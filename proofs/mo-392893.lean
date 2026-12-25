import OMAStatements.S_mo_392893
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392893.main := by
  intro K _ n hn
  refine ⟨fun c ↦ ?_, fun c A ↦ by simp, ?_⟩
  · rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  · dsimp only
    let I : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ n}
    let h : Polynomial K ⧸ I := Ideal.Quotient.mk I Polynomial.X
    have hhn : h ^ n = 0 := by
      change Ideal.Quotient.mk I (Polynomial.X ^ n) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hne : ∀ k : ℕ, k < n → h ^ k ≠ 0 := by
      intro k hk heq
      change Ideal.Quotient.mk I (Polynomial.X ^ k) = 0 at heq
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at heq
      have hdeg := Polynomial.natDegree_le_of_dvd heq (pow_ne_zero k Polynomial.X_ne_zero)
      simp only [Polynomial.natDegree_X_pow] at hdeg
      omega
    have hfin_eq : Module.finrank K (Polynomial K ⧸ I) = n := by
      let ev0 : Polynomial K →ₗ[K] (Fin n → K) :=
        { toFun := fun p i ↦ p.coeff i.val
          map_add' := fun p q ↦ by funext i; exact Polynomial.coeff_add p q i.val
          map_smul' := fun c p ↦ by funext i; exact Polynomial.coeff_smul c p i.val }
      let ev : (Polynomial K ⧸ I) →ₗ[K] (Fin n → K) :=
        Submodule.liftQ (I.restrictScalars K) ev0 (fun p hp ↦ by
          change p ∈ I at hp
          rw [Ideal.mem_span_singleton] at hp
          obtain ⟨q, rfl⟩ := hp
          funext i
          change (Polynomial.X ^ n * q).coeff i.val = 0
          rw [Polynomial.coeff_X_pow_mul']
          exact if_neg (by omega))
      let inv : (Fin n → K) →ₗ[K] (Polynomial K ⧸ I) :=
        { toFun := fun v ↦ Submodule.Quotient.mk (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ i.val)
          map_add' := fun u v ↦ by
            rw [← Submodule.Quotient.mk_add]; congr 1
            simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ by
            rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
            congr 1
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Pi.smul_apply, smul_eq_mul, Polynomial.smul_eq_C_mul, map_mul, mul_assoc] }
      have hleft : ∀ x, inv (ev x) = x := by
        intro x
        obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (∑ i : Fin n, Polynomial.C (p.coeff i.val) * Polynomial.X ^ i.val) =
          Submodule.Quotient.mk p
        rw [Submodule.Quotient.eq]
        change (∑ i : Fin n, Polynomial.C (p.coeff i.val) * Polynomial.X ^ i.val) - p ∈ I
        rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
        intro d hd
        rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨d, hd⟩]
        · simp
        · intro j _ hj
          have hne' : d ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul_X_pow, hne']
        · intro h; exact absurd (Finset.mem_univ (⟨d, hd⟩ : Fin n)) h
      have hright : ∀ v, ev (inv v) = v := by
        intro v; funext i
        change (∑ j : Fin n, Polynomial.C (v j) * Polynomial.X ^ j.val).coeff i.val = v i
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          have hne' : i.val ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul_X_pow, hne']
        · intro h; exact absurd (Finset.mem_univ i) h
      let e : (Polynomial K ⧸ I) ≃ₗ[K] (Fin n → K) :=
        LinearEquiv.ofLinearMap ev inv (LinearMap.ext hright) (LinearMap.ext hleft)
      rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_fin]
    exact ⟨hhn, hne, hfin_eq, by rw [Module.finrank_pi, Fintype.card_fin]⟩
