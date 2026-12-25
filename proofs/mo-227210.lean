import OMAStatements.S_mo_227210
import Mathlib

open OMA.S_mo_227210

private noncomputable def buildPerm {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective
    (Fin.lastCases j (fun i => j.succAbove (τ i)))
    (Finite.injective_iff_bijective.mp fun a b hab => by
      revert b hab
      refine Fin.lastCases ?_ (fun i => ?_) a
      · intro b hab
        revert hab
        refine Fin.lastCases ?_ (fun k => ?_) b
        · intro _; rfl
        · intro hab
          rw [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
          exact (Fin.succAbove_ne j (τ k) hab.symm).elim
      · intro b hab
        revert hab
        refine Fin.lastCases ?_ (fun k => ?_) b
        · intro hab
          rw [Fin.lastCases_castSucc, Fin.lastCases_last] at hab
          exact (Fin.succAbove_ne j (τ i) hab).elim
        · intro hab
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at hab
          exact congrArg Fin.castSucc (τ.injective (Fin.succAbove_right_injective hab)))

private lemma buildPerm_last {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    buildPerm j τ (Fin.last n) = j := by
  change Fin.lastCases j (fun i => j.succAbove (τ i)) (Fin.last n) = j
  exact Fin.lastCases_last

private lemma buildPerm_castSucc {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    buildPerm j τ i.castSucc = j.succAbove (τ i) := by
  change Fin.lastCases j (fun i => j.succAbove (τ i)) i.castSucc = j.succAbove (τ i)
  exact Fin.lastCases_castSucc i

private noncomputable def permSplitEquiv (n : ℕ) : (Fin (n + 1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (fun p => buildPerm p.1 p.2)
    ⟨fun ⟨j1, τ1⟩ ⟨j2, τ2⟩ heq => by
      have hj : j1 = j2 := by
        have := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n)) heq
        simpa [buildPerm_last] using this
      subst hj
      refine Prod.ext rfl (Equiv.ext fun i => ?_)
      have := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ i.castSucc) heq
      simp only [buildPerm_castSucc] at this
      exact Fin.succAbove_right_injective this,
     fun σ => by
      let j : Fin (n + 1) := σ (Fin.last n)
      have hne : ∀ i : Fin n, σ i.castSucc ≠ j := fun i h =>
        Fin.castSucc_ne_last i (σ.injective h)
      let f : Fin n → Fin n := fun i =>
        Classical.choose (Fin.exists_succAbove_eq (hne i))
      have hf : ∀ i : Fin n, j.succAbove (f i) = σ i.castSucc := fun i =>
        Classical.choose_spec (Fin.exists_succAbove_eq (hne i))
      have hfinj : Function.Injective f := fun i k hik => by
        have h1 : σ i.castSucc = σ k.castSucc := by rw [← hf i, ← hf k, hik]
        exact Fin.castSucc_injective n (σ.injective h1)
      let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      refine ⟨(j, τ), Equiv.ext fun x => ?_⟩
      refine Fin.lastCases ?_ (fun i => ?_) x
      · exact buildPerm_last j τ
      · rw [buildPerm_castSucc]
        exact hf i⟩

private lemma invLen_buildPerm {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    invLen (buildPerm j τ) = invLen τ + (n - j.val) := by
  let S := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    (fun p => p.1 < p.2 ∧ buildPerm j τ p.2 < buildPerm j τ p.1)
  let S1 := S.filter (fun p => p.2 ≠ Fin.last n)
  let S2 := S.filter (fun p => p.2 = Fin.last n)
  have hsplit : S.card = S1.card + S2.card := by
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 =>
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : S1 ∪ S2 = S := by
      ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hc1 : S1.card = invLen τ := by
    unfold invLen
    refine Finset.card_bij (fun p hp =>
      (p.1.castPred (by
        have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        intro h1; rw [h1] at hs; exact (not_lt_of_ge (Fin.le_last p.2) hs)),
       p.2.castPred (Finset.mem_filter.mp hp).2)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨⟨hab, hinv⟩, hb⟩ := hp
      have ha : a ≠ Fin.last n := fun h1 => by rw [h1] at hab; exact not_lt_of_ge (Fin.le_last b) hab
      refine ⟨by simpa [Fin.castPred_lt_castPred_iff] using hab, ?_⟩
      have h1 : buildPerm j τ a = j.succAbove (τ (a.castPred ha)) := by
        simpa [Fin.castSucc_castPred] using buildPerm_castSucc j τ (a.castPred ha)
      have h2 : buildPerm j τ b = j.succAbove (τ (b.castPred hb)) := by
        simpa [Fin.castSucc_castPred] using buildPerm_castSucc j τ (b.castPred hb)
      rw [h1, h2] at hinv
      exact (Fin.succAbove_lt_succAbove_iff.mp hinv)
    · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.castPred_inj.mp heq.1) (Fin.castPred_inj.mp heq.2)
    · intro ⟨i, k⟩ hik
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hik
      refine ⟨(i.castSucc, k.castSucc), ?_, by simp⟩
      simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨Fin.castSucc_lt_castSucc_iff.mpr hik.1, ?_⟩, Fin.castSucc_ne_last k⟩
      rw [buildPerm_castSucc, buildPerm_castSucc]
      exact Fin.succAbove_lt_succAbove_iff.mpr hik.2
  have hc2 : S2.card = n - j.val := by
    have hbij : S2.card = ((Finset.univ : Finset (Fin n)).filter (fun k => j.val ≤ k.val)).card := by
      refine Finset.card_bij (fun p hp =>
        τ (p.1.castPred (by
          have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          intro h1; rw [h1] at hs; exact not_lt_of_ge (Fin.le_last p.2) hs))) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        obtain ⟨⟨hab, hinv⟩, hb⟩ := hp
        subst hb
        have ha : a ≠ Fin.last n := fun h1 => by rw [h1] at hab; exact not_lt_of_ge (Fin.le_last _) hab
        rw [buildPerm_last] at hinv
        have h1 : buildPerm j τ a = j.succAbove (τ (a.castPred ha)) := by
          simpa [Fin.castSucc_castPred] using buildPerm_castSucc j τ (a.castPred ha)
        rw [h1] at hinv
        by_contra hlt
        have hcast : (τ (a.castPred ha)).val < j.val := by omega
        have hval : (j.succAbove (τ (a.castPred ha))).val = (τ (a.castPred ha)).val := by
          rw [Fin.succAbove_of_castSucc_lt]
          · simp
          · exact Fin.lt_def.mpr hcast
        have := Fin.lt_def.mp hinv
        omega
      · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        exact Prod.ext (Fin.castPred_inj.mp (τ.injective heq)) (hb1.trans hb2.symm)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨((τ⁻¹ k).castSucc, Fin.last n), ?_, by simp⟩
        simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨Fin.castSucc_lt_last _, ?_⟩, trivial⟩
        rw [buildPerm_last, buildPerm_castSucc, show τ (τ⁻¹ k) = k from τ.apply_symm_apply k]
        rw [Fin.succAbove_of_le_castSucc]
        · exact Fin.lt_def.mpr (by simp; omega)
        · exact Fin.le_def.mpr (by simp; omega)
    rw [hbij]
    have hcard : ((Finset.univ : Finset (Fin n)).filter (fun k => j.val ≤ k.val)).card =
        (Finset.Ico j.val n).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Ico.mpr ⟨hk, k.isLt⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        rw [Finset.mem_Ico] at hm
        exact ⟨⟨m, hm.2⟩, by simp [hm.1], rfl⟩
    rw [hcard, Nat.card_Ico]
  change S.card = invLen τ + (n - j.val)
  rw [hsplit, hc1, hc2]

private lemma poincare_eq : ∀ n : ℕ,
    ∑ σ : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^ invLen σ = flagPoincare n
  | 0 => by
      have h0 : invLen (1 : Equiv.Perm (Fin 0)) = 0 := by simp [invLen]
      simp [flagPoincare, h0]
  | n + 1 => by
      rw [← Equiv.sum_comp (permSplitEquiv n)]
      change ∑ p : Fin (n + 1) × Equiv.Perm (Fin n),
        (Polynomial.X : Polynomial ℤ) ^ invLen (buildPerm p.1 p.2) = flagPoincare (n + 1)
      have hterm : ∀ p : Fin (n + 1) × Equiv.Perm (Fin n),
          (Polynomial.X : Polynomial ℤ) ^ invLen (buildPerm p.1 p.2) =
          (Polynomial.X : Polynomial ℤ) ^ invLen p.2 * (Polynomial.X : Polynomial ℤ) ^ (n - p.1.val) :=
        fun p => by rw [invLen_buildPerm, pow_add]
      rw [Finset.sum_congr rfl (fun p _ => hterm p)]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul]
      rw [← Finset.mul_sum, poincare_eq n, mul_comm]
      have hfac : ∑ j : Fin (n + 1), (Polynomial.X : Polynomial ℤ) ^ (n - j.val) =
          ∑ k ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℤ) ^ k := by
        refine Finset.sum_bij (fun j _ => n - j.val) ?_ ?_ ?_ ?_
        · intro j _; rw [Finset.mem_range]; omega
        · intro a _ b _ hab; apply Fin.ext; omega
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨⟨n - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro j _; rfl
      rw [hfac]
      unfold flagPoincare
      rw [Finset.prod_range_succ, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_227210.main := by
  refine ⟨poincare_eq, ?_, ?_, ?_⟩
  · intro n
    have h := congrArg (Polynomial.eval (1 : ℤ)) (poincare_eq n)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      flagPoincare, Polynomial.eval_prod, Finset.card_range] at h
    exact_mod_cast h
  · intro n hn
    have h := congrArg (Polynomial.eval (-1 : ℤ)) (poincare_eq n)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X,
      flagPoincare, Polynomial.eval_prod] at h
    rw [h]
    apply Finset.prod_eq_zero (i := 1) (Finset.mem_range.mpr (by omega))
    simp [Finset.sum_range_succ]
  · intro W _ _ _
    refine ⟨?_, ?_⟩
    · intro g
      classical
      rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ W), Matrix.trace]
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, leftReg,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
      by_cases hg : g = 1
      · subst hg
        simp
      · have hne : ∀ h : W, g⁻¹ * h ≠ h := fun h heq => by
          have : g⁻¹ = 1 := mul_right_cancel (b := h) (by rwa [one_mul])
          exact hg (inv_eq_one.mp this)
        simp [hg, hne]
    · let e : regInvSub W ≃ₗ[ℚ] ℚ :=
        { toFun := fun f => f.val 1
          invFun := fun c => ⟨fun _ => c, fun _ _ => rfl⟩
          left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun h => by
            have := hf h 1; simp only [mul_one] at this; exact this.symm)
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e.finrank_eq, Module.finrank_self]
