import OMAStatements.S_mo_270050
import Mathlib

open OMA.S_mo_270050

private lemma reesLift_surj {R : Type*} [CommRing R] {I : Ideal R} {E : Type*}
    [AddCommGroup E] [Module R E] (φ : E →ₗ[R] I) (hφ : Function.Surjective φ) :
    Function.Surjective (reesLift φ) := by
  have hmono : ∀ (n : ℕ) (a : R) (ha : a ∈ I ^ n),
      ∃ s : SymmetricAlgebra R E, (reesLift φ s).val = Polynomial.C a * Polynomial.X ^ n := by
    intro n
    induction n with
    | zero =>
      intro a _
      refine ⟨algebraMap R (SymmetricAlgebra R E) a, ?_⟩
      rw [AlgHom.commutes]
      simp [Polynomial.algebraMap_eq]
    | succ n ih =>
      intro a ha
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro x hx y hy
        obtain ⟨sx, hsx⟩ := ih x hx
        obtain ⟨v, hv⟩ := hφ ⟨y, hy⟩
        refine ⟨sx * SymmetricAlgebra.ι R E v, ?_⟩
        rw [map_mul]
        change (reesLift φ sx).val * (reesLift φ (SymmetricAlgebra.ι R E v)).val = _
        have hι : (reesLift φ (SymmetricAlgebra.ι R E v)).val = Polynomial.C y * Polynomial.X := by
          unfold reesLift
          rw [SymmetricAlgebra.lift_ι_apply]
          change Polynomial.C (φ v).val * Polynomial.X = _
          rw [hv]
        rw [hsx, hι, pow_succ, map_mul]
        ring
      · intro x y ⟨sx, hsx⟩ ⟨sy, hsy⟩
        refine ⟨sx + sy, ?_⟩
        rw [map_add]
        change (reesLift φ sx).val + (reesLift φ sy).val = _
        rw [hsx, hsy, map_add, add_mul]
  intro ⟨p, hp⟩
  have hsum : p = ∑ n ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff n) * Polynomial.X ^ n := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using p.as_sum_range_C_mul_X_pow
  have hlift : ∀ n : ℕ, ∃ s : SymmetricAlgebra R E,
      (reesLift φ s).val = Polynomial.C (p.coeff n) * Polynomial.X ^ n :=
    fun n => hmono n (p.coeff n) (hp n)
  let s : ℕ → SymmetricAlgebra R E := fun n => Classical.choose (hlift n)
  have hs : ∀ n : ℕ, (reesLift φ (s n)).val = Polynomial.C (p.coeff n) * Polynomial.X ^ n :=
    fun n => Classical.choose_spec (hlift n)
  refine ⟨∑ n ∈ Finset.range (p.natDegree + 1), s n, Subtype.ext ?_⟩
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  simp_rw [hs]
  exact hsum.symm

theorem OMA.solution : type_of% @OMA.S_mo_270050.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ I E _ _ φ hφ
    have hsurj := reesLift_surj φ hφ
    exact ⟨hsurj, ⟨Ideal.quotientKerAlgEquivOfSurjective hsurj⟩⟩
  · -- surjXY is surjective
    intro ⟨p, hp⟩
    have hmem : ∃ a b : MvPolynomial (Fin 2) ℚ,
        p = a * MvPolynomial.X 0 + b * MvPolynomial.X 1 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · exact ⟨1, 0, by ring⟩
        · exact ⟨0, 1, by ring⟩
      · exact ⟨0, 0, by ring⟩
      · rintro x y _ _ ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
        exact ⟨a1 + a2, b1 + b2, by ring⟩
      · rintro r x _ ⟨a, b, rfl⟩
        exact ⟨r * a, r * b, by simp [smul_eq_mul]; ring⟩
    obtain ⟨a, b, hab⟩ := hmem
    exact ⟨(a, b), Subtype.ext hab.symm⟩
  · apply reesLift_surj
    intro ⟨p, hp⟩
    have hmem : ∃ a b : MvPolynomial (Fin 2) ℚ,
        p = a * MvPolynomial.X 0 + b * MvPolynomial.X 1 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · exact ⟨1, 0, by ring⟩
        · exact ⟨0, 1, by ring⟩
      · exact ⟨0, 0, by ring⟩
      · rintro x y _ _ ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
        exact ⟨a1 + a2, b1 + b2, by ring⟩
      · rintro r x _ ⟨a, b, rfl⟩
        exact ⟨r * a, r * b, by simp [smul_eq_mul]; ring⟩
    obtain ⟨a, b, hab⟩ := hmem
    exact ⟨(a, b), Subtype.ext hab.symm⟩
  · -- Koszul relation y * ι(1, 0) - x * ι(0, 1) ∈ ker (reesLift surjXY)
    rw [RingHom.mem_ker]
    change reesLift surjXY _ = 0
    apply Subtype.ext
    rw [map_sub, map_smul, map_smul]
    unfold reesLift
    rw [SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply]
    change MvPolynomial.X 1 • (Polynomial.C (surjXY (1, 0)).val * Polynomial.X) -
      MvPolynomial.X 0 • (Polynomial.C (surjXY (0, 1)).val * Polynomial.X) = 0
    simp only [surjXY, LinearMap.coe_mk, AddHom.coe_mk, one_mul, zero_mul, add_zero, zero_add,
      Algebra.smul_def, Polynomial.algebraMap_eq]
    ring
