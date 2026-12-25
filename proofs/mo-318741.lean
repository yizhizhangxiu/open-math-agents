import OMAStatements.S_mo_318741
import Mathlib

open OMA.S_mo_318741 Polynomial

private lemma coeff_eq_zero_of_mem_span_X_pow (n : ℕ) {p : Polynomial ℤ}
    (hp : p ∈ Ideal.span {Polynomial.X ^ (n + 1)}) (k : ℕ) (hk : k ≤ n) :
    p.coeff k = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  obtain ⟨q, rfl⟩ := hp
  rw [coeff_X_pow_mul']
  rw [if_neg (by omega)]

private lemma hClass_pow (n k : ℕ) :
    (hClass n) ^ k = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ (n + 1)}) (X ^ k) := by
  simp [hClass, ← map_pow]

theorem OMA.solution : type_of% @OMA.S_mo_318741.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · rw [hClass_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    · intro k a b hk hab
      have hsub : (a - b) • (hClass n) ^ k = 0 := by
        rw [sub_smul, hab, sub_self]
      rw [hClass_pow, show (a - b) • Ideal.Quotient.mk (Ideal.span {(X : Polynomial ℤ) ^ (n + 1)}) (X ^ k) =
          Ideal.Quotient.mk (Ideal.span {(X : Polynomial ℤ) ^ (n + 1)}) (C (a - b) * X ^ k) by
        rw [zsmul_eq_mul, ← map_intCast (Ideal.Quotient.mk (Ideal.span {(X : Polynomial ℤ) ^ (n + 1)})), ← map_mul]
        exact congrArg (Ideal.Quotient.mk _) (by rw [show C (a - b) = ((a - b : ℤ) : Polynomial ℤ) from map_intCast C (a - b)])] at hsub
      rw [Ideal.Quotient.eq_zero_iff_mem] at hsub
      have hc := coeff_eq_zero_of_mem_span_X_pow n hsub k hk
      rw [coeff_C_mul, coeff_X_pow_self, mul_one] at hc
      omega
  · intro heq
    have hsub : (hClass 3) ^ 2 - (hClass 3) ^ 1 = 0 := sub_eq_zero.mpr heq
    rw [hClass_pow, hClass_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hsub
    have hc := coeff_eq_zero_of_mem_span_X_pow 3 hsub 2 (by omega)
    simp [coeff_sub, coeff_X_pow, coeff_X] at hc
  · intro n d1 d2 deg1 deg2 hd1 hd2
    have hprod : fundClass n d1 deg1 * fundClass n d2 deg2 =
        ((deg1 * deg2 : ℕ) : ℤ) • (hClass n) ^ ((n - d1) + (n - d2)) := by
      unfold fundClass
      rw [smul_mul_smul_comm, ← pow_add]
      push_cast
      rfl
    refine ⟨fun hle => ?_, fun hlt => ?_⟩
    · rw [hprod]
      unfold fundClass
      congr 2; omega
    · rw [hprod]
      have hge : n + 1 ≤ (n - d1) + (n - d2) := by omega
      have hzero : (hClass n) ^ ((n - d1) + (n - d2)) = 0 := by
        rw [show (n - d1) + (n - d2) = (n + 1) + (((n - d1) + (n - d2)) - (n + 1)) by omega,
            pow_add, hClass_pow n (n + 1),
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
            zero_mul]
      rw [hzero, smul_zero]
  · intro n d deg hd
    unfold fundClass
    rw [smul_mul_assoc, ← pow_add, show n - d + d = n by omega]
