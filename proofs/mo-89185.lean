import OMAStatements.S_mo_89185
import Mathlib

open OMA.S_mo_89185 Polynomial

private def NonnegPoly (P : Polynomial ℤ) : Prop := ∀ k : ℕ, 0 ≤ P.coeff k

private lemma nonneg_one : NonnegPoly 1 := by
  intro k
  by_cases h : k = 0 <;> simp [h, coeff_one]

private lemma nonneg_mul {P Q : Polynomial ℤ} (hP : NonnegPoly P) (hQ : NonnegPoly Q) :
    NonnegPoly (P * Q) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)

private lemma nonneg_pow {P : Polynomial ℤ} (hP : NonnegPoly P) : ∀ m : ℕ, NonnegPoly (P ^ m)
  | 0 => by simpa using nonneg_one
  | m + 1 => by rw [pow_succ]; exact nonneg_mul (nonneg_pow hP m) hP

private lemma coeff_truncGeom (d k : ℕ) :
    (truncGeom d).coeff k = if k < d - 1 then 1 else 0 := by
  unfold truncGeom
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  simp [Finset.mem_range]

private lemma nonneg_truncGeom (d : ℕ) : NonnegPoly (truncGeom d) := by
  intro k
  rw [coeff_truncGeom]
  split_ifs <;> norm_num

private def IsPalin (M : ℕ) (P : Polynomial ℤ) : Prop :=
  (∀ k : ℕ, M < k → P.coeff k = 0) ∧ (∀ k : ℕ, k ≤ M → P.coeff k = P.coeff (M - k))

private lemma palin_one : IsPalin 0 1 := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have : k ≠ 0 := by omega
    simp [coeff_one, this]
  · have : k = 0 := by omega
    subst this; simp

private lemma palin_mul {M N : ℕ} {P Q : Polynomial ℤ} (hP : IsPalin M P) (hQ : IsPalin N Q) :
    IsPalin (M + N) (P * Q) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : M < x.1
    · simp [hP.1 x.1 h1]
    · have h2 : N < x.2 := by omega
      simp [hQ.1 x.2 h2]
  · intro k hk
    rw [coeff_mul, coeff_mul]
    have hsplit : ∀ (m : ℕ),
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, P.coeff x.1 * Q.coeff x.2 =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun x => x.1 ≤ M ∧ x.2 ≤ N),
          P.coeff x.1 * Q.coeff x.2 := by
      intro m
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnf
      rw [Finset.mem_filter] at hnf
      push Not at hnf
      by_cases h1 : x.1 ≤ M
      · have h2 : N < x.2 := hnf hx h1
        simp [hQ.1 x.2 h2]
      · simp [hP.1 x.1 (by omega)]
    rw [hsplit k, hsplit (M + N - k)]
    refine Finset.sum_bij (fun x _ => (M - x.1, N - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      refine ⟨by omega, by omega, by omega⟩
    · intro x hx y hy hxy
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext (by omega) (by omega)
    · intro y hy
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hy
      refine ⟨(M - y.1, N - y.2), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by omega, by omega, by omega⟩
      · exact Prod.ext (by omega) (by omega)
    · intro x hx
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [hP.2 x.1 hx.2.1, hQ.2 x.2 hx.2.2]

private lemma palin_pow {M : ℕ} {P : Polynomial ℤ} (hP : IsPalin M P) :
    ∀ m : ℕ, IsPalin (m * M) (P ^ m)
  | 0 => by simpa using palin_one
  | m + 1 => by
      rw [pow_succ, show (m + 1) * M = m * M + M by ring]
      exact palin_mul (palin_pow hP m) hP

private lemma palin_truncGeom {d : ℕ} (hd : 2 ≤ d) : IsPalin (d - 2) (truncGeom d) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [coeff_truncGeom, if_neg (by omega)]
  · rw [coeff_truncGeom, coeff_truncGeom, if_pos (by omega), if_pos (by omega)]

private lemma sum_range_choose_add (m : ℕ) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), Nat.choose (j + m) m = Nat.choose (k + m + 1) (m + 1)
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, sum_range_choose_add m k]
      rw [show k + 1 + m + 1 = (k + m + 1) + 1 by omega,
          show k + 1 + m = k + m + 1 by omega]
      rw [add_comm, ← Nat.choose_succ_succ (k + m + 1) m]

private lemma coeff_truncGeom_pow_le (r : ℕ) :
    ∀ m k : ℕ, k ≤ r → ((truncGeom (r + 2)) ^ (m + 1)).coeff k = (Nat.choose (k + m) m : ℤ)
  | 0, k, hk => by
      simp only [zero_add, pow_one, coeff_truncGeom, Nat.choose_zero_right, Nat.cast_one]
      rw [if_pos (by omega)]
  | m + 1, k, hk => by
      rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsum :
          ∑ j ∈ Finset.range (k + 1),
            ((truncGeom (r + 2)) ^ (m + 1)).coeff j * (truncGeom (r + 2)).coeff (k - j) =
          ∑ j ∈ Finset.range (k + 1), (Nat.choose (j + m) m : ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [coeff_truncGeom_pow_le r m j (by omega), coeff_truncGeom, if_pos (by omega), mul_one]
      rw [hsum, ← Nat.cast_sum, sum_range_choose_add m k]
      congr 2

theorem OMA.solution : type_of% @OMA.S_mo_89185.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n d p
    unfold primHodge
    split_ifs
    · exact nonneg_pow (nonneg_truncGeom d) (n + 1) _
    · exact le_rfl
  · intro n d p hn hd hp
    have hpal : IsPalin ((n + 1) * (d - 2)) ((truncGeom d) ^ (n + 1)) :=
      palin_pow (palin_truncGeom hd) (n + 1)
    have hq : n - 1 - p + 1 = n - p := by omega
    unfold primHodge
    rw [hq]
    by_cases h1 : n + 1 ≤ (p + 1) * d <;> by_cases h2 : n + 1 ≤ (n - p) * d
    · rw [if_pos h1, if_pos h2]
      have hsum : ((p + 1) * d - (n + 1)) + ((n - p) * d - (n + 1)) = (n + 1) * (d - 2) := by
        have hadd : (p + 1) * d + (n - p) * d = (n + 1) * d := by
          rw [← add_mul]; congr 1; omega
        zify [h1, h2, show 2 ≤ d by omega] at hadd ⊢
        linarith
      rw [hpal.2 ((p + 1) * d - (n + 1)) (by omega)]
      congr 1; omega
    · rw [if_pos h1, if_neg h2]
      apply hpal.1
      have hadd : (p + 1) * d + (n - p) * d = (n + 1) * d := by
        rw [← add_mul]; congr 1; omega
      zify [h1, show 2 ≤ d by omega] at hadd h2 ⊢
      linarith
    · rw [if_neg h1, if_pos h2]
      symm
      apply hpal.1
      have hadd : (p + 1) * d + (n - p) * d = (n + 1) * d := by
        rw [← add_mul]; congr 1; omega
      zify [h2, show 2 ≤ d by omega] at hadd h1 ⊢
      linarith
    · rw [if_neg h1, if_neg h2]
  · intro n d hn hd
    refine ⟨fun hlt => ?_, fun hle => ?_⟩
    · unfold primHodge
      rw [if_neg (by omega)]
    · unfold primHodge
      rw [if_pos (by omega)]
      have hdr : d = (d - 2) + 2 := by omega
      have hk : (0 + 1) * d - (n + 1) = d - (n + 1) := by omega
      rw [hk, show truncGeom d = truncGeom ((d - 2) + 2) by rw [← hdr]]
      rw [coeff_truncGeom_pow_le (d - 2) n (d - (n + 1)) (by omega)]
      congr 2; omega
  · have ht : truncGeom 3 = 1 + X := by
      simp [truncGeom, Finset.sum_range_succ]
    have hpow : (truncGeom 3) ^ 3 = 1 + C 3 * X + C 3 * X ^ 2 + X ^ 3 := by
      rw [ht]; simp only [map_ofNat]; ring
    have hc : ∀ k : ℕ, ((truncGeom 3) ^ 3).coeff k =
        (if k = 0 then 1 else 0) + (if k = 1 then 3 else 0) +
        (if k = 2 then 3 else 0) + (if k = 3 then 1 else 0) := by
      intro k
      rw [hpow]
      simp [coeff_add, coeff_one, coeff_X_pow, coeff_X, eq_comm]
    refine ⟨?_, ?_⟩ <;> simp [primHodge, hc]
  · have ht : truncGeom 4 = 1 + X + X ^ 2 := by
      simp [truncGeom, Finset.sum_range_succ]
    have hpow : (truncGeom 4) ^ 4 =
        1 + C 4 * X + C 10 * X ^ 2 + C 16 * X ^ 3 + C 19 * X ^ 4 +
        C 16 * X ^ 5 + C 10 * X ^ 6 + C 4 * X ^ 7 + X ^ 8 := by
      rw [ht]; simp only [map_ofNat]; ring
    have hc : ∀ k : ℕ, ((truncGeom 4) ^ 4).coeff k =
        (if k = 0 then 1 else 0) + (if k = 1 then 4 else 0) +
        (if k = 2 then 10 else 0) + (if k = 3 then 16 else 0) +
        (if k = 4 then 19 else 0) + (if k = 5 then 16 else 0) +
        (if k = 6 then 10 else 0) + (if k = 7 then 4 else 0) +
        (if k = 8 then 1 else 0) := by
      intro k
      rw [hpow]
      simp [coeff_add, coeff_one, coeff_X_pow, coeff_X, eq_comm]
    refine ⟨?_, ?_, ?_⟩ <;> simp [primHodge, hc]
  · have ht : truncGeom 5 = 1 + X + X ^ 2 + X ^ 3 := by
      simp [truncGeom, Finset.sum_range_succ]
    have hpow : (truncGeom 5) ^ 5 =
        1 + C 5 * X + C 15 * X ^ 2 + C 35 * X ^ 3 + C 65 * X ^ 4 +
        C 101 * X ^ 5 + C 135 * X ^ 6 + C 155 * X ^ 7 + C 155 * X ^ 8 +
        C 135 * X ^ 9 + C 101 * X ^ 10 + C 65 * X ^ 11 + C 35 * X ^ 12 +
        C 15 * X ^ 13 + C 5 * X ^ 14 + X ^ 15 := by
      rw [ht]; simp only [map_ofNat]; ring
    have hc : ∀ k : ℕ, ((truncGeom 5) ^ 5).coeff k =
        (if k = 0 then 1 else 0) + (if k = 1 then 5 else 0) +
        (if k = 2 then 15 else 0) + (if k = 3 then 35 else 0) +
        (if k = 4 then 65 else 0) + (if k = 5 then 101 else 0) +
        (if k = 6 then 135 else 0) + (if k = 7 then 155 else 0) +
        (if k = 8 then 155 else 0) + (if k = 9 then 135 else 0) +
        (if k = 10 then 101 else 0) + (if k = 11 then 65 else 0) +
        (if k = 12 then 35 else 0) + (if k = 13 then 15 else 0) +
        (if k = 14 then 5 else 0) + (if k = 15 then 1 else 0) := by
      intro k
      rw [hpow]
      simp [coeff_add, coeff_one, coeff_X_pow, coeff_X, eq_comm]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [primHodge, hc]
