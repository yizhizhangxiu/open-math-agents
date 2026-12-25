import OMAStatements.S_mo_246857
import Mathlib

open OMA.S_mo_246857 Polynomial

private lemma chowPow_X_C (a : ℚ) :
    ∀ n : ℕ, chowPow (X, C a) n =
      (X ^ n, if n = 0 then 0 else C ((n : ℚ) * a) * X ^ (n - 1))
  | 0 => by simp [chowPow]
  | 1 => by simp [chowPow, chowMul]
  | n + 2 => by
      rw [chowPow, chowPow_X_C a (n + 1)]
      apply Prod.ext
      · simp [chowMul, pow_succ]
      · simp only [chowMul, Nat.succ_ne_zero, ite_false, show n + 2 - 1 = n + 1 by omega,
          show n + 1 - 1 = n by omega, Nat.cast_add, Nat.cast_one]
        rw [show (X : Polynomial ℚ) ^ (n + 1) * C a = C a * X ^ (n + 1) by ring,
            show C (((n : ℚ) + 1) * a) * X ^ n * X = C (((n : ℚ) + 1) * a) * X ^ (n + 1) by ring,
            ← add_mul, ← map_add]
        congr 2; ring

private lemma poly_eval_bound {P : Polynomial ℚ} {k : ℕ} (hdeg : P.natDegree ≤ k) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ m : ℕ, 1 ≤ m → |P.eval (m : ℚ)| ≤ B * (m : ℚ) ^ k := by
  refine ⟨∑ i ∈ Finset.range (k + 1), |P.coeff i|,
    Finset.sum_nonneg fun i _ => abs_nonneg _, fun m hm => ?_⟩
  have hsum : P.eval (m : ℚ) = ∑ i ∈ Finset.range (k + 1), P.coeff i * (m : ℚ) ^ i := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rw [hsum, Finset.sum_mul]
  calc |∑ i ∈ Finset.range (k + 1), P.coeff i * (m : ℚ) ^ i|
      ≤ ∑ i ∈ Finset.range (k + 1), |P.coeff i * (m : ℚ) ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), |P.coeff i| * (m : ℚ) ^ k := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ (m : ℚ) ^ i by positivity)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by exact_mod_cast hm) (by omega)) (abs_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_246857.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r s dF dE hr hs hsr
    have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hsQ : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
    have hlam : chowPow (lambdaF r dF) r =
        (X ^ r, C ((r : ℚ) * (-(dF / (r : ℚ)))) * X ^ (r - 1)) := by
      unfold lambdaF
      rw [chowPow_X_C, if_neg (by omega)]
    have htop_lam : topDeg r dF (chowPow (lambdaF r dF) r) = 0 := by
      unfold topDeg
      rw [hlam]
      simp only [coeff_X_pow_self, mul_one, coeff_C_mul]
      field_simp [hrQ]
      ring
    have htop_dE : topDeg r dF (chowMul (subClass r s (dF - dE)) (X ^ s, 0)) = dE := by
      unfold topDeg chowMul subClass
      simp only [mul_zero, zero_add, ← pow_add, show r - s + s = r by omega,
        show r - s - 1 + s = r - 1 by omega, mul_assoc, coeff_X_pow_self, coeff_C_mul]
      ring
    have hlam_s : chowPow (lambdaF r dF) s =
        (X ^ s, C ((s : ℚ) * (-(dF / (r : ℚ)))) * X ^ (s - 1)) := by
      unfold lambdaF
      rw [chowPow_X_C, if_neg (by omega)]
    have htop_slope : topDeg r dF (chowMul (subClass r s (dF - dE)) (chowPow (lambdaF r dF) s)) =
        (s : ℚ) * (dE / (s : ℚ) - dF / (r : ℚ)) := by
      unfold topDeg chowMul subClass
      rw [hlam_s]
      simp only [← pow_add, show r - s + s = r by omega, coeff_X_pow_self, mul_one]
      have heq1 : X ^ (r - s) * (C ((s : ℚ) * (-(dF / (r : ℚ)))) * X ^ (s - 1)) =
          C ((s : ℚ) * (-(dF / (r : ℚ)))) * X ^ (r - 1) := by
        rw [show X ^ (r - s) * (C ((s : ℚ) * (-(dF / (r : ℚ)))) * X ^ (s - 1)) =
          C ((s : ℚ) * (-(dF / (r : ℚ)))) * (X ^ (r - s) * X ^ (s - 1)) by ring, ← pow_add]
        congr 2; omega
      have heq2 : C (-(dF - dE)) * X ^ (r - s - 1) * X ^ s =
          C (-(dF - dE)) * X ^ (r - 1) := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
      rw [heq1, heq2, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_self, mul_one, mul_one]
      field_simp [hsQ.ne', hrQ]
      ring
    refine ⟨htop_lam, htop_dE, htop_slope, ?_, ?_⟩
    · rw [htop_slope]
      constructor <;> intro h <;> nlinarith
    · rw [htop_slope]
      constructor <;> intro h <;> nlinarith
  · intro dF dE
    unfold topDeg chowMul subClass
    simp only [show 2 - 1 = 1 by omega, show 1 - 1 = 0 by omega, pow_one, pow_zero, mul_one]
    have h1 : (X * C (-(dF - dE)) + C (-(dF - dE)) * X : Polynomial ℚ) =
        C (-2 * (dF - dE)) * X := by
      simp only [map_mul, map_neg, map_ofNat]; ring
    rw [show (X * X : Polynomial ℚ) = X ^ 2 by ring, h1, coeff_X_pow_self, coeff_C_mul, coeff_X_one]
    ring
  · intro d muE muF c LE LF hd h1 h2
    have hdiff : ∀ m : ℕ, (redHilb d muF c LF).eval (m : ℚ) - (redHilb d muE c LE).eval (m : ℚ) =
        ((muF - muE) / (Nat.factorial (d - 1) : ℚ)) * (m : ℚ) ^ (d - 1) +
        (LF - LE).eval (m : ℚ) := by
      intro m
      unfold redHilb
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub]
      ring
    have hfac_pos : (0 : ℚ) < (Nat.factorial (d - 1) : ℚ) := by
      exact_mod_cast Nat.factorial_pos (d - 1)
    have hpos_ev : ∀ a : ℚ, 0 < a →
        ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 0 < a * (m : ℚ) ^ (d - 1) + (LF - LE).eval (m : ℚ) := by
      intro a ha
      by_cases hd1 : d = 1
      · subst hd1
        obtain ⟨hE0, hF0⟩ := h1 rfl
        refine ⟨0, fun m _ => by simp [hE0, hF0, ha]⟩
      · have hd2 : 2 ≤ d := by omega
        obtain ⟨hLE, hLF⟩ := h2 hd2
        have hdeg : (LF - LE).natDegree ≤ d - 2 := le_trans (natDegree_sub_le LF LE) (max_le hLF hLE)
        obtain ⟨B, hB0, hB⟩ := poly_eval_bound hdeg
        obtain ⟨N, hN⟩ := exists_nat_gt (B / a + 1)
        refine ⟨max N 1, fun m hm => ?_⟩
        have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
        have hmN : (N : ℚ) ≤ (m : ℚ) := by exact_mod_cast le_trans (le_max_left _ _) hm
        have hm_gt : B / a < (m : ℚ) := by linarith
        have ham : B < a * (m : ℚ) := by
          have := (div_lt_iff₀ ha).mp hm_gt
          linarith
        have hbd := hB m hm1
        have hneg : -(B * (m : ℚ) ^ (d - 2)) ≤ (LF - LE).eval (m : ℚ) := by
          linarith [neg_abs_le ((LF - LE).eval (m : ℚ))]
        have hpow : (m : ℚ) ^ (d - 1) = (m : ℚ) * (m : ℚ) ^ (d - 2) := by
          rw [← pow_succ']; congr 1; omega
        have hp_pos : (0 : ℚ) < (m : ℚ) ^ (d - 2) := by positivity
        rw [hpow]
        nlinarith
    refine ⟨fun hlt => ?_, fun ⟨N, hN⟩ => ?_⟩
    · have ha : 0 < (muF - muE) / (Nat.factorial (d - 1) : ℚ) :=
        div_pos (sub_pos.mpr hlt) hfac_pos
      obtain ⟨N, hN⟩ := hpos_ev _ ha
      exact ⟨N, fun m hm => by linarith [hdiff m, hN m hm]⟩
    · by_contra hgt
      push Not at hgt
      have hneg_ev : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
          0 < ((muE - muF) / (Nat.factorial (d - 1) : ℚ)) * (m : ℚ) ^ (d - 1) +
            (LE - LF).eval (m : ℚ) := by
        have ha : 0 < (muE - muF) / (Nat.factorial (d - 1) : ℚ) :=
          div_pos (sub_pos.mpr hgt) hfac_pos
        by_cases hd1 : d = 1
        · subst hd1
          obtain ⟨hE0, hF0⟩ := h1 rfl
          exact ⟨0, fun m _ => by simp only [hE0, hF0, sub_self, eval_zero, add_zero, Nat.sub_self, pow_zero, mul_one]; exact ha⟩
        · obtain ⟨hLE, hLF⟩ := h2 (by omega)
          have hdeg : (LE - LF).natDegree ≤ d - 2 := le_trans (natDegree_sub_le LE LF) (max_le hLE hLF)
          obtain ⟨B, hB0, hB⟩ := poly_eval_bound hdeg
          obtain ⟨M, hM⟩ := exists_nat_gt (B / ((muE - muF) / (Nat.factorial (d - 1) : ℚ)) + 1)
          refine ⟨max M 1, fun m hm => ?_⟩
          have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
          have hmM : (M : ℚ) ≤ (m : ℚ) := by exact_mod_cast le_trans (le_max_left _ _) hm
          have hm_gt : B / ((muE - muF) / (Nat.factorial (d - 1) : ℚ)) < (m : ℚ) := by linarith
          have ham : B < ((muE - muF) / (Nat.factorial (d - 1) : ℚ)) * (m : ℚ) := by
            have := (div_lt_iff₀ ha).mp hm_gt; linarith
          have hbd := hB m hm1
          have hneg : -(B * (m : ℚ) ^ (d - 2)) ≤ (LE - LF).eval (m : ℚ) := by
            linarith [neg_abs_le ((LE - LF).eval (m : ℚ))]
          have hpow : (m : ℚ) ^ (d - 1) = (m : ℚ) * (m : ℚ) ^ (d - 2) := by
            rw [← pow_succ']; congr 1; omega
          have hp_pos : (0 : ℚ) < (m : ℚ) ^ (d - 2) := by positivity
          rw [hpow]; nlinarith
      obtain ⟨M, hM⟩ := hneg_ev
      have h1 := hN (max N M) (le_max_left _ _)
      have h2 := hM (max N M) (le_max_right _ _)
      have h3 := hdiff (max N M)
      rw [eval_sub] at h2 h3
      have hneg : (muF - muE) / (Nat.factorial (d - 1) : ℚ) =
          -((muE - muF) / (Nat.factorial (d - 1) : ℚ)) := by ring
      rw [hneg] at h3
      linarith
  · intro mu c chiE chiF hlt
    refine ⟨0, fun m _ => ?_⟩
    unfold redHilb
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linarith
