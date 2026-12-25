import OMAStatements.S_mo_152770

open OMA.S_mo_152770 Filter

lemma base_pos (r : ℝ) : 0 < 1 + r ^ 2 := by positivity

lemma dpow (a r : ℝ) : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ a) (2 * r * a * (1 + r ^ 2) ^ (a - 1)) r := by
  have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  exact h.rpow_const (Or.inl (base_pos r).ne')

lemma split (a r : ℝ) (k : ℕ) : (1 + r ^ 2) ^ (a + k) = (1 + r ^ 2) ^ a * (1 + r ^ 2) ^ k := by
  rw [Real.rpow_add (base_pos r), Real.rpow_natCast]


theorem OMA.solution : type_of% @OMA.S_mo_152770.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN
    have h3 : (3:ℝ) ≤ N := mod_cast hN
    have h2 : (0:ℝ) < (N:ℝ) - 2 := by linarith
    refine ⟨?_, by norm_num [pCrit], by norm_num [pCrit], by norm_num [pCrit], ?_, ?_⟩
    · rw [pCrit, lt_div_iff₀ h2]; linarith
    · unfold pCrit; field_simp; ring
    · have hg := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4:ℝ)).const_add 1
      simp only [mul_zero, add_zero] at hg
      refine hg.congr (fun k => ?_)
      have : (k:ℝ) + 1 ≠ 0 := by positivity
      unfold pCrit; push_cast
      rw [show (k:ℝ) + 3 - 2 = k + 1 by ring]
      field_simp; ring
  · intro N r hN hr
    have h3 : (3:ℝ) ≤ N := mod_cast hN
    have h2 : (N:ℝ) - 2 ≠ 0 := by intro h; linarith
    refine ⟨Real.rpow_pos_of_pos (base_pos r) _, by simp [bubble], ?_, ?_⟩
    · exact (tendsto_rpow_neg_atTop (by linarith : (0:ℝ) < ((N:ℝ) - 2) / 2)).comp
        (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
    · set a : ℝ := -(((N : ℝ) - 2) / 2) with ha
      have d1 : deriv (bubble N) = fun x => 2 * x * a * (1 + x ^ 2) ^ (a - 1) := by
        funext x; exact (dpow a x).deriv
      have d2 : HasDerivAt (fun x => 2 * x * a * (1 + x ^ 2) ^ (a - 1))
          (2 * a * (1 + r ^ 2) ^ (a - 1) + 2 * r * a * (2 * r * (a-1) * (1 + r ^ 2) ^ (a - 1 - 1))) r := by
        exact ((((hasDerivAt_id r).const_mul 2).mul_const a).mul (dpow (a-1) r)).congr_deriv (by simp)
      have e : (bubble N r) ^ (pCrit N) = (1 + r ^ 2) ^ (a - 2) := by
        unfold bubble
        rw [← Real.rpow_mul (base_pos r).le]
        congr 1
        rw [ha]; unfold pCrit; field_simp; ring
      unfold radLap
      rw [e, d1, d2.deriv]
      have s1 : (1 + r ^ 2) ^ (a - 1) = (1 + r ^ 2) ^ (a - 2) * (1 + r ^ 2) ^ 1 := by
        rw [← split]; congr 1; push_cast; ring
      have s2 : a - 1 - 1 = a - 2 := by ring
      simp only []
      rw [s2, s1]
      generalize (1 + r ^ 2) ^ (a - 2) = P
      rw [ha]
      field_simp
      ring
  · intro N r hN hr
    have h3 : (3:ℝ) ≤ N := mod_cast hN
    have h2 : (N:ℝ) - 2 ≠ 0 := by intro h; linarith
    refine ⟨?_, ?_, ?_, by simp [dilMode], ?_⟩
    · set a : ℝ := -(((N : ℝ) - 2) / 2) with ha
      set m : ℝ := ((N : ℝ) - 2) / 2 with hm
      have hl : HasDerivAt (fun l : ℝ => l * r) r 1 := by
        simpa using (hasDerivAt_id (1:ℝ)).mul_const r
      have hb : HasDerivAt (fun l : ℝ => bubble N (l * r)) ((2 * r * a * (1 + r ^ 2) ^ (a - 1)) * r) 1 := by
        have h0 : HasDerivAt (bubble N) (2 * r * a * (1 + r ^ 2) ^ (a - 1)) (1 * r) := by
          rw [one_mul]; exact dpow a r
        exact h0.comp 1 hl
      have hp : HasDerivAt (fun l : ℝ => l ^ m) m 1 := by
        simpa using Real.hasDerivAt_rpow_const (x := 1) (p := m) (Or.inl one_ne_zero)
      refine (hp.mul hb).deriv.trans ?_
      have e0 : bubble N (1 * r) = (1 + r ^ 2) ^ (a - 1) * (1 + r ^ 2) ^ 1 := by
        rw [one_mul, ← split]; unfold bubble; rw [← ha]; congr 1; push_cast; ring
      have e1 : -((N:ℝ)/2) = a - 1 := by rw [ha]; ring
      unfold dilMode
      rw [e0, e1, Real.one_rpow, ← hm, show a = -m by rw [ha]]
      ring
    · set b : ℝ := -((N : ℝ) / 2) with hb
      set m : ℝ := ((N : ℝ) - 2) / 2 with hm
      have q : ∀ x : ℝ, HasDerivAt (fun x : ℝ => m * (1 - x^2)) (m * (-(2*x))) x := by
        intro x
        simpa using ((hasDerivAt_pow 2 x).const_sub 1).const_mul m
      have d1 : deriv (dilMode N) = fun x => m * (-(2*x)) * (1 + x ^ 2) ^ b + m * (1 - x^2) * (2 * x * b * (1 + x ^ 2) ^ (b - 1)) := by
        funext x; exact ((q x).mul (dpow b x)).deriv
      have q2 : HasDerivAt (fun x : ℝ => m * (-(2*x))) (m * (-2)) r := by
        simpa using (((hasDerivAt_id r).const_mul 2).neg).const_mul m
      have q3 : HasDerivAt (fun x : ℝ => 2 * x * b * (1 + x ^ 2) ^ (b - 1))
          (2 * b * (1 + r ^ 2) ^ (b - 1) + 2 * r * b * (2 * r * (b-1) * (1 + r ^ 2) ^ (b - 1 - 1))) r := by
        exact ((((hasDerivAt_id r).const_mul 2).mul_const b).mul (dpow (b-1) r)).congr_deriv (by simp)
      have d2 := (q2.fun_mul (dpow b r)).fun_add ((q r).fun_mul q3)
      have e : (bubble N r) ^ (pCrit N - 1) = ((1 + r ^ 2) ^ 2)⁻¹ := by
        unfold bubble
        rw [← Real.rpow_mul (base_pos r).le, ← Real.rpow_natCast (1 + r^2) 2, ← Real.rpow_neg (base_pos r).le]
        congr 1
        unfold pCrit; push_cast; field_simp; ring
      unfold linCrit radLap
      rw [e, d1, d2.deriv]
      unfold dilMode
      rw [← hb, ← hm]
      have s1 : (1 + r ^ 2) ^ b = (1 + r ^ 2) ^ (b - 2) * (1 + r ^ 2) ^ 2 := by
        rw [← split]; congr 1; push_cast; ring
      have s0 : (1 + r ^ 2) ^ (b-1) = (1 + r ^ 2) ^ (b - 2) * (1 + r ^ 2) ^ 1 := by
        rw [← split]; congr 1; push_cast; ring
      have s2 : b - 1 - 1 = b - 2 := by ring
      simp only []
      rw [s2, s1, s0]
      generalize (1 + r ^ 2) ^ (b - 2) = P
      have hr0 := hr.ne'
      have hB := (base_pos r).ne'
      have hN' : (N:ℝ) = -2 * b := by rw [hb]; ring
      have hm' : m = -b - 1 := by rw [hm, hb]; ring
      unfold pCrit
      rw [hm', hN']
      have : -2 * b - 2 ≠ 0 := by rw [← hN']; exact h2
      field_simp
      ring
    · simpa [dilMode] using (by linarith : (0:ℝ) < ((N:ℝ) - 2) / 2)
    · intro h1
      unfold dilMode
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by nlinarith)) (Real.rpow_pos_of_pos (base_pos r) _)
