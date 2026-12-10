import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# A three-state periodic regression test

This is an explicit positive spectral example, not a Wilson counterexample.
Unnormalized weights suffice because the same Gibbs factor cancels in the
ratio and the first moment.
-/

open Filter
open scoped Topology
namespace WilsonBridge

noncomputable def pairWeight (m : ℕ) (n t E : ℝ) : ℝ :=
  (1-Real.exp (-E))^(2*m) *
    (Real.exp (-(t*E))+Real.exp (-((4*n-t)*E)))

theorem filter_nonneg (m : ℕ) (E : ℝ) : 0 ≤ (1-Real.exp (-E))^(2*m) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem half_inv_le_stepFilter (n : ℝ) (hn : 1 ≤ n) :
    1/(2*n) ≤ 1-Real.exp (-(1/n)) := by
  have hn' : 0 < n := by linarith
  have hp : 0 < 1+1/n := by positivity
  have he := Real.add_one_le_exp (1/n)
  have hr : Real.exp (-(1/n)) ≤ 1/(1+1/n) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hp (by linarith)
  have h1 : 1/(2*n) ≤ 1-1/(1+1/n) := by
    field_simp
    nlinarith
  linarith

theorem stepFilter_le_inv (n : ℝ) :
    1-Real.exp (-(1/n)) ≤ 1/n := by
  linarith [Real.add_one_le_exp (-(1/n))]

/-- The soft shell is invisible at fixed time: its unnormalized signal is
bounded by a vanishing power. -/
theorem fixed_soft_bound (m : ℕ) (n t : ℝ) (hn : 1 ≤ n)
    (ht : 0 ≤ t) (htn : t ≤ 4*n) :
    pairWeight m n t (1/n) ≤ 2*(1/n)^(2*m) := by
  have hn' : 0 < n := by linarith
  have hz : 0 ≤ 1-Real.exp (-(1/n)) := by
    have hh : Real.exp (-(1/n)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (neg_nonpos.mpr (by positivity))
    linarith
  have hf := pow_le_pow_left₀ hz (stepFilter_le_inv n) (2*m)
  have ha : Real.exp (-(t*(1/n))) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (neg_nonpos.mpr (mul_nonneg ht (by positivity)))
  have hb : Real.exp (-((4*n-t)*(1/n))) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (neg_nonpos.mpr (mul_nonneg (by linarith) (by positivity)))
  unfold pairWeight
  calc
    _ ≤ (1-Real.exp (-(1/n)))^(2*m)*2 :=
      mul_le_mul_of_nonneg_left (by linarith) (filter_nonneg _ _)
    _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hf (by norm_num : (0:ℝ) ≤ 2)

/-- At time n the soft mode retains a polynomially small weight. -/
theorem moving_soft_lower (m : ℕ) (n : ℝ) (hn : 1 ≤ n) :
    (1/(2*n))^(2*m) * Real.exp (-1) ≤ pairWeight m n n (1/n) := by
  have hn' : 0 < n := by linarith
  have he : n*(1/n) = 1 := by field_simp
  unfold pairWeight
  rw [he]
  calc
    _ ≤ (1-Real.exp (-(1/n)))^(2*m)*Real.exp (-1) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (half_inv_le_stepFilter n hn) _)
        (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos _).le) (filter_nonneg _ _)

/-- At that same moving time the hard mode is exponentially small. -/
theorem moving_hard_upper (m : ℕ) (n : ℝ) (hn : 1 ≤ n) :
    pairWeight m n n 1 ≤ 2*Real.exp (-n) := by
  have hb : 0 ≤ 1-Real.exp (-1) := by
    have hh : Real.exp (-1) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (by norm_num)
    linarith
  have hf : (1-Real.exp (-1))^(2*m) ≤ 1 := by
    calc
      _ ≤ (1:ℝ)^(2*m) := pow_le_pow_left₀ hb (by linarith [Real.exp_pos (-1)]) _
      _ = _ := one_pow _
  have he : Real.exp (-(4*n-n)) ≤ Real.exp (-n) :=
    Real.exp_le_exp.2 (by linarith)
  simp only [pairWeight, mul_one]
  calc
    _ ≤ (Real.exp (-n)+Real.exp (-(4*n-n)))*1 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ _ := by linarith

theorem moving_hard_soft_ratio_bound (m : ℕ) (n : ℝ) (hn : 1 ≤ n) :
    pairWeight m n n 1 / pairWeight m n n (1/n) ≤
      (2*Real.exp 1*(2:ℝ)^(2*m)) * (n^(2*m)*Real.exp (-n)) := by
  have hn' : 0 < n := by linarith
  have hp : 0 < (1/(2*n))^(2*m)*Real.exp (-1) := by positivity
  have hs : 0 < pairWeight m n n (1/n) := hp.trans_le (moving_soft_lower m n hn)
  calc
    _ ≤ (2*Real.exp (-n))/((1/(2*n))^(2*m)*Real.exp (-1)) :=
      div_le_div₀ (by positivity) (moving_hard_upper m n hn) hp (moving_soft_lower m n hn)
    _ = _ := by
      rw [Real.exp_neg (1:ℝ), div_pow, mul_pow]
      field_simp
      ring

/-- The hard-to-soft ratio tends to zero on the moving diagonal. -/
theorem moving_hard_soft_ratio_tends_to_zero (m : ℕ) :
    Tendsto (fun n : ℝ => pairWeight m n n 1 / pairWeight m n n (1/n)) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with n hn
    have hs : 0 < pairWeight m n n (1/n) := by
      have hn' : 0 < n := by linarith
      exact (show 0 < (1/(2*n))^(2*m)*Real.exp (-1) by positivity).trans_le
        (moving_soft_lower m n hn)
    exact div_nonneg (mul_nonneg (filter_nonneg _ _) (by positivity)) hs.le
  · exact (eventually_ge_atTop (1:ℝ)).mono (moving_hard_soft_ratio_bound m)
  · simpa using tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*m))

end WilsonBridge

open Filter
open scoped Topology
namespace WilsonBridge

noncomputable def movingFirstMoment (m : ℕ) (n : ℝ) : ℝ :=
  (pairWeight m n n 1 * (Real.cosh 1 - 1) +
    pairWeight m n n (1/n) * (Real.cosh (1/n) - 1)) /
    (pairWeight m n n 1 + pairWeight m n n (1/n))

/-- The actual two-mode first moment tends to zero on the moving diagonal. -/
theorem moving_first_moment_tends_to_zero (m : ℕ) :
    Tendsto (movingFirstMoment m) atTop (𝓝 0) := by
  have hr := moving_hard_soft_ratio_tends_to_zero m
  have hz : Tendsto (fun n : ℝ => Real.cosh (1/n) - 1) atTop (𝓝 0) := by
    have hc := Real.continuous_cosh.continuousAt.tendsto.comp
      (by simpa [one_div] using tendsto_inv_atTop_zero :
        Tendsto (fun n : ℝ => 1/n) atTop (𝓝 (0:ℝ)))
    have hc1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [Function.comp_apply, Real.cosh_zero, sub_self] using hc.sub hc1
  have hn := (hr.mul_const (Real.cosh 1 - 1)).add hz
  have hd := hr.add_const (1:ℝ)
  have hfull := hn.div hd (by norm_num : (0:ℝ) + 1 ≠ 0)
  rw [show (((0:ℝ) * (Real.cosh 1 - 1) + 0) / (0+1)) = 0 by ring] at hfull
  apply hfull.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with n hn'
  have hnpos : 0 < n := by linarith
  have hs : 0 < pairWeight m n n (1/n) :=
    (show 0 < (1/(2*n))^(2*m) * Real.exp (-1) by positivity).trans_le
      (moving_soft_lower m n hn')
  have hh : 0 ≤ pairWeight m n n 1 := mul_nonneg (filter_nonneg _ _) (by positivity)
  have hs' : pairWeight m n n (1/n) ≠ 0 := hs.ne'
  have htot : pairWeight m n n 1 + pairWeight m n n (1/n) ≠ 0 :=
    (add_pos_of_nonneg_of_pos hh hs).ne'
  change (((pairWeight m n n 1 / pairWeight m n n (1/n)) * (Real.cosh 1 - 1)
    + (Real.cosh (1/n) - 1)) / (pairWeight m n n 1 / pairWeight m n n (1/n) + 1))
    = movingFirstMoment m n
  unfold movingFirstMoment
  field_simp

end WilsonBridge
