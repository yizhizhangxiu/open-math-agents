import OMAStatements.S_mo_275821
import Mathlib

open OMA.S_mo_275821

private lemma sol1_deriv (μ₁ μ₂ c x : ℝ) :
    deriv (sol1 μ₁ μ₂ c) x = (-x + transA μ₁ μ₂ c) / μ₁ := by
  have hd : HasDerivAt (fun s => (-s ^ 2 / 2 + transA μ₁ μ₂ c * s) / μ₁)
      ((-x + transA μ₁ μ₂ c) / μ₁) x := by
    have h1 : HasDerivAt (fun s => -s ^ 2 / 2) (-x) x := by
      have h := ((hasDerivAt_pow 2 x).fun_neg).div_const 2
      have hval : -(↑2 * x ^ (2 - 1)) / 2 = -x := by norm_num; ring
      exact hval ▸ h
    have h2 : HasDerivAt (fun s => transA μ₁ μ₂ c * s) (transA μ₁ μ₂ c) x :=
      ((hasDerivAt_id x).const_mul (transA μ₁ μ₂ c)).congr_deriv (mul_one _)
    exact (h1.fun_add h2).div_const μ₁
  unfold sol1
  exact hd.deriv

private lemma sol2_deriv (μ₁ μ₂ c x : ℝ) :
    deriv (sol2 μ₁ μ₂ c) x = (-(x - 1) + (transA μ₁ μ₂ c - 1)) / μ₂ := by
  have hd : HasDerivAt (fun s => (-(s - 1) ^ 2 / 2 + (transA μ₁ μ₂ c - 1) * (s - 1)) / μ₂)
      ((-(x - 1) + (transA μ₁ μ₂ c - 1)) / μ₂) x := by
    have hs : HasDerivAt (fun s : ℝ => s - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h1 : HasDerivAt (fun s => -(s - 1) ^ 2 / 2) (-(x - 1)) x := by
      have h := ((hs.pow 2).fun_neg).div_const 2
      have hval : -(↑2 * (x - 1) ^ (2 - 1) * 1) / 2 = -(x - 1) := by norm_num; ring
      exact hval ▸ h
    have h2 : HasDerivAt (fun s => (transA μ₁ μ₂ c - 1) * (s - 1)) (transA μ₁ μ₂ c - 1) x :=
      (hs.const_mul (transA μ₁ μ₂ c - 1)).congr_deriv (mul_one _)
    exact (h1.fun_add h2).div_const μ₂
  unfold sol2
  exact hd.deriv

theorem OMA.solution : type_of% @OMA.S_mo_275821.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Coercivity and continuity bounds
    intro μ₁ μ₂ E₁ E₂ h1 h2 hE1 hE2
    exact ⟨by nlinarith [min_le_left μ₁ μ₂, min_le_right μ₁ μ₂],
           by nlinarith [le_max_left μ₁ μ₂, le_max_right μ₁ μ₂]⟩
  · -- (2) Uniqueness of weak solution
    intro V _ a l hsub hdef u₁ u₂ hu1 hu2
    have h0 : a (u₁ - u₂) (u₁ - u₂) = 0 := by rw [hsub, hu1, hu2, sub_self]
    exact sub_eq_zero.mp (hdef (u₁ - u₂) h0)
  · -- (3) Exact 1D Poisson transmission solution
    intro μ₁ μ₂ c h1 h2 hc0 hc1
    have hden : 0 < μ₂ * c + μ₁ * (1 - c) := by nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [sol1]
    · simp [sol2]
    · unfold sol1 sol2 transA
      rw [div_eq_div_iff h1.ne' h2.ne']
      apply mul_right_cancel₀ hden.ne'
      have hmul : (μ₂ * c ^ 2 / 2 - μ₁ * (1 - c) ^ 2 / 2 + μ₁ * (1 - c)) /
          (μ₂ * c + μ₁ * (1 - c)) * (μ₂ * c + μ₁ * (1 - c)) =
          μ₂ * c ^ 2 / 2 - μ₁ * (1 - c) ^ 2 / 2 + μ₁ * (1 - c) :=
        div_mul_cancel₀ _ hden.ne'
      linear_combination (c * μ₂ + (1 - c) * μ₁) * hmul
    · intro x
      have heq : (fun s => deriv (sol1 μ₁ μ₂ c) s) = fun s => (-s + transA μ₁ μ₂ c) / μ₁ :=
        funext (sol1_deriv μ₁ μ₂ c)
      rw [heq]
      have hd : HasDerivAt (fun s => (-s + transA μ₁ μ₂ c) / μ₁) ((-1) / μ₁) x := by
        have h := (((hasDerivAt_id x).fun_neg).fun_add (hasDerivAt_const x (transA μ₁ μ₂ c))).div_const μ₁
        have hval : (-1 + 0) / μ₁ = -1 / μ₁ := by ring
        exact hval ▸ h
      rw [hd.deriv]
      field_simp [h1.ne']
    · intro x
      have heq : (fun s => deriv (sol2 μ₁ μ₂ c) s) =
          fun s => (-(s - 1) + (transA μ₁ μ₂ c - 1)) / μ₂ :=
        funext (sol2_deriv μ₁ μ₂ c)
      rw [heq]
      have hd : HasDerivAt (fun s => (-(s - 1) + (transA μ₁ μ₂ c - 1)) / μ₂) ((-1) / μ₂) x := by
        have h := ((((hasDerivAt_id x).sub_const 1).fun_neg).fun_add (hasDerivAt_const x (transA μ₁ μ₂ c - 1))).div_const μ₂
        have hval : (-1 + 0) / μ₂ = -1 / μ₂ := by ring
        exact hval ▸ h
      rw [hd.deriv]
      field_simp [h2.ne']
    · rw [sol1_deriv, sol2_deriv]
      field_simp [h1.ne', h2.ne']; ring
    · intro hne hd1 heq
      have hflux : μ₁ * deriv (sol1 μ₁ μ₂ c) c = μ₂ * deriv (sol2 μ₁ μ₂ c) c := by
        rw [sol1_deriv, sol2_deriv]; field_simp [h1.ne', h2.ne']; ring
      rw [← heq] at hflux
      exact hne ((mul_right_cancel₀ hd1) hflux)
  · -- (4) Exact weak formulation identity via piecewise integration by parts
    intro μ₁ μ₂ c v v' h1 h2 hc0 hc1 hv0 hv1 hdv hcv hcv'
    set A : ℝ := transA μ₁ μ₂ c
    have hfun1 : (fun x => μ₁ * (deriv (sol1 μ₁ μ₂ c) x * v' x)) =
        fun x => (-x + A) * v' x := by
      ext x; rw [sol1_deriv]; simp only [A]; field_simp [h1.ne']
    have hfun2 : (fun x => μ₂ * (deriv (sol2 μ₁ μ₂ c) x * v' x)) =
        fun x => (-x + A) * v' x := by
      ext x; rw [sol2_deriv]; simp only [A]; field_simp [h2.ne']; ring
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        hfun1, hfun2]
    have hcont_lin : ContinuousOn (fun x => -x + A) (Set.Icc 0 1) :=
      (continuous_neg.add continuous_const).continuousOn
    have hi_0c : IntervalIntegrable (fun x => (-x + A) * v' x) MeasureTheory.volume 0 c :=
      ((hcont_lin.mul hcv').mono (Set.Icc_subset_Icc le_rfl hc1.le)).intervalIntegrable_of_Icc hc0.le
    have hi_c1 : IntervalIntegrable (fun x => (-x + A) * v' x) MeasureTheory.volume c 1 :=
      ((hcont_lin.mul hcv').mono (Set.Icc_subset_Icc hc0.le le_rfl)).intervalIntegrable_of_Icc hc1.le
    rw [intervalIntegral.integral_add_adjacent_intervals hi_0c hi_c1]
    have hi_prod : IntervalIntegrable (fun x => (-x + A) * v' x) MeasureTheory.volume 0 1 :=
      (hcont_lin.mul hcv').intervalIntegrable_of_Icc zero_le_one
    have hi_v : IntervalIntegrable v MeasureTheory.volume 0 1 :=
      hcv.intervalIntegrable_of_Icc zero_le_one
    have hftc : ∫ x in (0 : ℝ)..1, ((-x + A) * v' x + (-1) * v x) =
        (-(1 : ℝ) + A) * v 1 - (-(0 : ℝ) + A) * v 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (-s + A) * v s) ?_ (hi_prod.add (hi_v.const_mul (-1)))
      intro x hx
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
      have hl : HasDerivAt (fun s => -s + A) (-1) x := by
        simpa using ((hasDerivAt_id x).neg).fun_add (hasDerivAt_const x A)
      have h := hl.mul (hdv x hx)
      have hval : -1 * v x + (-x + A) * v' x = (-x + A) * v' x + -1 * v x := add_comm _ _
      exact hval ▸ h
    rw [intervalIntegral.integral_add hi_prod (hi_v.const_mul (-1)),
        intervalIntegral.integral_const_mul, hv0, hv1] at hftc
    linarith
