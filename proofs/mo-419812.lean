import OMAStatements.S_mo_419812
import Mathlib

open OMA.S_mo_419812

private lemma heatK_hasDeriv_x (x y t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun v => heatK v y t) (-(x - y) / (2 * t) * heatK x y t) x := by
  have hpow : HasDerivAt (fun v => -(v - y) ^ 2 / (4 * t)) (-(x - y) / (2 * t)) x := by
    have hv : HasDerivAt (fun v : ℝ => v - y) 1 x := (hasDerivAt_id x).sub_const y
    have h := ((hv.pow 2).fun_neg).div_const (4 * t)
    refine h.congr_deriv ?_
    field_simp [ht.ne']; norm_num; ring
  have hexp := hpow.exp
  have h := hexp.const_mul ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)))
  unfold heatK
  exact h.congr_deriv (by ring)

private lemma heatK_dxx (x y t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => deriv (fun v => heatK v y t) u)
      (((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatK x y t) x := by
  have heq : (fun u => deriv (fun v => heatK v y t) u) =
      fun u => -(u - y) / (2 * t) * heatK u y t :=
    funext fun u => (heatK_hasDeriv_x u y t ht).deriv
  rw [heq]
  have hlin : HasDerivAt (fun u => -(u - y) / (2 * t)) (-1 / (2 * t)) x := by
    have h := (((hasDerivAt_id x).sub_const y).fun_neg).div_const (2 * t)
    exact h.congr_deriv (by ring)
  have h := hlin.mul (heatK_hasDeriv_x x y t ht)
  refine h.congr_deriv ?_
  field_simp [ht.ne']; ring

private lemma heatK_dt (x y t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => heatK x y s)
      (((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatK x y t) t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4pit : 0 < 4 * Real.pi * t := by positivity
  have hlin : HasDerivAt (fun s => 4 * Real.pi * s) (4 * Real.pi) t :=
    ((hasDerivAt_id t).const_mul (4 * Real.pi)).congr_deriv (mul_one _)
  have hpre : HasDerivAt (fun s => (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ) - 1) * (4 * Real.pi)) t := by
    have h := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h4pit.ne')).comp t hlin
    exact h.congr_deriv (by ring)
  have hpre' : HasDerivAt (fun s => (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)))
      (-(1 / (2 * t)) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))) t := by
    refine hpre.congr_deriv ?_
    rw [Real.rpow_sub h4pit, Real.rpow_one]
    field_simp [hpi.ne', ht.ne']
  have harg : HasDerivAt (fun s => -(x - y) ^ 2 / (4 * s)) ((x - y) ^ 2 / (4 * t ^ 2)) t := by
    have h4 : HasDerivAt (fun s => 4 * s) 4 t :=
      ((hasDerivAt_id t).const_mul 4).congr_deriv (mul_one _)
    have h := (hasDerivAt_const t (-(x - y) ^ 2)).fun_div h4 (by positivity)
    refine h.congr_deriv ?_
    field_simp [ht.ne']; ring
  have hexp := harg.exp
  have h := hpre'.mul hexp
  unfold heatK
  exact h.congr_deriv (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_419812.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Positivity, symmetry, and heat equation for heatK
    intro x y t ht
    have hpi : 0 < Real.pi := Real.pi_pos
    refine ⟨mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _), ?_, ?_⟩
    · unfold heatK
      congr 2; ring
    · rw [(heatK_dt x y t ht).deriv, (heatK_dxx x y t ht).deriv]
  · -- (2) Total mass normalization int_R heatK(x, y, t) dy = 1
    intro x t ht
    have hpi : 0 < Real.pi := Real.pi_pos
    unfold heatK
    have hfun : (fun y : ℝ => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - y) ^ 2 / (4 * t))) =
        fun y : ℝ => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / (4 * t)) * (y - x) ^ 2) := by
      ext y; congr 2; ring
    rw [hfun, MeasureTheory.integral_const_mul]
    have hshift : ∫ y : ℝ, Real.exp (-(1 / (4 * t)) * (y - x) ^ 2) =
        ∫ y : ℝ, Real.exp (-(1 / (4 * t)) * y ^ 2) :=
      MeasureTheory.integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(1 / (4 * t)) * y ^ 2)) x
    rw [hshift, integral_gaussian (1 / (4 * t))]
    have hdiv : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp [ht.ne']
    rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : 0 < 4 * Real.pi * t)]
    norm_num
  · -- (3) Sharp monotonicity of Gaussian exponent
    intro c₁ c₂ r t hc2 hc1 ht
    have h4t : 0 < 4 * t := by positivity
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    constructor <;> apply Real.exp_le_exp.mpr <;>
      exact div_le_div_of_nonneg_right (by nlinarith) h4t.le
  · -- (4) Half-line Dirichlet heat kernel
    intro x y t hx hy ht
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpre_pos : 0 < (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have hkm_pos : 0 < heatK x (-y) t := mul_pos hpre_pos (Real.exp_pos _)
    have hdiff_exp : heatK x (-y) t < heatK x y t := by
      unfold heatK
      apply mul_lt_mul_of_pos_left _ hpre_pos
      apply Real.exp_lt_exp.mpr
      have h4t : 0 < 4 * t := by positivity
      have hlt : -(x - (-y)) ^ 2 < -(x - y) ^ 2 := by nlinarith
      exact div_lt_div_of_pos_right hlt h4t
    refine ⟨?_, by unfold heatD; linarith, by unfold heatD; linarith, ?_⟩
    · unfold heatD heatK; ring
    · have hdt : HasDerivAt (fun s => heatD x y s)
          (((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatK x y t -
           ((x - (-y)) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatK x (-y) t) t :=
        (heatK_dt x y t ht).fun_sub (heatK_dt x (-y) t ht)
      have hdx_fn : (fun u => deriv (fun v => heatD v y t) u) =
          fun u => deriv (fun v => heatK v y t) u - deriv (fun v => heatK v (-y) t) u := by
        ext u
        exact ((heatK_hasDeriv_x u y t ht).fun_sub (heatK_hasDeriv_x u (-y) t ht)).deriv.trans (by
          rw [(heatK_hasDeriv_x u y t ht).deriv, (heatK_hasDeriv_x u (-y) t ht).deriv])
      have hdxx : HasDerivAt (fun u => deriv (fun v => heatD v y t) u)
          (((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatK x y t -
           ((x - (-y)) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatK x (-y) t) x := by
        rw [hdx_fn]
        exact (heatK_dxx x y t ht).fun_sub (heatK_dxx x (-y) t ht)
      rw [hdt.deriv, hdxx.deriv]
  · -- (5) Half-line Neumann heat kernel
    intro x y t hx hy ht
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpre_pos : 0 < (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have hkm_pos : 0 < heatK x (-y) t := mul_pos hpre_pos (Real.exp_pos _)
    have hdiff_exp : heatK x (-y) t ≤ heatK x y t := by
      unfold heatK
      apply mul_le_mul_of_nonneg_left _ hpre_pos.le
      apply Real.exp_le_exp.mpr
      have h4t : 0 < 4 * t := by positivity
      exact div_le_div_of_nonneg_right (by nlinarith) h4t.le
    refine ⟨?_, by unfold heatN; linarith, by unfold heatN; linarith, ?_⟩
    · have hdn : HasDerivAt (fun v => heatN v y t)
          (-(0 - y) / (2 * t) * heatK 0 y t + -(0 - (-y)) / (2 * t) * heatK 0 (-y) t) 0 :=
        (heatK_hasDeriv_x 0 y t ht).fun_add (heatK_hasDeriv_x 0 (-y) t ht)
      rw [hdn.deriv]
      have hsym : heatK 0 (-y) t = heatK 0 y t := by unfold heatK; congr 2; ring
      rw [hsym]; ring
    · have hdt : HasDerivAt (fun s => heatN x y s)
          (((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatK x y t +
           ((x - (-y)) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatK x (-y) t) t :=
        (heatK_dt x y t ht).fun_add (heatK_dt x (-y) t ht)
      have hdx_fn : (fun u => deriv (fun v => heatN v y t) u) =
          fun u => deriv (fun v => heatK v y t) u + deriv (fun v => heatK v (-y) t) u := by
        ext u
        exact ((heatK_hasDeriv_x u y t ht).fun_add (heatK_hasDeriv_x u (-y) t ht)).deriv.trans (by
          rw [(heatK_hasDeriv_x u y t ht).deriv, (heatK_hasDeriv_x u (-y) t ht).deriv])
      have hdxx : HasDerivAt (fun u => deriv (fun v => heatN v y t) u)
          (((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatK x y t +
           ((x - (-y)) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatK x (-y) t) x := by
        rw [hdx_fn]
        exact (heatK_dxx x y t ht).fun_add (heatK_dxx x (-y) t ht)
      rw [hdt.deriv, hdxx.deriv]
