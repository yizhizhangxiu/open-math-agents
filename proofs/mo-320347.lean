import OMAStatements.S_mo_320347
import Mathlib

open OMA.S_mo_320347

private lemma lap_log_quad (x y c : ℝ) (hpos : 0 < x ^ 2 + y ^ 2 + c) :
    deriv (fun u => deriv (fun t => Real.log (t ^ 2 + y ^ 2 + c)) u) x +
      deriv (fun v => deriv (fun t => Real.log (x ^ 2 + t ^ 2 + c)) v) y =
      4 * c / (x ^ 2 + y ^ 2 + c) ^ 2 := by
  have hd_axis : ∀ (a b : ℝ), 0 < a ^ 2 + b →
      deriv (fun u => deriv (fun t => Real.log (t ^ 2 + b)) u) a =
        2 * (b - a ^ 2) / (a ^ 2 + b) ^ 2 := fun a b hab => by
    have hcont : Continuous (fun u : ℝ => u ^ 2 + b) := (continuous_pow 2).add continuous_const
    have h1 : deriv (fun t => Real.log (t ^ 2 + b)) =ᶠ[nhds a] fun u : ℝ => 2 * u / (u ^ 2 + b) := by
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hab)] with u hu
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + b) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).add_const b
      rw [(hsq.log hu.ne').deriv]
    have hnum : HasDerivAt (fun u : ℝ => 2 * u) 2 a := by
      simpa using (hasDerivAt_id' a).const_mul 2
    have hden : HasDerivAt (fun u : ℝ => u ^ 2 + b) (2 * a) a := by
      simpa using (hasDerivAt_pow 2 a).add_const b
    rw [h1.deriv_eq, (hnum.fun_div hden hab.ne').deriv]
    field_simp [hab.ne']
    ring
  have hx : deriv (fun u => deriv (fun t => Real.log (t ^ 2 + y ^ 2 + c)) u) x =
      2 * ((y ^ 2 + c) - x ^ 2) / (x ^ 2 + (y ^ 2 + c)) ^ 2 := by
    have hfn : (fun u => deriv (fun t => Real.log (t ^ 2 + y ^ 2 + c)) u) =
        fun u => deriv (fun t => Real.log (t ^ 2 + (y ^ 2 + c))) u := by
      funext u; congr 1; funext t; congr 1; ring
    rw [hfn]
    exact hd_axis x (y ^ 2 + c) (by linarith)
  have hy : deriv (fun v => deriv (fun t => Real.log (x ^ 2 + t ^ 2 + c)) v) y =
      2 * ((x ^ 2 + c) - y ^ 2) / (y ^ 2 + (x ^ 2 + c)) ^ 2 := by
    have hfn : (fun v => deriv (fun t => Real.log (x ^ 2 + t ^ 2 + c)) v) =
        fun v => deriv (fun t => Real.log (t ^ 2 + (x ^ 2 + c))) v := by
      funext v; congr 1; funext t; congr 1; ring
    rw [hfn]
    exact hd_axis y (x ^ 2 + c) (by linarith)
  rw [hx, hy]
  have hd1 : x ^ 2 + (y ^ 2 + c) = x ^ 2 + y ^ 2 + c := by ring
  have hd2 : y ^ 2 + (x ^ 2 + c) = x ^ 2 + y ^ 2 + c := by ring
  rw [hd1, hd2]
  field_simp [hpos.ne']
  ring

theorem OMA.solution : type_of% @OMA.S_mo_320347.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Singular metric cancellation and gauge invariance
    intro h ψ hh
    have h1 : Real.exp (-Real.log h) * h = 1 := by
      rw [Real.exp_neg, Real.exp_log hh, inv_mul_cancel₀ hh.ne']
    have h2 : Real.exp (-Real.log (Real.exp ψ * h)) * (Real.exp ψ * h) = 1 := by
      have hp : 0 < Real.exp ψ * h := mul_pos (Real.exp_pos ψ) hh
      rw [Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne']
    refine ⟨h1, h2, fun φ => ?_⟩
    rw [← Real.exp_add]; congr 1; ring
  · -- (2) Regularized log Laplacian = 4 eps^2 / (x^2 + y^2 + eps^2)^2
    intro x y ε hpos
    exact lap_log_quad x y (ε ^ 2) hpos
  · -- (3) Harmonicity of log(x^2 + y^2) away from 0
    intro x y hne
    have hpos : 0 < x ^ 2 + y ^ 2 := by
      by_contra h; push Not at h
      have hx : x = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x, sq_nonneg y])
      have hy : y = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x, sq_nonneg y])
      exact hne (Prod.ext hx hy)
    have h := lap_log_quad x y 0 (by linarith)
    simpa using h
  · -- (4) Cup-product seminorm
    intro V W _ _ _ _ cup w c v₁ v₂
    refine ⟨by simp, by simp [map_smul], by simpa [map_add] using norm_add_le (cup v₁ w) (cup v₂ w), ?_⟩
    simp [map_smul, mul_pow]
