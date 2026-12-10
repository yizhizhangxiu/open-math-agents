import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import WilsonBridge.FiniteBridge

/-!
# Periodic spectral certificates

A real probability array is the finite spectral comparison model. Turning an
actual Wilson trace into this model, then proving a uniform inequality in the
moving time, are distinct tasks.
-/
open scoped BigOperators

namespace WilsonBridge

section Probability

variable {ι : Type*} [Fintype ι]

/-- A finite positive-moment bound, proved by a pointwise quadratic majorant. -/
theorem band_fraction_from_two_moments
    (w x : ι → ℝ) (α β : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hα : 0 < α) (hβ : 0 < β)
    (h₁ : α ≤ avg w x) (h₂ : avg w (fun i => x i ^ 2) ≤ β) :
    α^2 / (4*β) ≤ avg w (fun i => if α/2 ≤ x i then 1 else 0) := by
  classical
  let ind : ι → ℝ := fun i => if α/2 ≤ x i then 1 else 0
  have maj : ∀ i, x i ≤ α/2 + (α/(4*β))*x i^2 + (β/α)*ind i := by
    intro i
    by_cases hi : α/2 ≤ x i
    · rw [show ind i = 1 by simp [ind, hi], mul_one]
      have hq : α / (4 * β) * x i ^ 2 + β / α - x i =
          (α * x i - 2 * β)^2 / (4 * α * β) := by
        field_simp
        ring
      have hn : 0 ≤ (α * x i - 2 * β)^2 / (4 * α * β) :=
        div_nonneg (sq_nonneg _) (by positivity)
      linarith [hq]
    · rw [show ind i = 0 by simp [ind, hi], mul_zero, add_zero]
      exact le_add_of_le_of_nonneg (le_of_not_ge hi) (by positivity)
  have hm := avg_mono w x _ hw maj
  rw [avg_add, avg_add, avg_const, hw1, mul_one, avg_const_mul, avg_const_mul] at hm
  have hcoef : 0 ≤ α/(4*β) := by positivity
  have hb := mul_le_mul_of_nonneg_left h₂ hcoef
  have he : α / (4 * β) * β = α/4 := by field_simp
  rw [he] at hb
  have hh : α/4 ≤ β/α * avg w ind := by linarith
  apply (div_le_iff₀ (show 0 < 4*β by positivity)).2
  have hf : (α / 4) * α ≤ β * avg w ind := by
    apply (le_div_iff₀ hα).1
    rw [← div_mul_eq_mul_div]
    exact hh
  nlinarith

/-- Exact expectation bound when a known fraction lies in a contracting band. -/
theorem ratio_from_hard_fraction
    (w rate : ι → ℝ) (hard : ι → Prop) [DecidablePred hard] (ρ γ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hγ : γ ≤ 1)
    (hb : ∀ i, rate i ≤ 1)
    (hH : ∀ i, hard i → rate i ≤ γ)
    (hm : ρ ≤ avg w (fun i => if hard i then 1 else 0)) :
    avg w rate ≤ 1 - ρ * (1-γ) := by
  have hh : ∀ i, rate i ≤ 1 - (1-γ) * (if hard i then 1 else 0) := by
    intro i
    split_ifs with hi
    · simpa using hH i hi
    · simpa using hb i
  have H := avg_mono w rate _ hw hh
  rw [avg_sub, avg_const, hw1, mul_one, avg_const_mul] at H
  have hy := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 1-γ)
  linarith

end Probability

section Cosh

open Real

/-- Folding a periodic pair gives a contraction bounded by sech at the
increment alone; no limit or lower gap is required. -/
theorem folded_step_le_sech (u h E : ℝ) (hh : 0 ≤ h) (hu : h ≤ u) (hE : 0 ≤ E) :
    cosh ((u-h)*E) / cosh (u*E) ≤ 1 / cosh (h*E) := by
  have ha : 0 ≤ (u-h)*E := mul_nonneg (sub_nonneg.mpr hu) hE
  have hb : 0 ≤ h*E := mul_nonneg hh hE
  have hp : cosh ((u-h)*E) * cosh (h*E) ≤ cosh (u*E) := by
    rw [← show (u-h)*E+h*E = u*E by ring, Real.cosh_add]
    exact le_add_of_nonneg_right (mul_nonneg (Real.sinh_nonneg_iff.2 ha) (Real.sinh_nonneg_iff.2 hb))
  apply (div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)).2
  simpa using hp

theorem folded_step_le_hard_bound
    (u h E b : ℝ) (hh : 0 ≤ h) (hu : h ≤ u) (hb : 0 ≤ b) (hE : b ≤ E) :
    cosh ((u-h)*E) / cosh (u*E) ≤ 1 / cosh (h*b) := by
  calc
    _ ≤ 1 / cosh (h*E) := folded_step_le_sech u h E hh hu (hb.trans hE)
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (Real.cosh_pos _)
      apply Real.cosh_le_cosh.2
      rw [abs_of_nonneg (mul_nonneg hh hb), abs_of_nonneg (mul_nonneg hh (hb.trans hE))]
      exact mul_le_mul_of_nonneg_left hE hh

/-- The centred second moment is dominated by an earlier folded anchor. -/
theorem second_moment_weight_anchor (u h E : ℝ)
    (hu : 0 ≤ u) (hh : 0 ≤ h) (hE : 0 ≤ E) :
    cosh (u*E) * (cosh (h*E)-1)^2 ≤ cosh ((u+2*h)*E) := by
  have ha : (cosh (h*E)-1)^2 ≤ cosh (2*(h*E)) := by
    rw [Real.cosh_two_mul]
    nlinarith [Real.one_le_cosh (h*E), sq_nonneg (sinh (h*E))]
  calc
    _ ≤ cosh (u*E) * cosh (2*(h*E)) :=
      mul_le_mul_of_nonneg_left ha (Real.cosh_pos _).le
    _ ≤ _ := by
      rw [← show u*E+2*(h*E) = (u+2*h)*E by ring, Real.cosh_add]
      exact le_add_of_nonneg_right (mul_nonneg
        (Real.sinh_nonneg_iff.2 (mul_nonneg hu hE)) (Real.sinh_nonneg_iff.2 (by positivity)))

/-- Closed form of the periodic image ratio after separating off e^{-tE}. -/
theorem folded_tilt_formula (u t E : ℝ) :
    cosh ((u-t)*E) / cosh (u*E) =
      exp (-(t*E)) *
      ((1 + exp (-2*((u-t)*E))) / (1 + exp (-2*(u*E)))) := by
  have factor (v : ℝ) : cosh v = exp v * (1 + exp (-2*v)) / 2 := by
    rw [Real.cosh_eq]
    rw [mul_add, mul_one, ← Real.exp_add]
    rw [show v + (-2 * v) = -v by ring]
  rw [factor ((u-t)*E), factor (u*E)]
  have he : exp ((u-t)*E) = exp (-(t*E)) * exp (u*E) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have hE : exp (u*E) ≠ 0 := (Real.exp_pos _).ne'
  have hden : 1 + exp (-2*(u*E)) ≠ 0 := by positivity
  field_simp

/-- Relative loss lies between the pure Laplace tilt and twice it. -/
theorem folded_tilt_bounds (u t E : ℝ) (ht : 0 ≤ t) (htu : t ≤ u) (hE : 0 ≤ E) :
    exp (-(t*E)) ≤ cosh ((u-t)*E) / cosh (u*E) ∧
      cosh ((u-t)*E) / cosh (u*E) ≤ 2*exp (-(t*E)) := by
  rw [folded_tilt_formula]
  have hp : 0 < 1 + exp (-2*(u*E)) := by positivity
  have hn : exp (-2*(u*E)) ≤ exp (-2*((u-t)*E)) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg ht hE]
  have hu : exp (-2*((u-t)*E)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.mpr htu) hE])
  have a : 1 ≤ (1 + exp (-2*((u-t)*E))) / (1 + exp (-2*(u*E))) := by
    apply (le_div_iff₀ hp).2
    simpa using add_le_add_left hn 1
  have b : (1 + exp (-2*((u-t)*E))) / (1 + exp (-2*(u*E))) ≤ 2 := by
    apply (div_le_iff₀ hp).2
    linarith [Real.exp_pos (-2*(u*E))]
  constructor
  · simpa using mul_le_mul_of_nonneg_left a (Real.exp_pos _).le
  · simpa [mul_comm] using mul_le_mul_of_nonneg_left b (Real.exp_pos _).le

end Cosh

section MassShell

/-- The scalar geometry behind the fixed momentum annulus test.
Lorentz covariance and the invariant-subspace statements are separate inputs. -/
theorem annulus_intersects_small_mass_shell
    (p₁ p₂ b m : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : p₁ < p₂)
    (hb : 0 < b) (_hm : 0 ≤ m) (h : m^2 + p₁^2 < b^2) :
    ∃ p : ℝ, p₁ < p ∧ p < p₂ ∧ Real.sqrt (m^2+p^2) < b := by
  have hd : 0 ≤ b^2-m^2 := by nlinarith [sq_nonneg p₁]
  have hs : (Real.sqrt (b^2-m^2))^2 = b^2-m^2 := Real.sq_sqrt hd
  have hh : p₁ < Real.sqrt (b^2-m^2) := by
    by_contra! hv
    nlinarith [mul_nonneg (show 0 ≤ p₁ - Real.sqrt (b^2-m^2) by linarith)
      (show 0 ≤ p₁ + Real.sqrt (b^2-m^2) by positivity)]
  let p := (p₁ + min p₂ (Real.sqrt (b^2-m^2))) / 2
  have hmin : p₁ < min p₂ (Real.sqrt (b^2-m^2)) := lt_min hp₂ hh
  have hpl : p₁ < p := by dsimp [p]; linarith
  have hpu : p < min p₂ (Real.sqrt (b^2-m^2)) := by dsimp [p]; linarith
  have hpS : p < Real.sqrt (b^2-m^2) := hpu.trans_le (min_le_right _ _)
  refine ⟨p, hpl, hpu.trans_le (min_le_left _ _), ?_⟩
  have hpp : 0 ≤ p := hp₁.trans hpl.le
  have hlt : m^2+p^2 < b^2 := by
    nlinarith [mul_pos (show 0 < Real.sqrt (b^2-m^2) - p by linarith)
      (show 0 < Real.sqrt (b^2-m^2) + p by linarith [Real.sqrt_nonneg (b^2-m^2), hpS])]
  apply (Real.sqrt_lt' hb).2
  exact hlt

end MassShell
end WilsonBridge
