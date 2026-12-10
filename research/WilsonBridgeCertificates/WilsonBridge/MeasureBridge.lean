import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Positive-mass certificates for a prescribed spectral measure

These statements do not construct a Wilson measure or establish a decay
estimate for it.
-/

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace WilsonBridge

noncomputable def filteredWeight (t h : ℝ) (m : ℕ) (E : ℝ) : ℝ :=
  Real.exp (-(t*E)) * (1-Real.exp (-(h*E)))^(2*m)

/-- Positivity on a positive-energy set needs neither uniqueness of the vacuum
nor a strictly positive lower edge of the support. -/
theorem positive_filtered_anchor (ν : Measure ℝ) (t h : ℝ) (m : ℕ)
    (hh : 0 < h) (hpos : ν (Ioi (0 : ℝ)) ≠ 0)
    (hint : Integrable (filteredWeight t h m) ν) :
    0 < ∫ E, filteredWeight t h m E ∂ν := by
  have hnn : 0 ≤ filteredWeight t h m := by
    intro E
    unfold filteredWeight
    rw [pow_mul]
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (sq_nonneg _) _)
  apply (integral_pos_iff_support_of_nonneg hnn hint).2
  have hsubset : Ioi (0 : ℝ) ⊆ Function.support (filteredWeight t h m) := by
    intro E hE
    have hE' : 0 < E := hE
    have hhE : Real.exp (-(h*E)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (neg_neg_of_pos (mul_pos hh hE'))
    change filteredWeight t h m E ≠ 0
    exact ne_of_gt (mul_pos (Real.exp_pos _) (pow_pos (sub_pos.mpr hhE) _))
  exact lt_of_lt_of_le (pos_iff_ne_zero.2 hpos) (measure_mono hsubset)

/-- A fixed energy interval gives an elementary lower certificate for its heat
moment, even if other parts of the spectral measure are present. -/
theorem sublevel_laplace_lower (ν : Measure ℝ) [IsFiniteMeasure ν]
    (t b : ℝ) (ht : 0 ≤ t)
    (hint : Integrable (fun E : ℝ => Real.exp (-(t*E))) ν) :
    ν.real (Ioc 0 b) * Real.exp (-(t*b)) ≤
      ∫ E, Real.exp (-(t*E)) ∂ν := by
  let a : Set ℝ := Ioc 0 b
  have ha : MeasurableSet a := measurableSet_Ioc
  have hi : Integrable (a.indicator (fun _ => Real.exp (-(t*b)))) ν :=
    (integrable_const _).indicator ha
  have hle : ∀ E, a.indicator (fun _ => Real.exp (-(t*b))) E ≤ Real.exp (-(t*E)) := by
    intro E
    by_cases hE : E ∈ a
    · rw [Set.indicator_of_mem hE]
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hE.2 ht))
    · rw [Set.indicator_of_notMem hE]
      exact (Real.exp_pos _).le
  have hh := integral_mono hi hint hle
  rw [integral_indicator ha, setIntegral_const, smul_eq_mul] at hh
  exact hh

/-- Given a uniform physical-time exponential envelope, positive subgap
intervals have zero measure. The envelope is an input. -/
theorem exponential_envelope_excludes_interval (ν : Measure ℝ) [IsFiniteMeasure ν]
    (A rate b : ℝ) (hb : b < rate)
    (hint : ∀ t : ℝ, 0 ≤ t → Integrable (fun E : ℝ => Real.exp (-(t*E))) ν)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      (∫ E, Real.exp (-(t*E)) ∂ν) ≤ A * Real.exp (-(rate*t))) :
    ν (Ioc 0 b) = 0 := by
  have hbound : ∀ t : ℝ, 0 ≤ t →
      ν.real (Ioc 0 b) ≤ A * Real.exp (-((rate-b)*t)) := by
    intro t ht
    have h := (sublevel_laplace_lower ν t b ht (hint t ht)).trans (hdecay t ht)
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-(t*b)))
    rw [mul_assoc, ← Real.exp_add]
    rw [show -((rate-b)*t) + -(t*b) = -(rate*t) by ring]
    exact h
  have hT : Tendsto (fun t : ℝ => A * Real.exp (-((rate-b)*t))) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr hb)).2 tendsto_id)
    simpa using tendsto_const_nhds.mul he
  have hn : ν.real (Ioc 0 b) ≤ 0 :=
    ge_of_tendsto hT ((eventually_ge_atTop (0 : ℝ)).mono hbound)
  exact (measureReal_eq_zero_iff).1 (le_antisymm hn measureReal_nonneg)

/-- Eventual forward ratio on a uniform physical time grid: the pure
geometric iteration used before a positive spectral argument. -/
theorem iterate_ratio_bound (D : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hr : ∀ n, D (n+1) ≤ q * D n) :
    ∀ n, D n ≤ q^n * D 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        D (n+1) ≤ q * D n := hr n
        _ ≤ q * (q^n * D 0) := mul_le_mul_of_nonneg_left ih hq
        _ = q^(n+1) * D 0 := by rw [pow_succ]; ring

end WilsonBridge
