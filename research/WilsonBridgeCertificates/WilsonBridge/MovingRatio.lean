import WilsonBridge.MeasureBridge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Moving-cut ratio and the spectral transfer implication

The positivity/log-convexity of the finite moments and convergence at every
fixed time are separated from a *uniform moving-time drop*, which is a
hypothesis.
-/
open scoped Topology BigOperators
open Filter Set MeasureTheory

namespace WilsonBridge

section Finite

variable {ι : Type*} [Fintype ι]

noncomputable def geometricMoment (w r : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ i, w i * r i^n

/-- Positive sums of transition exponentials are discretely log-convex.
The ratio r may exceed one (backward periodic transitions). -/
theorem geometricMoment_logConvex (w r : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (n : ℕ) :
    geometricMoment w r (n+1)^2 ≤
      geometricMoment w r n * geometricMoment w r (n+2) := by
  unfold geometricMoment
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    exact mul_nonneg (hw i) (pow_nonneg (hr i) _)
  · intro i _
    exact mul_nonneg (hw i) (pow_nonneg (hr i) _)
  · intro i _
    rw [pow_succ _ n, pow_succ _ (n+1), pow_succ _ n]
    ring_nf
    rfl

end Finite

/-- Log-convexity moves a relative drop backwards to each earlier index. -/
theorem backward_ratio (D : ℕ → ℝ) (pos : ∀ n, 0 < D n)
    (logconv : ∀ n, D (n+1)^2 ≤ D n * D (n+2))
    (q : ℝ) (j k : ℕ) (hjk : j ≤ k) (hdrop : D (k+1) ≤ q * D k) :
    D (j+1) ≤ q * D j := by
  have hm : Monotone (fun n => D (n+1) / D n) :=
    monotone_nat_of_le_succ fun n =>
      (div_le_div_iff₀ (pos n) (pos (n+1))).2 (by
        have h := logconv n
        rw [pow_two] at h
        simpa only [mul_comm (D (n+2)) (D n)] using h)
  have hk := (div_le_iff₀ (pos k)).2 hdrop
  exact (div_le_iff₀ (pos j)).1 ((hm hjk).trans hk)

/-- Fixed-time convergence plus a uniform moving-time drop implies every
fixed-time drop in the limit. No moving-time convergence is assumed. -/
theorem moving_drop_passes_to_fixed_limit
    (D : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (u : ℕ → ℕ) (q : ℝ)
    (hpos : ∀ a k, 0 < D a k)
    (hlog : ∀ a k, D a (k+1)^2 ≤ D a k * D a (k+2))
    (hu : Tendsto u atTop atTop)
    (hfix : ∀ k, Tendsto (fun a => D a k) atTop (𝓝 (d k)))
    (hdrop : ∀ᶠ a in atTop, D a (u a+1) ≤ q*D a (u a)) (k : ℕ) :
    d (k+1) ≤ q*d k := by
  apply le_of_tendsto_of_tendsto (hfix (k+1)) (tendsto_const_nhds.mul (hfix k))
  filter_upwards [hu.eventually_ge_atTop k, hdrop] with a hak ha
  exact backward_ratio (D a) (hpos a) (hlog a) q k (u a) hak ha

/-- A lower spectral interval is excluded from a sampled heat moment whenever
its sampled ratio has a common physical exponential rate. -/
theorem grid_ratio_excludes_interval
    (ν : Measure ℝ) [IsFiniteMeasure ν] (D : ℕ → ℝ)
    (τ rate b : ℝ) (hτ : 0 < τ) (hb : b < rate)
    (hint : ∀ n : ℕ, Integrable (fun E : ℝ => Real.exp (-((n:ℝ)*τ*E))) ν)
    (hD : ∀ n : ℕ, D n = ∫ E, Real.exp (-((n:ℝ)*τ*E)) ∂ν)
    (hdrop : ∀ n, D (n+1) ≤ Real.exp (-(rate*τ))*D n) :
    ν (Ioc 0 b) = 0 := by
  have hbound (n : ℕ) :
      ν.real (Ioc 0 b) ≤ D 0 * Real.exp (-((rate-b)*τ*(n:ℝ))) := by
    have h := sublevel_laplace_lower ν ((n:ℝ)*τ) b (by positivity) (hint n)
    rw [← hD n] at h
    have hi := iterate_ratio_bound D _ (Real.exp_pos _).le hdrop n
    have heq : D 0 * Real.exp (-((rate-b)*τ*(n:ℝ))) * Real.exp (-((n:ℝ)*τ*b))
        = (Real.exp (-(rate*τ)))^n * D 0 := by
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
      rw [show -((rate-b)*τ*(n:ℝ)) + -((n:ℝ)*τ*b) = (n:ℝ) * (-(rate*τ)) by ring]
      ring
    exact le_of_mul_le_mul_right (h.trans (hi.trans (le_of_eq heq.symm))) (Real.exp_pos _)
  have hg : Tendsto (fun n : ℕ => (rate-b)*τ*(n:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (mul_pos (sub_pos.mpr hb) hτ)).2 tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => D 0 * Real.exp (-((rate-b)*τ*(n:ℝ)))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp hg)
  have hz : ν.real (Ioc 0 b) ≤ 0 := ge_of_tendsto' ht hbound
  exact (measureReal_eq_zero_iff).1 (le_antisymm hz measureReal_nonneg)

end WilsonBridge

open scoped Topology
open Filter Set MeasureTheory
namespace WilsonBridge

/-- Countable exhaustion of the open subgap interval. -/
theorem intervals_exhaust_gap (ν : Measure ℝ) (rate : ℝ)
    (h : ∀ b < rate, ν (Ioc 0 b) = 0) :
    ν (Ioo 0 rate) = 0 := by
  have heq : Ioo (0:ℝ) rate =
      ⋃ q : {q : ℚ // (q:ℝ) < rate}, Ioc 0 (q.1:ℝ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, hxq, hq⟩ := exists_rat_btwn hx.2
      exact mem_iUnion.2 ⟨⟨q,hq⟩, hx.1, hxq.le⟩
    · intro hx
      obtain ⟨q,hq⟩ := mem_iUnion.1 hx
      exact ⟨hq.1, hq.2.trans_lt q.2⟩
  rw [heq, measure_iUnion_null_iff]
  intro q
  exact h q.1 q.2

/-- End-to-end conditional transfer: with a sampled Laplace representation for
the fixed-time limit, a *supplied* moving-time Wilson-type drop excludes the
open interval (0,rate). The statement supplies no Wilson-specific input. -/
theorem moving_drop_excludes_open_gap
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (D : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (u : ℕ → ℕ) (τ rate : ℝ) (hτ : 0 < τ)
    (hpos : ∀ a k, 0 < D a k)
    (hlog : ∀ a k, D a (k+1)^2 ≤ D a k * D a (k+2))
    (hu : Tendsto u atTop atTop)
    (hfix : ∀ k, Tendsto (fun a => D a k) atTop (𝓝 (d k)))
    (hint : ∀ n : ℕ, Integrable (fun E : ℝ => Real.exp (-((n:ℝ)*τ*E))) ν)
    (hD : ∀ n : ℕ, d n = ∫ E, Real.exp (-((n:ℝ)*τ*E)) ∂ν)
    (hdrop : ∀ᶠ a in atTop, D a (u a+1) ≤ Real.exp (-(rate*τ))*D a (u a)) :
    ν (Ioo 0 rate) = 0 := by
  apply intervals_exhaust_gap
  intro b hb
  exact grid_ratio_excludes_interval ν d τ rate b hτ hb hint hD
    (moving_drop_passes_to_fixed_limit D d u _ hpos hlog hu hfix hdrop)

end WilsonBridge
