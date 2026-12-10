import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite weighted bridge identities

Finite probability objects stand in for conditional integrations. The tower
conditions are hypotheses, not a formalized construction of a Wilson bridge.
-/

open scoped BigOperators
namespace WilsonBridge

noncomputable def avg {ι : Type*} [Fintype ι] (w f : ι → ℝ) : ℝ :=
  ∑ i, w i * f i

section Weighted

variable {ι : Type*} [Fintype ι]

theorem avg_add (w f g : ι → ℝ) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (w f g : ι → ℝ) :
    avg w (fun i => f i - g i) = avg w f - avg w g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_const_mul (w f : ι → ℝ) (c : ℝ) :
    avg w (fun i => c * f i) = c * avg w f := by
  simp only [avg]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem avg_const (w : ι → ℝ) (c : ℝ) :
    avg w (fun _ => c) = c * ∑ i, w i := by
  simp [avg, mul_comm, Finset.mul_sum]

theorem avg_mono (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g := by
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))

/-- Pythagoras for an orthogonal projection (e.g. a conditional mean). -/
theorem conditional_loss (w f m : ι → ℝ)
    (h : avg w (fun i => f i * m i) = avg w (fun i => m i ^ 2)) :
    avg w (fun i => (f i - m i)^2) =
      avg w (fun i => f i^2) - avg w (fun i => m i^2) := by
  have hp : (fun i => (f i - m i)^2) =
      (fun i => (f i^2 + m i^2) - 2 * (f i * m i)) := by
    funext i
    ring
  rw [hp, avg_sub, avg_add, avg_const_mul, h]
  ring

/-- Moving the two cuts has a loss term and a recovery term with opposite signs. -/
theorem two_cut_variance_balance (w near common moved : ι → ℝ)
    (h₁ : avg w (fun i => near i * common i) = avg w (fun i => common i ^ 2))
    (h₂ : avg w (fun i => moved i * common i) = avg w (fun i => common i ^ 2)) :
    avg w (fun i => near i^2) - avg w (fun i => moved i^2) =
      avg w (fun i => (near i - common i)^2) -
      avg w (fun i => (moved i - common i)^2) := by
  rw [conditional_loss w near common h₁, conditional_loss w moved common h₂]
  ring

/-- Difference of endpoint derivatives of the self-adjoint inserted kernel. -/
theorem seam_commutator {R : Type*} [Ring R] (dp dm kp km : R) :
    (dm * kp - dp * km) - (kp * dm - km * dp) =
      (dm * kp - kp * dm) - (dp * km - km * dp) := by abel

/-- A squared score bound immediately implies the proposed variance certificate.
The mixed-moment inequality is the (usually analytic) conditional Cauchy input. -/
theorem score_certificate (response variance scoreBound : ℝ)
    (hpos : 0 < scoreBound) (h : response^2 ≤ variance * scoreBound) :
    response^2 / scoreBound ≤ variance :=
  (div_le_iff₀ hpos).2 h

end Weighted

section Pair

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A separate centering on each half removes every one-sided contribution. -/
theorem two_half_centered_difference
    (w : ι → κ → ℝ) (c : ι → κ → ℝ) (k : ι → κ → ℝ)
    (i₀ : ι) (j₀ : κ)
    (left : ∀ i, ∑ j, w i j * c i j = 0)
    (right : ∀ j, ∑ i, w i j * c i j = 0) :
    (∑ i, ∑ j, (w i j * c i j) * k i j) =
      ∑ i, ∑ j, (w i j * c i j) *
        (k i j - k i j₀ - k i₀ j + k i₀ j₀) := by
  have hp : (∑ i, ∑ j, (w i j * c i j) * k i j₀) = 0 := by
    simp_rw [← Finset.sum_mul, left, zero_mul, Finset.sum_const_zero]
  have hq : (∑ i, ∑ j, (w i j * c i j) * k i₀ j) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, right, zero_mul, Finset.sum_const_zero]
  have hr : (∑ i, ∑ j, (w i j * c i j) * k i₀ j₀) = 0 := by
    have hz (i : ι) : (∑ j, (w i j * c i j) * k i₀ j₀) = 0 := by
      rw [← Finset.sum_mul, left, zero_mul]
    simp_rw [hz, Finset.sum_const_zero]
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hp, hq, hr]
  ring

end Pair
end WilsonBridge
