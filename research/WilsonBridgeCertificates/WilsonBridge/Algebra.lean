import Mathlib.Tactic

/-!
# Algebra of the matched-kernel and mixed-sector reductions

The operator identities are stated in a ring, with explicit one-sided inverse
relations. They do not assert boundedness or domain properties for an
unbounded operator on a Hilbert space.
-/

namespace WilsonBridge

section Ring

variable {R : Type*} [Ring R]

/-- Shifted commutator between two resolvents, without commuting the insertions. -/
theorem shifted_commutator
    (r₁ r₂ q₁ q₂ g a b : R)
    (h₁ : r₁ * (q₁ + a) = 1) (h₂ : (q₂ + b) * r₂ = 1) :
    r₁ * (q₁ * g - g * q₂) * r₂ =
      g * r₂ - r₁ * g + r₁ * (g * b - a * g) * r₂ := by
  calc
    _ = (r₁ * (q₁ + a)) * g * r₂ - r₁ * g * ((q₂ + b) * r₂) +
          r₁ * (g * b - a * g) * r₂ := by noncomm_ring
    _ = _ := by simp [h₁, h₂]

/-- A scalar rate mismatch vanishes when the two shifts match and are central
relative to the insertion. -/
theorem matched_resolvent_commutator
    (r₁ r₂ q₁ q₂ g a : R)
    (h₁ : r₁ * (q₁ + a) = 1) (h₂ : (q₂ + a) * r₂ = 1)
    (hcomm : g * a = a * g) :
    r₁ * (q₁ * g - g * q₂) * r₂ = g * r₂ - r₁ * g := by
  rw [shifted_commutator r₁ r₂ q₁ q₂ g a a h₁ h₂, hcomm, sub_self]
  simp

/-- Perturbation of a weighted resolvent: retains the order of the factors. -/
theorem weighted_resolvent_difference
    (r s v w : R) (h : r - s = r * (w - v) * s) :
    r * v * s = r * w * s - (r - s) := by
  rw [h]
  noncomm_ring

/-- Midpoint boundary equation written without selecting either half. -/
theorem two_half_center
    (dp dm u hp hm : R) (h : (dp + dm) * u = hp - hm) :
    (hp - dp * u) + (hp - dp * u) =
      hp + hm + (dm - dp) * u := by
  have hh : hm = hp - (dp + dm) * u := by
    rw [h]
    abel
  rw [hh]
  noncomm_ring

/-- Exact three-term defect for a marked insertion after both legs are reversed. -/
theorem inverse_product_first_difference
    (r₀ r₁ a₀ a₁ : R)
    (h₁ : r₁ * a₁ = 1) (h₀ : a₀ * r₀ = 1) :
    r₁ - r₀ = -r₁ * (a₁ - a₀) * r₀ := by
  calc
    _ = -(r₁ * a₁) * r₀ + r₁ * (a₀ * r₀) := by simp [h₁, h₀, sub_eq_add_neg, add_comm]
    _ = _ := by noncomm_ring

end Ring

section RealAlgebra

/-- Scalar identity behind the bounded soft-band test. -/
theorem soft_complement
    (x y : ℝ) (h : x + y ≠ 0) :
    1 - 4 * x * y / (x + y)^2 = ((x - y) / (x + y))^2 := by
  field_simp
  ring

/-- Fixed-frequency normalizing identity for the companion low-pass operator. -/
theorem scalar_lowpass_complement
    (p w : ℝ) (h : w^2 + p^2 ≠ 0) :
    (1 : ℝ) - p^2 / (w^2 + p^2) = w^2 / (w^2 + p^2) := by
  field_simp
  ring

/-- Small-sum test for the two-leg trial residual. -/
theorem product_le_square_half_sum (x y : ℝ) :
    x * y ≤ ((x+y)/2)^2 := by nlinarith [sq_nonneg (x-y)]

/-- One step of the finite positive-trace filter. -/
theorem transfer_difference_step
    (x y : ℝ) (k l h : ℕ) :
    x^(k+h) * y^l - x^k * y^(l+h) =
      x^k * y^l * (x^h-y^h) := by
  simp only [pow_add]
  ring

/-- Nonnegative summand after an even number of transfer differences. -/
theorem transfer_even_summand_nonneg
    (x y : ℝ) (k l h m : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x^k * y^l * (x^h-y^h)^(2*m) := by
  rw [pow_mul]
  exact mul_nonneg (mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _))
    (pow_nonneg (sq_nonneg _) _)

/-- Interlacing source and kinetic response: the two resolvent expressions
differ by the generator commutator, with exactly the displayed sign. -/
theorem aligned_scalar_certificate
    (p q E : ℝ) (hp : p + E ≠ 0) (hq : q + E ≠ 0) :
    p / (q+E) - q / (p+E) - (p^2-q^2)/((p+E)*(q+E)) =
      p / (p+E) - q / (q+E) := by
  field_simp
  ring

/-- Quadratic approximation error between physical momentum squared and its
lattice difference estimator, once a scalar fourth-order error is supplied. -/
theorem cone_subtraction_bound
    (timeMoment spaceMoment coneMoment err : ℝ)
    (h : coneMoment ≤ spaceMoment + err) :
    timeMoment - spaceMoment - err ≤ timeMoment - coneMoment := by linarith

end RealAlgebra

end WilsonBridge
