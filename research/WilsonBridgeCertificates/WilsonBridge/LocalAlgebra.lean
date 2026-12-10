import Mathlib.Tactic

/-!
# Local algebra used by the SU(2) single-link discussion

These are polynomial identities, not a construction of a Wilson bridge,
an angular compactness argument, or a proof of uniform coverage.
-/

namespace WilsonBridge

/-- The radial differential expression, taking the first and second
derivatives as inputs. -/
noncomputable def radialOp (κ z d1 d2 : ℝ) : ℝ :=
  (1-z^2)*d2 + (κ*(1-z^2)-3*z)*d1

/-- Apply the displayed radial expression to the fundamental character. -/
theorem radial_fundamental (κ z : ℝ) :
    radialOp κ z 2 0 = 2*κ*(1-z^2)-6*z := by
  unfold radialOp
  ring

/-- Apply it to the adjoint character, including the drift term. -/
theorem radial_adjoint (κ z : ℝ) :
    radialOp κ z (8*z) 8 = -8*(4*z^2-1)+8*κ*z*(1-z^2) := by
  unfold radialOp
  ring

/-- Set y=r(1-z); this is the exact rescaling before taking a high-field limit. -/
theorem radial_rescaling (κ r y d1 d2 : ℝ) (hr : r ≠ 0) :
    radialOp κ (1-y/r) (-r*d1) (r^2*d2) / r =
      (2*y-y^2/r)*d2 + (3*(1-y/r)-κ*(2*y/r-y^2/r^2))*d1 := by
  unfold radialOp
  field_simp
  ring

/-- Laguerre mode of degree one for the limiting radial Gaussian expression. -/
theorem radial_limit_first_eigenmode (y : ℝ) :
    2*y*0 + (3-2*y)*1 = -2*(y-3/2) := by ring

/-- Laguerre mode of degree two for that limiting differential expression. -/
theorem radial_limit_second_eigenmode (y : ℝ) :
    2*y*2 + (3-2*y)*(2*y-5) = -4*(y^2-5*y+15/4) := by ring

/-- Scalar identity underlying the inverse-free variational certificate. -/
theorem certificate_completion_square (w s y : ℝ) :
    2*w*(s*y)-(s*y)^2 = w^2-(w-s*y)^2 := by ring

end WilsonBridge
