import OMAStatements.S_mo_363586
import Mathlib

open OMA.S_mo_363586

theorem OMA.solution : type_of% @OMA.S_mo_363586.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) 1D massive-Laplacian integration by parts
    intro a b m φ _ ha hb hdiff hcont2
    have hcont_φ : ContinuousOn φ (Set.uIcc a b) := fun x hx => (hdiff x hx).1.continuousAt.continuousWithinAt
    have hcont_φ' : ContinuousOn (deriv φ) (Set.uIcc a b) := fun x hx => (hdiff x hx).2.continuousAt.continuousWithinAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := φ) (v := deriv φ) (u' := deriv φ) (v' := deriv (deriv φ))
      (fun x hx => (hdiff x hx).1.hasDerivAt)
      (fun x hx => (hdiff x hx).2.hasDerivAt)
      hcont_φ'.intervalIntegrable
      hcont2.intervalIntegrable
    rw [ha, hb, zero_mul, zero_mul, sub_self] at hibp
    have hkin : (∫ x in a..b, (deriv φ x) ^ 2) = ∫ x in a..b, -(φ x * deriv (deriv φ) x) := by
      have hsq : (fun x => (deriv φ x) ^ 2) = fun x => deriv φ x * deriv φ x := funext fun x => sq _
      rw [hsq, intervalIntegral.integral_neg]
      linarith
    have hint1 : IntervalIntegrable (fun x => (deriv φ x) ^ 2) MeasureTheory.volume a b :=
      (hcont_φ'.pow 2).intervalIntegrable
    have hint2 : IntervalIntegrable (fun x => m ^ 2 * (φ x) ^ 2) MeasureTheory.volume a b :=
      ((hcont_φ.pow 2).const_mul (m ^ 2)).intervalIntegrable
    have hint3 : IntervalIntegrable (fun x => -(φ x * deriv (deriv φ) x)) MeasureTheory.volume a b :=
      (hcont_φ.mul hcont2).neg.intervalIntegrable
    rw [intervalIntegral.integral_add hint1 hint2, hkin, ← intervalIntegral.integral_add hint3 hint2]
    congr 1; funext x; ring
  · -- (2) Positivity, coercivity, and Boltzmann-weight bound
    intro p φ m lam hlam
    dsimp only
    have h1 : lam * φ ^ 4 ≤ (1 / 2) * p ^ 2 + (1 / 2) * m ^ 2 * φ ^ 2 + lam * φ ^ 4 := by
      nlinarith [sq_nonneg p, mul_nonneg (sq_nonneg m) (sq_nonneg φ)]
    have hφ4 : 0 ≤ φ ^ 4 := by nlinarith [sq_nonneg (φ ^ 2)]
    have h2 : 0 ≤ (1 / 2) * p ^ 2 + (1 / 2) * m ^ 2 * φ ^ 2 + lam * φ ^ 4 := by
      nlinarith [mul_nonneg hlam.le hφ4]
    have h3 : (1 / 2) * p ^ 2 + (1 / 2) * m ^ 2 * φ ^ 2 + lam * φ ^ 4 = 0 ↔ p = 0 ∧ φ = 0 := by
      constructor
      · intro h0
        have hp2 : p ^ 2 = 0 := by nlinarith [sq_nonneg p, mul_nonneg (sq_nonneg m) (sq_nonneg φ), mul_nonneg hlam.le hφ4]
        have hf4 : lam * φ ^ 4 = 0 := by nlinarith [sq_nonneg p, mul_nonneg (sq_nonneg m) (sq_nonneg φ), mul_nonneg hlam.le hφ4]
        have h4 : φ ^ 4 = 0 := (mul_eq_zero.mp hf4).resolve_left hlam.ne'
        have h2' : φ ^ 2 = 0 := sq_eq_zero_iff.mp (by rw [show (φ ^ 2) ^ 2 = φ ^ 4 by ring]; exact h4)
        exact ⟨sq_eq_zero_iff.mp hp2, sq_eq_zero_iff.mp h2'⟩
      · rintro ⟨rfl, rfl⟩; norm_num
    refine ⟨h1, h2, h3, Real.exp_pos _, Real.exp_le_exp.mpr (by linarith),
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hlam.le hφ4])⟩
  · -- (3) Z/2 symmetry and convexity of potential V
    intro m lam hm hlam
    dsimp only
    let V : ℝ → ℝ := fun x => (1 / 2) * m ^ 2 * x ^ 2 + lam * x ^ 4
    have hd1 : ∀ x : ℝ, HasDerivAt V (m ^ 2 * x + 4 * lam * x ^ 3) x := fun x => by
      have h1 : HasDerivAt (fun y : ℝ => (1 / 2) * m ^ 2 * y ^ 2) (m ^ 2 * x) x := by
        have := (hasDerivAt_pow 2 x).const_mul ((1 / 2) * m ^ 2)
        have hv : (1 / 2) * m ^ 2 * ((2 : ℕ) * x ^ (2 - 1)) = m ^ 2 * x := by push_cast; ring
        rwa [hv] at this
      have h2 : HasDerivAt (fun y : ℝ => lam * y ^ 4) (4 * lam * x ^ 3) x := by
        have := (hasDerivAt_pow 4 x).const_mul lam
        have hv : lam * ((4 : ℕ) * x ^ (4 - 1)) = 4 * lam * x ^ 3 := by push_cast; ring
        rwa [hv] at this
      exact h1.add h2
    have hder1 : deriv V = fun x : ℝ => m ^ 2 * x + 4 * lam * x ^ 3 := funext fun x => (hd1 x).deriv
    have hd2 : ∀ x : ℝ, HasDerivAt (deriv V) (m ^ 2 + 12 * lam * x ^ 2) x := fun x => by
      rw [hder1]
      have h1 : HasDerivAt (fun y : ℝ => m ^ 2 * y) (m ^ 2) x := by
        simpa using (hasDerivAt_id' x).const_mul (m ^ 2)
      have h2 : HasDerivAt (fun y : ℝ => 4 * lam * y ^ 3) (12 * lam * x ^ 2) x := by
        have := (hasDerivAt_pow 3 x).const_mul (4 * lam)
        have hv : 4 * lam * ((3 : ℕ) * x ^ (3 - 1)) = 12 * lam * x ^ 2 := by push_cast; ring
        rwa [hv] at this
      exact h1.add h2
    have hder2 : ∀ x : ℝ, deriv (deriv V) x = m ^ 2 + 12 * lam * x ^ 2 := fun x => (hd2 x).deriv
    have hconv : ConvexOn ℝ Set.univ V := by
      refine convexOn_of_deriv2_nonneg convex_univ ?_ ?_ ?_ ?_
      · exact fun x _ => (hd1 x).continuousAt.continuousWithinAt
      · exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
      · exact fun x _ => (hd2 x).differentiableAt.differentiableWithinAt
      · intro x _
        rw [show deriv^[2] V x = deriv (deriv V) x from rfl, hder2 x]
        positivity
    refine ⟨fun x => by ring, hder2, hconv, fun x => ⟨?_, ?_⟩⟩
    · have : 0 ≤ x ^ 4 := by nlinarith [sq_nonneg (x ^ 2)]
      nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg x), mul_nonneg hlam.le this]
    · constructor
      · intro hx
        have h4 : 0 ≤ x ^ 4 := by nlinarith [sq_nonneg (x ^ 2)]
        have hl : lam * x ^ 4 = 0 := by nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg x), mul_nonneg hlam.le h4]
        have hx4 : x ^ 4 = 0 := (mul_eq_zero.mp hl).resolve_left hlam.ne'
        exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (by rw [show (x ^ 2) ^ 2 = x ^ 4 by ring]; exact hx4))
      · rintro rfl; norm_num
  · -- (4) Finite-lattice Gibbs expectation properties
    intro Ω _ _ S O hS hO
    dsimp only
    have hZpos : Nonempty Ω → 0 < ∑ ω : Ω, Real.exp (-S ω) := fun ⟨ω₀⟩ =>
      Finset.sum_pos (fun ω _ => Real.exp_pos _) ⟨ω₀, Finset.mem_univ ω₀⟩
    refine ⟨hZpos, fun hne => ?_, ?_, ?_⟩
    · simp only [mul_one]
      exact inv_mul_cancel₀ (hZpos hne).ne'
    · exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun ω _ => (Real.exp_pos _).le))
        (Finset.sum_nonneg fun ω _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    · have hodd : (∑ ω : Ω, Real.exp (-S ω) * O ω) = -(∑ ω : Ω, Real.exp (-S ω) * O ω) := by
        have hneg := Equiv.sum_comp (Equiv.neg Ω) (fun ω : Ω => Real.exp (-S ω) * O ω)
        conv_lhs => rw [← hneg]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun ω _ => by
          change Real.exp (-S (-ω)) * O (-ω) = -(Real.exp (-S ω) * O ω)
          rw [hS ω, hO ω]; ring
      have hzero : (∑ ω : Ω, Real.exp (-S ω) * O ω) = 0 := by linarith
      rw [hzero, mul_zero]
