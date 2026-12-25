import OMAStatements.S_mo_319560
import Mathlib

open OMA.S_mo_319560

theorem OMA.solution : type_of% @OMA.S_mo_319560.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Product of commutators in S_n has sign 1
    intro n L
    induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih, mul_one]
      simp only [map_inv]
      have hc : (Equiv.Perm.sign p.1) * (Equiv.Perm.sign p.2) *
          (Equiv.Perm.sign p.1)⁻¹ * (Equiv.Perm.sign p.2)⁻¹ = 1 := by
        rw [mul_comm (Equiv.Perm.sign p.1) (Equiv.Perm.sign p.2)]
        group
      exact hc
  · -- (2) Riemann-Hurwitz genus formula and hyperbolic area inequality
    intro g n r hg hn hr
    dsimp only
    have hr2 : 2 * (r / 2) = r := Nat.mul_div_cancel' (even_iff_two_dvd.mp hr)
    have hrh : 2 * ((n * (g - 1) + 1 + r / 2 : ℕ) : ℤ) - 2 = (n : ℤ) * (2 * (g : ℤ) - 2) + (r : ℤ) := by
      have hg1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := Nat.cast_sub (by omega)
      have hr2z : 2 * ((r / 2 : ℕ) : ℤ) = (r : ℤ) := by exact_mod_cast hr2
      push_cast; rw [hg1]; linarith
    have hge : g ≤ n * (g - 1) + 1 + r / 2 := by
      have : g - 1 ≤ n * (g - 1) := Nat.le_mul_of_pos_left (g - 1) hn
      omega
    refine ⟨hrh, hge, fun hpos => ?_⟩
    have hpi : 0 < 4 * Real.pi := by positivity
    have hdiff : 0 < (r : ℝ) / 2 := by positivity
    have hr2r : 2 * ((r / 2 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hr2
    have hg1r : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ g)]; norm_num
    have hcast : ((n * (g - 1) + 1 + r / 2 : ℕ) : ℝ) - 1 = (n : ℝ) * ((g : ℝ) - 1) + (r : ℝ) / 2 := by
      push_cast; rw [hg1r]; linarith
    rw [hcast]
    nlinarith
  · -- (3) PSL_2(R) action on upper half-plane H
    intro a b c d z hdet him
    have hden_ne : (c : ℂ) * z + (d : ℂ) ≠ 0 := by
      intro h0
      have him0 : ((c : ℂ) * z + (d : ℂ)).im = 0 := by rw [h0, Complex.zero_im]
      simp [Complex.mul_im] at him0
      have hc0 : c = 0 := him0.resolve_right him.ne'
      subst hc0
      have hre0 : ((0 : ℝ) : ℂ) * z + (d : ℂ) = 0 := h0
      simp at hre0
      have hd0 : d = 0 := by exact_mod_cast hre0
      subst hd0; norm_num at hdet
    have him_eq : (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im =
        z.im / ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 := by
      rw [Complex.div_im]
      have hnsq : Complex.normSq ((c : ℂ) * z + (d : ℂ)) = ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 :=
        (Complex.sq_norm _).symm
      rw [hnsq]
      simp [Complex.mul_re, Complex.mul_im]
      have hnum : (a * z.im) * (c * z.re + d) - (a * z.re + b) * (c * z.im) =
          (a * d - b * c) * z.im := by ring
      rw [← sub_div, hnum, hdet, one_mul]
    have hpos_im : 0 < (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im := by
      rw [him_eq]
      exact div_pos him (pow_pos (norm_pos_iff.mpr hden_ne) 2)
    have hpsl : ((-a : ℂ) * z + (-b : ℂ)) / ((-c : ℂ) * z + (-d : ℂ)) =
        ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ)) := by
      have h1 : (-a : ℂ) * z + (-b : ℂ) = -((a : ℂ) * z + (b : ℂ)) := by ring
      have h2 : (-c : ℂ) * z + (-d : ℂ) = -((c : ℂ) * z + (d : ℂ)) := by ring
      rw [h1, h2, neg_div_neg_eq]
    exact ⟨hden_ne, him_eq, hpos_im, hpsl⟩
