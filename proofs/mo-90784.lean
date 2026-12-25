import OMAStatements.S_mo_90784
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_90784.main := by
  constructor
  · intro z
    refine ⟨fun N ↦ ?_, fun hz ↦ hasSum_geometric_of_norm_lt_one hz⟩
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  · intro p hp w c s hc
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have hnorm : ‖c * (p : ℂ) ^ (-s)‖ = (p : ℝ) ^ ((w : ℝ) / 2 - s.re) := by
      rw [norm_mul, hc, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re,
        ← Real.rpow_add hp_pos, sub_eq_add_neg]
    refine ⟨hnorm, fun hs ↦ ?_, fun hs ↦ ?_⟩
    · have hlt : ‖c * (p : ℂ) ^ (-s)‖ < 1 := by
        rw [hnorm]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
      exact ⟨hlt, hasSum_geometric_of_norm_lt_one hlt⟩
    · rw [hnorm, ← Real.rpow_neg_one (p : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hp_gt1 (by linarith)
