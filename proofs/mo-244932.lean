import OMAStatements.S_mo_244932

open OMA.S_mo_244932 Filter Set
open scoped Topology

private theorem log_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]

private theorem cusp_pos {r : ℝ} (hr : 0 < r) (h : r < 1) : 0 < cuspG r := by
  unfold cuspG
  exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr))
    (sq_pos_of_neg (Real.log_neg hr h)))

private theorem inner_derivative {r : ℝ} (hr : 0 < r) (h : r < 1) :
    r * deriv (fun t : ℝ => Real.log (cuspG t)) r = -2 - 2 / Real.log r := by
  have hl := (Real.log_neg hr h).ne
  have he : (fun t : ℝ => Real.log (cuspG t)) =ᶠ[𝓝 r]
      (fun t => -Real.log 2 - 2 * Real.log t - 2 * Real.log (Real.log t)) := by
    filter_upwards [Ioo_mem_nhds hr h] with t ht
    have htlog := (Real.log_neg ht.1 ht.2).ne
    simp only [cuspG, one_div, Real.log_inv]
    rw [Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ ht.1.ne'))
      (pow_ne_zero _ htlog), Real.log_mul (by norm_num) (pow_ne_zero _ ht.1.ne'),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hd := Real.hasDerivAt_log hr.ne'
  have hc := (Real.hasDerivAt_log hl).comp r hd
  rw [Filter.EventuallyEq.deriv_eq he]
  have hh := (((hasDerivAt_const r (-Real.log 2)).sub (hd.const_mul 2)).sub (hc.const_mul 2)).deriv
  change deriv (fun t : ℝ => -Real.log 2 - 2 * Real.log t - 2 * Real.log (Real.log t)) r = _ at hh
  rw [hh]
  field_simp [hr.ne', hl]
  <;> ring

private theorem curvature {r : ℝ} (hr : 0 < r) (h : r < 1) :
    -(1 / 4 : ℝ) * r⁻¹ * deriv (fun s : ℝ => s * deriv (fun t : ℝ => Real.log (cuspG t)) s) r =
      -cuspG r := by
  have hl := (Real.log_neg hr h).ne
  have he : (fun s : ℝ => s * deriv (fun t : ℝ => Real.log (cuspG t)) s) =ᶠ[𝓝 r]
      (fun s => -2 - 2 / Real.log s) := by
    filter_upwards [Ioo_mem_nhds hr h] with t ht
    exact inner_derivative ht.1 ht.2
  have hd := (hasDerivAt_const r (2 : ℝ)).div (Real.hasDerivAt_log hr.ne') hl
  rw [Filter.EventuallyEq.deriv_eq he]
  have hh := ((hasDerivAt_const r (-2 : ℝ)).sub hd).deriv
  change deriv (fun t : ℝ => -2 - 2 / Real.log t) r = _ at hh
  rw [hh]
  unfold cuspG
  field_simp [hr.ne', hl]
  <;> ring

private theorem cusp_area (e : ℝ) (he : 0 < e) (hh : e < 1 / 2) :
    (∫ r in e..(1 / 2 : ℝ), cuspG r * r) =
      1 / (2 * Real.log 2) - 1 / (2 * (-Real.log e)) := by
  have hd (x : ℝ) (hx : x ∈ uIcc e (1 / 2 : ℝ)) :
      HasDerivAt (fun r : ℝ => -(1 / (2 * Real.log r))) (cuspG x * x) x := by
    rw [uIcc_of_le hh.le] at hx
    have hp := he.trans_le hx.1
    have hn := (Real.log_neg hp (hx.2.trans_lt (by norm_num))).ne
    convert (((hasDerivAt_const x (1 : ℝ)).div
      ((Real.hasDerivAt_log hp.ne').const_mul 2) (mul_ne_zero (by norm_num) hn)).neg) using 1 <;> try rfl
    unfold cuspG
    field_simp [hp.ne', hn]
    <;> ring
  have hi : IntervalIntegrable (fun r : ℝ => cuspG r * r) MeasureTheory.volume e (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    unfold cuspG
    apply ContinuousOn.mul _ continuous_id.continuousOn
    apply continuousOn_const.div (continuousOn_const.mul (continuous_id.continuousOn.pow 2) |>.mul (Real.continuousOn_log.mono _ |>.pow 2))
    · intro x hx
      rw [uIcc_of_le hh.le] at hx
      exact (one_div_pos.mp (cusp_pos (he.trans_le hx.1) (hx.2.trans_lt (by norm_num)))).ne'
    · intro x hx
      rw [uIcc_of_le hh.le] at hx
      exact (he.trans_le hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, log_half]
  ring_nf

private theorem cusp_length (e : ℝ) (he : 0 < e) (hh : e < 1 / 2) :
    (∫ r in e..(1 / 2 : ℝ), Real.sqrt (cuspG r)) =
      (Real.log (-Real.log e) - Real.log (Real.log 2)) / Real.sqrt 2 := by
  have hd (x : ℝ) (hx : x ∈ uIcc e (1 / 2 : ℝ)) :
      HasDerivAt (fun r : ℝ => -Real.log (-Real.log r) / Real.sqrt 2)
        (Real.sqrt (cuspG x)) x := by
    rw [uIcc_of_le hh.le] at hx
    have hp := he.trans_le hx.1
    have hn := Real.log_neg hp (hx.2.trans_lt (by norm_num))
    have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hc := (Real.hasDerivAt_log (neg_pos.mpr hn).ne').comp x (Real.hasDerivAt_log hp.ne').neg
    convert hc.neg.div_const (Real.sqrt 2) using 1 <;> try rfl
    unfold cuspG
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * x ^ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hp.le,
      Real.sqrt_sq_eq_abs, abs_of_neg hn, Real.sqrt_one]
    field_simp [hp.ne', hn.ne, hs.ne']
    <;> ring
  have hi : IntervalIntegrable (fun r : ℝ => Real.sqrt (cuspG r)) MeasureTheory.volume e (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    apply Real.continuous_sqrt.comp_continuousOn
    unfold cuspG
    apply continuousOn_const.div (continuousOn_const.mul (continuous_id.continuousOn.pow 2) |>.mul (Real.continuousOn_log.mono _ |>.pow 2))
    · intro x hx
      rw [uIcc_of_le hh.le] at hx
      exact (one_div_pos.mp (cusp_pos (he.trans_le hx.1) (hx.2.trans_lt (by norm_num)))).ne'
    · intro x hx
      rw [uIcc_of_le hh.le] at hx
      exact (he.trans_le hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, log_half, neg_neg]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_244932.main := by
  have hn : Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hb : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo 0 (1 / 2 : ℝ) :=
    Ioo_mem_nhdsGT (by norm_num)
  refine ⟨fun r hp hr => ⟨cusp_pos hp hr, curvature hp hr⟩,
    ⟨cusp_area, ?_⟩, ⟨cusp_length, ?_⟩, ?_⟩
  · have hi := tendsto_inv_atTop_zero.comp (hn.const_mul_atTop (show 0 < (2 : ℝ) by norm_num))
    have ht := (tendsto_const_nhds (x := 1 / (2 * Real.log 2))).sub hi
    have heq : (fun ε : ℝ => 1 / (2 * Real.log 2) - (2 * -Real.log ε)⁻¹) =ᶠ[𝓝[>] 0]
        (fun ε => ∫ r in ε..(1 / 2 : ℝ), cuspG r * r) := by
      filter_upwards [hb] with x hx
      rw [cusp_area x hx.1 hx.2, one_div (2 * -Real.log x)]
    exact (by simpa only [Function.comp_apply, sub_zero] using ht.congr' heq)
  · have hlog := Real.tendsto_log_atTop.comp hn
    have ht := (hlog.atTop_add (g := fun _ => -Real.log (Real.log 2)) tendsto_const_nhds).atTop_div_const
      (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))
    apply ht.congr'
    filter_upwards [hb] with x hx
    exact (cusp_length x hx.1 hx.2).symm
  · have ht : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt] using Real.continuous_mul_log.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    have hs := (tendsto_const_nhds (x := (2 : ℝ))).mul (ht.pow 2)
    convert hs using 1
    · ext x
      simp only [cuspG, one_div, inv_inv]
      ring
    · norm_num
