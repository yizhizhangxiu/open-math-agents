import OMAStatements.S_mo_105573
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open OMA.S_mo_105573 Filter Set
open scoped Topology

private theorem scaleDeriv (l t : ℝ) :
    HasDerivAt (einsteinScale l) (-2 * l) t := by
  have h : (0 : ℝ) - 2 * l * 1 = -2 * l := by ring
  rw [← h]
  exact (hasDerivAt_const t (1 : ℝ)).sub
    ((hasDerivAt_id t).const_mul (2 * l))

theorem OMA.solution : type_of% @OMA.S_mo_105573.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l v t hp
    refine ⟨scaleDeriv l t, ?_, ?_⟩
    · have he : -2 * l * ((3 : ℝ) / 2) *
          einsteinScale l t ^ ((3 : ℝ) / 2 - 1) * v =
          -(einsteinScal l t * einsteinVol l v t) := by
        unfold einsteinScal einsteinVol
        rw [Real.rpow_sub hp, Real.rpow_one]
        ring
      rw [← he]
      exact ((scaleDeriv l t).rpow_const (Or.inl hp.ne')).mul_const v
    · have he : (0 * einsteinScale l t - 3 * l * (-2 * l)) /
          einsteinScale l t ^ 2 = (2 / 3 : ℝ) * (einsteinScal l t) ^ 2 := by
        unfold einsteinScal
        ring
      rw [← he]
      exact (hasDerivAt_const t (3 * l)).div (scaleDeriv l t) hp.ne'
  · intro l v hl hv
    let T : ℝ := 1 / (2 * l)
    have hden : 0 < 2 * l := by positivity
    have hz : einsteinScale l T = 0 := by
      dsimp [einsteinScale, T]
      field_simp
      <;> ring
    have hpos : ∀ t < T, 0 < einsteinScale l t := by
      intro t ht
      have hh := (lt_div_iff₀ hden).mp ht
      unfold einsteinScale
      nlinarith
    change (∀ t : ℝ, 0 ≤ t → t < T → 0 < einsteinScale l t) ∧
      Tendsto (einsteinVol l v) (𝓝[<] T) (𝓝 0) ∧
      Tendsto (einsteinScal l) (𝓝[<] T) atTop
    have hs : Tendsto (einsteinScale l) (𝓝[<] T) (𝓝 0) := by
      rw [← hz]
      exact (scaleDeriv l T).continuousAt.continuousWithinAt
    refine ⟨fun t _ ht => hpos t ht, ?_, ?_⟩
    · change Tendsto (fun t => (einsteinScale l t) ^ ((3 : ℝ) / 2) * v) (𝓝[<] T) (𝓝 0)
      simpa [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)] using
        (hs.rpow_const (p := (3 : ℝ) / 2) (Or.inr (by norm_num))).mul_const v
    · have hs' : Tendsto (einsteinScale l) (𝓝[<] T) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hs, ?_⟩
        filter_upwards [self_mem_nhdsWithin (s := Iio T) (a := T)] with t ht
        exact hpos t ht
      change Tendsto (fun t => 3 * l / einsteinScale l t) (𝓝[<] T) atTop
      simpa [div_eq_mul_inv] using
        (tendsto_inv_nhdsGT_zero.comp hs').const_mul_atTop (by positivity : 0 < 3 * l)
  · intro v t
    simp [einsteinScale, einsteinVol, einsteinScal]
  · intro l v hl hv
    have hc : 0 < -2 * l := by nlinarith
    have hs : Tendsto (einsteinScale l) atTop atTop := by
      refine tendsto_atTop.2 (fun b => ?_)
      filter_upwards [eventually_ge_atTop ((b - 1) / (-2 * l))] with t ht
      have hh := (div_le_iff₀ hc).mp ht
      unfold einsteinScale
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have hm := mul_nonneg hc.le ht
      unfold einsteinScale
      nlinarith
    · change Tendsto (fun t => (einsteinScale l t) ^ ((3 : ℝ) / 2) * v) atTop atTop
      simpa [mul_comm] using
        ((tendsto_rpow_atTop (by norm_num : 0 < (3 : ℝ) / 2)).comp hs).const_mul_atTop hv
    · change Tendsto (fun t => 3 * l / einsteinScale l t) atTop (𝓝 0)
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp hs).const_mul (3 * l)
  · intro l t
    refine ⟨(scaleDeriv l t).prodMk (hasDerivAt_const t (1 : ℝ)), ?_⟩
    intro hl
    have hd : 2 * l ≠ 0 := by positivity
    unfold einsteinScale
    field_simp
    <;> ring
