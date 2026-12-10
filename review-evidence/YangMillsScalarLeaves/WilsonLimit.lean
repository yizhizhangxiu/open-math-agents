import PeriodicGrid
import RegularFamily
import TensorIntegral

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsReductionAudit MeasureTheory Filter Set Function
open scoped Topology BigOperators Classical

namespace ArchiveWilson

private abbrev Coord (n : ℕ) := Σ _ : Fin n, Axis

private noncomputable def pointChart (n : ℕ) : (Coord n → ℝ) ≃ₜ Points n :=
  (PiLp.homeomorph 2 (fun _ : Coord n => ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).toHomeomorph

private theorem pointChart_volume (n : ℕ) : MeasurePreserving (pointChart n) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).measurePreserving.comp
    (PiLp.volume_preserving_toLp (Coord n))

variable {g : GaugeGroup}

theorem eventually_suitable (C : WilsonFamily g) {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∀ᶠ p : ℕ in atTop, C.suitable p t := by
  obtain ⟨R,hR⟩ := t.hasCompactSupport.isBounded.exists_norm_le
  have hperiod : Tendsto (fun p => ((C.period p).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  filter_upwards [hperiod.eventually_gt_atTop (2*R)] with p hp
  intro x hx i a
  have hcoord := (PiLp.norm_apply_le (x i) a).trans ((PiLp.norm_apply_le x i).trans (hR x hx))
  rw [Real.norm_eq_abs, abs_le] at hcoord
  constructor <;> linarith [hcoord.1,hcoord.2]

/-- Fixed suitable period, with arbitrary positive, strictly increasing denominators. -/
theorem fixed_period (C : WilsonFamily g) {n : ℕ} (t : WilsonFamily.SeparatedTest n)
    (p : ℕ) (hs : C.suitable p t) :
    Tendsto (fun N => (C.mesh N : ℂ) ^ (4*n) *
      ∑ x : Fin n → Site (C.period p * C.denominator N),
        t (WithLp.toLp 2 fun i => C.place N p (x i))) atTop (𝓝 (∫ x, t x)) := by
  let f (x : Coord n → ℝ) := t (pointChart n x)
  have hf : Continuous f := t.continuous.comp (pointChart n).continuous
  have hi : Integrable f :=
    hf.integrable_of_hasCompactSupport (t.hasCompactSupport.comp_homeomorph (pointChart n))
  have lim := complex_grid_limit (C.period p) C.denominator C.denominatorStrict f hf hi.integrableOn
  have he : (∫ x in region (Coord n) (C.period p), f x) = ∫ x : Points n, t x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact (pointChart_volume n).integral_comp (pointChart n).toMeasurableEquiv.measurableEmbedding t
    · intro x hout
      by_contra hn
      have hx := hs (subset_tsupport _ (show f x ≠ 0 from hn))
      apply hout
      apply mem_univ_pi.mpr
      rintro ⟨i,a⟩
      have h := hx i a
      change -((C.period p).val / (2:ℝ)) < x ⟨i,a⟩ ∧ x ⟨i,a⟩ < _ at h
      exact ⟨by simpa only [neg_div] using h.1, h.2.le⟩
  rw [he] at lim
  apply lim.congr'
  filter_upwards with N
  let V := C.period p * C.denominator N
  let e := Equiv.piCurry (fun (_ : Fin n) (_ : Axis) => ZMod V.val)
  let F (y : Fin n → Site V) := t (WithLp.toLp 2 fun i => C.place N p (y i))
  have hsample (x : Coord n → ZMod V.val) :
      f (sample (C.period p) (C.denominator N) x) = F (e x) := by
    apply congrArg (fun z : Points n => t z)
    ext i a
    change ((x ⟨i,a⟩).valMinAbs : ℝ) / (C.denominator N).val =
      ((C.denominator N).val : ℝ)⁻¹ * ((x ⟨i,a⟩).valMinAbs : ℝ)
    ring
  have hcard : Fintype.card (Coord n) = 4*n := by simp [Coord,Axis,Nat.mul_comm]
  simp_rw [hsample]
  have hr : (∑ x : Coord n → ZMod V.val, F (e x)) = ∑ y : Fin n → Site V, F y :=
    e.sum_comp F
  rw [hcard, Complex.real_smul]
  apply congrArg₂ (· * ·)
  · simp [WilsonFamily.mesh]
  · trans (∑ x : Coord n → ZMod V.val, F (e x))
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      exact congrArg (@Finset.univ (Coord n → ZMod V.val)) (Subsingleton.elim _ _)
    · exact hr

/-- The identity sequence of volumes realizes both ordered limits of the source definition. -/
theorem scalar_converges (C : WilsonFamily g) :
    (scalarFamily C).Converges id (fun v _ => ∏ i, (v i).2) := by
  intro n v t
  let q : ℂ := ∏ i, (v i).2
  refine ⟨eventually_suitable (scalarFamily C) t, fun _ => (∫ x, t x) * q, ?_, ?_⟩
  · intro p hp
    have lim := (fixed_period C t p hp).mul_const q
    apply lim.congr'
    filter_upwards with N
    rw [mul_assoc, Finset.sum_mul]
    apply congrArg (fun z : ℂ => (C.mesh N : ℂ) ^ (4*n) * z)
    apply Finset.sum_congr rfl
    intro x _
    exact congrArg (fun z : ℂ => t (WithLp.toLp 2 fun i => C.place N p (x i)) * z)
      (scalar_finiteMoment C N p v x).symm
  · rw [integral_mul_const]
    exact tendsto_const_nhds

end ArchiveWilson
