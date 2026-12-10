import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace YMRepair

def positiveRegion : Set Spacetime := {p | 0 < time p}
def energyBand (b : ℝ) : Set Spacetime := {p | 0 < time p ∧ time p < b}

theorem time_measurable : Measurable time :=
  (EuclideanSpace.proj (𝕜 := ℝ) timeAxis).continuous.measurable

theorem positiveRegion_measurable : MeasurableSet positiveRegion :=
  measurableSet_lt measurable_const time_measurable

theorem energyBand_measurable (b : ℝ) : MeasurableSet (energyBand b) :=
  positiveRegion_measurable.inter (measurableSet_lt time_measurable measurable_const)

variable {H : HilbertSpace} {L : FieldLabels}

def LaplaceBound (E : EnergyMomentumMeasure H) (gap : ℝ) : Prop :=
  ∀ (ψ : H.carrier) (t : ℝ), 0 ≤ t →
    (∫ p in positiveRegion, Real.exp (-t * time p) ∂(E.diagonal ψ)) ≤
      (E.diagonal ψ).real univ * Real.exp (-gap * t)

theorem projection_eq_zero_iff_measure_null (E : EnergyMomentumMeasure H)
    {s : Set Spacetime} (hs : MeasurableSet s) :
    E.projection s = 0 ↔ ∀ ψ, E.diagonal ψ s = 0 := by
  constructor
  · intro hp ψ
    have h := E.diagonalIdentity hs ψ
    rw [hp, zero_apply, inner_zero_right] at h
    have hz := Complex.ofReal_eq_zero.mp h
    exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
  · intro h
    ext ψ
    have hi := E.intersection hs hs
    rw [inter_self] at hi
    have hz := E.diagonalIdentity hs ψ
    rw [Measure.real, h ψ, ENNReal.toReal_zero, Complex.ofReal_zero] at hz
    rw [zero_apply, ← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
      E.selfAdjoint hs, ← ContinuousLinearMap.comp_apply, hi, ← hz]

theorem exp_integrableOn_positive (μ : Measure Spacetime) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun p => Real.exp (-t * time p)) positiveRegion μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact (Real.measurable_exp.comp (measurable_const.mul time_measurable)).aestronglyMeasurable
  · refine (ae_restrict_iff' positiveRegion_measurable).2 (Eventually.of_forall fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hp.le)

theorem band_null_of_laplaceBound (E : EnergyMomentumMeasure H) {gap b : ℝ}
    (h : LaplaceBound E gap) (hb : b < gap) (ψ : H.carrier) :
    E.diagonal ψ (energyBand b) = 0 := by
  let μ := E.diagonal ψ
  have hsub : energyBand b ⊆ positiveRegion := fun _ hp => hp.1
  have hup (t : ℝ) (ht : 0 ≤ t) :
      μ.real (energyBand b) ≤ μ.real univ * Real.exp (-((gap - b) * t)) := by
    have hi := exp_integrableOn_positive μ ht
    have hl : μ.real (energyBand b) * Real.exp (-t * b) ≤
        ∫ p in positiveRegion, Real.exp (-t * time p) ∂μ := by
      calc
        _ = ∫ _ in energyBand b, Real.exp (-t * b) ∂μ := by
          rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ p in energyBand b, Real.exp (-t * time p) ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub)
            (energyBand_measurable b) ?_
          intro p hp
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp.2.le (neg_nonpos.mpr ht))
        _ ≤ _ := setIntegral_mono_set hi
          (Eventually.of_forall fun p => (Real.exp_pos _).le) (Eventually.of_forall hsub)
    have hk := mul_le_mul_of_nonneg_right (hl.trans (h ψ t ht)) (Real.exp_pos (t * b)).le
    rw [mul_assoc, ← Real.exp_add, show -t * b + t * b = 0 by ring,
      Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add,
      show -gap * t + t * b = -((gap - b) * t) by ring] at hk
    exact hk
  have hlim : Tendsto (fun t : ℝ => μ.real univ * Real.exp (-((gap - b) * t))) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr hb)).2
        (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop))
    simpa only [mul_zero, Function.comp_apply, id_eq] using hh.const_mul (μ.real univ)
  have hz : μ.real (energyBand b) = 0 :=
    le_antisymm (ge_of_tendsto hlim ((eventually_ge_atTop 0).mono hup)) measureReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)

/-- At one fixed rate, even endpoint accumulation is allowed: the open band
is a countable union of strictly smaller open bands. -/
theorem projection_zero_of_laplaceBound (E : EnergyMomentumMeasure H) {gap : ℝ}
    (h : LaplaceBound E gap) : E.projection (energyBand gap) = 0 := by
  apply (projection_eq_zero_iff_measure_null E (energyBand_measurable gap)).mpr
  intro ψ
  have hun : (⋃ n : ℕ, energyBand (gap - ((n : ℝ) + 1)⁻¹)) = energyBand gap := by
    ext p
    simp only [mem_iUnion, energyBand, mem_ofPred_eq]
    constructor
    · rintro ⟨n, h0, hn⟩
      have hh : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      exact ⟨h0, by linarith⟩
    · rintro ⟨h0, hg⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (gap - time p)⁻¹
      have h_inv : ((n : ℝ) + 1)⁻¹ < gap - time p := by
        rw [inv_lt_comm₀ (by positivity) (sub_pos.mpr hg)]
        linarith
      exact ⟨n, h0, by linarith⟩
  rw [← hun]
  apply measure_iUnion_null
  intro n
  have hh : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  exact band_null_of_laplaceBound E h (by linarith) ψ

theorem laplaceBound_of_projection_zero (E : EnergyMomentumMeasure H) {gap : ℝ}
    (h : E.projection (energyBand gap) = 0) : LaplaceBound E gap := by
  intro ψ t ht
  let μ := E.diagonal ψ
  have hn := (projection_eq_zero_iff_measure_null E (energyBand_measurable gap)).mp h ψ
  have hsub : energyBand gap ⊆ positiveRegion := fun _ hp => hp.1
  have hp : ∀ᵐ p ∂(μ.restrict positiveRegion), p ∉ energyBand gap := by
    have hh : (μ.restrict positiveRegion) (energyBand gap) = 0 := by
      rw [Measure.restrict_apply (energyBand_measurable gap), inter_eq_left.mpr hsub]
      exact hn
    exact ae_iff.mpr (by simpa using hh)
  have hbound : (fun p => Real.exp (-t * time p)) ≤ᵐ[μ.restrict positiveRegion]
      (fun _ => Real.exp (-gap * t)) := by
    filter_upwards [hp, ae_restrict_mem positiveRegion_measurable] with p hnot hpos
    have hg : gap ≤ time p := le_of_not_gt (fun hlt => hnot ⟨hpos, hlt⟩)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hg)]
  calc
    _ ≤ ∫ _ in positiveRegion, Real.exp (-gap * t) ∂μ :=
      integral_mono_ae (exp_integrableOn_positive μ ht) (integrable_const _) hbound
    _ = μ.real positiveRegion * Real.exp (-gap * t) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (Real.exp_pos _).le

theorem fixedRate_iff_zero_band (E : EnergyMomentumMeasure H) (gap : ℝ) :
    LaplaceBound E gap ↔ E.projection (energyBand gap) = 0 :=
  ⟨projection_zero_of_laplaceBound E, laplaceBound_of_projection_zero E⟩

theorem allRates_forbid_finite_positive (E : EnergyMomentumMeasure H)
    (h : ∀ gap : ℝ, 0 < gap → LaplaceBound E gap) (c : ℝ) (hc : 0 < c) :
    E.projection (energyBand c) = 0 :=
  (fixedRate_iff_zero_band E c).mp (h c hc)

/-- The all-rates hypothesis in the original R2 split characterizes
absence of ALL positive-energy spectrum, not a positive mass gap. -/
theorem allRates_iff_zero_positive (E : EnergyMomentumMeasure H) :
    (∀ gap : ℝ, 0 < gap → LaplaceBound E gap) ↔ E.projection positiveRegion = 0 := by
  constructor
  · intro h
    have hu : (⋃ n : ℕ, energyBand ((n : ℝ) + 1)) = positiveRegion := by
      ext p
      simp only [mem_iUnion, energyBand, positiveRegion, mem_ofPred_eq]
      constructor
      · rintro ⟨_, h0, _⟩
        exact h0
      · intro h0
        obtain ⟨n, hn⟩ := exists_nat_gt (time p)
        exact ⟨n, h0, by linarith⟩
    apply (projection_eq_zero_iff_measure_null E positiveRegion_measurable).mpr
    intro ψ
    rw [← hu]
    apply measure_iUnion_null
    intro n
    exact (projection_eq_zero_iff_measure_null E (energyBand_measurable _)).mp
      (allRates_forbid_finite_positive E h _ (by positivity)) ψ
  · intro h gap _
    apply (fixedRate_iff_zero_band E gap).mpr
    apply (projection_eq_zero_iff_measure_null E (energyBand_measurable gap)).mpr
    intro ψ
    exact measure_mono_null (fun _ hp => hp.1)
      ((projection_eq_zero_iff_measure_null E positiveRegion_measurable).mp h ψ)

theorem original_spectral_inputs_incompatible (W : WightmanTheory H L)
    (h : ∀ gap : ℝ, 0 < gap → LaplaceBound W.energyMomentum gap)
    (hne : ∃ cutoff : ℝ, 0 < cutoff ∧ W.energyMomentum.projection (energyBand cutoff) ≠ 0) :
    False := by
  obtain ⟨cutoff, hc, hh⟩ := hne
  exact hh (allRates_forbid_finite_positive W.energyMomentum h cutoff hc)

theorem repaired_spectral_interface (W : WightmanTheory H L) :
    PositiveFiniteMassGap W ↔
    ∃ gap cutoff : ℝ, 0 < gap ∧ 0 < cutoff ∧
      LaplaceBound W.energyMomentum gap ∧ W.energyMomentum.projection (energyBand cutoff) ≠ 0 := by
  constructor
  · rintro ⟨gap, cutoff, hg, hc, hz, hn⟩
    exact ⟨gap, cutoff, hg, hc, (fixedRate_iff_zero_band _ _).mpr hz, hn⟩
  · rintro ⟨gap, cutoff, hg, hc, h, hn⟩
    exact ⟨gap, cutoff, hg, hc, (fixedRate_iff_zero_band _ _).mp h, hn⟩

end YMRepair
