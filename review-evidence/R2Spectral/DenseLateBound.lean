import SpectralRepair

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace YMR2Spectral
open YMRepair

variable {H : HilbertSpace} {L : FieldLabels}

def LateBound (E : EnergyMomentumMeasure H) (δ : ℝ) (ψ : H.carrier) : Prop :=
  ∃ A : ℝ, ∀ᶠ t : ℝ in atTop,
    (∫ p in positiveRegion, Real.exp (-t * time p) ∂(E.diagonal ψ)) ≤
      A * Real.exp (-δ * t)

theorem small_band_null_of_late (E : EnergyMomentumMeasure H) {δ b : ℝ}
    (hb : b < δ) (ψ : H.carrier) (h : LateBound E δ ψ) :
    E.diagonal ψ (energyBand b) = 0 := by
  obtain ⟨A, hA⟩ := h
  let μ := E.diagonal ψ
  have hsub : energyBand b ⊆ positiveRegion := fun _ hp => hp.1
  have hup : ∀ᶠ t : ℝ in atTop,
      μ.real (energyBand b) ≤ A * Real.exp (-((δ - b) * t)) := by
    filter_upwards [hA, eventually_ge_atTop 0] with t ht htn
    have hi := exp_integrableOn_positive μ htn
    have hl : μ.real (energyBand b) * Real.exp (-t * b) ≤
        ∫ p in positiveRegion, Real.exp (-t * time p) ∂μ := by
      calc
        _ = ∫ _ in energyBand b, Real.exp (-t * b) ∂μ := by
          rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ p in energyBand b, Real.exp (-t * time p) ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub)
            (energyBand_measurable b) ?_
          intro p hp
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp.2.le (neg_nonpos.mpr htn))
        _ ≤ _ := setIntegral_mono_set hi
          (Eventually.of_forall fun p => (Real.exp_pos _).le) (Eventually.of_forall hsub)
    have hk := mul_le_mul_of_nonneg_right (hl.trans ht) (Real.exp_pos (t * b)).le
    rw [mul_assoc, ← Real.exp_add, show -t * b + t * b = 0 by ring,
      Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add,
      show -δ * t + t * b = -((δ - b) * t) by ring] at hk
    exact hk
  have hlim : Tendsto (fun t : ℝ => A * Real.exp (-((δ - b) * t))) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr hb)).2
        (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop))
    simpa only [mul_zero, Function.comp_apply, id_eq] using hh.const_mul A
  have hz : μ.real (energyBand b) = 0 :=
    le_antisymm (ge_of_tendsto hlim hup) measureReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)

theorem band_null_of_late (E : EnergyMomentumMeasure H) {δ : ℝ}
    (ψ : H.carrier) (h : LateBound E δ ψ) :
    E.diagonal ψ (energyBand δ) = 0 := by
  have hun : (⋃ n : ℕ, energyBand (δ - ((n : ℝ) + 1)⁻¹)) = energyBand δ := by
    ext p
    simp only [mem_iUnion, energyBand, mem_ofPred_eq]
    constructor
    · rintro ⟨n, h0, hn⟩
      have hh : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      exact ⟨h0, by linarith⟩
    · rintro ⟨h0, hg⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (δ - time p)⁻¹
      have h_inv : ((n : ℝ) + 1)⁻¹ < δ - time p := by
        rw [inv_lt_comm₀ (by positivity) (sub_pos.mpr hg)]
        linarith
      exact ⟨n, h0, by linarith⟩
  rw [← hun]
  apply measure_iUnion_null
  intro n
  have hh : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  exact small_band_null_of_late E (by linarith) ψ h

theorem individual_projection_zero_of_late (E : EnergyMomentumMeasure H) {δ : ℝ}
    (ψ : H.carrier) (h : LateBound E δ ψ) : E.projection (energyBand δ) ψ = 0 := by
  let S := energyBand δ
  let P := E.projection S
  have hS := energyBand_measurable δ
  have hi := E.intersection hS hS
  rw [inter_self] at hi
  have hz := E.diagonalIdentity hS ψ
  have hm := band_null_of_late E ψ h
  change E.diagonal ψ S = 0 at hm
  rw [Measure.real, hm, ENNReal.toReal_zero, Complex.ofReal_zero] at hz
  change P ψ = 0
  rw [← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    E.selfAdjoint hS, ← ContinuousLinearMap.comp_apply, hi, ← hz]

theorem zero_projection_of_dense_late (E : EnergyMomentumMeasure H) {δ : ℝ}
    {D : Set H.carrier} (hd : Dense D) (h : ∀ ψ ∈ D, LateBound E δ ψ) :
    E.projection (energyBand δ) = 0 := by
  let P := E.projection (energyBand δ)
  let K : Set H.carrier := {ψ | P ψ = 0}
  have hK : IsClosed K := isClosed_eq P.continuous continuous_const
  have hsub : D ⊆ K := fun ψ hψ => individual_projection_zero_of_late E ψ (h ψ hψ)
  have hall : univ ⊆ K := hd.closure_eq ▸ closure_minimal hsub hK
  ext ψ
  exact hall (mem_univ ψ)

/-- It is enough to check generators individually, not their linear
combinations. The common vanishing projection kills their full span. -/
theorem zero_projection_of_dense_span_late (E : EnergyMomentumMeasure H) {δ : ℝ}
    {G : Set H.carrier} (hd : Dense (Submodule.span ℂ G : Set H.carrier))
    (h : ∀ ψ ∈ G, LateBound E δ ψ) :
    E.projection (energyBand δ) = 0 := by
  let P := E.projection (energyBand δ)
  let K := LinearMap.ker P.toLinearMap
  have hK : IsClosed (K : Set H.carrier) := isClosed_eq P.continuous continuous_const
  have hsub : Submodule.span ℂ G ≤ K :=
    Submodule.span_le.mpr (fun ψ hψ => individual_projection_zero_of_late E ψ (h ψ hψ))
  have hall : univ ⊆ (K : Set H.carrier) :=
    hd.closure_eq ▸ closure_minimal hsub hK
  ext ψ
  exact hall (mem_univ ψ)

/-- The Wightman domain is by definition the span of vacuum field words.
An observable-dependent prefactor and onset are allowed; the rate is common. -/
theorem zero_projection_of_word_late (W : WightmanTheory H L)
    (hw : W.fields.DomainAxioms) {δ : ℝ}
    (h : ∀ w : List (L.carrier × TestFunction),
      LateBound W.energyMomentum δ (W.fields.vector w).1) :
    W.energyMomentum.projection (energyBand δ) = 0 := by
  apply zero_projection_of_dense_span_late W.energyMomentum
    (G := range fun w => (W.fields.vector w).1)
  · rw [← hw.cyclicVacuum]
    exact hw.denseDomain
  · rintro ψ ⟨w, rfl⟩
    exact h w

theorem mass_gap_iff_dense_late_with_finite_band (W : WightmanTheory H L) :
    PositiveFiniteMassGap W ↔
    ∃ δ cutoff : ℝ, 0 < δ ∧ 0 < cutoff ∧
      (∃ D : Set H.carrier, Dense D ∧ ∀ ψ ∈ D, LateBound W.energyMomentum δ ψ) ∧
      W.energyMomentum.projection (energyBand cutoff) ≠ 0 := by
  constructor
  · rintro ⟨δ, cutoff, hδ, hc, hz, hn⟩
    have hb := (fixedRate_iff_zero_band W.energyMomentum δ).mpr hz
    refine ⟨δ, cutoff, hδ, hc, ⟨univ, dense_univ, ?_⟩, hn⟩
    intro ψ _
    exact ⟨(W.energyMomentum.diagonal ψ).real univ, (eventually_ge_atTop 0).mono (hb ψ)⟩
  · rintro ⟨δ, cutoff, hδ, hc, ⟨D, hD, hb⟩, hn⟩
    exact ⟨δ, cutoff, hδ, hc, zero_projection_of_dense_late W.energyMomentum hD hb, hn⟩

end YMR2Spectral
