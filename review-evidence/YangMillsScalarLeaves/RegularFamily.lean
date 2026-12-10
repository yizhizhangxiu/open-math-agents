import Reference.CompactGauge
import ReductionEquivalence

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter
open scoped Topology

namespace YangMillsReductionAudit

/-- The family in document 14: unit insertions, normalized Haar measure,
and logarithmic running with slope one. -/
noncomputable def unitFamily (g : GaugeGroup) : WilsonFamily g where
  period p := ⟨p+1, Nat.succ_pos _⟩
  denominator n := ⟨n+1, Nat.succ_pos _⟩
  periodStrict := fun _ _ h => Nat.add_lt_add_right h 1
  denominatorStrict := fun _ _ h => Nat.add_lt_add_right h 1
  beta n _ := Real.log ((n+1 : ℕ) : ℝ)
  haar := YMWilsonH1.trivialHaar g
  probability := YMWilsonH1.trivialHaar_Probability g
  invariantHaar := YMWilsonH1.trivialHaar_IsHaarMeasure g
  Token := Unit
  insertion _ _ _ _ _ := 1

theorem unitFamily_regular (g : GaugeGroup) : WilsonRegularity (unitFamily g) := by
  constructor
  · refine ⟨1, zero_lt_one, fun ε hε => ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    intro p
    have hlog : 0 < Real.log ((n+1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n+1))
    let q : ℝ := ((n+1 : ℕ) : ℝ)
    have hq : Real.log q ≠ 0 := hlog.ne'
    change |Real.log q / Real.log ((q⁻¹)⁻¹) - 1| < ε
    simpa only [inv_inv, div_self hq, sub_self, abs_zero] using hε
  · intros
    exact continuous_const
  · intros
    rfl
  · intro v
    exact ⟨∅, fun _ _ _ _ _ _ => rfl⟩

/-- Document 12, §2.1: reuse the given regular family's lattice and measure. -/
def scalarFamily {g : GaugeGroup} (C : WilsonFamily g) : WilsonFamily g := { C with
  Token := ℕ × ℂ
  insertion := fun _ _ v _ _ => v.2 }

theorem scalarFamily_regular {g : GaugeGroup} {C : WilsonFamily g} (hC : WilsonRegularity C) :
    WilsonRegularity (scalarFamily C) where
  running := hC.running
  continuous := fun _ _ _ _ => continuous_const
  invariant := fun _ _ _ _ _ _ => rfl
  localSupport := fun _ => ⟨∅, fun _ _ _ _ _ _ => rfl⟩

open MeasureTheory
open scoped Matrix.Norms.Frobenius

private theorem energy_continuous (g : GaugeGroup) (l : ℕ+) :
    Continuous (wilsonEnergy (g := g) (l := l)) := by
  have hp (x : Site l) (i j : Axis) :
      Continuous (fun U : Configuration g l => plaquette U x i j) := by
    unfold plaquette
    fun_prop
  unfold wilsonEnergy
  apply continuous_finsetSum
  intro p _
  have htr := (continuous_subtype_val.comp (continuous_subtype_val.comp
    (hp p.1 p.2.val.1 p.2.val.2))).matrix_trace
  exact continuous_const.sub ((Complex.continuous_re.comp htr).div_const _)

/-- Normalization in document 12, §2.3, for an arbitrary real coupling. -/
theorem wilsonLaw_probability (g : GaugeGroup) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    IsProbabilityMeasure (wilsonLaw g l β haar) := by
  let μ : Measure (Configuration g l) := Measure.pi fun _ => haar
  let d := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  have hd : Continuous d := Real.continuous_exp.comp (continuous_const.mul (energy_continuous g l))
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ))
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have : OpensMeasurableSpace (Configuration g l) :=
    inferInstanceAs (OpensMeasurableSpace ((Site l × Axis) → g.image))
  have hi : Integrable d μ := hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace d)
  have hZ : 0 < ∫ U, d U ∂μ := integral_exp_pos hi
  constructor
  change μ.withDensity (fun U => ENNReal.ofReal (d U / ∫ V, d V ∂μ)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (Filter.Eventually.of_forall (fun U => div_nonneg (Real.exp_pos _).le hZ.le)),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

theorem scalar_finiteMoment {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ) {n : ℕ}
    (v : Fin n → ℕ × ℂ) (x : Fin n → Site (C.period p * C.denominator N)) :
    (scalarFamily C).finiteMoment N p v x = ∏ i, (v i).2 := by
  have : IsProbabilityMeasure C.haar := C.probability
  have := wilsonLaw_probability g (C.period p * C.denominator N) (C.beta N p) C.haar
  change (∫ _ : Configuration g (C.period p * C.denominator N), (∏ i, (v i).2)
    ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) = _
  simp

theorem regularAll_proved : RegularAll := fun g _ _ => ⟨unitFamily g, unitFamily_regular g⟩

theorem old_iff_fullAll : Before ↔ FullAll := old_iff_full regularAll_proved

end YangMillsReductionAudit
