import DiracPVM
import SpectralRepair
import ExactR2SpectralSignatures

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set
noncomputable section
namespace YMR2Spectral

def oneEnergyPoint : Spacetime := EuclideanSpace.single timeAxis 1

theorem time_oneEnergyPoint : time oneEnergyPoint = 1 := by simp [time, oneEnergyPoint]

theorem time_origin : time (0 : Spacetime) = 0 := by rfl

def withPVM {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (p : Spacetime) : Hierarchy C :=
  { T with theory := { T.theory with energyMomentum := pointPVM T.H p } }

theorem no_cutoff_for_origin_model {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) :
    ¬ ∃ c : ℝ, 0 < c ∧ (withPVM T 0).theory.energyMomentum.projection
      (YMRepair.energyBand c) ≠ 0 := by
  rintro ⟨c, _, hc⟩
  apply hc
  exact pointPVM_projection_of_notMem T.H 0 (by simp [YMRepair.energyBand, time_origin])

theorem fixed_rate_one_model {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) :
    YMRepair.LaplaceBound (withPVM T oneEnergyPoint).theory.energyMomentum 1 := by
  apply (YMRepair.fixedRate_iff_zero_band _ 1).mpr
  exact pointPVM_projection_of_notMem T.H oneEnergyPoint (by simp [YMRepair.energyBand, time_oneEnergyPoint])

theorem fixed_rate_two_fails {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (hx : ∃ x : T.H.carrier, x ≠ 0) :
    ¬ YMRepair.LaplaceBound (withPVM T oneEnergyPoint).theory.energyMomentum 2 := by
  intro h
  have hz := (YMRepair.fixedRate_iff_zero_band _ 2).mp h
  have hm : oneEnergyPoint ∈ YMRepair.energyBand 2 := by
    change 0 < time oneEnergyPoint ∧ time oneEnergyPoint < 2
    rw [time_oneEnergyPoint]
    norm_num
  change (pointPVM T.H oneEnergyPoint).projection (YMRepair.energyBand 2) = 0 at hz
  rw [pointPVM_projection_of_mem T.H oneEnergyPoint hm] at hz
  obtain ⟨x, hx⟩ := hx
  exact hx (DFunLike.congr_fun hz x)

theorem reject_H1_from_inhabited_Hilbert {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (hx : ∃ x : T.H.carrier, x ≠ 0) : ¬ H1 := by
  intro h
  exact fixed_rate_two_fails T hx (h g C (withPVM T oneEnergyPoint) 2 (by norm_num))

theorem reject_H2_from_hierarchy {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) : ¬ H2 := by
  intro h
  exact no_cutoff_for_origin_model T (h g C (withPVM T 0))

/-- The literal assumptions contradict each other as soon as a raw
hierarchy is supplied. No continuum or Wightman axiom is needed. -/
theorem frozen_pair_incompatible {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (h₁ : H1) (h₂ : H2) : False :=
  YMRepair.original_spectral_inputs_incompatible T.theory (h₁ g C T) (h₂ g C T)

end YMR2Spectral
