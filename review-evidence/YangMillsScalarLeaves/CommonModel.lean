import WilsonLimit
import ScalarTheory
import ModelConsequences

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open ArchiveScalar YangMillsReductionAudit

namespace ArchiveWilson

def scalarProject : ℕ × ℂ → Σ _ : ℕ, ℂ := fun v => ⟨v.1, v.2⟩

theorem scalarProject_surjective : Function.Surjective scalarProject :=
  fun ⟨d,z⟩ => ⟨(d,z),rfl⟩

noncomputable def model {g : GaugeGroup} (C : WilsonFamily g) : Hierarchy (scalarFamily C) :=
  scalarHierarchy fieldTheory scalarProject

theorem model_reconstructed {g : GaugeGroup} (C : WilsonFamily g) : (model C).Reconstructed :=
  scalar_reconstructed (C := scalarFamily C) fieldTheory scalarProject theory_axioms faithful
    acts scalarProject_surjective scalarExpectation

theorem model_ope {g : GaugeGroup} (C : WilsonFamily g) : (model C).OperatorProductExpansion :=
  unitChannel_expansion (C := scalarFamily C) fieldTheory scalarProject

theorem model_fails_trace {g : GaugeGroup} (C : WilsonFamily g) : ¬ (model C).TraceTest :=
  scalar_not_traceTest (C := scalarFamily C) fieldTheory scalarProject

theorem commonModel : ConstantModelExists := by
  rintro g ⟨C,hC⟩
  exact ⟨scalarFamily C, scalarFamily_regular hC, id, strictMono_id, model C,
    scalar_converges C, model_reconstructed C, model_ope C⟩

theorem leaf05 : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1.H1 :=
  (leaves_of_model commonModel).1

theorem leaf06 : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1.H2 :=
  (leaves_of_model commonModel).2.1

theorem leaf08 : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1.H2 :=
  (leaves_of_model commonModel).2.2

theorem first_three : First ∧ Second ∧ Third := prefix_of_model commonModel

theorem final_pillar_equivalent : Before ↔ Last := old_iff_last commonModel

theorem final_pillar_full : Last ↔ FullAll := last_iff_full commonModel regularAll_proved

end ArchiveWilson
