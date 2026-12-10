import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1

/-! Archive item 14. Equivalences for PR #209153 and the explicit constant-model premise. -/

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

namespace YangMillsReductionAudit

abbrev Before : Prop := OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.H2
abbrev First : Prop := OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.H1
abbrev Second : Prop := OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.H2
abbrev Third : Prop := OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.H3
abbrev Last : Prop := OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.H4
abbrev RegularAll : Prop := OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.H1

abbrev Regular (g : GaugeGroup) : Prop :=
  ∃ C : WilsonFamily g, WilsonRegularity C

abbrev OPEWitness (g : GaugeGroup) : Prop :=
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion

abbrev Full (g : GaugeGroup) : Prop :=
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order

abbrev FullAll : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple → Full g

-- This is the exact remaining construction lemma, proved on paper by the
-- scalar constant model. It is NOT supplied as an axiom or proved here.
abbrev ConstantModelExists : Prop :=
  ∀ g : GaugeGroup, Regular g → OPEWitness g

theorem old_implies_last : Before → Last := by
  intro h g hn hg hO
  rcases hO with ⟨C, hC, order, ho, T, hconv, hrec, hope⟩
  exact h g hn hg ⟨C, hC⟩

theorem last_implies_old (build : ConstantModelExists) : Last → Before := by
  intro h g hn hg hA
  exact h g hn hg (build g hA)

theorem old_iff_last (build : ConstantModelExists) : Before ↔ Last :=
  ⟨old_implies_last, last_implies_old build⟩

-- Even without the constant model, the original goal implies EACH pillar:
-- every antecedent entails Regular, and Full supplies every conclusion.
theorem old_implies_first (h : Before) : First := by
  intro g hn hg hA
  rcases h g hn hg hA with ⟨C, hC, order, ho, T, hp⟩
  exact ⟨C, hC, order, ho, T, hp.wilson⟩

theorem old_implies_second (h : Before) : Second := by
  intro g hn hg hW
  rcases hW with ⟨C, hC, order, ho, T, hconv⟩
  rcases h g hn hg ⟨C, hC⟩ with ⟨C', hC', order', ho', T', hp⟩
  exact ⟨C', hC', order', ho', T', hp.wilson, hp.reconstruction⟩

theorem old_implies_third (h : Before) : Third := by
  intro g hn hg hF
  rcases hF with ⟨C, hC, order, ho, T, hconv, hrec⟩
  rcases h g hn hg ⟨C, hC⟩ with ⟨C', hC', order', ho', T', hp⟩
  exact ⟨C', hC', order', ho', T', hp.wilson, hp.reconstruction, hp.ope⟩

theorem old_iff_all_four : Before ↔ (First ∧ Second ∧ Third ∧ Last) := by
  constructor
  · intro h
    exact ⟨old_implies_first h, old_implies_second h,
      old_implies_third h, old_implies_last h⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.main h1 h2 h3 h4

-- Alternative route using completed prefix proofs instead of a model lemma.
theorem old_iff_last_of_prefix (h1 : First) (h2 : Second) (h3 : Third) :
    Before ↔ Last := by
  exact ⟨old_implies_last, fun h4 =>
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.main h1 h2 h3 h4⟩

-- The same construction proves the first three pillars independently of Last.
theorem prefix_of_model (build : ConstantModelExists) : First ∧ Second ∧ Third := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hn hg hA
    rcases build g hA with ⟨C, hC, order, ho, T, hconv, hrec, hope⟩
    exact ⟨C, hC, order, ho, T, hconv⟩
  · intro g hn hg hW
    rcases hW with ⟨C, hC, order, ho, T, hconv⟩
    rcases build g ⟨C, hC⟩ with ⟨C', hC', order', ho', T', hc, hr, hop⟩
    exact ⟨C', hC', order', ho', T', hc, hr⟩
  · intro g hn hg hF
    rcases hF with ⟨C, hC, order, ho, T, hconv, hrec⟩
    exact build g ⟨C, hC⟩

theorem old_iff_full (hreg : RegularAll) : Before ↔ FullAll := by
  constructor
  · intro h g hn hg
    exact h g hn hg (hreg g hn hg)
  · intro h g hn hg hA
    exact h g hn hg

theorem last_iff_full (build : ConstantModelExists) (hreg : RegularAll) :
    Last ↔ FullAll :=
  (old_iff_last build).symm.trans (old_iff_full hreg)

#print axioms old_implies_last
#print axioms old_iff_all_four
#print axioms old_iff_last
#print axioms last_iff_full

end YangMillsReductionAudit
