import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @yizhizhangxiu
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory
open scoped InnerProductSpace

def H1 : Prop :=
  ∀ {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C),
    T.Reconstructed → T.OperatorProductExpansion → HasTranslationStressTensor T →
    (∀ q l, T.theory.poincare.onLabels (T.theory.poincare.pureTranslation q) l = l) →
    (∃ u : T.Field 0, ∀ f : TestFunction, T.theory.fields.field (T.toLabel 0 u) f =
        (∫ x : Spacetime, f x) • LinearMap.id)

def H2 : Prop :=
  ∀ {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) {order : ℕ → ℕ},
    T.Properties order → HasTranslationStressTensor T → HasCurvatureFieldContent T →
    (∀ (n : ℕ) (a : Fin n → T.Tag),
      (∃ f : Fin n → TestFunction, (∀ i, HasCompactSupport (f i : Spacetime → ℂ)) ∧
        T.theory.fields.vacuumExpectation (fun i => T.toLabel (a i).1 (a i).2) f ≠ 0) →
      ∃ (h : Fin n → ℝ) (b : ℝ), StrictMono h ∧ 0 < b ∧
        ContinuousOn (fun z : ℂ × Hierarchy.OPEPoints n =>
          T.continuation a (fun i => (time (z.2.ofLp i) : ℂ) + (h i : ℂ) * z.1)
            (Hierarchy.spatialPoints z.2))
          ({z : ℂ | 0 < z.im ∧ z.im < b} ×ˢ Set.univ)) →
    (∀ q l, T.theory.poincare.onLabels (T.theory.poincare.pureTranslation q) l = l) →
    (∃ u : T.Field 0, ∀ f : TestFunction, T.theory.fields.field (T.toLabel 0 u) f =
        (∫ x : Spacetime, f x) • LinearMap.id) →
    T.toLabel 4 T.centeredTrace ≠ 0

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro unit exclusion g C T order ht hw hc hs hf
  exact exclusion T ht hw hc hs hf (unit T ht.reconstruction ht.ope hw hf)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
