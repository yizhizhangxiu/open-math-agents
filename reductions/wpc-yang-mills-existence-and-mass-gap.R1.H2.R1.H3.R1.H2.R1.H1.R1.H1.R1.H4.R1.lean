import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @yizhizhangxiu
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory
open scoped InnerProductSpace

def H1 : Prop :=
  ∀ {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C),
    T.Reconstructed →
    (∀ q l, T.theory.poincare.onLabels (T.theory.poincare.pureTranslation q) l = l) →
    (∀ (a : T.Tag) (x : Spacetime) (f : TestFunction),
      inner ℂ T.theory.fields.vacuum.1
        (T.theory.fields.field (T.toLabel a.1 a.2) f T.theory.fields.vacuum).1 =
      (∫ y : Spacetime, f y) * T.correlation (some T.selected)
        (Fin.cons a (Fin.elim0 : Fin 0 → T.Tag))
        (WithLp.toLp 2 (Fin.cons x (Fin.elim0 : Fin 0 → Spacetime))))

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
    T.toLabel 4 T.centeredTrace ≠ 0 →
    (∀ (a : T.Tag) (x : Spacetime) (f : TestFunction),
      inner ℂ T.theory.fields.vacuum.1
        (T.theory.fields.field (T.toLabel a.1 a.2) f T.theory.fields.vacuum).1 =
      (∫ y : Spacetime, f y) * T.correlation (some T.selected)
        (Fin.cons a (Fin.elim0 : Fin 0 → T.Tag))
        (WithLp.toLp 2 (Fin.cons x (Fin.elim0 : Fin 0 → Spacetime)))) →
    ∃ f₁ f₂ : TestFunction, T.theory.fields.vacuumExpectation
      ![T.toLabel 4 T.centeredTrace, T.toLabel 4 T.centeredTrace] ![f₁, f₂] ≠ 0

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro singleton comparison g C T order ht hw hc hs hf hn
  exact comparison T ht hw hc hs hf hn (singleton T ht.reconstruction hf)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
