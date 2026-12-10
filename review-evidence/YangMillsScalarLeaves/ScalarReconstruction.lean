import UnitChannel
import TensorIntegral

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Function
open scoped BigOperators Topology

namespace ArchiveScalar

variable {g : GaugeGroup} {C : WilsonFamily g} {H : HilbertSpace}
    (theory : WightmanTheory H scalarLabels) (project : C.Token → Σ _ : ℕ, ℂ)

private noncomputable abbrev S := scalarHierarchy theory project

/-- The explicit operator-side identity still required from the scalar field theory. -/
abbrev ScalarExpectation (theory : WightmanTheory H scalarLabels) : Prop :=
  ∀ {n : ℕ} (v : Fin n → Σ _ : ℕ, ℂ) (f : Fin n → TestFunction),
    theory.fields.vacuumExpectation (fun i => (v i).2) f =
      (∏ i, (v i).2) * ∏ i, ∫ x, f i x

theorem scalar_boundary (hE : ScalarExpectation theory) {n : ℕ} (v : Fin n → Σ _ : ℕ, ℂ)
    (height : Fin n → ℝ) (f : Fin n → TestFunction) :
    Tendsto (fun r => ∫ x : Points n, (S theory project).continuation v
      (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) * Hierarchy.tensorTest f x)
      (𝓝[>] 0) (𝓝 (theory.fields.vacuumExpectation (fun i => (v i).2) f)) := by
  change Tendsto (fun _ : ℝ => ∫ x : Points n, (∏ i, (v i).2) * Hierarchy.tensorTest f x) _ _
  rw [integral_const_mul, integral_tensorTest, hE v f]
  exact tendsto_const_nhds

/-- Assemble all 15 reconstruction fields for the scalar hierarchy, making the
remaining field-theory inputs explicit. -/
theorem scalar_reconstructed
    (hW : theory.Axioms) (hF : theory.fields.Faithful)
    (hActs : ∃ (z : ℂ) (f : TestFunction), theory.fields.field z f ≠ 0)
    (hp : Surjective project) (hE : ScalarExpectation theory) :
    (S theory project).Reconstructed where
  wightman := hW
  faithful := hF
  injective _ := fun _ _ h => h
  acts := by
    obtain ⟨z, f, hz⟩ := hActs
    exact ⟨⟨0, z⟩, f, hz⟩
  covers := fun z => ⟨⟨0, z⟩, rfl⟩
  represents := hp
  normalized := by change IsProbabilityMeasure (Measure.dirac ()); infer_instance
  fullSupport := by
    change (Measure.dirac ()).IsOpenPosMeasure
    constructor
    intro U _ hU
    have hu : U = Set.univ := Set.eq_univ_of_forall fun u =>
      hU.elim fun v hv => Subsingleton.elim v u ▸ hv
    simp [hu]
  permutation := by
    intro s n a x hx π
    exact Equiv.prod_comp π (fun i => (a i).2)
  smooth := by intros; exact contDiffOn_const
  characterContinuity := by intros; exact continuous_const
  mixture := by
    intro n a x _
    change (∫ _ : Unit, (∏ i, (a i).2) ∂Measure.dirac ()) = _
    rw [integral_dirac]
    rfl
  analytic := by intros; exact differentiableOn_const _
  root := by intros; rfl
  boundary := fun v height _ f => scalar_boundary theory project hE v height f

end ArchiveScalar
