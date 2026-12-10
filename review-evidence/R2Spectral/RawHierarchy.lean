import ZeroWilsonWitness
import WilsonObstruction
import LeafModels

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory
namespace YMR2Spectral

def lorentzOne : ProperLorentz := ⟨1, by simp⟩

def lorentzMul (g h : ProperLorentz) : ProperLorentz := by
  refine ⟨g.val * h.val, ?_, ?_, ?_⟩
  · change LinearMap.det (((g.val.val).comp h.val.val).toLinearMap) = 1
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, g.prop.1, h.prop.1, mul_one]
  · intro x
    change minkowskiSquare (g.val.val (h.val.val x)) = minkowskiSquare x
    rw [g.prop.2.1, h.prop.2.1]
  · intro x
    change g.val.val (h.val.val x) ∈ forwardCone ↔ x ∈ forwardCone
    exact (g.prop.2.2 _).trans (h.prop.2.2 _)

local instance : One PoincareCoordinates := ⟨(lorentzOne, 0)⟩
local instance : Mul PoincareCoordinates :=
  ⟨fun a b => (lorentzMul a.1 b.1, a.1.val.val b.2 + a.2)⟩

def rawPoincare (H : HilbertSpace) (L : FieldLabels) : PoincareAction H L where
  Symmetry := PoincareCoordinates
  onStates := fun _ => ContinuousLinearMap.id ℂ _
  onLabels := fun _ => LinearEquiv.refl ℂ _
  onTests := fun g f =>
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.ofUnit g.1.val⁻¹) f).compSubConstCLM ℂ g.2
  pureTranslation := fun x => (lorentzOne,x)
  identity := rfl
  composition := by intro g h; ext x; rfl
  unitary := by intro g x; rfl
  stronglyContinuous := by intro x; exact continuous_const
  coordinates := Homeomorph.refl _
  identityCoordinates := ⟨rfl, rfl⟩
  productCoordinates := fun _ _ => ⟨rfl, rfl⟩
  translationCoordinates := fun _ => ⟨rfl,rfl⟩
  pullback := fun _ _ _ => rfl
  translationZero := rfl
  translationAdd := by
    intro x y
    change (lorentzOne, x + y) = (lorentzMul lorentzOne lorentzOne, y + x)
    apply Prod.ext
    · apply Subtype.ext
      change (1 : (Spacetime →L[ℝ] Spacetime)ˣ) = 1 * 1
      simp
    · exact add_comm _ _

def rawTranslation (H : HilbertSpace) : TranslationAction H where
  operator := fun _ => ContinuousLinearMap.id ℂ _
  identity := rfl
  add := by intro x y; ext z; rfl
  unitary := by intro x z; rfl
  stronglyContinuous := by intro z; exact continuous_const

def rawHilbert : HilbertSpace where
  carrier := ℂ
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance

def rawLabels : FieldLabels where
  carrier := ℂ
  addCommGroup := inferInstance
  module := inferInstance

def rawFields : FieldSystem rawHilbert rawLabels where
  domain := ⊤
  vacuum := ⟨(1 : ℂ), Submodule.mem_top⟩
  field := 0

def rawTheory : WightmanTheory rawHilbert rawLabels where
  fields := rawFields
  adjointLabel := 0
  translations := rawTranslation rawHilbert
  energyMomentum := pointPVM rawHilbert 0
  poincare := rawPoincare rawHilbert rawLabels
  translationCompatibility := fun _ => rfl

/-- An actual inhabitant of the unqualified Hierarchy type quantified by
the original R2 leaves. It is not a continuum Wilson realization. -/
def bareHierarchy (g : GaugeGroup) : Hierarchy (YMWilsonH1.trivialWilsonFamily g) where
  H := rawHilbert
  labels := rawLabels
  theory := rawTheory
  Field := fun _ => ℂ
  fieldAdd := fun _ => inferInstance
  fieldSpace := fun _ => inferInstance
  fieldFinite := fun _ => inferInstance
  toLabel := fun _ => 0
  project := fun _ => ⟨0, 0⟩
  Character := Unit
  characterMetric := inferInstance
  characterCompact := inferInstance
  phaseMeasure := Measure.dirac ()
  selected := ()
  correlation := fun _ _ _ => 0
  continuation := fun _ _ _ => 0
  Channel := fun _ => Unit
  finiteChannels := fun _ => inferInstance
  actor := fun _ _ => 0
  coefficient := fun _ _ _ _ _ => 0
  centeredTrace := 0

/-- Unconditional refutation of the exact archived rate leaf. -/
theorem exact_H1_false : ¬ H1 := by
  apply reject_H1_from_inhabited_Hilbert (bareHierarchy YMRepair.trivialGauge)
  exact ⟨(1 : ℂ), (one_ne_zero : (1 : ℂ) ≠ 0)⟩

/-- Unconditional refutation of the exact archived window leaf. -/
theorem exact_H2_false : ¬ H2 :=
  reject_H2_from_hierarchy (bareHierarchy YMRepair.trivialGauge)

end YMR2Spectral

#print axioms YMR2Spectral.exact_H1_false
#print axioms YMR2Spectral.exact_H2_false
