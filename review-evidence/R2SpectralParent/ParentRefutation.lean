import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Exponential

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology BigOperators

noncomputable section

namespace YMZeroWitness

private def L1 : ProperLorentz :=
  ⟨1, by
    refine ⟨?_, ?_, ?_⟩
    · change LinearMap.det (LinearMap.id : Spacetime →ₗ[ℝ] Spacetime) = 1
      exact LinearMap.det_id
    · intro x
      rfl
    · intro x
      rfl⟩

private def Lmul (g h : ProperLorentz) : ProperLorentz :=
  ⟨g.1 * h.1, by
    refine ⟨?_, ?_, ?_⟩
    · change LinearMap.det (g.1.val.toLinearMap.comp h.1.val.toLinearMap) = 1
      rw [LinearMap.det_comp, g.2.1, h.2.1, mul_one]
    · intro x
      change minkowskiSquare (g.1.val (h.1.val x)) = _
      rw [g.2.2.1, h.2.2.1]
    · intro x
      change g.1.val (h.1.val x) ∈ forwardCone ↔ x ∈ forwardCone
      exact (g.2.2.2 _).trans (h.2.2.2 _)⟩

private theorem shift_growth (b : Spacetime) :
    (fun x : Spacetime => x - b).HasTemperateGrowth := by
  exact (ContinuousLinearMap.id ℝ Spacetime).hasTemperateGrowth.sub (by fun_prop)

private theorem shift_isometry (b : Spacetime) : Isometry (fun x : Spacetime => x - b) :=
  Isometry.of_dist_eq fun x y => dist_sub_right x y b

private def pullTest (s : PoincareCoordinates) (f : YangMills.TestFunction) :
    YangMills.TestFunction :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (shift_growth s.2) (shift_isometry s.2).antilipschitz
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquiv ℝ Spacetime s.1.val⁻¹) f)

private def Hzero : HilbertSpace where
  carrier := PUnit
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance

private def Lzero : FieldLabels where
  carrier := PUnit
  addCommGroup := inferInstance
  module := inferInstance

private instance : Subsingleton Hzero.carrier := by
  change Subsingleton PUnit
  infer_instance

private def translationsZero : TranslationAction Hzero where
  operator _ := 0
  identity := Subsingleton.elim _ _
  add _ _ := Subsingleton.elim _ _
  unitary _ x := congrArg norm (Subsingleton.elim _ x)
  stronglyContinuous _ := continuous_const

private def momentumZero : EnergyMomentumMeasure Hzero where
  projection _ := 0
  empty := rfl
  univ := Subsingleton.elim _ _
  intersection _ _ := Subsingleton.elim _ _
  selfAdjoint _ := Subsingleton.elim _ _
  countablyAdditive _ _ _ _ := by
    simp
  diagonal _ := 0
  finite _ := inferInstance
  diagonalIdentity _ _ := by simp

private def actionZero : PoincareAction Hzero Lzero where
  Symmetry := PoincareCoordinates
  one := ⟨(L1, 0)⟩
  mul := ⟨fun g h => (Lmul g.1 h.1, g.1.val.val h.2 + g.2)⟩
  topology := inferInstance
  onStates _ := 0
  onLabels _ := LinearEquiv.refl ℂ _
  onTests := pullTest
  pureTranslation x := (L1, x)
  identity := Subsingleton.elim _ _
  composition _ _ := Subsingleton.elim _ _
  unitary _ x := congrArg norm (Subsingleton.elim _ x)
  stronglyContinuous _ := continuous_const
  coordinates := Homeomorph.refl _
  identityCoordinates := ⟨rfl, rfl⟩
  productCoordinates _ _ := ⟨rfl, rfl⟩
  translationCoordinates _ := ⟨rfl, rfl⟩
  pullback _ _ _ := rfl
  translationZero := rfl
  translationAdd x y := by
    change (L1, x + y) = (Lmul L1 L1, L1.val.val y + x)
    have h : L1 = Lmul L1 L1 := Subtype.ext (by simp [L1, Lmul])
    exact Prod.ext h (by change x + y = y + x; exact add_comm _ _)

private def theoryZero : WightmanTheory Hzero Lzero where
  fields := ⟨⊤, 0, 0⟩
  adjointLabel := 0
  translations := translationsZero
  energyMomentum := momentumZero
  poincare := actionZero
  translationCompatibility _ := rfl

private def hierarchyZero {g : GaugeGroup} (C : WilsonFamily g) : Hierarchy C where
  H := Hzero
  labels := Lzero
  theory := theoryZero
  Field _ := ℂ
  fieldAdd _ := inferInstance
  fieldSpace _ := inferInstance
  fieldFinite _ := inferInstance
  toLabel _ := 0
  project _ := ⟨0, 0⟩
  Character := PUnit
  characterMetric := inferInstance
  characterSets := inferInstance
  characterBorel := inferInstance
  characterCompact := inferInstance
  phaseMeasure := 0
  selected := PUnit.unit
  correlation {_} _ _ _ := 1
  continuation {_} _ _ _ := 0
  Channel _ := Unit
  finiteChannels _ := inferInstance
  actor _ _ := 0
  coefficient {_} {_} _ _ _ _ _ := 0
  centeredTrace := 0

end YMZeroWitness
namespace YMZeroWitness

open Matrix
open scoped Matrix.Norms.L2Operator

private def trivialGauge : GaugeGroup where
  n := 0
  image := ⊥
  imageClosed := by
    simpa only [Subgroup.coe_bot] using
      (isClosed_singleton : IsClosed ({1} : Set (UnitaryRepresentation 0)))
  lieAlgebra := ⊥
  generates X := by
    constructor
    · intro h t
      have hx : X = 0 := (Submodule.mem_bot (R := ℝ)).mp h
      refine ⟨1, ?_⟩
      simp [hx]
    · intro h
      have hexp : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => 1 := by
        funext t
        obtain ⟨u, hu⟩ := h t
        have hu' : u.1 = 1 := Subgroup.mem_bot.mp u.2
        simpa [hu'] using hu.symm
      have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
        simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
      rw [hexp] at hd
      exact (Submodule.mem_bot (R := ℝ)).mpr (hd.unique (hasDerivAt_const 0 1))

private instance : Subsingleton trivialGauge.image where
  allEq a b := by
    apply Subtype.ext
    exact (Subgroup.mem_bot.mp a.2).trans (Subgroup.mem_bot.mp b.2).symm

private def gaugeSupport : TopologicalSpace.PositiveCompacts trivialGauge.image :=
  ⟨⟨univ, isCompact_univ⟩, by rw [interior_univ]; exact Set.univ_nonempty⟩

private def trivialFamily : WilsonFamily trivialGauge where
  period n := ⟨n + 1, Nat.zero_lt_succ n⟩
  denominator n := ⟨n + 1, Nat.zero_lt_succ n⟩
  periodStrict := fun _ _ h => Nat.succ_lt_succ h
  denominatorStrict := fun _ _ h => Nat.succ_lt_succ h
  beta _ _ := 0
  haar := Measure.haarMeasure gaugeSupport
  probability := ⟨Measure.haarMeasure_self (K₀ := gaugeSupport)⟩
  invariantHaar := by infer_instance
  Token := Unit
  insertion _ _ _ _ _ := 0

end YMZeroWitness

/-- The formal step quantifies over every raw hierarchy, including the
zero-Hilbert-space hierarchy whose positive-energy projections all vanish. -/
theorem OMA.disproof : ¬ (OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1.H1) := by
  intro h
  obtain ⟨_, m, _, hm⟩ :=
    h YMZeroWitness.trivialGauge YMZeroWitness.trivialFamily (YMZeroWitness.hierarchyZero _) 1 zero_lt_one
  exact hm rfl

#print axioms OMA.disproof
