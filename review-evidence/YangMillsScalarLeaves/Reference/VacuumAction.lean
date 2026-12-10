-- Adapted from the locally verified DiracPVM and RawHierarchy modules.
import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Function
open scoped InnerProductSpace
noncomputable section
namespace ArchiveVacuumAction

variable (H : HilbertSpace)

open Classical in
def pointPVM (p : Spacetime) : EnergyMomentumMeasure H where
  projection s := if p ∈ s then ContinuousLinearMap.id ℂ _ else 0
  empty := by simp
  univ := by simp
  intersection := by
    intro a b _ _
    by_cases ha : p ∈ a <;> by_cases hb : p ∈ b <;> simp [ha, hb]
  selfAdjoint := by
    intro a _
    by_cases ha : p ∈ a <;> simp [ha, ContinuousLinearMap.adjoint_id]
  countablyAdditive := by
    intro a _ hd x
    by_cases h : p ∈ ⋃ n, a n
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      simp only [if_pos h, ContinuousLinearMap.id_apply]
      let g : ℕ → H.carrier := fun j =>
        (if p ∈ a j then ContinuousLinearMap.id ℂ _ else 0) x
      have hg : HasSum g (g i) := hasSum_single i (fun j hji => by
        have hj : p ∉ a j := fun h' => Set.disjoint_left.mp (hd hji) h' hi
        simp [g, hj])
      simpa [g, hi] using hg
    · have hna (i : ℕ) : p ∉ a i := fun hi => h (Set.mem_iUnion.mpr ⟨i,hi⟩)
      simp [h, hna]
  diagonal x := ENNReal.ofReal (‖x‖ ^ 2) • Measure.dirac p
  finite x := by
    refine ⟨?_⟩
    simp [Measure.smul_apply]
  diagonalIdentity := by
    intro S hS x
    by_cases h : p ∈ S
    · rw [if_pos h, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K,
        Measure.real, Measure.smul_apply, Measure.dirac_apply' _ hS]
      simp [h]
    · rw [if_neg h, zero_apply, inner_zero_right,
        Measure.real, Measure.smul_apply, Measure.dirac_apply' _ hS]
      simp [h]

theorem pointPVM_projection_of_mem (p : Spacetime) {s : Set Spacetime}
    (h : p ∈ s) : (pointPVM H p).projection s = ContinuousLinearMap.id ℂ _ := by
  simp [pointPVM, h]

theorem pointPVM_projection_of_notMem (p : Spacetime) {s : Set Spacetime}
    (h : p ∉ s) : (pointPVM H p).projection s = 0 := by
  simp [pointPVM, h]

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

end ArchiveVacuumAction
end
