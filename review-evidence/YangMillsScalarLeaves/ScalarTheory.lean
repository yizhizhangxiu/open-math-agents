import Reference.VacuumAction
import ScalarReconstruction

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open ArchiveVacuumAction MeasureTheory Set Function
open scoped BigOperators InnerProductSpace ComplexConjugate

noncomputable section
namespace ArchiveScalar

abbrev H : HilbertSpace where
  carrier := ℂ
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance
private abbrev dom := (⊤ : Submodule ℂ ℂ)

def scalarFields : FieldSystem H scalarLabels where
  domain := ⊤
  vacuum := ⟨(1 : ℂ), Submodule.mem_top⟩
  field := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
    ((SchwartzMap.integralCLM ℂ (volume : Measure Spacetime)).toLinearMap.smulRight
      (LinearMap.id : dom →ₗ[ℂ] dom))

def fieldTheory : WightmanTheory H scalarLabels where
  fields := scalarFields
  adjointLabel :=
    { toFun := conj
      map_add' := map_add _
      map_smul' := fun a z => map_mul (starRingEnd ℂ) a z }
  translations := rawTranslation H
  energyMomentum := pointPVM H 0
  poincare := rawPoincare H scalarLabels
  translationCompatibility _ := rfl

theorem W0 : fieldTheory.W0 where
  spectralRepresentation := by
    intro x p
    change charFun (ENNReal.ofReal (‖x‖ ^ 2) • Measure.dirac (0 : Spacetime)) p = inner ℂ x x
    rw [charFun_apply, integral_smul_measure, integral_dirac, inner_zero_left, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, inner_self_eq_norm_sq_to_K]
    simp
  positiveEnergy := by
    apply pointPVM_projection_of_notMem H
    have hs : spatial (0 : Spacetime) = 0 := by ext i; rfl
    simp [forwardCone, show time (0 : Spacetime) = 0 from rfl, hs]
  uniqueVacuum := by
    intro x _
    change ∃ c : ℂ, c * 1 = (x : ℂ)
    exact ⟨x,mul_one _⟩

theorem W1 : fieldTheory.W1 where
  domain := by
    constructor
    · change ‖(1 : ℂ)‖ = 1
      simp
    · exact dense_univ
    · symm
      apply top_le_iff.mp
      intro x _
      let S := Submodule.span ℂ (range fun word => (scalarFields.vector word).1)
      have h1 : (1 : ℂ) ∈ S := Submodule.subset_span ⟨[], rfl⟩
      have hh := S.smul_mem (x : ℂ) h1
      change (x : ℂ) * 1 ∈ S at hh
      change x ∈ S
      simpa only [mul_one] using hh
    · intro a u
      change Continuous (fun t : TestFunction => (a : ℂ) * ((∫ x, t x) * (u.val : ℂ)))
      exact continuous_const.mul ((SchwartzMap.integralCLM ℂ (volume : Measure Spacetime)).continuous.mul
        continuous_const)
  adjoint := by
    intro a f u v
    change inner ℂ ((a : ℂ) * ((∫ x, f x) * (u.val : ℂ))) (v.val : ℂ) =
      inner ℂ (u.val : ℂ) (conj a * ((∫ x, conj (f x)) * v.val))
    rw [integral_conj]
    simp only [RCLike.inner_apply, map_mul]
    ring

private theorem integral_onTests (g : fieldTheory.poincare.Symmetry) (f : TestFunction) :
    (∫ x, fieldTheory.poincare.onTests g f x) = ∫ x, f x := by
  change PoincareCoordinates at g
  let e := ContinuousLinearEquiv.ofUnit g.1.val
  let m := e.toHomeomorph.toMeasurableEquiv
  have hp : MeasurePreserving m volume volume := by
    refine ⟨m.measurable, ?_⟩
    change Measure.map g.1.val.val.toLinearMap volume = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (g.1.prop.1.trans_ne one_ne_zero), g.1.prop.1]
    simp
  change (∫ x : Spacetime, f (m.symm (x - g.2))) = _
  rw [integral_sub_right_eq_self (fun x => f (m.symm x))]
  exact hp.symm.integral_comp' f

theorem W2 : fieldTheory.W2 where
  labelIdentity := fun _ => rfl
  labelComposition := fun _ _ _ => rfl
  domainInvariant := fun _ _ hx => hx
  vacuumInvariant := fun _ => rfl
  fieldCovariance := by
    intro g a f u
    change (a : ℂ) * ((∫ x, f x) * (u.val : ℂ)) =
      a * ((∫ x, fieldTheory.poincare.onTests g f x) * u.val)
    rw [integral_onTests]

theorem W3 : fieldTheory.W3 where
  locality := by
    intro a b f h _ u
    apply Subtype.ext
    change (a : ℂ) * ((∫ x, f x) * (b * ((∫ x, h x) * (u.val : ℂ)))) =
      b * ((∫ x, h x) * (a * ((∫ x, f x) * u.val)))
    ring

theorem theory_axioms : fieldTheory.Axioms := ⟨W0,W1,W2,W3⟩

private theorem normalized_test : ∃ f : TestFunction, (∫ x, f x) = 1 := by
  let b : ContDiffBump (0 : Spacetime) := ⟨1,2,by norm_num,by norm_num⟩
  let k := b.normed (volume : Measure Spacetime)
  have hc : HasCompactSupport (fun x => (k x : ℂ)) :=
    b.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff_normed), ?_⟩
  change (∫ x : Spacetime, (k x : ℂ)) = 1
  rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]

theorem faithful : fieldTheory.fields.Faithful := by
  intro a ha
  obtain ⟨f,hf⟩ := normalized_test
  refine ⟨f, fun he => ha ?_⟩
  have h := congrArg (fun (L : dom →ₗ[ℂ] dom) => (L ⟨1, Submodule.mem_top⟩).val) he
  change (a : ℂ) * ((∫ x, f x) * 1) = 0 at h
  simpa only [hf,mul_one] using h

theorem acts : ∃ (z : ℂ) (f : TestFunction), fieldTheory.fields.field z f ≠ 0 := by
  obtain ⟨f,h⟩ := faithful (1 : ℂ) one_ne_zero
  exact ⟨1,f,h⟩

private theorem word_value (w : List (ℂ × TestFunction)) :
    (scalarFields.vector w).val = (w.map (fun a => a.1 * ∫ x, a.2 x)).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change a.1 * ((∫ x, a.2 x) * (scalarFields.vector w).val) = _ 
    rw [ih, List.map_cons, List.prod_cons, mul_assoc]

theorem scalarExpectation : ScalarExpectation fieldTheory := by
  intro n v f
  change inner ℂ (1 : ℂ) (scalarFields.vector (List.ofFn fun i => ((v i).2, f i))).val = _
  rw [word_value]
  simp [RCLike.inner_apply, List.map_ofFn, List.prod_ofFn, Finset.prod_mul_distrib, Function.comp_def]

end ArchiveScalar
end
