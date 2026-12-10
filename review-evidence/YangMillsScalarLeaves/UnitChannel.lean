import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
import Mathlib

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology BigOperators Classical

namespace ArchiveScalar

abbrev scalarLabels : FieldLabels where
  carrier := ℂ
  addCommGroup := inferInstance
  module := inferInstance

/-- Scalar labels and correlations from document 12. The field theory is a parameter;
the OPE calculation itself does not use its axioms. -/
noncomputable def scalarHierarchy {g : GaugeGroup} {C : WilsonFamily g} {H : HilbertSpace}
    (theory : WightmanTheory H scalarLabels) (project : C.Token → Σ _ : ℕ, ℂ) : Hierarchy C where
  H := H
  labels := scalarLabels
  theory := theory
  Field _ := ℂ
  toLabel _ := LinearMap.id
  project := project
  Character := Unit
  phaseMeasure := Measure.dirac ()
  selected := ()
  correlation _ a _ := ∏ i, (a i).2
  continuation a _ _ := ∏ i, (a i).2
  Channel j := Fin (if j = 0 then 1 else 0)
  actor _ _ := 1
  coefficient a _ _ _ _ := ∏ i, (a i).2
  centeredTrace := 0

variable {g : GaugeGroup} {C : WilsonFamily g} {H : HilbertSpace}
    (theory : WightmanTheory H scalarLabels) (project : C.Token → Σ _ : ℕ, ℂ)

private noncomputable abbrev S := scalarHierarchy theory project

theorem grouped_scalar {I J : Type} [Fintype I] [Fintype J]
    (s : Option Unit) (a : I → Σ _ : ℕ, ℂ) (x : I → Spacetime)
    (b : J → Σ _ : ℕ, ℂ) (y : J → Spacetime) :
    (S theory project).grouped s a x b y = (∏ i, (a i).2) * ∏ j, (b j).2 := by
  classical
  let e := (Fintype.equivFin (I ⊕ J)).symm
  let f := fun i : I ⊕ J => (Sum.elim a b i).2
  change (∏ i, f (e i)) = _
  rw [Equiv.prod_comp e f, Fintype.prod_sum_type]
  rfl

theorem unitChannel_expansion : (S theory project).OperatorProductExpansion := by
  classical
  constructor
  · intro I inst a M η ε _ _ hε j i
    by_cases hj : j = 0
    · subst j
      have hw : 0 ≤ (S theory project).weight a := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have hn : ((0 : ℕ) : ℝ) - (S theory project).weight a - ε < 0 := by
        push_cast
        linarith
      filter_upwards [(tendsto_rpow_neg_nhdsGT_zero hn).eventually_ge_atTop (‖∏ k, (a k).2‖)] with r hr
      exact fun _ _ _ => hr
    · have hi := i.isLt
      change i.val < (if j = 0 then 1 else 0) at hi
      simp [hj] at hi
  · intro I J instI instJ a b M η c ε _ _ _ _ D
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ∈ Ioi (0 : ℝ))
    intro x o y _ _ s
    let q := ∏ i, (a i).2
    let v := ∏ j, (b j).2
    have hsum : (∑ j : Fin (D+1), ∑ i : (S theory project).Channel j.val,
        (S theory project).coefficient a j.val i x o *
          (S theory project).grouped s (fun _ : Unit => ⟨j.val,(S theory project).actor j.val i⟩)
            (fun _ => o) b y) = q*v := by
      rw [Finset.sum_eq_single (0 : Fin (D+1))]
      · change (∑ _ : Fin 1, q * (S theory project).grouped s
            (fun _ : Unit => ⟨0,(1 : ℂ)⟩) (fun _ => o) b y) = q * v
        rw [Fin.sum_univ_one]
        apply congrArg (q * ·)
        exact (grouped_scalar theory project s (fun _ : Unit => ⟨0, (1 : ℂ)⟩)
          (fun _ => o) b y).trans (by simp [v])
      · intro j _ hj
        apply Finset.sum_eq_zero
        intro i _
        have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
        have hi := i.isLt
        change i.val < (if j.val = 0 then 1 else 0) at hi
        simp [hj'] at hi
      · simp
    rw [hsum, grouped_scalar theory project s a x b y]
    change ‖q*v-q*v‖ ≤ _
    simpa only [sub_self,norm_zero] using (Real.rpow_nonneg hr.le ((D:ℝ)+1-(S theory project).weight a-ε))

/-- This model's two-point trace vanishes, so it cannot pass the positive-amplitude test. -/
theorem scalar_not_traceTest : ¬ (S theory project).TraceTest := by
  intro ht
  have hz (r : ℝ) : (S theory project).traceTwo r = 0 := by
    simp [Hierarchy.traceTwo,S,scalarHierarchy]
  have hlim := ht.shortDistance
  simp only [hz, smul_zero] at hlim
  have he := tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℂ))) hlim
  exact ht.amplitudePositive.ne' (Complex.ofReal_eq_zero.mp he.symm)

end ArchiveScalar
