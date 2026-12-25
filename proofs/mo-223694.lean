import OMAStatements.S_mo_223694
import Mathlib

open OMA.S_mo_223694

namespace OMA223694

lemma exists_nonzero_weight {G : Type u} {n : ℕ} (p : RawJoin G n) :
    ∃ i : Fin (n + 1), p.1.1 i ≠ 0 := by
  by_contra h
  push_neg at h
  have hsum : ∑ i : Fin (n + 1), p.1.1 i = 0 := Finset.sum_eq_zero fun i _ => h i
  rw [p.1.2.2] at hsum
  exact one_ne_zero hsum

lemma action_props (G : Type u) [Group G] (n : ℕ) :
    (∀ x : MilnorJoin G n, joinAct 1 x = x) ∧
    (∀ a b : G, ∀ x : MilnorJoin G n, joinAct (a * b) x = joinAct a (joinAct b x)) ∧
    (∀ a : G, ∀ x : MilnorJoin G n, joinAct a x = x → a = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; induction x using Quotient.inductionOn with | h p =>
    apply Quotient.sound; exact ⟨rfl, fun i _ => one_mul (p.2 i)⟩
  · intro a b x; induction x using Quotient.inductionOn with | h p =>
    apply Quotient.sound; exact ⟨rfl, fun i _ => mul_assoc a b (p.2 i)⟩
  · intro a x hx; induction x using Quotient.inductionOn with | h p =>
    obtain ⟨_, hg⟩ := Quotient.exact hx
    obtain ⟨i, hi⟩ := exists_nonzero_weight p
    exact mul_right_cancel (b := p.2 i) (by simpa [one_mul] using hg i hi)

lemma incl_contract_props (G : Type u) [Group G] (n : ℕ) :
    Function.Injective (@joinIncl G _ n) ∧
    (∀ a : G, ∀ x : MilnorJoin G n, joinIncl (joinAct a x) = joinAct a (joinIncl x)) ∧
    (∀ x : MilnorJoin G n, joinContract ⟨0, le_rfl, zero_le_one⟩ x = joinIncl x) ∧
    (∀ x : MilnorJoin G n, joinContract ⟨1, zero_le_one, le_rfl⟩ x = basePt G n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    induction x using Quotient.inductionOn with | h p =>
    induction y using Quotient.inductionOn with | h q =>
    obtain ⟨ht, hg⟩ := Quotient.exact hxy
    apply Quotient.sound
    refine ⟨Subtype.ext (funext fun i => ?_), fun i hi => ?_⟩
    · have := congrFun (congrArg Subtype.val ht) i.castSucc
      simpa [Fin.snoc_castSucc] using this
    · have := hg i.castSucc (by simpa [Fin.snoc_castSucc] using hi)
      simpa [Fin.snoc_castSucc] using this
  · intro a x; induction x using Quotient.inductionOn with | h p =>
    apply Quotient.sound
    refine ⟨rfl, fun j hj => ?_⟩
    refine Fin.lastCases (fun hi => ?_) (fun i _ => ?_) j hj
    · dsimp only at hi; rw [Fin.snoc_last] at hi; exact absurd rfl hi
    · simp [Fin.snoc_castSucc]
  · intro x; induction x using Quotient.inductionOn with | h p =>
    apply Quotient.sound
    refine ⟨Subtype.ext (funext fun j => ?_), fun j _ => rfl⟩
    refine Fin.lastCases (by simp) (fun i => by simp [Fin.snoc_castSucc]) j
  · intro x; induction x using Quotient.inductionOn with | h p =>
    apply Quotient.sound
    refine ⟨Subtype.ext (funext fun j => ?_), fun j hj => ?_⟩
    · refine Fin.lastCases (by simp) (fun i => by simp [Fin.snoc_castSucc]) j
    · refine Fin.lastCases (by simp) (fun i hi => ?_) j hj
      dsimp only at hi; rw [Fin.snoc_castSucc] at hi; exact absurd (by simp) hi

lemma subgroup_props (G : Type u) [Group G] (H : Subgroup G) (n : ℕ) :
    Function.Injective (@mapSubgroup G _ H n) ∧
    (∀ (h : H) (x : MilnorJoin H n), mapSubgroup H (joinAct h x) = joinAct h.1 (mapSubgroup H x)) ∧
    (∀ x : MilnorJoin H n, joinIncl (mapSubgroup H x) = mapSubgroup H (joinIncl x)) ∧
    (∀ (a : G) (x y : MilnorJoin H n), joinAct a (mapSubgroup H x) = mapSubgroup H y → a ∈ H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    induction x using Quotient.inductionOn with | h p =>
    induction y using Quotient.inductionOn with | h q =>
    obtain ⟨ht, hg⟩ := Quotient.exact hxy
    apply Quotient.sound
    exact ⟨ht, fun i hi => Subtype.ext (hg i hi)⟩
  · intro h x; induction x using Quotient.inductionOn with | h p => rfl
  · intro x; induction x using Quotient.inductionOn with | h p =>
    apply Quotient.sound
    refine ⟨rfl, fun j _ => ?_⟩
    refine Fin.lastCases (by simp) (fun i => by simp [Fin.snoc_castSucc]) j
  · intro a x y hxy
    induction x using Quotient.inductionOn with | h p =>
    induction y using Quotient.inductionOn with | h q =>
    obtain ⟨_, hg⟩ := Quotient.exact hxy
    obtain ⟨i, hi⟩ := exists_nonzero_weight p
    have heq : a * (p.2 i).1 = (q.2 i).1 := hg i hi
    have ha : a = (q.2 i).1 * (p.2 i).1⁻¹ := by
      rw [← heq]; group
    rw [ha]
    exact H.mul_mem (q.2 i).2 (H.inv_mem (p.2 i).2)

lemma weight_props (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) (i : Fin (n + 1)) :
    (∀ x : MilnorJoin G n, 0 ≤ weight i x) ∧
    (∀ x : MilnorJoin G n, ∑ j : Fin (n + 1), weight j x = 1) ∧
    @Continuous (MilnorJoin G n) ℝ (instTopologicalSpaceQuotient (s := joinSetoid G n)) _ (weight i) := by
  refine ⟨fun x => by induction x using Quotient.inductionOn with | h p => exact p.1.2.1 i,
          fun x => by induction x using Quotient.inductionOn with | h p => exact p.1.2.2, ?_⟩
  letI : TopologicalSpace (MilnorJoin G n) := instTopologicalSpaceQuotient (s := joinSetoid G n)
  exact continuous_quot_lift _ ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))

end OMA223694

theorem OMA.solution : type_of% @OMA.S_mo_223694.main :=
  ⟨OMA223694.action_props, OMA223694.incl_contract_props, OMA223694.subgroup_props,
   OMA223694.weight_props⟩
