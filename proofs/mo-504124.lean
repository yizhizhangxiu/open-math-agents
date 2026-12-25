import OMAStatements.S_mo_504124
import Mathlib

open OMA.S_mo_504124
open CategoryTheory

namespace OMA504124

lemma pushout_llp {C : Type u} [Category.{v} C] {A B X U V : C}
    {i : A ⟶ B} {f : A ⟶ X} (sq : PushoutSq i f) {p : U ⟶ V} (hllp : HasLLP i p) :
    HasLLP sq.inl p := by
  intro u v huv
  have hcomm : (f ≫ u) ≫ p = i ≫ (sq.inr ≫ v) := by
    rw [Category.assoc, huv, ← Category.assoc, sq.comm, Category.assoc]
  obtain ⟨l, hl1, hl2⟩ := hllp (f ≫ u) (sq.inr ≫ v) hcomm
  obtain ⟨k, ⟨hk1, hk2⟩, _⟩ := sq.isUniv u l hl1.symm
  refine ⟨k, hk1, ?_⟩
  obtain ⟨k', _, huniq⟩ := sq.isUniv (u ≫ p) (sq.inr ≫ v) (by rwa [← Category.assoc])
  have h1 : sq.inl ≫ (k ≫ p) = u ≫ p ∧ sq.inr ≫ (k ≫ p) = sq.inr ≫ v :=
    ⟨by rw [← Category.assoc, hk1], by rw [← Category.assoc, hk2, hl2]⟩
  have h2 : sq.inl ≫ v = u ≫ p ∧ sq.inr ≫ v = sq.inr ≫ v := ⟨huv.symm, rfl⟩
  exact (huniq (k ≫ p) h1).trans (huniq v h2).symm

lemma retract_trick {C : Type u} [Category.{v} C] {A B E : C}
    {f : A ⟶ B} {i : A ⟶ E} {p : E ⟶ B} (hfac : i ≫ p = f) (hllp : HasLLP f p) :
    IsRetractOf f i := by
  have hcomm : i ≫ p = f ≫ 𝟙 B := by rw [hfac, Category.comp_id]
  obtain ⟨l, hl1, hl2⟩ := hllp i (𝟙 B) hcomm
  exact ⟨𝟙 A, 𝟙 A, l, p, Category.id_comp _, hl2, by rw [Category.id_comp, hl1], by rw [hfac, Category.id_comp]⟩

lemma cof_of_llp_afib {C : Type u} [Category.{v} C] (M : PointedModelCat C) {A B : C} (f : A ⟶ B)
    (h : ∀ {U V : C} (p : U ⟶ V), M.Fib p → M.W p → HasLLP f p) : M.Cof f := by
  obtain ⟨E, i, p, hi, hp, hw, hfac⟩ := M.fact_cof_afib f
  exact M.cof_retract (retract_trick hfac (h p hp hw)) hi

lemma acof_of_llp_fib {C : Type u} [Category.{v} C] (M : PointedModelCat C) {A B : C} (f : A ⟶ B)
    (h : ∀ {U V : C} (p : U ⟶ V), M.Fib p → HasLLP f p) : M.Cof f ∧ M.W f := by
  obtain ⟨E, i, p, hi, hwi, hp, hfac⟩ := M.fact_acof_fib f
  have hret := retract_trick hfac (h p hp)
  exact ⟨M.cof_retract hret hi, M.w_retract hret hwi⟩

lemma main_proof (C : Type u) [Category.{v} C] (M : PointedModelCat C) :
    (∀ (X Y : CofObj M) (e : X.1 ≅ Y.1), M.Cof e.hom ∧ M.W e.hom) ∧
    (∀ (X Y Z' : CofObj M) (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z'.1),
      (M.Cof f → M.Cof g → M.Cof (f ≫ g)) ∧
      (M.W f → M.W g → M.W (f ≫ g)) ∧
      (M.W f → M.W (f ≫ g) → M.W g) ∧
      (M.W g → M.W (f ≫ g) → M.W f)) ∧
    (∃ Zc : CofObj M, Zc.1 = M.Z ∧ ∀ X : CofObj M, (∃! f : Zc.1 ⟶ X.1, True) ∧ M.Cof (M.zTo X.1)) ∧
    (∀ (A B X : CofObj M) (i : A.1 ⟶ B.1) (f : A.1 ⟶ X.1), M.Cof i →
      ∃ (P : CofObj M) (sq : PushoutSq i f), sq.P = P.1 ∧ M.Cof sq.inl ∧ (M.W i → M.W sq.inl)) ∧
    (∀ (X Y : CofObj M) (f : X.1 ⟶ Y.1),
      ∃ (E : CofObj M) (i : X.1 ⟶ E.1) (p : E.1 ⟶ Y.1),
        M.Cof i ∧ M.W p ∧ M.Fib p ∧ i ≫ p = f) ∧
    (∀ (X Y : CofObj M),
      ∃ (S : CofObj M) (i₁ : X.1 ⟶ S.1) (i₂ : Y.1 ⟶ S.1),
        M.Cof i₁ ∧ M.Cof i₂ ∧
        ∀ (Q : CofObj M) (g₁ : X.1 ⟶ Q.1) (g₂ : Y.1 ⟶ Q.1),
          ∃! k : S.1 ⟶ Q.1, i₁ ≫ k = g₁ ∧ i₂ ≫ k = g₂) ∧
    (∀ (X : C),
      ∃ (QX : CofObj M) (q : QX.1 ⟶ X),
        M.Fib q ∧ M.W q ∧ ∀ (A : CofObj M) (f : A.1 ⟶ X), ∃ g : A.1 ⟶ QX.1, g ≫ q = f) := by
  have pushout_cof_stable : ∀ {A B X : C} {i : A ⟶ B} {f : A ⟶ X} (sq : PushoutSq i f),
      M.Cof i → M.Cof sq.inl := fun sq hi =>
    cof_of_llp_afib M sq.inl fun p hp hw => pushout_llp sq (M.llp_cof_afib hi hp hw)
  have pushout_acof_stable : ∀ {A B X : C} {i : A ⟶ B} {f : A ⟶ X} (sq : PushoutSq i f),
      M.Cof i → M.W i → M.Cof sq.inl ∧ M.W sq.inl := fun sq hi hwi =>
    acof_of_llp_fib M sq.inl fun p hp => pushout_llp sq (M.llp_acof_fib hi hwi hp)
  have hZ_cof : M.Cof (M.zTo M.Z) := by
    have heq : M.zTo M.Z = 𝟙 M.Z := (M.zTo_uniq (𝟙 M.Z)).symm
    rw [heq]
    exact M.cof_of_iso (Iso.refl M.Z)
  let Zc : CofObj M := ⟨M.Z, hZ_cof⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ e; exact ⟨M.cof_of_iso e, M.w_of_iso e⟩
  · intro _ _ _ _ _
    exact ⟨M.cof_comp, M.w_comp, M.w_cancel_left, M.w_cancel_right⟩
  · refine ⟨Zc, rfl, fun X => ⟨⟨M.zTo X.1, trivial, fun f _ => M.zTo_uniq f⟩, X.2⟩⟩
  · intro A B X i f hi
    let sq := M.pushout_cof i f hi
    have hinl_cof : M.Cof sq.inl := pushout_cof_stable sq hi
    have hP_cof : M.Cof (M.zTo sq.P) := by
      have heq : M.zTo sq.P = M.zTo X.1 ≫ sq.inl := (M.zTo_uniq (M.zTo X.1 ≫ sq.inl)).symm
      rw [heq]
      exact M.cof_comp X.2 hinl_cof
    exact ⟨⟨sq.P, hP_cof⟩, sq, rfl, hinl_cof, fun hw => (pushout_acof_stable sq hi hw).2⟩
  · intro X Y f
    obtain ⟨E, i, p, hi, hp, hw, hcomp⟩ := M.fact_cof_afib f
    have hE_cof : M.Cof (M.zTo E) := by
      have heq : M.zTo E = M.zTo X.1 ≫ i := (M.zTo_uniq (M.zTo X.1 ≫ i)).symm
      rw [heq]
      exact M.cof_comp X.2 hi
    exact ⟨⟨E, hE_cof⟩, i, p, hi, hw, hp, hcomp⟩
  · intro X Y
    let sq := M.pushout_cof (M.zTo Y.1) (M.zTo X.1) Y.2
    have hinl_cof : M.Cof sq.inl := pushout_cof_stable sq Y.2
    let hsq_swap : PushoutSq (M.zTo X.1) (M.zTo Y.1) :=
      { P := sq.P
        inl := sq.inr
        inr := sq.inl
        comm := sq.comm.symm
        isUniv := fun g h hc => by
          obtain ⟨k, ⟨hk1, hk2⟩, huniq⟩ := sq.isUniv h g hc.symm
          exact ⟨k, ⟨hk2, hk1⟩, fun k' ⟨hk'1, hk'2⟩ => huniq k' ⟨hk'2, hk'1⟩⟩ }
    have hinr_cof : M.Cof sq.inr := by
      have h := pushout_cof_stable hsq_swap X.2
      exact h
    have hS_cof : M.Cof (M.zTo sq.P) := by
      have heq : M.zTo sq.P = M.zTo X.1 ≫ sq.inl := (M.zTo_uniq (M.zTo X.1 ≫ sq.inl)).symm
      rw [heq]
      exact M.cof_comp X.2 hinl_cof
    refine ⟨⟨sq.P, hS_cof⟩, sq.inl, sq.inr, hinl_cof, hinr_cof, fun Q g₁ g₂ => ?_⟩
    have hc : M.zTo X.1 ≫ g₁ = M.zTo Y.1 ≫ g₂ :=
      (M.zTo_uniq (M.zTo X.1 ≫ g₁)).trans (M.zTo_uniq (M.zTo Y.1 ≫ g₂)).symm
    exact sq.isUniv g₁ g₂ hc
  · intro X
    obtain ⟨QX, i, q, hi, hq, hw, _⟩ := M.fact_cof_afib (M.zTo X)
    have hi' : M.Cof (M.zTo QX) := by rwa [M.zTo_uniq i] at hi
    refine ⟨⟨QX, hi'⟩, q, hq, hw, fun A f => ?_⟩
    have hc : M.zTo QX ≫ q = M.zTo A.1 ≫ f :=
      (M.zTo_uniq (M.zTo QX ≫ q)).trans (M.zTo_uniq (M.zTo A.1 ≫ f)).symm
    obtain ⟨g, _, hgp⟩ := M.llp_cof_afib A.2 hq hw (M.zTo QX) f hc
    exact ⟨g, hgp⟩

end OMA504124

theorem OMA.solution : type_of% @OMA.S_mo_504124.main :=
  OMA504124.main_proof
