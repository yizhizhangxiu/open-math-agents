import OMAStatements.S_mo_492711
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated

namespace OMA.P_mo_492711

private lemma zero_of_triangle_shift {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {A B C : D} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk a b c ∈ distTriang D) (L : D) (k : ℤ)
    (hA : ∀ g : L ⟶ A⟦k⟧, g = 0) (hC : ∀ g : L ⟶ C⟦k⟧, g = 0)
    (f : L ⟶ B⟦k⟧) : f = 0 := by
  let T := (Triangle.shiftFunctor D k).obj (Triangle.mk a b c)
  have hTk : T ∈ distTriang D := Triangle.shift_distinguished _ hT k
  have hfb : f ≫ T.mor₂ = 0 := hC (f ≫ T.mor₂)
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hTk f hfb
  have hg0 : g = 0 := hA g
  rw [hg, hg0, zero_comp]
  rfl

private lemma zero_of_tstruct {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (t : TStructure D) {X Y : D} (hX : t.le (-1) X) (hY : t.ge 1 Y)
    (k : ℤ) (hk : k ≤ 1) (f : X ⟶ Y⟦k⟧) : f = 0 := by
  have hX' : t.le 0 (X⟦(-1 : ℤ)⟧) := t.le_shift (-1) (-1) 0 (by omega) X hX
  have hYk : t.ge (1 - k) (Y⟦k⟧) := t.ge_shift 1 k (1 - k) (by omega) Y hY
  have hYk' : t.ge (2 - k) ((Y⟦k⟧)⟦(-1 : ℤ)⟧) :=
    t.ge_shift (1 - k) (-1) (2 - k) (by omega) (Y⟦k⟧) hYk
  have hY1 : t.ge 1 ((Y⟦k⟧)⟦(-1 : ℤ)⟧) :=
    t.ge_antitone (by omega : (1 : ℤ) ≤ 2 - k) _ hYk'
  have hzero : (shiftFunctor D (-1 : ℤ)).map f = 0 := t.zero' _ hX' hY1
  exact (shiftEquiv D (-1 : ℤ)).functor.map_injective (hzero.trans (Functor.map_zero _ _ _).symm)

private lemma devissage {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {m : ℕ} (L : D) (k : ℤ) (M : Fin (m + 1) → D) (Q : Fin m → D)
    (h0 : IsZero (M 0))
    (hT : ∀ r : Fin m, ∃ (a : M r.castSucc ⟶ M r.succ) (b : M r.succ ⟶ Q r)
      (c : Q r ⟶ (M r.castSucc)⟦(1 : ℤ)⟧), Triangle.mk a b c ∈ distTriang D)
    (hQ : ∀ (r : Fin m) (f : L ⟶ (Q r)⟦k⟧), f = 0) :
    ∀ (f : L ⟶ (M (Fin.last m))⟦k⟧), f = 0 := by
  have hind : ∀ (n : ℕ) (hn : n ≤ m) (f : L ⟶ (M ⟨n, Nat.lt_succ_of_le hn⟩)⟦k⟧), f = 0 := by
    intro n
    induction n with
    | zero =>
      intro _ f
      exact ((shiftFunctor D k).map_isZero h0).eq_of_tgt f 0
    | succ n ih =>
      intro hn f
      let r : Fin m := ⟨n, hn⟩
      obtain ⟨a, b, c, hTr⟩ := hT r
      exact zero_of_triangle_shift a b c hTr L k
        (fun g => ih (Nat.le_of_lt hn) g)
        (fun g => hQ r g) f
  exact hind m le_rfl

private lemma pzm_of_adj {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Preadditive C₁] [Preadditive C₂] [HasZeroObject C₁] [HasZeroObject C₂]
    {FL : C₁ ⥤ C₂} {FR : C₂ ⥤ C₁} (adj : FL ⊣ FR) : FR.PreservesZeroMorphisms := by
  have : FR.IsRightAdjoint := adj.isRightAdjoint
  exact ⟨fun X Y => by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C₂)
    have hz : IsZero (FR.obj Z) := FR.map_isZero hZ
    have hfac : (0 : X ⟶ Y) = (0 : X ⟶ Z) ≫ (0 : Z ⟶ Y) := by simp
    rw [hfac, FR.map_comp, hz.eq_of_tgt (FR.map (0 : X ⟶ Z)) 0, Limits.zero_comp]⟩

end OMA.P_mo_492711

theorem OMA.solution : type_of% @OMA.S_mo_492711.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D _ _ _ _ _ _ t X Y hX hY k hk f
    exact OMA.P_mo_492711.zero_of_tstruct t hX hY k hk f
  · intro D _ _ _ _ _ _ m L k M Q h0 hT hQ f
    exact OMA.P_mo_492711.devissage L k M Q h0 hT hQ f
  · intro D D_Z D_Y D_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      t_Y iStar iPush adjI _ iYStar iYPush adjIY _ jRStar jRPush adjJR _
      L M iShriekM eM iYShriekM a b c hTr hDisj hLE hGE f
    have : iPush.PreservesZeroMorphisms := OMA.P_mo_492711.pzm_of_adj adjI
    have : iYPush.PreservesZeroMorphisms := OMA.P_mo_492711.pzm_of_adj adjIY
    have : jRPush.PreservesZeroMorphisms := OMA.P_mo_492711.pzm_of_adj adjJR
    have hZ : ∀ g : iStar.obj L ⟶ iShriekM⟦(1 : ℤ)⟧, g = 0 :=
      OMA.P_mo_492711.zero_of_triangle_shift a b c hTr (iStar.obj L) 1
        (fun g => by
          let eShift := (iYPush.commShiftIso (1 : ℤ)).app iYShriekM
          let g' : iYStar.obj (iStar.obj L) ⟶ iYShriekM⟦(1 : ℤ)⟧ :=
            (adjIY.homEquiv _ _).symm (g ≫ eShift.inv)
          have hg' : g' = 0 :=
            OMA.P_mo_492711.zero_of_tstruct t_Y hLE hGE 1 le_rfl g'
          have hge : g ≫ eShift.inv = 0 := by
            rw [← (adjIY.homEquiv _ _).apply_symm_apply (g ≫ eShift.inv)]
            change (adjIY.homEquiv _ _) g' = 0
            rw [hg', Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
          have hg0 := congrArg (· ≫ eShift.hom) hge
          simpa using hg0)
        (fun g => by
          let eShift := (jRPush.commShiftIso (1 : ℤ)).app (jRStar.obj iShriekM)
          let g' : jRStar.obj (iStar.obj L) ⟶ (jRStar.obj iShriekM)⟦(1 : ℤ)⟧ :=
            (adjJR.homEquiv _ _).symm (g ≫ eShift.inv)
          have hg' : g' = 0 := hDisj.eq_of_src g' 0
          have hge : g ≫ eShift.inv = 0 := by
            rw [← (adjJR.homEquiv _ _).apply_symm_apply (g ≫ eShift.inv)]
            change (adjJR.homEquiv _ _) g' = 0
            rw [hg', Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
          have hg0 := congrArg (· ≫ eShift.hom) hge
          simpa using hg0)
    let eMShift : M⟦(1 : ℤ)⟧ ≅ iPush.obj (iShriekM⟦(1 : ℤ)⟧) :=
      (shiftFunctor D (1 : ℤ)).mapIso eM ≪≫ ((iPush.commShiftIso (1 : ℤ)).app iShriekM).symm
    let f' : iStar.obj L ⟶ iShriekM⟦(1 : ℤ)⟧ := (adjI.homEquiv _ _).symm (f ≫ eMShift.hom)
    have hf' : f' = 0 := hZ f'
    have hfe : f ≫ eMShift.hom = 0 := by
      rw [← (adjI.homEquiv _ _).apply_symm_apply (f ≫ eMShift.hom)]
      change (adjI.homEquiv _ _) f' = 0
      rw [hf', Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
    have hf0 := congrArg (· ≫ eMShift.inv) hfe
    simpa using hf0
