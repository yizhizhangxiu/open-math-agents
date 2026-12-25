import OMAReductions.R_mo_106971_R1
import Mathlib.Analysis.Normed.Module.FiniteDimension

-- Credit: @bigdegenenergy
open OMA.S_mo_106971 OMA.R_mo_106971_R1
open Set
open scoped Classical Topology unitInterval

namespace OMA.P_mo_106971_R1_H3

noncomputable section

local instance : TopologicalSpace TOP := OMA.S_mo_106971.instTopologicalSpaceTOP

/-- The simplex identifications before imposing the coset relation. -/
def SimplexRelation (a b : Cells) : Prop :=
  ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
    a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
    b = ⟨k, u, stdSimplex.map f t⟩

theorem SimplexRelation.simplex {m k : ℕ}
    (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m) :
    SimplexRelation
      ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩
      ⟨k, u, stdSimplex.map f t⟩ :=
  ⟨m, k, f, u, t, rfl, rfl⟩

abbrev TopRealization := Quot SimplexRelation

def PLFamily {k : ℕ} (fam : Family k) : Prop :=
  LocallyPL (fun s v => fam s v) ∧ LocallyPL (fun s v => (fam s).symm v)

abbrev PLCells := Σ k : ℕ, Σ _ : {fam : Family k // PLFamily fam}, Delta k

def forgetPL (c : PLCells) : Cells := ⟨c.1, c.2.1.val, c.2.2⟩

def PLSimplexRelation (c d : PLCells) : Prop := SimplexRelation (forgetPL c) (forgetPL d)

abbrev PLRealization := Quot PLSimplexRelation

def includePL : C(PLRealization, TopRealization) where
  toFun := Quot.map forgetPL (fun _ _ h => h)
  continuous_toFun := by
    apply continuous_quot_map
    refine continuous_sigma fun k => continuous_sigma fun fam => ?_
    change Continuous fun t : Delta k => (⟨k, fam.val, t⟩ : Cells)
    exact continuous_sigmaMk.comp (continuous_sigmaMk (i := fam.val))

def project : C(TopRealization, Realization) where
  toFun := Quot.map id (by rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩; exact Gluing.simplex f u t)
  continuous_toFun := continuous_quot_map _ continuous_id

def identityFamily (k : ℕ) : Family k := ContinuousMap.const _ (Homeomorph.refl E)

theorem identityPL (k : ℕ) : LocallyPL (fun (_ : Delta k) (v : E) => v) := by
  intro z hz
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, 1, fun _ => Set.univ,
    fun _ => AffineMap.snd (k := ℝ), ?_, ?_, ?_⟩
  · intro i
    exact ⟨0, Fin.elim0, (Set.eq_univ_of_forall fun _ i => Fin.elim0 i).symm⟩
  · exact fun w hw => ⟨0, Set.mem_univ _⟩
  · intros
    rfl

def plBase : PLRealization :=
  Quot.mk _ ⟨0, ⟨identityFamily 0, ⟨identityPL 0, identityPL 0⟩⟩, stdSimplex.vertex (0 : Fin 1)⟩

abbrev topBase : TopRealization := includePL plBase

abbrev quotientBase : Realization := project topBase

abbrev Fiber := {x : TopRealization // project x = quotientBase}

private theorem pl_projects_to_base (x : PLRealization) :
    project (includePL x) = quotientBase := by
  induction x using Quot.ind with
  | _ c =>
    obtain ⟨k, ⟨fam, hfam⟩, t⟩ := c
    change Quot.mk Gluing ⟨k, fam, t⟩ = Quot.mk Gluing ⟨0, identityFamily 0, stdSimplex.vertex (0 : Fin 1)⟩
    have hcoset : Gluing ⟨k, fam, t⟩ ⟨k, identityFamily k, t⟩ :=
      Gluing.coset fam (identityFamily k) t hfam.2 hfam.1
    let f : Fin (k + 1) →o Fin 1 := OrderHom.const _ 0
    have hsimplex := Quot.sound (Gluing.simplex f (identityFamily 0) t)
    have heq : stdSimplex.map f t = stdSimplex.vertex (0 : Fin 1) := Subsingleton.elim _ _
    rw [heq] at hsimplex
    exact (Quot.sound hcoset).trans hsimplex

def includeFiber : C(PLRealization, Fiber) :=
  ⟨fun x => ⟨includePL x, pl_projects_to_base x⟩, includePL.continuous.subtype_mk _⟩

abbrev fiberBase : Fiber := includeFiber plBase

def fiberInclusion : C(Fiber, TopRealization) := ⟨Subtype.val, continuous_subtype_val⟩

theorem polyhedron_closed {k : ℕ} {P : Set (Ambient k)} (h : Polyhedron P) : IsClosed P := by
  obtain ⟨m, f, rfl⟩ := h
  simpa only [Set.ofPred_forall] using isClosed_iInter (fun i =>
    isClosed_le (f i).continuous_of_finiteDimensional (continuous_const (y := (0 : ℝ))))

theorem polyhedron_preimage {k m : ℕ} {P : Set (Ambient k)}
    (h : Polyhedron P) (g : Ambient m →ᵃ[ℝ] Ambient k) : Polyhedron (g ⁻¹' P) := by
  obtain ⟨d, f, rfl⟩ := h
  exact ⟨d, fun i => (f i).comp g, rfl⟩

theorem polyhedron_inter {k : ℕ} {P Q : Set (Ambient k)}
    (hP : Polyhedron P) (hQ : Polyhedron Q) : Polyhedron (P ∩ Q) := by
  obtain ⟨m, f, rfl⟩ := hP
  obtain ⟨n, g, rfl⟩ := hQ
  refine ⟨m + n, fun i => Sum.elim f g (finSumFinEquiv.symm i), ?_⟩
  ext z
  constructor
  · rintro ⟨hf, hg⟩ i
    rcases eq : finSumFinEquiv.symm i with j | j
    · simpa only [eq, Sum.elim_inl] using hf j
    · simpa only [eq, Sum.elim_inr] using hg j
  · intro h
    exact ⟨fun i => by simpa using h (finSumFinEquiv (.inl i)),
      fun j => by simpa using h (finSumFinEquiv (.inr j))⟩

def restrictFamily {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (fam : Family k) : Family m :=
  ⟨fun t => fam (stdSimplex.map φ t), fam.continuous.comp (stdSimplex.continuous_map φ)⟩

theorem restrictFamily_comp {m k l : ℕ} (φ : Fin (m + 1) →o Fin (k + 1))
    (ψ : Fin (k + 1) →o Fin (l + 1)) (fam : Family l) :
    restrictFamily φ (restrictFamily ψ fam) = restrictFamily (ψ.comp φ) fam :=
  ContinuousMap.ext fun t => congrArg fam (stdSimplex.map_comp_apply φ ψ t)

theorem locallyPL_restrict {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1))
    {f : Delta k → E → E} (hf : LocallyPL f) : LocallyPL fun t v => f (stdSimplex.map φ t) v := by
  let A : Ambient m →ᵃ[ℝ] Ambient k :=
    (FunOnFinite.linearMap ℝ ℝ (φ : Fin (m + 1) → Fin (k + 1))).toAffineMap.prodMap
      (AffineMap.id ℝ E)
  intro z hz
  have hz' : A z ∈ Domain k := (stdSimplex.map φ ⟨z.1, hz⟩).property
  obtain ⟨U, hU, hAz, d, P, fP, hP, cover, eq⟩ := hf (A z) hz'
  refine ⟨A ⁻¹' U, hU.preimage A.continuous_of_finiteDimensional, hAz,
    d, fun i => A ⁻¹' P i, fun i => (fP i).comp A, fun i => polyhedron_preimage (hP i) A, ?_, ?_⟩
  · rintro w ⟨hw, hw'⟩
    exact cover (A w) ⟨hw, (stdSimplex.map φ ⟨w.1, hw'⟩).property⟩
  · intro i t v h
    exact eq i (stdSimplex.map φ t) v h

theorem plFamily_restrict {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1))
    {fam : Family k} (h : PLFamily fam) : PLFamily (restrictFamily φ fam) :=
  ⟨locallyPL_restrict φ h.1, locallyPL_restrict φ h.2⟩

theorem plFamily_of_surj_restrict {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1))
    (hφ : Function.Surjective φ) {fam : Family k} (h : PLFamily (restrictFamily φ fam)) :
    PLFamily fam := by
  choose lift hlift using hφ
  let sec : Fin (k + 1) →o Fin (m + 1) := ⟨lift, by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · rfl
    · by_contra! hab
      have hh := φ.monotone hab.le
      rw [hlift, hlift] at hh
      exact (not_le_of_gt hij) hh⟩
  have eq : restrictFamily sec (restrictFamily φ fam) = fam := by
    rw [restrictFamily_comp]
    apply ContinuousMap.ext
    intro t
    change fam (stdSimplex.map (φ.comp sec) t) = fam t
    have he : (φ.comp sec : Fin (k + 1) → Fin (k + 1)) = id := funext hlift
    rw [he, stdSimplex.map_id_apply]
  rw [← eq]
  exact plFamily_restrict sec h

theorem locallyPL_compose {k : ℕ} {f g : Delta k → E → E}
    (hf : LocallyPL f) (hg : LocallyPL g) : LocallyPL fun t v => f t (g t v) := by
  classical
  intro z hz
  let s : Delta k := ⟨z.1, hz⟩
  obtain ⟨U, hU, hzU, m, P, A, hP, coverP, eqP⟩ := hg z hz
  obtain ⟨V, hV, hzV, n, Q, B, hQ, coverQ, eqQ⟩ := hf (z.1, g s z.2) hz
  let F : Fin m → Ambient k →ᵃ[ℝ] Ambient k := fun i => (AffineMap.fst (k := ℝ)).prod (A i)
  let W : Set (Ambient k) := U ∩ ⋂ i, ((P i)ᶜ ∪ F i ⁻¹' V)
  have hW : IsOpen W := hU.inter <| isOpen_iInter_of_finite fun i =>
    (polyhedron_closed (hP i)).isOpen_compl.union (hV.preimage (F i).continuous_of_finiteDimensional)
  have hzW : z ∈ W := by
    refine ⟨hzU, Set.mem_iInter.2 fun i => ?_⟩
    by_cases hi : z ∈ P i
    · refine Or.inr ?_
      have eq := eqP i s z.2 ⟨hzU, hi⟩
      change (z.1, A i z) ∈ V
      rwa [← eq]
    · exact Or.inl hi
  let e := Fintype.equivFin (Fin m × Fin n)
  refine ⟨W, hW, hzW, Fintype.card (Fin m × Fin n),
    fun l => P (e.symm l).1 ∩ F (e.symm l).1 ⁻¹' Q (e.symm l).2,
    fun l => (B (e.symm l).2).comp (F (e.symm l).1),
    fun l => polyhedron_inter (hP _) (polyhedron_preimage (hQ _) (F _)), ?_, ?_⟩
  · rintro w ⟨hw, hwD⟩
    obtain ⟨i, hi⟩ := coverP w ⟨hw.1, hwD⟩
    have hFi := (Set.mem_iInter.mp hw.2 i).resolve_left (fun hc => hc hi)
    obtain ⟨j, hj⟩ := coverQ (F i w) ⟨hFi, hwD⟩
    refine ⟨e (i,j), ?_⟩
    simpa only [Equiv.symm_apply_apply, Set.mem_inter_iff, Set.mem_preimage] using And.intro hi hj
  · intro l t v hl
    let i := (e.symm l).1
    let j := (e.symm l).2
    have hg' := eqP i t v ⟨hl.1.1, hl.2.1⟩
    have hFv := (Set.mem_iInter.mp hl.1.2 i).resolve_left (fun hc => hc hl.2.1)
    change (t.val, A i (t.val,v)) ∈ V at hFv
    have hQv : (t.val, A i (t.val,v)) ∈ Q j := hl.2.2
    change f t (g t v) = B j (t.val, A i (t.val,v))
    rw [hg']
    exact eqQ j t _ ⟨hFv, hQv⟩

theorem plFamily_of_coset {k : ℕ} {a b : Family k}
    (h : LocallyPL (fun s v => (a s).symm (b s v)))
    (h' : LocallyPL (fun s v => (b s).symm (a s v))) :
    PLFamily a ↔ PLFamily b := by
  constructor
  · intro ha
    constructor
    · simpa only [Homeomorph.apply_symm_apply] using locallyPL_compose ha.1 h
    · simpa only [Homeomorph.apply_symm_apply] using locallyPL_compose h' ha.2
  · intro hb
    constructor
    · simpa only [Homeomorph.apply_symm_apply] using locallyPL_compose hb.1 h'
    · simpa only [Homeomorph.apply_symm_apply] using locallyPL_compose h hb.2


abbrev Face (k : ℕ) := {s : Finset (Fin (k + 1)) // s.Nonempty}

def Face.dim {k : ℕ} (f : Face k) : ℕ := f.val.card - 1

theorem Face.card_eq {k : ℕ} (f : Face k) : f.val.card = f.dim + 1 := by
  have := Finset.card_pos.mpr f.property
  unfold dim
  omega

def Face.embed {k : ℕ} (f : Face k) : Fin (f.dim + 1) ↪o Fin (k + 1) :=
  f.val.orderEmbOfFin f.card_eq

def Face.op {k : ℕ} (f : Face k) : Fin (f.dim + 1) →o Fin (k + 1) :=
  ⟨f.embed, f.embed.monotone⟩

@[simp] theorem Face.embed_mem {k : ℕ} (f : Face k) (i : Fin (f.dim + 1)) :
    f.op i ∈ f.val := Finset.orderEmbOfFin_mem f.val f.card_eq i

theorem Face.range_op {k : ℕ} (f : Face k) : Set.range f.op = f.val :=
  Finset.range_orderEmbOfFin f.val f.card_eq

def supportFace {k : ℕ} (t : Delta k) : Face k := by
  refine ⟨Finset.univ.filter (fun i => 0 < t i), ?_⟩
  by_contra hn
  have hzero i : t i = 0 := by
    have hnot : ¬ 0 < t i := fun hi => hn ⟨i, by simp [hi]⟩
    exact le_antisymm (le_of_not_gt hnot) (t.property.1 i)
  have hs := t.property.2
  change (∑ i, t i) = 1 at hs
  simp [hzero] at hs

@[simp] theorem mem_supportFace {k : ℕ} (t : Delta k) (i : Fin (k + 1)) :
    i ∈ (supportFace t).val ↔ 0 < t i := by
  change i ∈ Finset.univ.filter (fun j => 0 < t j) ↔ 0 < t i
  simp

def supportPoint {k : ℕ} (t : Delta k) : Delta (supportFace t).dim := by
  let f := supportFace t
  refine ⟨fun i => t (f.op i), (fun i => t.property.1 _), ?_⟩
  have eq : Finset.univ.map f.embed.toEmbedding = f.val :=
    Finset.map_orderEmbOfFin_univ _ _
  change Finset.sum Finset.univ (fun i => t (f.embed i)) = 1
  have sumEq : ∑ i, t (f.embed i) = ∑ i ∈ f.val, t i := by
    rw [← eq, Finset.sum_map]
    rfl
  rw [sumEq, ← t.property.2]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    le_antisymm (le_of_not_gt ((mem_supportFace t i).not.mp hi)) (t.property.1 i)

theorem map_apply_injective {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1))
    (hφ : Function.Injective φ) (t : Delta m) (i : Fin (m + 1)) :
    stdSimplex.map φ t (φ i) = t i := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_single i (fun j hmem hne => ?_) (by simp)
  exact False.elim (hne (hφ (Finset.mem_filter.mp hmem).2))

theorem map_supportPoint {k : ℕ} (t : Delta k) :
    stdSimplex.map (supportFace t).op (supportPoint t) = t := by
  apply Subtype.ext
  funext i
  let f := supportFace t
  by_cases hi : i ∈ f.val
  · obtain ⟨j, rfl⟩ : i ∈ Set.range f.op := f.range_op.symm ▸ hi
    exact map_apply_injective f.op f.embed.injective (supportPoint t) j
  · have hz : t i = 0 := le_antisymm (le_of_not_gt ((mem_supportFace t i).not.mp hi)) (t.property.1 i)
    have hn : ∀ j, f.op j ≠ i := fun j hj => hi (hj ▸ f.embed_mem j)
    change stdSimplex.map f.op (supportPoint t) i = t i
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, hz]
    exact Finset.sum_eq_zero (fun j hj => False.elim (hn j (Finset.mem_filter.mp hj).2))

theorem support_map_iff {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (t : Delta m)
    (j : Fin (k + 1)) :
    0 < stdSimplex.map φ t j ↔ ∃ i, 0 < t i ∧ φ i = j := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => show 0 ≤ t i from t.property.1 i)]
  simp [and_comm]

def faceMap {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (t : Delta m) :
    Fin ((supportFace t).dim + 1) →o Fin ((supportFace (stdSimplex.map φ t)).dim + 1) := by
  let a := (supportFace t).val.orderIsoOfFin (supportFace t).card_eq
  let b := (supportFace (stdSimplex.map φ t)).val.orderIsoOfFin (supportFace (stdSimplex.map φ t)).card_eq
  let v (i : Fin ((supportFace t).dim + 1)) : (supportFace (stdSimplex.map φ t)).val :=
    ⟨φ (a i), (mem_supportFace _ _).2 ((support_map_iff φ t _).2
      ⟨a i, (mem_supportFace t _).1 (a i).property, rfl⟩)⟩
  exact ⟨fun i => b.symm (v i), fun _ _ hij => b.symm.monotone (φ.monotone (a.monotone hij))⟩

theorem faceMap_comp {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (t : Delta m) :
    (supportFace (stdSimplex.map φ t)).op.comp (faceMap φ t) = φ.comp (supportFace t).op := by
  apply OrderHom.ext
  funext i
  change (((supportFace (stdSimplex.map φ t)).val.orderIsoOfFin
    (supportFace (stdSimplex.map φ t)).card_eq) _) = (φ ((supportFace t).op i))
  exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)

theorem faceMap_surj {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (t : Delta m) :
    Function.Surjective (faceMap φ t) := by
  intro j
  let f := supportFace t
  let g := supportFace (stdSimplex.map φ t)
  obtain ⟨i, hi, he⟩ := (support_map_iff φ t (g.op j)).1
    ((mem_supportFace _ _).1 (g.embed_mem j))
  obtain ⟨l, hl⟩ : i ∈ Set.range f.op := f.range_op.symm ▸ (mem_supportFace t i).2 hi
  refine ⟨l, g.embed.injective ?_⟩
  have h := congrFun (congrArg DFunLike.coe (faceMap_comp φ t)) l
  change g.op (faceMap φ t l) = φ (f.op l) at h
  exact h.trans ((congrArg φ hl).trans he)

theorem map_supportPoint_faceMap {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (t : Delta m) :
    stdSimplex.map (faceMap φ t) (supportPoint t) = supportPoint (stdSimplex.map φ t) := by
  let g := supportFace (stdSimplex.map φ t)
  apply Subtype.ext
  funext j
  have h1 := map_apply_injective g.op g.embed.injective
    (stdSimplex.map (faceMap φ t) (supportPoint t)) j
  have h2 := map_apply_injective g.op g.embed.injective (supportPoint (stdSimplex.map φ t)) j
  change stdSimplex.map (faceMap φ t) (supportPoint t) j =
    supportPoint (stdSimplex.map φ t) j
  apply h1.symm.trans
  apply Eq.trans _ h2
  rw [stdSimplex.map_comp_apply (faceMap φ t) g.op, map_supportPoint]
  have hf : g.op ∘ faceMap φ t = φ ∘ (supportFace t).op :=
    congrArg DFunLike.coe (faceMap_comp φ t)
  rw [hf, ← stdSimplex.map_comp_apply, map_supportPoint]

def normalize (c : Cells) : Cells :=
  ⟨(supportFace c.2.2).dim, restrictFamily (supportFace c.2.2).op c.2.1, supportPoint c.2.2⟩

theorem normalize_rel (c : Cells) : SimplexRelation (normalize c) c := by
  obtain ⟨k, fam, t⟩ := c
  have h := SimplexRelation.simplex (supportFace t).op fam (supportPoint t)
  rw [map_supportPoint] at h
  exact h

theorem normalize_simplex {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1))
    (fam : Family k) (t : Delta m) :
    SimplexRelation (normalize ⟨m, restrictFamily φ fam, t⟩)
      (normalize ⟨k, fam, stdSimplex.map φ t⟩) := by
  let f := supportFace t
  let g := supportFace (stdSimplex.map φ t)
  change SimplexRelation ⟨f.dim, restrictFamily f.op (restrictFamily φ fam), supportPoint t⟩
    ⟨g.dim, restrictFamily g.op fam, supportPoint (stdSimplex.map φ t)⟩
  have h := SimplexRelation.simplex (faceMap φ t) (restrictFamily g.op fam) (supportPoint t)
  change SimplexRelation ⟨f.dim, restrictFamily (faceMap φ t) (restrictFamily g.op fam), _⟩ _ at h
  rw [restrictFamily_comp, faceMap_comp, map_supportPoint_faceMap] at h
  rwa [restrictFamily_comp]

def PLAtPoint (c : Cells) : Prop := PLFamily (normalize c).2.1

theorem plAt_simplex {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1))
    (fam : Family k) (t : Delta m) :
    PLAtPoint ⟨m, restrictFamily φ fam, t⟩ ↔ PLAtPoint ⟨k, fam, stdSimplex.map φ t⟩ := by
  change PLFamily (restrictFamily (supportFace t).op (restrictFamily φ fam)) ↔
    PLFamily (restrictFamily (supportFace (stdSimplex.map φ t)).op fam)
  rw [restrictFamily_comp, ← faceMap_comp, ← restrictFamily_comp]
  exact ⟨plFamily_of_surj_restrict _ (faceMap_surj φ t), plFamily_restrict _⟩

theorem plAt_gluing {a b : Cells} (h : Gluing a b) : PLAtPoint a ↔ PLAtPoint b := by
  cases h with
  | coset a b t h h' =>
    exact plFamily_of_coset (locallyPL_restrict (supportFace t).op h)
      (locallyPL_restrict (supportFace t).op h')
  | simplex φ fam t => exact plAt_simplex φ fam t

def quotientPLAt : Realization → Prop :=
  Quot.lift PLAtPoint (fun _ _ h => propext (plAt_gluing h))

def liftPLCell (c : Cells) (hp : PLFamily c.2.1) : PLCells := ⟨c.1, ⟨c.2.1, hp⟩, c.2.2⟩

def normalizeInPL (c : Cells) (hp : PLAtPoint c) : PLRealization :=
  Quot.mk _ (liftPLCell (normalize c) hp)

def plChoice (c : Cells) : Option PLRealization :=
  if hp : PLAtPoint c then some (normalizeInPL c hp) else none

theorem plChoice_eq {a b : Cells} (h : SimplexRelation a b) :
    plChoice a = plChoice b := by
  obtain ⟨m, k, φ, fam, t, rfl, rfl⟩ := h
  let a : Cells := ⟨_, restrictFamily φ fam, t⟩
  let b : Cells := ⟨_, fam, stdSimplex.map φ t⟩
  change plChoice a = plChoice b
  have hiff : PLAtPoint a ↔ PLAtPoint b := plAt_simplex φ fam t
  by_cases ha : PLAtPoint a
  · have hb := hiff.mp ha
    simp only [plChoice, dif_pos ha, dif_pos hb, Option.some.injEq]
    exact Quot.sound (normalize_simplex φ fam t)
  · simp only [plChoice, dif_neg ha, dif_neg (fun hb => ha (hiff.mpr hb))]

def normalizePL : TopRealization → Option PLRealization :=
  Quot.lift plChoice (fun _ _ h => plChoice_eq h)

theorem normalizePL_include (x : PLRealization) : normalizePL (includePL x) = some x := by
  induction x using Quot.ind with
  | _ c =>
    obtain ⟨k, ⟨fam, hf⟩, t⟩ := c
    let a : Cells := ⟨k, fam, t⟩
    change plChoice a = _
    have ha : PLAtPoint a := plFamily_restrict (supportFace t).op hf
    rw [plChoice, dif_pos ha]
    exact congrArg some (Quot.sound (normalize_rel a))

theorem injective_includePL : Function.Injective includePL := by
  intro x y h
  exact Option.some.inj ((normalizePL_include x).symm.trans
    ((congrArg normalizePL h).trans (normalizePL_include y)))

theorem plAt_fiber (c : Cells) (h : project (Quot.mk _ c) = quotientBase) :
    PLAtPoint c := by
  have hbase : quotientPLAt quotientBase := by
    change PLFamily (restrictFamily (supportFace (stdSimplex.vertex (0 : Fin 1))).op (identityFamily 0))
    have h := (show PLFamily (identityFamily 0) from ⟨identityPL 0, identityPL 0⟩)
    exact plFamily_restrict _ h
  change quotientPLAt (project (Quot.mk _ c))
  rwa [h]

theorem include_normalizeInPL (c : Cells) (h : PLAtPoint c) :
    includePL (normalizeInPL c h) = Quot.mk _ c := Quot.sound (normalize_rel c)

theorem surjective_includeFiber : Function.Surjective includeFiber := by
  rintro ⟨x, hx⟩
  induction x using Quot.ind with
  | _ c =>
    exact ⟨normalizeInPL c (plAt_fiber c hx), Subtype.ext (include_normalizeInPL _ _)⟩

def faceClosedSet {k : ℕ} (fam : Family k) (C : Set PLRealization) (f : Face k) :
    Set (Delta k) :=
  if hf : PLFamily (restrictFamily f.op fam) then
    stdSimplex.map f.op '' ((fun t => Quot.mk PLSimplexRelation ⟨f.dim, ⟨_, hf⟩, t⟩) ⁻¹' C)
  else ∅

theorem eq_faceClosedSet {k : ℕ} (fam : Family k) (C : Set PLRealization) :
    (fun t => Quot.mk SimplexRelation ⟨k, fam, t⟩) ⁻¹' (includePL '' C) =
      ⋃ f : Face k, faceClosedSet fam C f := by
  ext t
  constructor
  · rintro ⟨x, hx, ex⟩
    let a : Cells := ⟨k, fam, t⟩
    have ha : PLAtPoint a := by
      apply plAt_fiber
      calc
        project (Quot.mk SimplexRelation a) = project (includePL x) := congrArg project ex.symm
        _ = quotientBase := (includeFiber x).property
    have hfx : normalizeInPL a ha = x :=
      injective_includePL ((include_normalizeInPL a ha).trans ex.symm)
    refine Set.mem_iUnion.2 ⟨supportFace t, ?_⟩
    have hf : PLFamily (restrictFamily (supportFace t).op fam) := ha
    rw [faceClosedSet, dif_pos hf]
    refine ⟨supportPoint t, ?_, map_supportPoint t⟩
    change normalizeInPL a ha ∈ C
    rwa [hfx]
  · intro h
    obtain ⟨f, hf⟩ := Set.mem_iUnion.1 h
    by_cases hpl : PLFamily (restrictFamily f.op fam)
    · rw [faceClosedSet, dif_pos hpl] at hf
      obtain ⟨s, hs, rfl⟩ := hf
      exact ⟨_, hs, Quot.sound (SimplexRelation.simplex f.op fam s)⟩
    · simp [faceClosedSet, hpl] at hf

theorem faceClosedSet_closed {k : ℕ} (fam : Family k) {C : Set PLRealization}
    (hC : IsClosed C) (f : Face k) : IsClosed (faceClosedSet fam C f) := by
  by_cases hf : PLFamily (restrictFamily f.op fam)
  · rw [faceClosedSet, dif_pos hf]
    have hc : Continuous (fun t => Quot.mk PLSimplexRelation ⟨f.dim, ⟨_, hf⟩, t⟩) :=
      continuous_quot_mk.comp (continuous_sigmaMk.comp continuous_sigmaMk)
    exact ((hC.preimage hc).isCompact.image (stdSimplex.continuous_map f.op)).isClosed
  · simp [faceClosedSet, hf]

theorem closedMap_includePL : IsClosedMap includePL := by
  intro C hc
  apply isQuotientMap_quot_mk.isClosed_preimage.1
  rw [isClosed_sigma_iff]
  intro k
  rw [isClosed_sigma_iff]
  intro fam
  change IsClosed ((fun t => Quot.mk SimplexRelation ⟨k, fam, t⟩) ⁻¹' (includePL '' C))
  rw [eq_faceClosedSet]
  exact isClosed_iUnion_of_finite fun f => faceClosedSet_closed fam hc f

theorem bijective_includeFiber : Function.Bijective includeFiber :=
  ⟨fun _ _ h => injective_includePL (congrArg Subtype.val h), surjective_includeFiber⟩

def fiberHomeomorph : PLRealization ≃ₜ Fiber where
  toEquiv := Equiv.ofBijective includeFiber bijective_includeFiber
  continuous_toFun := includeFiber.continuous
  continuous_invFun := by
    apply continuous_iff_isClosed.mpr
    intro s hs
    let e := Equiv.ofBijective includeFiber bijective_includeFiber
    change IsClosed (e.symm ⁻¹' s)
    rw [← Equiv.image_eq_preimage_symm]
    exact (closedMap_includePL.codRestrict fun x => (includeFiber x).property) s hs

theorem fiber_comparison : H3 := by
  intro x
  change ∃ e : PLRealization ≃ₜ {t : TopRealization // project t = project (includePL x)},
    ∀ z, (e z).val = includePL z
  have eq : {t : TopRealization | project t = quotientBase} =
      {t : TopRealization | project t = project (includePL x)} := by
    rw [pl_projects_to_base x]
  exact ⟨fiberHomeomorph.trans (Homeomorph.setCongr eq), fun _ => rfl⟩

end

end OMA.P_mo_106971_R1_H3

theorem OMA.solution : OMA.R_mo_106971_R1.H3 :=
  OMA.P_mo_106971_R1_H3.fiber_comparison
