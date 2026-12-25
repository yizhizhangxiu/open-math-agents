import OMAReductions.R_Erdos642_erdos_642_R1_H1_R2

/-
Proof of `Erdos642.erdos_642.R1.H1.R2.H1`:
Separation bookkeeping for graphs in which every cycle has more vertices than chords.
-/

-- Credit: @GusEllerm

namespace OMA.R_Erdos642_erdos_642_R1_H1_R2

open scoped Classical

private lemma isChord_map_of_injective {V W : Type*} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) {v : W} {c : (G.comap f).Walk v v} {e : Sym2 W}
    (he : c.IsChord e) :
    (c.map (SimpleGraph.Hom.comap f G)).IsChord (Sym2.map f e) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.map_mk, SimpleGraph.Walk.isChord_sym2Mk]
    rw [SimpleGraph.Walk.isChord_sym2Mk] at he
    obtain ⟨hadj, hnot, hx, hy⟩ := he
    refine ⟨hadj, ?_, ?_, ?_⟩
    · intro h
      rw [SimpleGraph.Walk.edges_map, List.mem_map] at h
      obtain ⟨e', he', heq⟩ := h
      have : e' = s(x, y) := Sym2.map.injective hf (heq.trans (Sym2.map_mk f x y).symm)
      exact hnot (this ▸ he')
    · rw [SimpleGraph.Walk.support_map, List.mem_map]
      exact ⟨x, hx, rfl⟩
    · rw [SimpleGraph.Walk.support_map, List.mem_map]
      exact ⟨y, hy, rfl⟩

private lemma isCycle_map_of_injective {V W : Type*} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) {v : W} {c : (G.comap f).Walk v v} (hc : c.IsCycle) :
    (c.map (SimpleGraph.Hom.comap f G)).IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.edges_map]
    exact hc.edges_nodup.map (Sym2.map.injective hf)
  · intro hnil
    exact hc.ne_nil (by cases c <;> simp_all)
  · rw [SimpleGraph.Walk.support_map]
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | cons _ p =>
      simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.tail_cons]
      have hnd := hc.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
      exact hnd.map hf

private lemma cycles_of_comap {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {f : W → V} (hf : Function.Injective f)
    (hG : Erdos642.CyclesHaveMoreVerticesThanChords G) :
    Erdos642.CyclesHaveMoreVerticesThanChords (G.comap f) := by
  let φ : G.comap f →g G := SimpleGraph.Hom.comap f G
  intro v c hc
  have hc' : (c.map φ).IsCycle := isCycle_map_of_injective hf hc
  have hlt : {e : Sym2 V | (c.map φ).IsChord e}.ncard < c.length :=
    lt_of_lt_of_eq (hG (f v) (c.map φ) hc') (SimpleGraph.Walk.length_map φ c)
  have hsub : Sym2.map f '' {e : Sym2 W | c.IsChord e} ⊆ {e : Sym2 V | (c.map φ).IsChord e} := by
    rintro _ ⟨e, he, rfl⟩
    exact isChord_map_of_injective hf he
  have hle : {e : Sym2 W | c.IsChord e}.ncard ≤ {e : Sym2 V | (c.map φ).IsChord e}.ncard := by
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective hf)]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  exact lt_of_le_of_lt hle hlt

private lemma edgeSet_image_comap {V W : Type*} {G : SimpleGraph V} {f : W → V} :
    Sym2.map f '' (G.comap f).edgeSet =
      {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ Set.range f} := by
  ext e
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ x y =>
      refine ⟨he', ?_⟩
      intro u hu
      simp only [Sym2.map_mk, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact ⟨x, rfl⟩
      · exact ⟨y, rfl⟩
  · rintro ⟨he, hmem⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨x, hx⟩ := hmem u (Sym2.mem_mk_left u v)
      obtain ⟨y, hy⟩ := hmem v (Sym2.mem_mk_right u v)
      subst hx; subst hy
      exact ⟨s(x, y), he, rfl⟩

private lemma delete_vertex_step {n k : ℕ} (G : SimpleGraph (Fin n))
    (hG : Erdos642.CyclesHaveMoreVerticesThanChords G)
    (v : Fin n) (S : Finset (Fin n)) (hS : S.card < 2 * k)
    (hnb : ∀ w, G.Adj v w → w ∈ S) :
    ∃ F : SimpleGraph (Fin (n - 1)), Erdos642.CyclesHaveMoreVerticesThanChords F ∧
      G.edgeSet.ncard ≤ F.edgeSet.ncard + 2 * k := by
  let T : Finset (Fin n) := Finset.univ.erase v
  have hTcard : Fintype.card {x : Fin n // x ∈ T} = n - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin]
  let e : Fin (n - 1) ≃ {x : Fin n // x ∈ T} := (Fintype.equivFinOfCardEq hTcard).symm
  let f : Fin (n - 1) → Fin n := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hrange : Set.range f = {x : Fin n | x ≠ v} := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨i, rfl⟩
      exact (Finset.mem_erase.mp (e i).property).1
    · intro hne
      have hx : x ∈ T := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩
      exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  let F : SimpleGraph (Fin (n - 1)) := G.comap f
  refine ⟨F, cycles_of_comap hf hG, ?_⟩
  have hcov : G.edgeSet ⊆
      (Sym2.map f '' F.edgeSet) ∪ ((fun w : Fin n => s(v, w)) '' (S : Set (Fin n))) := by
    intro ed hed
    by_cases hv : v ∈ ed
    · right
      induction ed using Sym2.ind with
      | _ x y =>
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact ⟨y, hnb y hed, rfl⟩
        · exact ⟨x, hnb x (SimpleGraph.Adj.symm hed), Sym2.eq_swap⟩
    · left
      rw [edgeSet_image_comap]
      refine ⟨hed, fun u hu => ?_⟩
      rw [hrange]
      intro huv
      exact hv (huv ▸ hu)
  have h1 : G.edgeSet.ncard ≤
      (Sym2.map f '' F.edgeSet).ncard + ((fun w : Fin n => s(v, w)) '' (S : Set (Fin n))).ncard :=
    (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have h2 : (Sym2.map f '' F.edgeSet).ncard = F.edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective hf)
  have h3 : ((fun w : Fin n => s(v, w)) '' (S : Set (Fin n))).ncard ≤ S.card := by
    calc ((fun w : Fin n => s(v, w)) '' (S : Set (Fin n))).ncard
        ≤ (S : Set (Fin n)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = S.card := Set.ncard_coe_finset S
  omega

end OMA.R_Erdos642_erdos_642_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos642_erdos_642_R1_H1_R2.H1 := by
  classical
  intro k n hk G hG
  constructor
  · intro hn
    have h1 : G.edgeSet.ncard ≤ n.choose 2 :=
      (Erdos642.le_maxEdges G hG).trans (Erdos642.maxEdges_le_choose_two n)
    have h2 : n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have h3 : n * n ≤ 2 * k * n := Nat.mul_le_mul_right n hn
    omega
  · intro hgt A B hA hB hAB hABi hcross
    by_cases hAs : A.card < 2 * k
    · left
      have hBne : ∃ v : Fin n, v ∉ B := by
        by_contra h
        push Not at h
        apply hB
        ext x
        simp [h x]
      obtain ⟨v, hvB⟩ := hBne
      refine OMA.R_Erdos642_erdos_642_R1_H1_R2.delete_vertex_step G hG v A hAs fun w hvw => ?_
      by_contra hwA
      exact hcross w v hwA hvB (SimpleGraph.Adj.symm hvw)
    · by_cases hBs : B.card < 2 * k
      · left
        have hAne : ∃ v : Fin n, v ∉ A := by
          by_contra h
          push Not at h
          apply hA
          ext x
          simp [h x]
        obtain ⟨v, hvA⟩ := hAne
        refine OMA.R_Erdos642_erdos_642_R1_H1_R2.delete_vertex_step G hG v B hBs fun w hvw => ?_
        by_contra hwB
        exact hcross v w hvA hwB hvw
      · right
        have ha_ge : 2 * k ≤ A.card := by omega
        have hb_ge : 2 * k ≤ B.card := by omega
        have ha_lt : A.card < n := by
          have hss : A ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hA
          simpa using Finset.card_lt_card hss
        have hb_lt : B.card < n := by
          have hss : B ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hB
          simpa using Finset.card_lt_card hss
        have hab : A.card + B.card ≤ n + k := by
          have h := Finset.card_union_add_card_inter A B
          rw [hAB, Finset.card_univ, Fintype.card_fin] at h
          omega
        let eA : Fin A.card ≃ {x : Fin n // x ∈ A} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
        let eB : Fin B.card ≃ {x : Fin n // x ∈ B} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
        let fA : Fin A.card → Fin n := fun i => (eA i).val
        let fB : Fin B.card → Fin n := fun i => (eB i).val
        have hfA : Function.Injective fA := Subtype.val_injective.comp eA.injective
        have hfB : Function.Injective fB := Subtype.val_injective.comp eB.injective
        have hrangeA : Set.range fA = (A : Set (Fin n)) := by
          ext x; simp only [Set.mem_range, Finset.mem_coe, fA]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (eA i).property, fun hx => ⟨eA.symm ⟨x, hx⟩, by simp⟩⟩
        have hrangeB : Set.range fB = (B : Set (Fin n)) := by
          ext x; simp only [Set.mem_range, Finset.mem_coe, fB]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (eB i).property, fun hx => ⟨eB.symm ⟨x, hx⟩, by simp⟩⟩
        let F : SimpleGraph (Fin A.card) := G.comap fA
        let J : SimpleGraph (Fin B.card) := G.comap fB
        refine ⟨A.card, B.card, ha_ge, hb_ge, ha_lt, hb_lt, hab, F, J,
          OMA.R_Erdos642_erdos_642_R1_H1_R2.cycles_of_comap hfA hG,
          OMA.R_Erdos642_erdos_642_R1_H1_R2.cycles_of_comap hfB hG, ?_⟩
        have hcov : G.edgeSet ⊆ (Sym2.map fA '' F.edgeSet) ∪ (Sym2.map fB '' J.edgeSet) := by
          intro ed hed
          induction ed using Sym2.ind with
          | _ x y =>
            by_cases hxA : x ∈ A
            · by_cases hyA : y ∈ A
              · left
                rw [OMA.R_Erdos642_erdos_642_R1_H1_R2.edgeSet_image_comap]
                refine ⟨hed, fun u hu => ?_⟩
                rw [hrangeA]
                simp only [Sym2.mem_iff] at hu
                rcases hu with rfl | rfl <;> assumption
              · right
                have hyB : y ∈ B := by
                  have : y ∈ A ∪ B := by rw [hAB]; exact Finset.mem_univ y
                  exact (Finset.mem_union.mp this).resolve_left hyA
                have hxB : x ∈ B := by
                  by_contra hxB
                  exact hcross y x hyA hxB (SimpleGraph.Adj.symm hed)
                rw [OMA.R_Erdos642_erdos_642_R1_H1_R2.edgeSet_image_comap]
                refine ⟨hed, fun u hu => ?_⟩
                rw [hrangeB]
                simp only [Sym2.mem_iff] at hu
                rcases hu with rfl | rfl <;> assumption
            · right
              have hxB : x ∈ B := by
                have : x ∈ A ∪ B := by rw [hAB]; exact Finset.mem_univ x
                exact (Finset.mem_union.mp this).resolve_left hxA
              have hyB : y ∈ B := by
                by_contra hyB
                exact hcross x y hxA hyB hed
              rw [OMA.R_Erdos642_erdos_642_R1_H1_R2.edgeSet_image_comap]
              refine ⟨hed, fun u hu => ?_⟩
              rw [hrangeB]
              simp only [Sym2.mem_iff] at hu
              rcases hu with rfl | rfl <;> assumption
        have h1 := (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le _ _)
        rw [Set.ncard_image_of_injective _ (Sym2.map.injective hfA),
            Set.ncard_image_of_injective _ (Sym2.map.injective hfB)] at h1
        exact h1
