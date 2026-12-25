import OMAReductions.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ClearExcept

/-!
# Seven states, low pair costs and moving letters with a three-point fibre

By @yizhizhangxiu with Codex. An extremal triple would force more
external states than are available. We then exclude a two-point
invariant set common to a pair of moving letters. This forces all
moving letters to have the same fibre and to permute its exterior.
Uses the word-action and row-growth argument by @Qwert-ly and
the block and distance arguments from my reductions #358186 and #358806.
-/

namespace OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H1_R1_H1_R1

open OMA.S_sync_avoiding_word_2n_2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/383b53aa66943d03f268b96450923e3e4f43fa3e/proofs/sync-avoiding-word-2n-2.R1.H2.lean (via LTS Wiki)
-- @Qwert-ly. Word action and linear rank argument.
-- The local abbreviation for the image has been expanded.
private lemma act_nil {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ [] p = p :=
  rfl

private lemma act_cons {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (a : Fin k) (w : List (Fin k)) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ (a :: w) p =
      OMA.S_sync_avoiding_word_2n_2.act δ w (δ p a) :=
  rfl

private lemma act_append {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (u v : List (Fin k)) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ (u ++ v) p =
      OMA.S_sync_avoiding_word_2n_2.act δ v (OMA.S_sync_avoiding_word_2n_2.act δ u p) := by
  simp [OMA.S_sync_avoiding_word_2n_2.act, List.foldl_append]

private lemma act_singleton {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (a : Fin k) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ [a] p = δ p a :=
  rfl
private lemma row_sum_eq_card {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (S : Finset (Fin n)) (w : List (Fin k)) :
    ∑ j : Fin n, ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ) =
      (S.card : ℚ) := by
  classical
  have hnat : ∑ j : Fin n, (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card = S.card := by
    calc
      ∑ j : Fin n, (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card
          = ∑ j : Fin n, ∑ p ∈ S, if OMA.S_sync_avoiding_word_2n_2.act δ w p = j then 1 else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.card_filter]
      _ = ∑ p ∈ S, ∑ j : Fin n, if OMA.S_sync_avoiding_word_2n_2.act δ w p = j then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ _p ∈ S, 1 := by
            refine Finset.sum_congr rfl fun p _ => by simp
      _ = S.card := by simp
  exact_mod_cast hnat

private lemma row_eq_indicator_of_card_image {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (S : Finset (Fin n)) (w : List (Fin k))
    (hcard : (S.image (act δ w)).card = S.card) (j : Fin n) :
    ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ) =
      if j ∈ S.image (act δ w) then 1 else 0 := by
  classical
  have hinj : Set.InjOn (OMA.S_sync_avoiding_word_2n_2.act δ w) (S : Set (Fin n)) :=
    Finset.card_image_iff.mp hcard
  by_cases hj : j ∈ S.image (act δ w)
  · rw [if_pos hj]
    rcases Finset.mem_image.mp hj with ⟨p0, hp0, hp0j⟩
    have hfilt : S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j) = {p0} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hpj⟩
        exact hinj hp hp0 (hpj.trans hp0j.symm)
      · rintro rfl
        exact ⟨hp0, hp0j⟩
    rw [hfilt]
    simp
  · rw [if_neg hj]
    have hfilt : S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp heq
      exact hj (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    rw [hfilt]
    simp

private lemma row_span_finrank_bound {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (S : Finset (Fin n)) (hS_pos : 0 < S.card)
    (H : Submodule ℚ (Fin n → ℚ))
    (w_out : List (Fin k))
    (hout : (fun j : Fin n =>
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w_out p = j)).card : ℚ)) ∉ H)
    (t : ℕ)
    (hHt : ∀ w : List (Fin k), w.length ≤ t →
      (fun j : Fin n =>
        ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ)) ∈ H) :
    t + 1 ≤ Module.finrank ℚ H := by
  classical
  let row : List (Fin k) → (Fin n → ℚ) :=
    fun w j => ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ)
  let T : Fin k → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) := fun a =>
    { toFun := fun v j => ∑ x : Fin n, if δ x a = j then v x else 0
      map_add' := fun v1 v2 => by
        ext j
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      map_smul' := fun c v => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring }
  have hTrow : ∀ (w : List (Fin k)) (a : Fin k), T a (row w) = row (w ++ [a]) := by
    intro w a
    ext j
    change ∑ x : Fin n, (if δ x a = j then
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card : ℚ) else 0) =
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j)).card : ℚ)
    have hnat : ∑ x : Fin n, (if δ x a = j then
        (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card else 0) =
        (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j)).card := by
      calc
        ∑ x : Fin n, (if δ x a = j then
            (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card else 0)
            = ∑ x : Fin n, ∑ p ∈ S,
                if δ x a = j ∧ OMA.S_sync_avoiding_word_2n_2.act δ w p = x then 1 else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : δ x a = j
                · rw [if_pos hx, Finset.card_filter]
                  refine Finset.sum_congr rfl fun p _ => by simp [hx]
                · simp [hx]
        _ = ∑ p ∈ S, ∑ x : Fin n,
                if δ x a = j ∧ OMA.S_sync_avoiding_word_2n_2.act δ w p = x then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ p ∈ S,
                if OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j then 1 else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [act_append, act_singleton]
              by_cases hpa : δ (OMA.S_sync_avoiding_word_2n_2.act δ w p) a = j
              · rw [if_pos hpa]
                rw [Finset.sum_eq_single (OMA.S_sync_avoiding_word_2n_2.act δ w p)]
                · simp [hpa]
                · intro x _ hne
                  simp [hne.symm]
                · intro hmem
                  exact False.elim (hmem (Finset.mem_univ _))
              · rw [if_neg hpa]
                refine Finset.sum_eq_zero fun x _ => ?_
                by_cases hxeq : OMA.S_sync_avoiding_word_2n_2.act δ w p = x
                · subst hxeq; simp [hpa]
                · simp [hxeq]
        _ = (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j)).card := by
              rw [Finset.card_filter]
    calc
      ∑ x : Fin n, (if δ x a = j then
          ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card : ℚ) else 0)
          = ((∑ x : Fin n, if δ x a = j then
              (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card else 0 : ℕ) : ℚ) := by
              push_cast
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs <;> simp
      _ = ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j)).card : ℚ) := by
              exact_mod_cast hnat
  let L : ℕ → Submodule ℚ (Fin n → ℚ) :=
    fun i => Submodule.span ℚ { v : Fin n → ℚ | ∃ w : List (Fin k), w.length ≤ i ∧ v = row w }
  have hL_mono : ∀ i j : ℕ, i ≤ j → L i ≤ L j := by
    intro i j hij
    refine Submodule.span_mono ?_
    rintro v ⟨w, hw, rfl⟩
    exact ⟨w, le_trans hw hij, rfl⟩
  have hL_le_H : L t ≤ H := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨w, hw, rfl⟩
    exact hHt w hw
  have hrow0_ne : row [] ≠ 0 := by
    intro hzero
    have hsum := row_sum_eq_card δ S []
    have hsum0 : ∑ j : Fin n, row [] j = 0 := by simp [hzero]
    have hcard0 : (S.card : ℚ) = 0 := by rw [← hsum]; exact hsum0
    have hS0 : S.card = 0 := by exact_mod_cast hcard0
    omega
  have hL0 : 1 ≤ Module.finrank ℚ (L 0) := by
    have hmem : row [] ∈ L 0 := Submodule.subset_span ⟨[], le_rfl, rfl⟩
    have hle : Submodule.span ℚ {row []} ≤ L 0 := Submodule.span_le.mpr (by simp [hmem])
    have h1 : Module.finrank ℚ (Submodule.span ℚ {row []}) = 1 :=
      finrank_span_singleton hrow0_ne
    have hm := Submodule.finrank_mono hle
    omega
  have hstrict : ∀ i : ℕ, i < t → L i < L (i + 1) := by
    intro i hi
    apply lt_of_le_of_ne (hL_mono i (i + 1) (Nat.le_succ i))
    intro heq
    have hinv : ∀ a : Fin k, Submodule.map (T a) (L i) ≤ L i := by
      intro a
      have hstep : Submodule.map (T a) (L i) ≤ L (i + 1) := by
        rw [Submodule.map_le_iff_le_comap]
        refine Submodule.span_le.mpr ?_
        rintro v ⟨w, hw, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, hTrow w a]
        refine Submodule.subset_span ⟨w ++ [a], ?_, rfl⟩
        simp only [List.length_append, List.length_singleton]
        omega
      rwa [← heq] at hstep
    have hall : ∀ u : List (Fin k), row u ∈ L i := by
      intro u
      induction u using List.reverseRecOn with
      | nil => exact Submodule.subset_span ⟨[], Nat.zero_le i, rfl⟩
      | append_singleton u a ih =>
        rw [← hTrow u a]
        exact hinv a (Submodule.mem_map_of_mem ih)
    exact hout (hL_le_H (hL_mono i t (le_of_lt hi) (hall w_out)))
  have hgrow : ∀ i : ℕ, i ≤ t → i + 1 ≤ Module.finrank ℚ (L i) := by
    intro i
    induction i with
    | zero => intro _; exact hL0
    | succ i ih =>
      intro hi
      have hfl := Submodule.finrank_lt_finrank_of_lt (hstrict i (by omega))
      have hprev := ih (by omega)
      omega
  exact le_trans (hgrow t le_rfl) (Submodule.finrank_mono hL_le_H)


private lemma collect {k : ℕ} (δ : Aut 7 k) (r : Fin 7)
    (join : ∀ x y, ∃ w, act δ w x = r ∧ act δ w y = r)
    (S : Finset (Fin 7)) : ∃ w, ∀ x ∈ S, act δ w x = r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert x S _ ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv,h⟩ := join (act δ u x) r
    refine ⟨u ++ v,fun y hy => ?_⟩
    rw [act_append]
    rcases Finset.mem_insert.mp hy with rfl|mem
    · exact hv
    rw [hu y mem]
    exact h

-- Enumerate all legal letters. Escape of off-diagonal cuts makes
-- every pair jointly routable to every diagonal.
private lemma realize (G : (Fin 7 → Fin 7) → Prop)
    (cuts : ∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, G f ∧ (f p.1, f p.2) ∉ C) :
    ∃ (k : ℕ) (δ : Aut 7 k), Strong δ ∧ (∃ v, Reset δ v) ∧
      ∀ f, G f ↔ ∃ a, f = fun x => δ x a := by
  classical
  let k := Fintype.card {f // G f}
  let e : {f // G f} ≃ Fin k := Fintype.equivFin _
  let δ : Aut 7 k := fun x a => (e.symm a).val x
  have mem (f) : G f ↔ ∃ a, f = fun x => δ x a := by
    constructor
    · intro h
      exact ⟨e ⟨f,h⟩,by simp [δ]⟩
    rintro ⟨a,rfl⟩
    exact (e.symm a).property
  have go (r x y : Fin 7) : ∃ w, act δ w x = r ∧ act δ w y = r := by
    let C := Finset.univ.filter (fun p : Fin 7 × Fin 7 =>
      ∃ w, act δ w x = p.1 ∧ act δ w y = p.2)
    have ne : C.Nonempty :=
      ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,[],rfl,rfl⟩⟩
    suffices h : (r,r) ∈ C from (Finset.mem_filter.mp h).2
    by_contra no
    obtain ⟨p,hp,f,hf,out⟩ := cuts r C ne no
    obtain ⟨w,wx,wy⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨a,rfl⟩ := (mem _).1 hf
    exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w ++ [a],
      by rw [act_append,wx];rfl,by rw [act_append,wy];rfl⟩)
  obtain ⟨v,hv⟩ := collect δ 0 (go 0) Finset.univ
  refine ⟨k,δ,?_,⟨v,0,fun x => hv x (Finset.mem_univ _)⟩,mem⟩
  intro x y
  obtain ⟨w,h,_⟩ := go y x x
  exact ⟨w,h⟩

section Seven
variable {k : ℕ} (δ : Aut 7 k) (d : Finset (Fin 7) → ℕ)

private lemma steps (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (w : List (Fin k)) (X : Finset (Fin 7)) :
    d X ≤ w.length + d (X.image (act δ w)) := by
  induction w generalizing X with
  | nil =>
    change d X ≤ 0 + d (X.image id)
    simp
  | cons a w ih =>
    have h := ih (X.image (fun p => δ p a))
    rw [Finset.image_image] at h
    change d (X.image (fun p => δ p a)) ≤ w.length + d (X.image (act δ (a::w))) at h
    have := step a X
    rw [List.length_cons]
    omega

end Seven

-- The labels outside I add zero-sum constraints.
set_option maxHeartbeats 1000000 in
private lemma blocks {k : ℕ} (δ : Aut 7 k) (hs : Strong δ) (hr : ∃ v, Reset δ v)
    (d : Finset (Fin 7) → ℕ)
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (π : Fin 7 → Fin 7) (I R : Finset (Fin 7)) (a : ℕ)
    (two : 2 ≤ I.card) (ir : I ⊆ R)
    (onto : R ⊆ Finset.univ.image π)
    (need : ∀ X : Finset (Fin 7), X.card ≤ I.card → a ≤ d X → I ⊆ X.image π)
    (S : Finset (Fin 7)) (small : S.card ≤ I.card) :
    d S ≤ a + (7 - R.card) := by
  classical
  by_contra! big
  have thick := need S small (by omega)
  have cs : S.card = I.card :=
    Nat.le_antisymm small ((Finset.card_le_card thick).trans Finset.card_image_le)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  have br := ir hb
  let F := fun y => Finset.univ.filter (fun p => π p = y)
  let H := fun L : Finset (Fin 7) => (show Submodule ℚ (Fin 7 → ℚ) from
    { carrier := {v | ∀ y ∈ L, (∑ i ∈ F y, v i) = if y ∈ I then ∑ i ∈ F b, v i else 0}
      add_mem' := by
        intro u v hu hv y hy
        simp only [Pi.add_apply,Finset.sum_add_distrib,hu y hy,hv y hy]
        split <;> simp
      zero_mem' := by intro y _; simp
      smul_mem' := by
        intro c v hv y hy
        simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hv y hy]
        split <;> simp })
  have rank (L : Finset (Fin 7)) (sub : L ⊆ R.erase b) :
      Module.finrank ℚ (H L) + L.card ≤ 7 := by
    induction L using Finset.induction_on with
    | empty =>
      have h := Submodule.finrank_le (H ∅)
      simpa [Module.finrank_fin_fun] using h
    | @insert y L hy ih =>
      obtain ⟨ne,yr⟩ := Finset.mem_erase.mp (sub (Finset.mem_insert_self y L))
      obtain ⟨p,_,ep⟩ := Finset.mem_image.mp (onto yr)
      let v : Fin 7 → ℚ := Pi.single p 1
      have s (z) : (∑ i ∈ F z, v i) = if y = z then 1 else 0 := by
        by_cases eq : y = z
        · rw [if_pos eq,Finset.sum_eq_single p]
          · simp [v]
          · intro i _ h; simp [v,h]
          · intro no; exact (no (by simp [F,ep,eq])).elim
        rw [if_neg eq]
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have h : i ≠ p := by intro e;subst i;exact eq (ep.symm.trans (Finset.mem_filter.mp hi).2)
        simp [v,h]
      have lt : H (insert y L) < H L := by
        apply lt_of_le_of_ne
        · intro u hu z hz
          exact hu z (Finset.mem_insert_of_mem hz)
        intro eq
        have mem : v ∈ H (insert y L) := by
          rw [eq]
          intro z hz
          rw [s z,s b,if_neg ne,if_neg (show y ≠ z by rintro rfl; contradiction)]
          simp
        have hh := mem y (Finset.mem_insert_self y L)
        rw [s y,s b,if_neg ne,if_pos rfl] at hh
        simp at hh
      have := Submodule.finrank_lt_finrank_of_lt lt
      have := ih ((Finset.subset_insert _ _).trans sub)
      rw [Finset.card_insert_of_notMem hy]
      omega
  have rk := rank (R.erase b) (Finset.Subset.refl _)
  rw [Finset.card_erase_of_mem br] at rk
  let row := fun (w : List (Fin k)) (i : Fin 7) =>
    ((S.filter (fun p => act δ w p = i)).card : ℚ)
  have inside (w : List (Fin k)) (hl : w.length ≤ 8 - R.card) :
      row w ∈ H (R.erase b) := by
    let X := S.image (act δ w)
    have xc : X.card ≤ S.card := Finset.card_image_le
    have high : a ≤ d X := by
      have := steps δ d step w S
      unfold X
      omega
    have sub := need X (xc.trans small) high
    have card : (X.image π).card ≤ X.card := Finset.card_image_le
    have same := Finset.eq_of_subset_of_card_le sub (card.trans (xc.trans small))
    have lo := Finset.card_le_card sub
    have inj := Finset.card_image_iff.mp (show (X.image π).card = X.card by omega)
    have sums (z) : (∑ i ∈ F z, row w i) = if z ∈ I then 1 else 0 := by
      have val (i) : row w i = if i ∈ X then 1 else 0 :=
        row_eq_indicator_of_card_image δ S w (show X.card = S.card by omega) i
      by_cases hz : z ∈ I
      · obtain ⟨p,hp,e⟩ := Finset.mem_image.mp (sub hz)
        rw [if_pos hz,Finset.sum_eq_single p]
        · rw [val,if_pos hp]
        · intro i hi ne
          rw [val,if_neg]
          exact fun h => ne (inj h hp (((Finset.mem_filter.mp hi).2).trans e.symm))
        intro no
        exact (no (by simp [F,e])).elim
      rw [if_neg hz]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      rw [val,if_neg]
      exact fun h => hz (same.symm ▸ Finset.mem_image.mpr ⟨i,h,(Finset.mem_filter.mp hi).2⟩)
    intro y _
    rw [sums y,sums b,if_pos hb]
  obtain ⟨p,_,ep⟩ := Finset.mem_image.mp (onto br)
  obtain ⟨u,r,hu⟩ := hr
  obtain ⟨v,hv⟩ := hs r p
  let w := u ++ v
  have hw (i) : act δ w i = p := by unfold w;rw [act_append,hu,hv]
  have out : row w ∉ H (R.erase b) := by
    intro mem
    have s (z) : (∑ i ∈ F z, row w i) = if b = z then (S.card : ℚ) else 0 := by
      have val (i) (ne : i ≠ p) : row w i = 0 := by simp [row,hw,ne.symm]
      by_cases e : b = z
      · rw [if_pos e,Finset.sum_eq_single p]
        · simp [row,hw]
        · exact fun i _ h => val i h
        intro no; exact (no (by simp [F,ep,e])).elim
      rw [if_neg e]
      refine Finset.sum_eq_zero fun i hi => val i ?_
      intro eq
      subst i
      exact e (ep.symm.trans (Finset.mem_filter.mp hi).2)
    have positive : (S.card : ℚ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (I.erase b).card by
      rw [Finset.card_erase_of_mem hb];omega)
    obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hy
    have l := mem y (Finset.mem_erase.mpr ⟨ne,ir hi⟩)
    rw [s,s,if_neg ne.symm,if_pos hi,if_pos rfl] at l
    exact positive l.symm
  have := row_span_finrank_bound δ S (by omega) _ w out (8 - R.card) inside
  have := Finset.card_le_card ir
  omega
section Tight
variable {k : ℕ} (δ : Aut 7 k) (d : Finset (Fin 7) → ℕ)
private lemma grow (hs : Strong δ) (X : Finset (Fin 7)) (ne : X.Nonempty)
    (r : ℕ) (Y : Finset (Fin 7))
    (inside : ∀ x ∈ X, ∀ w : List (Fin k), w.length ≤ r → act δ w x ∈ Y) :
    min 7 (X.card + r) ≤ Y.card := by
  classical
  induction r generalizing Y with
  | zero =>
    rw [Nat.add_zero]
    exact le_trans (min_le_right _ _) (Finset.card_le_card fun x h => inside x h [] le_rfl)
  | succ r ih =>
    by_cases top : Y = Finset.univ
    · rw [top,Finset.card_univ,Fintype.card_fin]
      exact min_le_left _ _
    let Z := Y.filter (fun p => ∀ a, δ p a ∈ Y)
    have lt : Z.card < Y.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro sub
      obtain ⟨x,hx⟩ := ne
      have inv (w : List (Fin k)) (y) (hy : y ∈ Y) : act δ w y ∈ Y := by
        induction w generalizing y with
        | nil => exact hy
        | cons a w rec => exact rec _ ((Finset.mem_filter.mp (sub hy)).2 a)
      apply top
      apply Finset.eq_univ_of_forall
      intro y
      obtain ⟨w,hw⟩ := hs x y
      rw [← hw]
      exact inv w x (inside x hx [] (Nat.zero_le _))
    have lo := ih Z (by
      intro x hx w hw
      refine Finset.mem_filter.mpr ⟨inside x hx w (by omega),fun a => ?_⟩
      have h := inside x hx (w ++ [a]) (by simp;omega)
      rw [act_append,act_singleton] at h
      exact h)
    omega

variable (q : Fin 7)

private lemma routing (hs : Strong δ) :
    ∃ ρ : Fin 7 → ℕ,
      (∀ x w, act δ w x = q → ρ x ≤ List.length w) ∧
      (∀ x, ∃ w, act δ w x = q ∧ w.length = ρ x) := by
  classical
  have ex (x : Fin 7) : ∃ l : ℕ, ∃ w, act δ w x = q ∧ w.length = l := by
    obtain ⟨w,hw⟩ := hs x q
    exact ⟨_,w,hw,rfl⟩
  exact ⟨fun x => Nat.find (ex x),
    fun x w e => Nat.find_min' (ex x) ⟨w,e,rfl⟩,fun x => Nat.find_spec (ex x)⟩

private lemma escape (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (drop : ∀ X, 0 < d X → d X < 13 → ∃ a, d X = 1 + d (X.image (fun p => δ p a)))
    (X) (small : d X < 13) :
    ∃ w, w.length = d X ∧ q ∉ X.image (act δ w) := by
  generalize h : d X = l at *
  induction l generalizing X with
  | zero =>
    refine ⟨[],rfl,?_⟩
    change q ∉ X.image id
    rw [Finset.image_id]
    exact (zero X).1 h
  | succ l ih =>
    obtain ⟨a,e⟩ := drop X (by omega) (by omega)
    obtain ⟨w,hw,out⟩ := ih _ (show d (X.image (fun p => δ p a)) = l by omega) (by omega)
    rw [Finset.image_image] at out
    exact ⟨a :: w,by rw [List.length_cons,hw],out⟩

private lemma rigid
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 8)
    (drop : ∀ X, 0 < d X → d X < 13 → ∃ a, d X = 1 + d (X.image (fun p => δ p a)))
    (ρ : Fin 7 → ℕ)
    (least : ∀ x w, act δ w x = q → ρ x ≤ List.length w)
    (reach : ∀ x, ∃ w, act δ w x = q ∧ w.length = ρ x)
    (S : Finset (Fin 7)) (high : 11 ≤ d S) (size : S.card = 4)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (C D : Finset (Fin 7)) (cs : C ⊆ S) (ds : D ⊆ S) (cc : C.card = 3) (dc : D.card = 3)
    (rich : 4 ≤ d C) (dear : 4 ≤ d D) (cd : C ≠ D) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
      ∃ u v : Fin 7, u ≠ v ∧ ρ u = i ∧ ρ v = i := by
  classical
  have inj (w : List (Fin k)) (le : w.length ≤ 2) : Set.InjOn (act δ w) (S : Set (Fin 7)) := by
    apply Finset.card_image_iff.mp
    have h := steps δ d step w S
    have l : (S.image (act δ w)).card ≤ S.card := Finset.card_image_le
    by_contra ne
    have := tri (S.image (act δ w)) (by omega)
    omega
  have ex (X : Finset (Fin 7)) (sub : X ⊆ S) (card : X.card = 3) :
      ∃ p ∈ S, p ∉ X ∧ S = insert p X := by
    obtain ⟨p,hp,hp'⟩ := Finset.exists_mem_notMem_of_card_lt_card (show X.card < S.card by omega)
    exact ⟨p,hp,hp',(Finset.eq_of_subset_of_card_le (Finset.insert_subset hp sub)
      (by rw [Finset.card_insert_of_notMem hp',card,size])).symm⟩
  obtain ⟨z,zs,zc,ez⟩ := ex C cs cc
  obtain ⟨y,ys,yd,ey⟩ := ex D ds dc
  have yz : y ≠ z := by
    intro eq
    apply cd
    subst y
    exact (show S.erase z = C by rw [ez,Finset.erase_insert zc]).symm.trans
      (by rw [ey,Finset.erase_insert yd])
  have yc : y ∈ C := (Finset.mem_insert.mp (ez ▸ ys : y ∈ insert z C)).resolve_left yz
  have zd : z ∈ D := (Finset.mem_insert.mp (ey ▸ zs : z ∈ insert y D)).resolve_left yz.symm
  let P := C.erase y
  have pc : P.card = 2 := by rw [show P = C.erase y from rfl,Finset.card_erase_of_mem yc,cc]
  have cy : C = insert y P := (Finset.insert_erase yc).symm
  have dz : D = insert z P := by
    have eq := congrArg (fun U : Finset (Fin 7) => U.erase y) (ey.symm.trans ez)
    change (insert y D).erase y = (insert z C).erase y at eq
    rwa [Finset.erase_insert yd,Finset.erase_insert_of_ne yz.symm] at eq
  have ps : P ⊆ S := (Finset.erase_subset _ _).trans cs
  have yn : y ∉ P := Finset.notMem_erase _ _
  have zn : z ∉ P := fun h => zc (Finset.mem_of_mem_erase h)
  have pp := pair P pc.le
  obtain ⟨w,wl,miss⟩ := escape δ d q zero drop P (by omega)
  have hit (p : Fin 7) (hp : 4 ≤ d (insert p P)) : act δ w p = q := by
    have bound := steps δ d step w (insert p P)
    have has : q ∈ (insert p P).image (act δ w) := by
      by_contra no
      have := (zero _).2 no
      omega
    rw [Finset.image_insert] at has
    exact ((Finset.mem_insert.mp has).resolve_right miss).symm
  have hy := hit y (by rw [← cy];omega)
  have hz := hit z (by rw [← dz];omega)
  have eq3 : d P = 3 := by
    by_contra low
    exact yz (inj w (by omega) ys zs (hy.trans hz.symm))
  have far (p : Fin 7) (pS : p ∈ S) (out : p ∉ P) (hp : act δ w p = q) :
      ρ p = 3 := by
    have h := least p w hp
    by_contra ne
    obtain ⟨v,hv,lv⟩ := reach p
    have seen : q ∈ P.image (act δ v) := by
      by_contra no
      have := (zero _).2 no
      have := steps δ d step v P
      omega
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp seen
    exact out ((inj v (by omega) (ps hi) pS (eq.trans hv.symm)) ▸ hi)
  have ry := far y ys yn hy
  have rz := far z zs zn hz
  intro i lo hi
  let v := w.take (3-i)
  have len : v.length = 3-i := by unfold v;rw [List.length_take];omega
  have rho (p) (h : ρ p = 3) (eq : act δ w p = q) : ρ (act δ v p) = i := by
    have up := least _ (w.drop (3-i)) (show act δ (w.drop (3-i)) (act δ v p) = q by
      rw [← act_append];unfold v;rw [List.take_append_drop,eq])
    rw [List.length_drop] at up
    obtain ⟨b,bq,bl⟩ := reach (act δ v p)
    have low := least p (v ++ b) (by rw [act_append,bq])
    rw [List.length_append] at low
    omega
  exact ⟨_,_,fun h => yz (inj v (by omega) ys zs h),rho y ry hy,rho z rz hz⟩

private lemma layers (ρ : Fin 7 → ℕ) (rq : ρ q = 0)
    (many : ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
      ∃ u v : Fin 7, u ≠ v ∧ ρ u = i ∧ ρ v = i) :
    (∀ i : ℕ, 1 ≤ i → i ≤ 3 → (Finset.univ.filter (fun p => ρ p = i)).card = 2) ∧
    (∀ p, ρ p ≤ 3) := by
  let L := fun i => Finset.univ.filter (fun p => ρ p = i)
  have ge (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) : 2 ≤ (L i).card := by
    obtain ⟨x,y,ne,hx,hy⟩ := many i lo hi
    have sub : ({x,y} : Finset (Fin 7)) ⊆ L i :=
      Finset.insert_subset (by simp [L,hx]) (Finset.singleton_subset_iff.mpr (by simp [L,hy]))
    exact (Finset.card_pair ne).symm.le.trans (Finset.card_le_card sub)
  have dis (i j : ℕ) (ne : i ≠ j) : Disjoint (L i) (L j) := by
    apply Finset.disjoint_left.mpr
    intro p h g
    exact ne ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp g).2)
  have g1 := ge 1 (by decide) (by decide)
  have g2 := ge 2 (by decide) (by decide)
  have g3 := ge 3 (by decide) (by decide)
  let U := insert q (L 1 ∪ L 2 ∪ L 3)
  have card : U.card = (L 1).card + (L 2).card + (L 3).card + 1 := by
    unfold U
    rw [Finset.card_insert_of_notMem (by simp [L,rq]),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨dis 1 3 (by decide),dis 2 3 (by decide)⟩),
      Finset.card_union_of_disjoint (dis 1 2 (by decide))]
  have ub : U.card ≤ 7 := (Finset.card_le_univ _).trans (by simp)
  constructor
  · intro i lo hi
    change (L i).card = 2
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl <;> omega
  · have full : U = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_univ,Fintype.card_fin]; omega)
    intro p
    have hp : p ∈ U := full.symm ▸ Finset.mem_univ p
    simp only [U,L,Finset.mem_insert,Finset.mem_union,Finset.mem_filter,
      Finset.mem_univ,true_and] at hp
    rcases hp with rfl|((h|h)|h) <;> omega


private lemma uniqueTriple (hs : Strong δ)
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 8)
    (drop : ∀ X, 0 < d X → d X < 13 → ∃ a, d X = 1 + d (X.image (fun p => δ p a)))
    (m : Fin k) (mq : δ q m ≠ q)
    (cm : (Finset.univ.filter fun p => δ p m ≠ q).card = 4)
    (S : Finset (Fin 7)) (high : 11 ≤ d S) (size : S.card = 4)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (C D : Finset (Fin 7)) (cs : C ⊆ S) (ds : D ⊆ S) (cc : C.card = 3) (dc : D.card = 3)
    (rich : 4 ≤ d C) (dear : 4 ≤ d D) (cd : C ≠ D) : False := by
  classical
  obtain ⟨ρ,least,reach⟩ := routing δ q hs
  have rq : ρ q = 0 := Nat.eq_zero_of_le_zero (least q [] rfl)
  have many := rigid δ d q step zero tri drop ρ least reach S high size pair C D cs ds cc dc rich dear cd
  have count := (layers q ρ rq many).1 1 (by decide) (by decide)
  let B := Finset.univ.filter (fun p => δ p m = q)
  have sub : B ⊆ Finset.univ.filter (fun p => ρ p = 1) := by
    intro p hp
    have e := (Finset.mem_filter.mp hp).2
    have up := least p [m] e
    rw [List.length_singleton] at up
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra h
    obtain ⟨w,hw,lw⟩ := reach p
    rw [List.length_eq_zero_iff.mp (show w.length = 0 by omega)] at hw
    change p = q at hw
    exact mq (hw ▸ e)
  have ce : Bᶜ = Finset.univ.filter (fun p => δ p m ≠ q) := by ext; simp [B]
  rw [← ce,Finset.card_compl,Fintype.card_fin] at cm
  have := Finset.card_le_card sub
  omega

end Tight

private lemma separate (d : Finset (Fin 7) → ℕ) (q : Fin 7)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (w : Fin 7 → Fin 7) (n : ℕ)
    (pay : ∀ X, d X ≤ n + d (X.image w))
    (p s r : Fin 7) (miss : q ∉ ({q,p} : Finset (Fin 7)).image w)
    (ds : n < d {q,s}) (large : n < d {q,p,r}) :
    d {q,s,r} ≤ n + 3 := by
  have hit (X) (high : n < d X) : q ∈ X.image w := by
    by_contra bad
    have := (zero _).mpr bad
    have := pay X
    omega
  have reach : w r = q := by
    have a := hit _ large
    rw [Finset.pair_comm p r, Finset.insert_comm q, Finset.image_insert] at a
    exact ((Finset.mem_insert.mp a).resolve_right miss).symm
  have b := pay (insert r {q,s})
  rw [Finset.image_insert, reach,
    Finset.insert_eq_of_mem (hit _ ds), Finset.insert_comm r q, Finset.pair_comm r s] at b
  have := pair (({q,s} : Finset (Fin 7)).image w)
    (Finset.card_image_le.trans Finset.card_le_two)
  omega

private lemma descendWord (d : Finset (Fin 7) → ℕ) (q : Fin 7)
    (G : (Fin 7 → Fin 7) → Prop)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pay : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (X) (small : d X < 13) :
    ∃ w : Fin 7 → Fin 7, q ∉ X.image w ∧ ∀ Y, d Y ≤ d X + d (Y.image w) := by
  generalize e : d X = n at *
  induction n generalizing X with
  | zero =>
    refine ⟨id,?_,?_⟩
    · rw [Finset.image_id]
      exact (zero _).mp e
    intro Y
    simp
  | succ n ih =>
    obtain ⟨f,hf,ef⟩ := down X (by omega) (by omega)
    obtain ⟨w,miss,cost⟩ := ih _ (show d (X.image f) = n by omega) (by omega)
    refine ⟨w ∘ f,by rwa [Finset.image_image] at miss,?_⟩
    intro Y
    have h := cost (Y.image f)
    rw [Finset.image_image] at h
    have := pay f hf Y
    omega

private lemma shape (d : Finset (Fin 7) → ℕ) (q : Fin 7)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (m : Fin 7 → Fin 7) (mq : m q ≠ q)
    (pay : ∀ X, d X ≤ 1 + d (X.image m))
    (X : Finset (Fin 7)) (size : X.card ≤ 3) (rich : 5 ≤ d X) :
    ∃ p r, m p = q ∧ (r ≠ q ∧ ¬ m r = q) ∧ X = {q,p,r} := by
  have qX : q ∈ X := by
    by_contra bad
    have := (zero _).mpr bad
    omega
  have h := pay X
  have qY : q ∈ X.image m := by
    by_contra bad
    have := (zero _).mpr bad
    omega
  obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp qY
  have pq : q ≠ p := fun e => mq (e.symm ▸ ep)
  have ex : ∃ r ∈ X, r ≠ q ∧ ¬ m r = q := by
    by_contra! no
    have sub : X.image m ⊆ {q,m q} := by
      intro u hu
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
      by_cases e : r = q
      · simp [e]
      simp [no r hr e]
    have := pair _ ((Finset.card_le_card sub).trans Finset.card_le_two)
    omega
  obtain ⟨r,hr,nr,mr⟩ := ex
  have pr : p ≠ r := fun e => mr (e ▸ ep)
  refine ⟨p,r,ep,⟨nr,mr⟩,Eq.symm (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset qX (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr))) ?_)⟩
  rw [Finset.card_insert_of_notMem (by simp [pq,Ne.symm nr]),Finset.card_pair pr]
  exact size

private lemma outer (d : Finset (Fin 7) → ℕ) (q : Fin 7)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (m : Fin 7 → Fin 7) (pay : ∀ X, d X ≤ 1 + d (X.image m))
    (u r : Fin 7) (eu : m u = q) (hu : 5 ≤ d {q,u,r}) :
    r ≠ q ∧ ¬ m r = q := by
  have h := pay {q,u,r}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,eu] at h
  have bnd := pair _ (show ({m q,q} : Finset (Fin 7)).card ≤ 2 from Finset.card_le_two)
  constructor
  · intro e
    rw [e,Finset.pair_comm q,Finset.insert_idem] at h
    rw [e] at hu;omega
  intro e
  rw [e,Finset.pair_eq_singleton] at h;omega


section Movers
variable (q : Fin 7) (d : Finset (Fin 7) → ℕ) (G : (Fin 7 → Fin 7) → Prop)

-- A moving letter has four non-fibre inputs, with distinct images.
private lemma outsideSet (m : Fin 7 → Fin 7) (mq : m q ≠ q)
    (size : (Finset.univ.filter fun p => m p ≠ q).card = 4)
    (rank : 5 ≤ (Finset.univ.image m).card) :
    ∃ R : Finset (Fin 7), R.card = 3 ∧ (∀ i, i ∈ R ↔ i ≠ q ∧ m i ≠ q) ∧
      ∀ i ∈ R, ∀ j, m j = m i → j = i := by
  let V := Finset.univ.filter fun p => m p ≠ q
  have vq : q ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,mq⟩
  have cv : V.card = 4 := size
  have sub : Finset.univ.image m ⊆ insert q (V.image m) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    by_cases eq : m i = q
    · exact Finset.mem_insert.mpr (.inl eq)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,eq⟩)))
  have inj : Set.InjOn m (V : Set (Fin 7)) := by
    apply Finset.card_image_iff.mp
    have := Finset.card_le_card sub
    have := Finset.card_insert_le q (V.image m)
    have h : (V.image m).card ≤ V.card := Finset.card_image_le
    omega
  refine ⟨V.erase q,by rw [Finset.card_erase_of_mem vq,cv],fun i => by simp [V],?_⟩
  intro i hi j e
  have iv := Finset.mem_of_mem_erase hi
  exact inj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [e];exact (Finset.mem_filter.mp iv).2⟩) iv e

private lemma hitPair (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (m : Fin 7 → Fin 7) (pay : ∀ X, d X ≤ 1 + d (X.image m))
    (X : Finset (Fin 7)) (high : 2 ≤ d X) :
    q ∈ X ∧ (∃ p ∈ X, m p = q) ∧ ({q,m q} : Finset (Fin 7)) ⊆ X.image m := by
  have a : q ∈ X := by
    by_contra no;have := (zero _).mpr no;omega
  have b : q ∈ X.image m := by
    by_contra no;have := (zero _).mpr no;have := pay X;omega
  exact ⟨a,Finset.mem_image.mp b,Finset.insert_subset b
    (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ a))⟩

private lemma whole (q u r : Fin 7) (ne : u ≠ q) (nq : r ≠ q) (nu : r ≠ u) :
    ({q,u,r} : Finset (Fin 7)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [Ne.symm ne,Ne.symm nq]),Finset.card_pair nu.symm]

private lemma threeBlocks {k : ℕ} (δ : Aut 7 k) (hs : Strong δ) (hr : ∃ w, Reset δ w)
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (m : Fin 7 → Fin 7) (mq : m q ≠ q) (back : m (m q) = q)
    (pay : ∀ X, d X ≤ 1 + d (X.image m))
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (R : Finset (Fin 7)) (cr : R.card = 3) (mem : ∀ i, i ∈ R ↔ i ≠ q ∧ m i ≠ q)
    (T : Finset (Fin 7)) (ct : T.card ≤ 3) (high : 9 ≤ d T) :
    3 ≤ d {q,m q} := by
  by_contra! low
  obtain ⟨r,rr⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  obtain ⟨nq,ne⟩ := (mem _).mp rr
  have nu : r ≠ m q := by intro e;exact ne (by rw [e,back])
  let π := fun i => if i = q then q else if m i = q then m q else r
  let I : Finset (Fin 7) := {q,m q,r}
  have cI : I.card = 3 := whole q (m q) r mq nq nu
  have onto : I ⊆ Finset.univ.image π := by
    refine Finset.insert_subset (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,by simp [π]⟩)
      (Finset.insert_subset (Finset.mem_image.mpr ⟨m q,Finset.mem_univ _,by simp [π,mq,back]⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,by simp [π,nq,ne]⟩)))
  have need (X : Finset (Fin 7)) (_ : X.card ≤ I.card) (rich : 4 ≤ d X) : I ⊆ X.image π := by
    obtain ⟨qx,⟨p,hp,ep⟩,_⟩ := hitPair q d zero m pay X (by omega)
    have pq : p ≠ q := by intro e;exact mq (e ▸ ep)
    refine Finset.insert_subset (Finset.mem_image.mpr ⟨q,qx,by simp [π]⟩)
      (Finset.insert_subset (Finset.mem_image.mpr ⟨p,hp,by simp [π,pq,ep]⟩)
        (Finset.singleton_subset_iff.mpr ?_))
    by_contra no
    have sub : X.image m ⊆ {q,m q} := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      by_cases a : i = q
      · simp [a]
      by_cases b : m i = q
      · simp [b]
      exact (no (Finset.mem_image.mpr ⟨i,hi,by simp [π,a,b]⟩)).elim
    have := mono _ _ sub
    have := pay X
    omega
  have := blocks δ hs hr d step π I I 4 (by omega) (Finset.Subset.refl _) onto need T (by omega)
  omega


private lemma sameLevel (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (pay : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (p s r : Fin 7) (a : 6 ≤ d {q,p,r}) (b : 6 ≤ d {q,s,r}) :
    d {q,p} = d {q,s} := by
  have le (x y : Fin 7) (u : 6 ≤ d {q,x,r}) (v : 6 ≤ d {q,y,r}) : d {q,y} ≤ d {q,x} := by
    by_contra! lt
    have := pair _ (show ({q,y} : Finset (Fin 7)).card ≤ 2 from Finset.card_le_two)
    obtain ⟨w,miss,c⟩ := descendWord d q G zero pay down {q,x} (by omega)
    have := separate d q zero pair w _ c x y r miss lt (by omega)
    omega
  exact le_antisymm (le s p b a) (le p s a b)

-- Two external inputs with long enough forward orbits have to
-- fill a two-element set on which their images are injective.
private lemma forceFixed (R : Finset (Fin 7)) (cr : R.card = 3)
    (m : Fin 7 → Fin 7) (one : ∀ i ∈ R, ∀ j, m j = m i → j = i)
    (a r : Fin 7) (ar : a ∈ R) (rr : r ∈ R) (ra : r ≠ a)
    (ma : m a ∈ R) (mr : m r ∈ R) (na : m a ≠ a) (nr : m r ≠ a) :
    ∀ i, m (m i) ∈ R → m (m i) ≠ a → m i = a ∨ m i = r := by
  have am : m a ≠ m r := fun h => ra (one a ar r h.symm)
  have full : ({a,m a,m r} : Finset (Fin 7)) = R := by
    apply Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ar (Finset.insert_subset ma (Finset.singleton_subset_iff.mpr mr)))
    rw [cr,whole a (m a) (m r) na nr am.symm]
  intro i hi ne
  rw [← full,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi.resolve_left ne with h|h
  · exact .inl (one a ar _ h)
  exact .inr (one r rr _ h)

set_option maxHeartbeats 1100000 in
private lemma noNine (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (pay : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (back : ∀ m, G m → m q ≠ q → ∀ n, G n → n q ≠ q → n (m q) = q)
    (supp : ∀ p, 2 ≤ d {q,p} ↔ ∀ g, G g → g q ≠ q → g p = q)
    (every : ∀ n, G n → n q ≠ q → 3 ≤ d {q,n q})
    (m : Fin 7 → Fin 7) (gm : G m) (mq : m q ≠ q)
    (R : Finset (Fin 7)) (cr : R.card = 3) (mem : ∀ i, i ∈ R ↔ i ≠ q ∧ m i ≠ q)
    (one : ∀ i ∈ R, ∀ j, m j = m i → j = i)
    (T : Finset (Fin 7)) (ct : T.card ≤ 3) (high : 9 ≤ d T) : False := by
  have em := pay m gm
  have mm := back m gm mq m gm mq
  have dy : d {q,m q} = 3 := le_antisymm (pair _ Finset.card_le_two) (every m gm mq)
  have actM (p r) (hp : m p = q) : d {q,p,r} ≤ 1 + d {q,m q,m r} := by
    have h := em {q,p,r}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,hp,Finset.insert_comm (m q) q] at h
    exact h
  obtain ⟨p,t,ep,rt,eT⟩ := shape d q zero pair m mq em T ct (by omega)
  rw [eT] at high
  let r := m t
  have big : 8 ≤ d {q,m q,r} := by
    have h := actM p t ep
    unfold r;omega
  obtain ⟨g,gg,hg⟩ := down {q,m q} (by omega) (by omega)
  rw [Finset.image_insert,Finset.image_singleton] at hg
  have gq : g q = q := by
    by_contra bad
    have := every g gg bad
    rw [back m gm mq g gg bad,Finset.pair_comm (g q) q] at hg
    omega
  rw [gq] at hg
  let x := g (m q)
  let a := g r
  have dx : d {q,x} = 2 := by unfold x;omega
  have mx := (supp x).mp dx.ge m gm mq
  have xa : 7 ≤ d {q,x,a} := by
    have u := pay g gg {q,m q,r}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,gq] at u
    unfold x a;omega
  have extR (i) (hi : 6 ≤ d {q,m q,i}) : i ∈ R ∧ i ≠ a := by
    refine ⟨(mem i).mpr (outer d q pair m em _ _ mm (by omega)),?_⟩
    intro e
    rw [e] at hi
    have := sameLevel q d G zero pair pay down x (m q) a (by omega) hi
    omega
  have ar := (mem a).mpr (outer d q pair m em x a mx (by omega))
  obtain ⟨rr,ra⟩ := extR r (by omega)
  obtain ⟨ma,na⟩ := extR (m a) (by have := actM x a mx;omega)
  have r1 := actM (m q) r mm
  obtain ⟨mr,nr⟩ := extR (m r) (by omega)
  have force := forceFixed R cr m one a r ar rr ra ma mr na nr
  obtain ⟨mmr,nnr⟩ := extR (m (m r)) (by have := actM (m q) (m r) mm;omega)
  have fix := (force r mmr nnr).resolve_left nr
  have tr : t = r := one r rr t fix.symm
  have hT := pay g gg T
  have cu : (T.image g).card ≤ 3 := Finset.card_image_le.trans ct
  have l : 9 ≤ d T := by rw [eT];exact high
  obtain ⟨u,v,eu,_,ev⟩ := shape d q zero pair m mq em _ cu (by omega)
  have av : a = v := by
    have e : a ∈ T.image g := Finset.mem_image_of_mem _ (show r ∈ T by rw [eT,tr];simp)
    rw [ev,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at e
    have out := (mem a).mp ar
    exact (e.resolve_left out.1).resolve_left (fun h => out.2 (h.symm ▸ eu))
  rw [ev,← av] at hT
  rw [← eT] at high
  have i := actM u a eu
  have j := actM (m q) (m a) mm
  obtain ⟨mma,nna⟩ := extR (m (m a)) (by omega)
  have eq := (force a mma nna).resolve_left na
  exact ra (one a ar r (fix.trans eq.symm))

-- Five is the largest possible support of triples with a fixed
-- external point. A saturated orbit forces all three inner pairs
-- to have equal cost, and then the support would have to grow again.
set_option maxHeartbeats 900000 in
private lemma saturated {k : ℕ} (δ : Aut 7 k) (hs : Strong δ)
    (step : ∀ i X, d X ≤ 1 + d (X.image (fun p => δ p i)))
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (pay : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (back : ∀ m, G m → m q ≠ q → ∀ n, G n → n q ≠ q → n (m q) = q)
    (supp : ∀ p, 2 ≤ d {q,p} ↔ ∀ g, G g → g q ≠ q → g p = q)
    (m n : Fin 7 → Fin 7) (gm : G m) (gn : G n) (mq : m q ≠ q) (nq : n q ≠ q)
    (cm : (Finset.univ.filter fun p => m p ≠ q).card = 4)
    (a : Fin 7) (aq : a ≠ q) (ma : m a ≠ q)
    (cost : 8 ≤ d {q,m q,a})
    (other : ∀ r, r ≠ q → m r ≠ q → r ≠ a → d {q,m q,m r} ≤ 3 ∨ n (m r) = q) :
    False := by
  classical
  have mm := back m gm mq m gm mq
  have nm := back m gm mq n gn nq
  have mn := back n gn nq m gm mq
  have ay : a ≠ m q := by intro e;exact ma (by rw [e,mm])
  let T : Finset (Fin 7) := {q,m q,a}
  have ct : T.card = 3 := whole _ _ _ mq aq ay
  let E := Finset.univ.filter fun i => m i = q
  have ce : E.card = 3 := by
    have eq : Eᶜ = Finset.univ.filter fun p => m p ≠ q := by ext; simp [E]
    rw [← eq,Finset.card_compl,Fintype.card_fin] at cm
    omega
  let K := insert q (insert a E)
  have ck : K.card = 5 := by
    unfold K
    rw [Finset.card_insert_of_notMem (by simp [E,mq,aq.symm]),
        Finset.card_insert_of_notMem (by simp [E,ma]),ce]
  have em := pay m gm
  have only (X : Finset (Fin 7)) (c : X.card ≤ 3) (h : 5 ≤ d X)
      (bound : 2 + d {q,n q} < d X) : ∃ p ∈ E, X = {q,p,a} := by
    obtain ⟨p,r,ep,⟨rq,mr⟩,e⟩ := shape d q zero pair m mq em X c h
    refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ep⟩,?_⟩
    by_cases ea : r = a
    · rw [e,ea]
    have u := em X
    rw [e] at h u bound
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,ep,Finset.insert_comm (m q) q] at u
    rcases other r rq mr ea with low|hit
    · omega
    have v := pay n gn {q,m q,m r}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,nm,hit,
      Finset.pair_eq_singleton,Finset.pair_comm (n q) q] at v
    omega
  have reach (j : ℕ) (jl : j ≤ 3) (lim : 2 + d {q,n q} < 8 - j) (w : List (Fin k))
      (l : w.length ≤ j) : ∃ p ∈ E, T.image (act δ w) = {q,p,a} ∧ 8 - j ≤ d {q,p,a} := by
    have v := steps δ d step w T
    have dt : 8 ≤ d T := cost
    have s : (T.image (act δ w)).card ≤ 3 := Finset.card_image_le.trans ct.le
    obtain ⟨p,hp,e⟩ := only _ s (by omega) (by omega)
    exact ⟨p,hp,e,by rw [← e];omega⟩
  have ne := Finset.card_pos.mp (by omega : 0 < T.card)
  have up := pair _ (show ({q,n q} : Finset (Fin 7)).card ≤ 2 from Finset.card_le_two)
  have allE (p) (ep : m p = q) : 6 ≤ d {q,p,a} := by
    by_contra! small
    have pk : p ∈ K := by simp [K,E,ep]
    have reach' := grow δ hs T ne 2 (K.erase p) (by
      intro i hi w l
      obtain ⟨s,es,e,h⟩ := reach 2 (by decide) (by omega) w l
      have sp : s ≠ p := by intro eq;rw [eq] at h;omega
      have qp : q ≠ p := by intro eq;exact mq (eq.symm ▸ ep)
      have ap : a ≠ p := by intro eq;exact ma (eq.symm ▸ ep)
      have v := Finset.mem_image_of_mem (act δ w) hi
      rw [e] at v
      simp only [Finset.mem_insert,Finset.mem_singleton] at v
      rcases v with u|u|u <;> rw [u] <;> simp [K,qp,ap,sp,es])
    rw [Finset.card_erase_of_mem pk] at reach'
    omega
  have low : d {q,n q} ≤ 2 := by
    by_contra! big
    obtain ⟨f,gf,ef⟩ := down {q,n q} (by omega) (by omega)
    rw [Finset.image_insert,Finset.image_singleton] at ef
    have u : ∃ p, d {q,p} = 2 := by
      by_cases eq : f q = q
      · rw [eq] at ef; exact ⟨f (n q),by omega⟩
      rw [back n gn nq f gf eq,Finset.pair_comm (f q) q] at ef
      exact ⟨f q,by omega⟩
    obtain ⟨p,ep⟩ := u
    have mp := (supp p).mp ep.ge m gm mq
    have := sameLevel q d G zero pair pay down p (n q) a (allE p mp) (allE _ mn)
    omega
  have reach' := grow δ hs T ne 3 K (by
    intro i hi w l
    obtain ⟨s,es,e,_⟩ := reach 3 (by decide) (by omega) w l
    have v := Finset.mem_image_of_mem (act δ w) hi
    rw [e] at v
    simp only [Finset.mem_insert,Finset.mem_singleton] at v
    rcases v with u|u|u <;> rw [u] <;> simp [K,es])
  omega

-- From high cost and the coverage of the two external states one
-- recovers the whole four-point set, even after a short return.
private lemma lock (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (m : Fin 7 → Fin 7) (em : ∀ X, d X ≤ 1 + d (X.image m))
    (N S T : Finset (Fin 7)) (es : S = insert q (insert (m q) N))
    (cs : S.card = 4)
    (mn : N.image m = N)
    (unique : ∀ X, X ⊆ S → X.card ≤ 3 → 4 ≤ d X → X = T)
    (Y Z : Finset (Fin 7)) (b : Fin 7) (bs : b ∈ S) (bt : b ∉ T)
    (u : Fin 7) (eq : Y = insert u Z) (inc : N ⊆ Y) (cy : Y.card ≤ 4)
    (cz : Z.card ≤ 3) (hy : 2 ≤ d Y) (hz : 5 ≤ d Z) : m u = b := by
  have full : Y.image m = S := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · have hit := (hitPair q d zero m em Y hy).2.2
      have su : N ⊆ Y.image m := mn ▸ Finset.image_mono m inc
      rw [es]
      exact Finset.insert_subset (hit (by simp)) (Finset.insert_subset (hit (by simp)) su)
    exact (Finset.card_image_le.trans cy).trans cs.ge
  have sub : Z.image m ⊆ S := by
    rw [← full]
    exact Finset.image_mono m (by rw [eq];exact Finset.subset_insert _ _)
  have equal := unique (Z.image m) sub (Finset.card_image_le.trans cz) (by have := em Z;omega)
  have h : b ∈ Y.image m := full.symm ▸ bs
  rw [eq,Finset.image_insert,equal] at h
  exact ((Finset.mem_insert.mp h).resolve_right bt).symm

set_option maxHeartbeats 1000000 in
private lemma noTwin (top : d Finset.univ = 13)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 8)
    (pay : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (cuts : ∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, G f ∧ (f p.1, f p.2) ∉ C)
    (back : ∀ m, G m → m q ≠ q → ∀ n, G n → n q ≠ q → n (m q) = q)
    (supp : ∀ p, 2 ≤ d {q,p} ↔ ∀ g, G g → g q ≠ q → g p = q)
    (m n : Fin 7 → Fin 7) (gm : G m) (gn : G n) (mq : m q ≠ q) (nq : n q ≠ q)
    (cm : (Finset.univ.filter fun p => m p ≠ q).card = 4)
    (rank : 5 ≤ (Finset.univ.image m).card)
    (N : Finset (Fin 7)) (cn : N.card = 2)
    (out : ∀ i ∈ N, i ≠ q ∧ m i ≠ q)
    (one : ∀ i ∈ N, ∀ j, m j = m i → j = i)
    (two : ∀ i ∈ N, ∀ j, n j = n i → j = i)
    (mn : N.image m = N) (nn : N.image n = N)
    (small : ∀ i, m (n i) = q ∨ m (n i) = m q ∨ m (n i) ∈ N)
    (extra : ∀ i, i ≠ q → m i ≠ q → i ∉ N → n (m i) = q) : False := by
  classical
  obtain ⟨k,δ,hs,hr,mem⟩ := realize G cuts
  have step (i) := pay _ ((mem _).mpr ⟨i,rfl⟩)
  have drop (X) (lo : 0 < d X) (hi : d X < 13) :
      ∃ i, d X = 1 + d (X.image (fun p => δ p i)) := by
    obtain ⟨f,gf,ef⟩ := down X lo hi
    obtain ⟨i,rfl⟩ := (mem _).mp gf
    exact ⟨i,ef⟩
  let S := insert q (insert (m q) N)
  have mm := back m gm mq m gm mq
  have qn : q ∉ N := fun h => (out _ h).1 rfl
  have yn : m q ∉ N := fun h => (out _ h).2 mm
  have cs : S.card = 4 := by
    unfold S
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm mq,qn]),Finset.card_insert_of_notMem yn,cn]
  let f := m ∘ n
  have inc (X : Finset (Fin 7)) : X.image f ⊆ S := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    simpa only [S,Finset.mem_insert,Function.comp_apply,f] using small j
  have cost (X) : d X ≤ 2 + d (X.image f) := by
    have u := pay n gn X
    have v := pay m gm (X.image n)
    rw [Finset.image_image] at v
    unfold f
    omega
  have high : 11 ≤ d S := by
    have := mono _ _ (inc Finset.univ)
    have := cost Finset.univ
    omega
  have normal (i) (hi : i ∈ N) : m i ∈ N := mn ▸ Finset.mem_image_of_mem m hi
  have normal' (i) (hi : i ∈ N) : n i ∈ N := nn ▸ Finset.mem_image_of_mem n hi
  have force (X) (full : X.image f = S) : N ⊆ X := by
    intro i hi
    have v : f i ∈ S := Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr
      (.inr (normal _ (normal' i hi)))))
    rw [← full] at v
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp v
    exact two i hi j (one _ (normal' i hi) (n j) e) ▸ hj
  have cover (X) (rich : 2 ≤ d X) (full : X.image f = S) : S ⊆ X.image m := by
    have hit := (hitPair q d zero m (pay m gm) X rich).2.2
    have su : N ⊆ X.image m := mn ▸ Finset.image_mono m (force _ full)
    exact Finset.insert_subset (hit (by simp)) (Finset.insert_subset (hit (by simp)) su)
  have good (X : Finset (Fin 7)) (sub : X ⊆ S) (bad : X ≠ S) : X.card ≤ 3 := by
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,bad⟩)
    omega
  have ex : ∃ T : Finset (Fin 7), T ⊆ S ∧ T.card ≤ 3 ∧ 6 ≤ d T := by
    by_contra! no
    have need (X : Finset (Fin 7)) (_ : X.card ≤ S.card) (h : 8 ≤ d X) : S ⊆ X.image m := by
      apply cover X (by omega)
      by_contra ne
      have := no _ (inc X) (good _ (inc X) ne)
      have := cost X
      omega
    have here : S ⊆ Finset.univ.image m := by
      apply cover Finset.univ (by omega)
      by_contra ne
      have := no _ (inc Finset.univ) (good _ (inc Finset.univ) ne)
      have := cost Finset.univ
      omega
    have := blocks δ hs hr d step m S (Finset.univ.image m) 8 (by omega)
      here (Finset.Subset.refl _) need S le_rfl
    omega
  obtain ⟨T,ts,ct,ht⟩ := ex
  have card (Y : Finset (Fin 7)) (sm : Y.card ≤ 3) (rich : 4 ≤ d Y) : Y.card = 3 := by
    by_contra bad
    have := pair Y (by omega)
    omega
  have t3 := card T ct (by omega)
  have unique (Y : Finset (Fin 7)) (ys : Y ⊆ S) (cy : Y.card ≤ 3) (hy : 4 ≤ d Y) : Y = T := by
    by_contra ne
    obtain ⟨i,rfl⟩ := (mem m).mp gm
    exact uniqueTriple δ d q hs step zero tri drop i mq cm S high cs pair
      Y T ys ts (card _ cy hy) t3 hy (by omega) ne
  have em := pay m gm
  obtain ⟨p,a,ep,⟨aq,ma⟩,et⟩ := shape d q zero pair m mq em T ct (by omega)
  have loc (t) (h : t ∈ S) : t = q ∨ t = m q ∨ t ∈ N := by simpa [S] using h
  have py : p = m q := by
    rcases loc p (ts (by rw [et];simp)) with e|e|e
    · exact (mq (e ▸ ep)).elim
    · exact e
    exact ((out _ e).2 ep).elim
  rw [py] at et
  have an : a ∈ N := by
    rcases loc a (ts (by rw [et];simp)) with e|e|e
    · exact (aq e).elim
    · exact (ma (by rw [e,mm])).elim
    exact e
  have only (i) (hi : i ∈ N) (ti : i ∈ T) : i = a := by
    rw [et,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at ti
    exact (ti.resolve_left (out _ hi).1).resolve_left (fun e => yn (e ▸ hi))
  have fixed : m a = a := by
    have ret : T.image m ⊆ S := by
      rw [et,Finset.image_insert,Finset.image_insert,Finset.image_singleton,mm]
      apply Finset.insert_subset (by simp [S])
      exact Finset.insert_subset (by simp [S]) (Finset.singleton_subset_iff.mpr
        (by simp [S,normal _ an]))
    have u := unique _ ret (Finset.card_image_le.trans ct) (by have := em T;omega)
    exact only _ (normal a an) (u ▸ Finset.mem_image_of_mem m (by rw [et];simp : a ∈ T))
  by_cases fullT : 8 ≤ d T
  · apply saturated q d G δ hs step zero pair pay down back supp m n gm gn mq nq cm a aq ma
      (by rw [← et];exact fullT)
    intro r rq mr ra
    by_cases rn : r ∈ N
    · left
      by_contra! u
      have sub : ({q,m q,m r} : Finset (Fin 7)) ⊆ S := by
        exact Finset.insert_subset (by simp [S]) (Finset.insert_subset (by simp [S])
          (Finset.singleton_subset_iff.mpr (by simp [S,normal _ rn])))
      have eq := unique _ sub ((Finset.card_insert_le q _).trans
        (Nat.add_le_add_right Finset.card_le_two 1)) u
      have eq' := only _ (normal _ rn) (by rw [← eq];simp)
      exact ra (one a an r (eq'.trans fixed.symm))
    exact .inr (extra r rq mr rn)
  obtain ⟨b,bs,bt⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : T.card < S.card)
  have eqS : S = insert b T := (Finset.eq_of_subset_of_card_le (Finset.insert_subset bs ts)
    (by rw [Finset.card_insert_of_notMem bt,t3,cs])).symm
  have bn : b ∈ N := by
    rcases loc b bs with e|e|e
    · exact (bt (by rw [e,et];simp)).elim
    · exact (bt (by rw [e,et];simp)).elim
    exact e
  have keep := lock q d zero m em N S T rfl cs mn unique
  have mb := keep S T b bs bt b eqS (by
    intro i hi;exact Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr (.inr hi))))
    cs.le ct (by omega) (by omega)
  have stay (g) (gg : G g) : g b = b := by
    have s := pay g gg S
    have t := pay g gg T
    have full : (S.image g).image f = S := by
      by_contra no
      have eq := unique _ (inc _) (good _ (inc _) no) (by have := cost (S.image g);omega)
      have u := cost (S.image g)
      rw [eq] at u
      omega
    have eq : S.image g = insert (g b) (T.image g) := by rw [eqS,Finset.image_insert]
    have u := keep _ _ b bs bt (g b) eq (force _ full) (Finset.card_image_le.trans cs.le)
      (Finset.card_image_le.trans ct) (by omega) (by omega)
    exact one b bn _ (u.trans mb.symm)
  obtain ⟨p,hp,g,gg,out'⟩ := cuts q {(b,b)} (Finset.singleton_nonempty _)
    (by simp [Ne.symm (out _ bn).1])
  rw [Finset.mem_singleton.mp hp] at out'
  exact out' (by simp [stay g gg])

-- The consecutive images under n, m and n are large. At least
-- two external points must be passed from n to m, and if there
-- are only two, both must still be external for n after applying m.
private lemma overlap (top : d Finset.univ = 13)
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 8)
    (m n : Fin 7 → Fin 7)
    (em : ∀ X, d X ≤ 1 + d (X.image m))
    (en : ∀ X, d X ≤ 1 + d (X.image n))
    (nm : n (m q) = q) (mn : m (n q) = q)
    (R U : Finset (Fin 7)) (erm : ∀ i, i ∈ R ↔ i ≠ q ∧ m i ≠ q)
    (ern : ∀ i, i ∈ U ↔ i ≠ q ∧ n i ≠ q)
    (N : Finset (Fin 7)) (defN : N = U.image n ∩ R) :
    2 ≤ N.card ∧
    (N.card = 2 → N = R.image m ∩ U → N.image m = N) ∧
    (∀ i, m (n i) = q ∨ m (n i) = m q ∨ m (n i) ∈ N.image m) := by
  have small (i) : m (n i) = q ∨ m (n i) = m q ∨ m (n i) ∈ N.image m := by
    by_cases iq : i = q
    · exact .inl (by rw [iq,mn])
    by_cases ni : n i = q
    · exact .inr (.inl (by rw [ni]))
    by_cases ni' : m (n i) = q
    · exact .inl ni'
    refine .inr (.inr (Finset.mem_image_of_mem _ ?_))
    rw [defN]
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ ((ern i).mpr ⟨iq,ni⟩),
      (erm _).mpr ⟨ni,ni'⟩⟩
  let S := insert q (insert (m q) (N.image m))
  have sub : (Finset.univ.image n).image m ⊆ S := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    simpa only [S,Finset.mem_insert] using small i
  have high : 11 ≤ d S := by
    have := mono _ _ sub
    have := en Finset.univ
    have := em (Finset.univ.image n)
    omega
  let L := N.image m ∩ U
  have sub' : S.image n ⊆ insert q (insert (n q) (L.image n)) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    simp only [S,Finset.mem_insert] at hi ⊢
    rcases hi with h|h|h
    · exact .inr (.inl (congrArg n h))
    · exact .inl (by rw [h,nm])
    by_cases iq : i = q
    · exact .inr (.inl (congrArg n iq))
    by_cases eq : n i = q
    · exact .inl eq
    exact .inr (.inr (Finset.mem_image_of_mem n (Finset.mem_inter.mpr ⟨h,(ern i).mpr ⟨iq,eq⟩⟩)))
  have cl : 2 ≤ L.card := by
    by_contra! low
    have l : (L.image n).card ≤ L.card := Finset.card_image_le
    have := Finset.card_insert_le (n q) (L.image n)
    have := Finset.card_insert_le q (insert (n q) (L.image n))
    have := Finset.card_le_card sub'
    have := tri (S.image n) (by omega)
    have := en S
    omega
  have subL : L ⊆ N.image m := Finset.inter_subset_left
  have l := Finset.card_le_card subL
  have i : (N.image m).card ≤ N.card := Finset.card_image_le
  refine ⟨by omega,?_,small⟩
  intro cN rev
  have eq : L = N.image m := Finset.eq_of_subset_of_card_le subL (by omega)
  have nr : N ⊆ R := by rw [defN];exact Finset.inter_subset_right
  have inU : N.image m ⊆ U := eq ▸ (show L ⊆ U from Finset.inter_subset_right)
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  intro p hp
  rw [rev]
  exact Finset.mem_inter.mpr ⟨Finset.image_mono m nr hp,inU hp⟩

set_option maxHeartbeats 1000000 in
private lemma permutations (top : d Finset.univ = 13)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 8)
    (pay : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (cuts : ∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, G f ∧ (f p.1, f p.2) ∉ C)
    (back : ∀ m, G m → m q ≠ q → ∀ n, G n → n q ≠ q → n (m q) = q)
    (supp : ∀ p, 2 ≤ d {q,p} ↔ ∀ g, G g → g q ≠ q → g p = q)
    (frame : ∀ m, G m → m q ≠ q →
      (Finset.univ.filter fun p => m p ≠ q).card = 4 ∧ 5 ≤ (Finset.univ.image m).card)
    (existsM : ∃ m, G m ∧ m q ≠ q) :
    ∃ E R : Finset (Fin 7), E.card = 3 ∧ R.card = 3 ∧
      (∀ i, i ∈ R ↔ i ≠ q ∧ i ∉ E) ∧
      (∀ p, p ∈ E ↔ 2 ≤ d {q,p}) ∧
      (∀ m, G m → m q ≠ q → m q ∈ E ∧ (∀ p, m p = q ↔ p ∈ E) ∧ R.image m = R) := by
  classical
  have avoid (m n) (gm : G m) (gn : G n) (mq : m q ≠ q) (nq : n q ≠ q)
      (R U : Finset (Fin 7)) (erm : ∀ i, i ∈ R ↔ i ≠ q ∧ m i ≠ q)
      (ern : ∀ i, i ∈ U ↔ i ≠ q ∧ n i ≠ q)
      (N : Finset (Fin 7)) (defN : N = U.image n ∩ R) (rev : N = R.image m ∩ U) :
      3 ≤ N.card := by
    obtain ⟨lower,preserve,small⟩ := overlap q d top mono tri m n (pay m gm) (pay n gn)
      (back m gm mq n gn nq) (back n gn nq m gm mq) R U erm ern N defN
    by_contra! few
    have cn : N.card = 2 := by omega
    have mn := preserve cn rev
    have nn := (overlap q d top mono tri n m (pay n gn) (pay m gm)
      (back n gn nq m gm mq) (back m gm mq n gn nq) U R ern erm N rev).2.1 cn defN
    rw [mn] at small
    obtain ⟨cm,rm⟩ := frame m gm mq
    obtain ⟨cf,rn⟩ := frame n gn nq
    obtain ⟨_,_,eM,iM⟩ := outsideSet q m mq cm rm
    obtain ⟨_,_,eN,iN⟩ := outsideSet q n nq cf rn
    have extM (i) (hi : i ∈ N) := (erm i).mp
      ((Finset.mem_inter.mp (defN ▸ hi : i ∈ U.image n ∩ R)).2)
    have extN (i) (hi : i ∈ N) := (ern i).mp
      ((Finset.mem_inter.mp (rev ▸ hi : i ∈ R.image m ∩ U)).2)
    have one (i) (hi : i ∈ N) := iM i ((eM i).mpr (extM i hi))
    have two (i) (hi : i ∈ N) := iN i ((eN i).mpr (extN i hi))
    apply noTwin q d G top zero mono pair tri pay down cuts back supp m n gm gn mq nq cm rm N
      cn extM one two mn nn small
    intro i iq mi o
    by_contra bad
    have mem : m i ∈ N := by
      rw [rev]
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ ((erm i).mpr ⟨iq,mi⟩),
        (ern _).mpr ⟨mi,bad⟩⟩
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp (mn.symm ▸ mem : m i ∈ N.image m)
    exact o (one j hj i eq.symm ▸ hj)
  have perm (m) (gm : G m) (mq : m q ≠ q) (R : Finset (Fin 7)) (cr : R.card = 3)
      (e : ∀ i, i ∈ R ↔ i ≠ q ∧ m i ≠ q) : R.image m = R := by
    have c := avoid m m gm gm mq mq R R e e _ rfl rfl
    have eq : R.image m ∩ R = R := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by omega)
    have sub : R ⊆ R.image m := by
      intro i hi
      exact (Finset.mem_inter.mp (eq.symm ▸ hi : i ∈ R.image m ∩ R)).1
    exact (Finset.eq_of_subset_of_card_le sub Finset.card_image_le).symm
  obtain ⟨m,gm,mq⟩ := existsM
  obtain ⟨cm,rm⟩ := frame m gm mq
  obtain ⟨R,cr,erm,_⟩ := outsideSet q m mq cm rm
  have fixed := perm m gm mq R cr erm
  let E := Finset.univ.filter fun i => m i = q
  have ce : E.card = 3 := by
    have eq : Eᶜ = Finset.univ.filter fun p => m p ≠ q := by ext; simp [E]
    rw [← eq,Finset.card_compl,Fintype.card_fin] at cm
    omega
  have agree (n) (gn : G n) (nq : n q ≠ q) :
      (∀ p, n p = q ↔ p ∈ E) ∧ R.image n = R := by
    obtain ⟨cn,rn⟩ := frame n gn nq
    obtain ⟨U,cu,ern,_⟩ := outsideSet q n nq cn rn
    have pn := perm n gn nq U cu ern
    have c := avoid m n gm gn mq nq R U erm ern (U ∩ R) (by rw [pn])
      (by rw [fixed,Finset.inter_comm])
    have eq : U = R :=
      (Finset.eq_of_subset_of_card_le (show U ∩ R ⊆ U from Finset.inter_subset_left)
        (by omega)).symm.trans (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
    subst U
    refine ⟨?_,pn⟩
    intro p
    have h := (erm p).symm.trans (ern p)
    by_cases e : p = q
    · simp [E,e,mq,nq]
    simp only [E,Finset.mem_filter,Finset.mem_univ,true_and]
    exact not_iff_not.mp ⟨fun b => (h.mpr ⟨e,b⟩).2,fun b => (h.mp ⟨e,b⟩).2⟩
  refine ⟨E,R,ce,cr,fun p => by simpa [E] using erm p,?_,?_⟩
  · intro p
    rw [supp]
    exact ⟨fun hp n gn nq => ((agree n gn nq).1 p).mpr hp,
      fun h => ((agree m gm mq).1 p).mp (h m gm mq)⟩
  intro n gn nq
  exact ⟨((agree m gm mq).1 (n q)).mp (back n gn nq m gm mq),agree n gn nq⟩

end Movers

-- Every inner state can be sent out by some letter fixing q.
def H1 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      5 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card ∈
        Finset.Icc 4 4) ∧
      ∀ X, d X ≤ 1 + d (X.image f)
    d Finset.univ = 13 →
    (∀ X Y, X ⊆ Y → d X ≤ d Y) →
    (∀ X, d X = 0 ↔ q ∉ X) →
    (∀ X, X.card ≤ 2 → d X ≤ 2) →
    (∀ X, X.card ≤ 3 → d X ≤ 8) →
    (∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)) →
    (∃ m, ok m ∧ m q ≠ q ∧ (Finset.univ.filter fun p => m p ≠ q).card = 4) →
    (∀ X, 0 < d X → d X < 13 → ∃ f, ok f ∧ d X = 1 + d (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) →
    ∀ E R : Finset (Fin 7), E.card = 3 → R.card = 3 →
    (∀ i, i ∈ R ↔ i ≠ q ∧ i ∉ E) →
    (∀ p, p ∈ E ↔ 2 ≤ d {q,p}) →
    (∀ m, ok m → m q ≠ q → m q ∈ E ∧ (∀ p, m p = q ↔ p ∈ E) ∧ R.image m = R) →
    (∀ p ∈ E, d {q,p} = 2 ↔ ∃ f, ok f ∧ f q = q ∧ f p ∉ E) →
    (∀ p ∈ E, d {q,p} = 2) → False

-- The fibre contains both a two-step pair and a three-step pair.
def H2 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      5 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card ∈
        Finset.Icc 4 4) ∧
      ∀ X, d X ≤ 1 + d (X.image f)
    d Finset.univ = 13 →
    (∀ X Y, X ⊆ Y → d X ≤ d Y) →
    (∀ X, d X = 0 ↔ q ∉ X) →
    (∀ X, X.card ≤ 2 → d X ≤ 3) →
    (∀ X, X.card ≤ 3 → d X ≤ 8) →
    (∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)) →
    (∃ m, ok m ∧ m q ≠ q ∧ (Finset.univ.filter fun p => m p ≠ q).card = 4) →
    (∀ X, 0 < d X → d X < 13 → ∃ f, ok f ∧ d X = 1 + d (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) →
    ∀ E R : Finset (Fin 7), E.card = 3 → R.card = 3 →
    (∀ i, i ∈ R ↔ i ≠ q ∧ i ∉ E) →
    (∀ p, p ∈ E ↔ 2 ≤ d {q,p}) →
    (∀ m, ok m → m q ≠ q → m q ∈ E ∧ (∀ p, m p = q ↔ p ∈ E) ∧ R.image m = R) →
    (∀ p ∈ E, d {q,p} = 2 ↔ ∃ f, ok f ∧ f q = q ∧ f p ∉ E) →
    (∃ x ∈ E, ∃ z ∈ E, d {q,x} = 3 ∧ d {q,z} = 2) → False

theorem main : H1 → H2 → OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  classical
  intro low high q d ok top mono zero pair nine count move down cuts back supp
  have pay (f) (gf : ok f) := gf.2.2
  have frame (m) (gm : ok m) (mq : m q ≠ q) :
      (Finset.univ.filter fun p => m p ≠ q).card = 4 ∧ 5 ≤ (Finset.univ.image m).card := by
    have := Finset.mem_Icc.mp (gm.2.1 mq)
    exact ⟨by omega,gm.1⟩
  obtain ⟨m,gm,mq,cm⟩ := move
  have tri (T : Finset (Fin 7)) (ct : T.card ≤ 3) : d T ≤ 8 := by
    by_contra! big
    obtain ⟨k,δ,hs,hr,mem⟩ := realize ok cuts
    have step (i) := pay _ ((mem _).mpr ⟨i,rfl⟩)
    have every (n) (gn : ok n) (nq : n q ≠ q) : 3 ≤ d {q,n q} := by
      obtain ⟨cn,rn⟩ := frame n gn nq
      obtain ⟨R,cr,e,_⟩ := outsideSet q n nq cn rn
      exact threeBlocks q d δ hs hr step zero n nq (back n gn nq n gn nq)
        (pay n gn) mono R cr e T ct big
    obtain ⟨R,cr,e,one⟩ := outsideSet q m mq cm gm.1
    exact noNine q d ok zero pair pay down back supp every m gm mq R cr e one T ct big
  obtain ⟨E,R,ce,cr,extR,levels,common⟩ :=
    permutations q d ok top zero mono pair tri pay down cuts back supp frame ⟨m,gm,mq⟩
  have exits (p) (ep : p ∈ E) :
      d {q,p} = 2 ↔ ∃ f, ok f ∧ f q = q ∧ f p ∉ E := by
    constructor
    · intro eq
      obtain ⟨f,gf,h⟩ := down {q,p} (by omega) (by omega)
      rw [Finset.image_insert,Finset.image_singleton] at h
      have fq : f q = q := by
        by_contra bad
        obtain ⟨a,b,_⟩ := common f gf bad
        have := (levels _).mp a
        rw [(b p).mpr ep,Finset.pair_comm (f q) q] at h
        omega
      rw [fq] at h
      exact ⟨f,gf,fq,fun e => by have := (levels _).mp e;omega⟩
    rintro ⟨f,gf,fq,out⟩
    have u := pay f gf {q,p}
    rw [Finset.image_insert,Finset.image_singleton,fq] at u
    have := (levels _).mp ep
    have := mt (levels _).mpr out
    omega
  by_cases small : ∀ X : Finset (Fin 7), X.card ≤ 2 → d X ≤ 2
  · apply low q d top mono zero small tri count ⟨m,gm,mq,cm⟩ down cuts E R ce cr extR levels common exits
    intro p ep
    exact le_antisymm (small _ Finset.card_le_two) ((levels _).mp ep)
  have get (X : Finset (Fin 7)) (c : X.card ≤ 2) (u : 2 ≤ d X) :
      ∃ p ∈ E, d {q,p} = d X := by
    obtain ⟨h,⟨p,hp,eq⟩,_⟩ := hitPair q d zero m (pay m gm) X u
    have ne : q ≠ p := by intro e;exact mq (e.symm ▸ eq)
    have ex : ({q,p} : Finset (Fin 7)) = X :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset h (Finset.singleton_subset_iff.mpr hp))
        (by rw [Finset.card_pair ne];exact c)
    exact ⟨p,((common m gm mq).2.1 p).mp eq,congrArg d ex⟩
  push Not at small
  obtain ⟨X,c,h⟩ := small
  have := pair _ c
  obtain ⟨x,hx,dx⟩ := get X c (by omega)
  obtain ⟨f,_,ef⟩ := down X (by omega) (by omega)
  obtain ⟨z,hz,dz⟩ := get (X.image f) (Finset.card_image_le.trans c) (by omega)
  exact high q d top mono zero pair tri count ⟨m,gm,mq,cm⟩ down cuts E R ce cr extR levels
    common exits ⟨x,hx,z,hz,by omega,by omega⟩


end OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H1_R1_H1_R1
