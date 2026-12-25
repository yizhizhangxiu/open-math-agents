import OMAReductions.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

/-!
# Three-point costs on seven states with all ranks at least six

By @yizhizhangxiu with Codex. This continues #358186. We use the row
argument of @Qwert-ly (#353551) as adapted in #356291, and the cost
and descent machinery of #358186. Statement by @thatoneguy006.

When all pairs cost at most two, a six-step compression bounds triples
by eight. Otherwise the two inner points have unequal costs. The outer
points allowing expensive triples of the two types form disjoint sets
of size at most two each. A moving letter has just one collision and
therefore carries distinct expensive outer points to distinct points
of a single type. This rules out cost nine without a case enumeration.
-/

namespace OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open OMA.S_sync_avoiding_word_2n_2

-- Row and compression lemmas from #356291 and #353551.
private lemma act_append {n k : ℕ} (δ : Aut n k)
    (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p =
      act δ v (act δ u p) := by
  simp [act, List.foldl_append]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f848bad20597783a9914bb6ddd97a7319a4a7f45/reductions/sync-avoiding-word-2n-2.R1.lean (via LTS Wiki, @Qwert-ly)
private lemma act_singleton {n k : ℕ} (δ : Aut n k)
    (a : Fin k) (p : Fin n) :
    act δ [a] p = δ p a :=
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f848bad20597783a9914bb6ddd97a7319a4a7f45/reductions/sync-avoiding-word-2n-2.R1.lean (via LTS Wiki, @Qwert-ly)
private lemma row_sum_eq_card {n k : ℕ} (δ : Aut n k)
    (S : Finset (Fin n)) (w : List (Fin k)) :
    ∑ j : Fin n, ((S.filter (fun p => act δ w p = j)).card : ℚ) =
      (S.card : ℚ) := by
  classical
  have hnat : ∑ j : Fin n, (S.filter (fun p => act δ w p = j)).card = S.card := by
    calc
      ∑ j : Fin n, (S.filter (fun p => act δ w p = j)).card
          = ∑ j : Fin n, ∑ p ∈ S, if act δ w p = j then 1 else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.card_filter]
      _ = ∑ p ∈ S, ∑ j : Fin n, if act δ w p = j then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ _p ∈ S, 1 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp
      _ = S.card := by simp
  exact_mod_cast hnat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f848bad20597783a9914bb6ddd97a7319a4a7f45/reductions/sync-avoiding-word-2n-2.R1.lean (via LTS Wiki, @Qwert-ly)
private lemma row_eq_indicator_of_card_image {n k : ℕ}
    (δ : Aut n k) (S : Finset (Fin n)) (w : List (Fin k))
    (hcard : (S.image (act δ w)).card = S.card) (j : Fin n) :
    ((S.filter (fun p => act δ w p = j)).card : ℚ) =
      if j ∈ S.image (act δ w) then 1 else 0 := by
  classical
  have hinj : Set.InjOn (act δ w) (S : Set (Fin n)) :=
    Finset.card_image_iff.mp hcard
  by_cases hj : j ∈ S.image (act δ w)
  · rw [if_pos hj]
    rcases Finset.mem_image.mp hj with ⟨p0, hp0, hp0j⟩
    have hfilt : S.filter (fun p => act δ w p = j) = {p0} := by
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
    have hfilt : S.filter (fun p => act δ w p = j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp heq
      exact hj (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    rw [hfilt]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f848bad20597783a9914bb6ddd97a7319a4a7f45/reductions/sync-avoiding-word-2n-2.R1.lean (via LTS Wiki, @Qwert-ly)
private lemma row_span_finrank_bound {n k : ℕ}
    (δ : Aut n k)
    (S : Finset (Fin n)) (hS_pos : 0 < S.card)
    (H : Submodule ℚ (Fin n → ℚ))
    (w_out : List (Fin k))
    (hout : (fun j : Fin n =>
      ((S.filter (fun p => act δ w_out p = j)).card : ℚ)) ∉ H)
    (t : ℕ)
    (hHt : ∀ w : List (Fin k), w.length ≤ t →
      (fun j : Fin n =>
        ((S.filter (fun p => act δ w p = j)).card : ℚ)) ∈ H) :
    t + 1 ≤ Module.finrank ℚ H := by
  classical
  let row : List (Fin k) → (Fin n → ℚ) :=
    fun w j => ((S.filter (fun p => act δ w p = j)).card : ℚ)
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
      ((S.filter (fun p => act δ w p = x)).card : ℚ) else 0) =
      ((S.filter (fun p => act δ (w ++ [a]) p = j)).card : ℚ)
    have hnat : ∑ x : Fin n, (if δ x a = j then
        (S.filter (fun p => act δ w p = x)).card else 0) =
        (S.filter (fun p => act δ (w ++ [a]) p = j)).card := by
      calc
        ∑ x : Fin n, (if δ x a = j then
            (S.filter (fun p => act δ w p = x)).card else 0)
            = ∑ x : Fin n, ∑ p ∈ S,
                if δ x a = j ∧ act δ w p = x then 1 else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : δ x a = j
                · rw [if_pos hx, Finset.card_filter]
                  refine Finset.sum_congr rfl fun p _ => by simp [hx]
                · simp [hx]
        _ = ∑ p ∈ S, ∑ x : Fin n,
                if δ x a = j ∧ act δ w p = x then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ p ∈ S,
                if act δ (w ++ [a]) p = j then 1 else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [act_append, act_singleton]
              by_cases hpa : δ (act δ w p) a = j
              · rw [if_pos hpa]
                rw [Finset.sum_eq_single (act δ w p)]
                · simp [hpa]
                · intro x _ hne
                  simp [hne.symm]
                · intro hmem
                  exact False.elim (hmem (Finset.mem_univ _))
              · rw [if_neg hpa]
                refine Finset.sum_eq_zero fun x _ => ?_
                by_cases hxeq : act δ w p = x
                · subst hxeq; simp [hpa]
                · simp [hxeq]
        _ = (S.filter (fun p => act δ (w ++ [a]) p = j)).card := by
              rw [Finset.card_filter]
    calc
      ∑ x : Fin n, (if δ x a = j then
          ((S.filter (fun p => act δ w p = x)).card : ℚ) else 0)
          = ((∑ x : Fin n, if δ x a = j then
              (S.filter (fun p => act δ w p = x)).card else 0 : ℕ) : ℚ) := by
              push_cast
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs <;> simp
      _ = ((S.filter (fun p => act δ (w ++ [a]) p = j)).card : ℚ) := by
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
    have hsum0 : ∑ j : Fin n, row [] j = 0 := by
      simp [hzero]
    have hcard0 : (S.card : ℚ) = 0 := by
      rw [← hsum]
      exact hsum0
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
    have hmem_out : row w_out ∈ H := hL_le_H (hL_mono i t (le_of_lt hi) (hall w_out))
    exact hout hmem_out
  have hgrow : ∀ i : ℕ, i ≤ t → i + 1 ≤ Module.finrank ℚ (L i) := by
    intro i
    induction i with
    | zero => intro _; exact hL0
    | succ i ih =>
      intro hi
      have hlt : L i < L (i + 1) := hstrict i (by omega)
      have hfl : Module.finrank ℚ (L i) < Module.finrank ℚ (L (i + 1)) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hprev := ih (by omega)
      omega
  exact le_trans (hgrow t le_rfl) (Submodule.finrank_mono hL_le_H)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f848bad20597783a9914bb6ddd97a7319a4a7f45/reductions/sync-avoiding-word-2n-2.R1.lean (via LTS Wiki, @Qwert-ly)
private lemma avoid_or_compress {n k r : ℕ} (pos : 0 < r)
    (δ : Aut n k) (q : Fin n)
    (S : Finset (Fin n)) (hS : S.card = r)
    (havoid : ∃ w : List (Fin k), ∀ p ∈ S, act δ w p ≠ q) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧
      (q ∉ S.image (act δ w) ∨
        (S.image (act δ w)).card < r) := by
  classical
  by_contra hno
  push Not at hno
  let H : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { v : Fin n → ℚ | ∑ j : Fin n, v j = (r : ℚ) * v q }
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
        linarith
      zero_mem' := by simp
      smul_mem' := fun c {v} hv => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hv ⊢
        rw [hv]
        ring }
  rcases havoid with ⟨w_av, hwav⟩
  have hout : (fun j : Fin n =>
      ((S.filter (fun p => act δ w_av p = j)).card : ℚ)) ∉ H := by
    intro hmem
    have hsum := row_sum_eq_card δ S w_av
    have hfq : S.filter (fun p => act δ w_av p = q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      exact hwav p hp
    have heq : ∑ j : Fin n,
        ((S.filter (fun p => act δ w_av p = j)).card : ℚ) =
        (r : ℚ) * ((S.filter (fun p => act δ w_av p = q)).card : ℚ) := hmem
    rw [hsum, hS, hfq] at heq
    have nz : (r : ℚ) ≠ 0 := by positivity
    simp [nz] at heq
  have hHt : ∀ w : List (Fin k), w.length ≤ n - 1 →
      (fun j : Fin n =>
        ((S.filter (fun p => act δ w p = j)).card : ℚ)) ∈ H := by
    intro w hw
    rcases hno w hw with ⟨hqw, hcw⟩
    have hce : (S.image (act δ w)).card = S.card := by
      have hle : (S.image (act δ w)).card ≤ S.card :=
        Finset.card_image_le
      omega
    have hq1 := row_eq_indicator_of_card_image δ S w hce q
    rw [if_pos hqw] at hq1
    have hsum := row_sum_eq_card δ S w
    change ∑ j : Fin n,
      ((S.filter (fun p => act δ w p = j)).card : ℚ) =
      (r : ℚ) * ((S.filter (fun p => act δ w p = q)).card : ℚ)
    rw [hsum, hS, hq1]
    norm_num
  have hbound : (n - 1) + 1 ≤ Module.finrank ℚ H :=
    row_span_finrank_bound δ S (by omega) H w_av hout (n - 1) hHt
  have hH_lt : H < (⊤ : Submodule ℚ (Fin n → ℚ)) := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hout
    rw [htop]
    trivial
  have hH_fin : Module.finrank ℚ H < n := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hH_lt
    simpa [finrank_top, Module.finrank_fin_fun] using hlt
  omega

-- Word costs and exact descent from #358186.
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

variable (q : Fin 7)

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

end Seven

private lemma low_bound (q : Fin 7) (d : Finset (Fin 7) → ℕ)
    (G : (Fin 7 → Fin 7) → Prop)
    (step : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 2)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 9)
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (X : Finset (Fin 7)) (size : X.card ≤ 3) : d X ≤ 8 := by
  classical
  by_contra! bad
  have c : X.card = 3 := by
    by_contra ne
    have := pair X (by omega)
    omega
  let k := Fintype.card {f // G f}
  let e : {f // G f} ≃ Fin k := Fintype.equivFin _
  let δ : Aut 7 k := fun p a => (e.symm a).val p
  have cost (a : Fin k) : ∀ Y, d Y ≤ 1 + d (Y.image (fun p => δ p a)) :=
    step _ (e.symm a).property
  have drop (Y) (lo : 0 < d Y) (hi : d Y < 13) :
      ∃ a, d Y = 1 + d (Y.image (fun p => δ p a)) := by
    obtain ⟨f,hf,ef⟩ := down Y lo hi
    exact ⟨e ⟨f,hf⟩,by simpa [δ] using ef⟩
  obtain ⟨v,_,avoid⟩ := escape δ d q zero drop X ((tri X size).trans_lt (by decide))
  obtain ⟨w,hw,loss⟩ := avoid_or_compress (by decide : 0 < 3) δ q X c
    ⟨v,fun p hp eq => avoid (Finset.mem_image.mpr ⟨p,hp,eq⟩)⟩
  have st := steps δ d cost w X
  rcases loss with out|small
  · have := (zero _).mpr out
    omega
  · have := pair _ (Nat.le_of_lt_succ small)
    omega

private lemma oneLoss (f : Fin 7 → Fin 7) (rank : 6 ≤ (Finset.univ.image f).card)
    (X : Finset (Fin 7)) : X.card ≤ (X.image f).card + 1 := by
  let U : Finset (Fin 7) := Finset.univ
  have cover : U.image f ⊆ X.image f ∪ (U \ X).image f := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    by_cases mem : i ∈ X
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem f mem)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_sdiff.mpr ⟨hi,mem⟩))
  have h := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have b : ((U \ X).image f).card ≤ (U \ X).card := Finset.card_image_le
  have eq : (U \ X).card = 7 - X.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have small : X.card ≤ 7 := by simpa using Finset.card_le_univ X
  change 6 ≤ (U.image f).card at rank
  omega

private lemma offPair {x t : Fin 7} (xt : x ≠ t) (f : Fin 7 → Fin 7)
    (rank : 6 ≤ (Finset.univ.image f).card) (same : f x = f t) :
    ∀ i j, i ≠ x → j ≠ x → f i = f j → i = j := by
  let U := (Finset.univ : Finset (Fin 7)).erase x
  have sub : Finset.univ.image f ⊆ U.image f := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    by_cases ix : i = x
    · rw [ix,same]
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨xt.symm,Finset.mem_univ _⟩)
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨ix,hi⟩)
  have eq : (U.image f).card = U.card :=
    le_antisymm Finset.card_image_le (by
      have h := rank.trans (Finset.card_le_card sub)
      have c : U.card = 6 := by
        unfold U
        rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
      exact c.le.trans h)
  intro i j ix jx
  exact (Finset.card_image_iff.mp eq)
    (Finset.mem_erase.mpr ⟨ix,Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨jx,Finset.mem_univ _⟩)

section Costs
variable (q : Fin 7) (d : Finset (Fin 7) → ℕ)
  (G : (Fin 7 → Fin 7) → Prop)
  (step : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
  (zero : ∀ X, d X = 0 ↔ q ∉ X)
  (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
  (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
  (move : ∃ m, G m ∧ m q ≠ q)

include step zero in
private lemma hit {X : Finset (Fin 7)} (hi : 2 ≤ d X)
    {m : Fin 7 → Fin 7} (gm : G m) : ∃ i ∈ X, m i = q := by
  apply Finset.mem_image.mp
  by_contra bad
  have := (zero _).mpr bad
  have := step m gm X
  omega

include step zero move in
private lemma costPair (X : Finset (Fin 7)) (size : X.card ≤ 2) (hi : 2 ≤ d X) :
    ∃ i, i ≠ q ∧ X = {q,i} := by
  obtain ⟨m,gm,mq⟩ := move
  obtain ⟨i,mem,eq⟩ := hit q d G step zero hi gm
  have ne : i ≠ q := fun e => mq (by rwa [e] at eq)
  have inq : q ∈ X := by
    by_contra out
    have := (zero _).mpr out
    omega
  refine ⟨i,ne,(Finset.eq_of_subset_of_card_le
    (Finset.insert_subset inq (Finset.singleton_subset_iff.mpr mem)) ?_).symm⟩
  rwa [Finset.card_pair ne.symm]

include step zero pair down move in
private lemma twoLevels (large : ¬ ∀ X : Finset (Fin 7), X.card ≤ 2 → d X ≤ 2) :
    ∃ x t, x ≠ q ∧ t ≠ q ∧ x ≠ t ∧ d {q,x} = 3 ∧ d {q,t} = 2 := by
  push Not at large
  obtain ⟨X,c,h⟩ := large
  have dx : d X = 3 := by have := pair X c; omega
  obtain ⟨x,nx,rfl⟩ := costPair q d G step zero move X c (by omega)
  obtain ⟨g,_,eq⟩ := down {q,x} (by omega) (by omega)
  obtain ⟨t,nt,e⟩ := costPair q d G step zero move _
    (Finset.card_image_le.trans c : (({q,x} : Finset (Fin 7)).image g).card ≤ 2) (by omega)
  rw [e] at eq
  refine ⟨x,t,nx,nt,?_,dx,by omega⟩
  intro h
  rw [h] at dx eq
  omega

variable (x t : Fin 7) (nx : x ≠ q) (nt : t ≠ q) (xt : x ≠ t)
  (dx : d {q,x} = 3) (dt : d {q,t} = 2)
  (rank : ∀ f, G f → 6 ≤ (Finset.univ.image f).card)

include step zero dx dt xt in
private lemma fibres (cnt : ∀ m, G m → m q ≠ q →
      (Finset.univ.filter fun p => m p ≠ q).card = 5)
    (m : Fin 7 → Fin 7) (gm : G m) (mq : m q ≠ q) :
    ∀ p, m p = q ↔ p = x ∨ p = t := by
  have back (p : Fin 7) (hi : 2 ≤ d {q,p}) : m p = q := by
    obtain ⟨i,hi',e⟩ := hit q d G step zero hi gm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi'
    rcases hi' with rfl|rfl
    · contradiction
    · exact e
  have mx := back x (by omega)
  have mt := back t (by omega)
  have eq : ({x,t} : Finset (Fin 7)) = Finset.univ.filter (fun p => m p = q) := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,mx,mt]
    rw [Finset.card_pair xt]
    have sum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun p => m p = q)
    rw [Finset.card_univ,Fintype.card_fin] at sum
    have other := cnt m gm mq
    change (Finset.univ.filter fun p => ¬ m p = q).card = 5 at other
    omega
  intro p
  have h := Finset.ext_iff.mp eq p
  simpa using h.symm

variable (fib : ∀ m, G m → m q ≠ q → ∀ p, m p = q ↔ p = x ∨ p = t)

include step zero move fib in
private lemma innerPair {i : Fin 7} (hi : 2 ≤ d {q,i}) : i = x ∨ i = t := by
  obtain ⟨m,gm,mq⟩ := move
  obtain ⟨j,hj,eq⟩ := hit q d G step zero hi gm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with e|e
  · rw [e] at eq; contradiction
  · rw [e] at eq
    exact (fib _ gm mq _).mp eq

include step zero move fib dx in
private lemma imageX (f) (gf : G f) :
    (({q,x} : Finset (Fin 7)).image f = {q,x} ∨
     ({q,x} : Finset (Fin 7)).image f = {q,t}) ∧
    (f q ≠ q → f q = x ∨ f q = t) ∧ (f q = q → f x = x ∨ f x = t) := by
  have st := step f gf {q,x}
  rw [Finset.image_insert,Finset.image_singleton] at st ⊢
  by_cases fq : f q = q
  · rw [fq] at st ⊢
    have e := innerPair q d G step zero move x t fib (i := f x) (by omega)
    exact ⟨e.imp (fun h => by rw [h]) (fun h => by rw [h]),fun h => (h rfl).elim,fun _ => e⟩
  have fx := (fib _ gf fq x).mpr (Or.inl rfl)
  rw [fx,Finset.pair_comm (f q) q] at st ⊢
  have e := innerPair q d G step zero move x t fib (i := f q) (by omega)
  exact ⟨e.imp (fun h => by rw [h]) (fun h => by rw [h]),fun _ => e,fun h => (fq h).elim⟩

include step pair move fib in
private lemma outside {p i : Fin 7} (ep : p = x ∨ p = t) (hi : 5 ≤ d {q,p,i}) :
    i ≠ q ∧ i ≠ x ∧ i ≠ t := by
  obtain ⟨m,gm,mq⟩ := move
  have e := fib m gm mq
  have st := step m gm {q,p,i}
  have sub (bad : i = q ∨ i = x ∨ i = t) :
      ({q,p,i} : Finset (Fin 7)).image m ⊆ {m q,q} := by
    rcases bad with rfl|h
    · simp [Finset.insert_subset_iff,(e p).mpr ep]
    · simp [(e p).mpr ep,(e i).mpr h]
  have no (bad : i = q ∨ i = x ∨ i = t) : False := by
    have := pair _ ((Finset.card_le_card (sub bad)).trans Finset.card_le_two)
    omega
  exact ⟨fun h => no (Or.inl h),fun h => no (Or.inr (Or.inl h)),fun h => no (Or.inr (Or.inr h))⟩

include step zero down move dx dt fib in
private lemma exits :
    ∃ k, G k ∧ k q = q ∧ (k x = x ∨ k x = t) ∧
      ∀ i, 3 ≤ d {q,t,i} → k i = x ∨ k i = t := by
  obtain ⟨k,gk,st⟩ := down {q,t} (by omega) (by omega)
  obtain ⟨_,mv,fix⟩ := imageX q d G step zero move x t dx fib k gk
  rw [Finset.image_insert,Finset.image_singleton] at st
  have kq : k q = q := by
    by_contra ne
    rw [(fib k gk ne t).mpr (Or.inr rfl),Finset.pair_comm (k q) q] at st
    rcases mv ne with e|e
    · rw [e] at st; omega
    · rw [e] at st; omega
  rw [kq] at st
  have ke : ¬ (k t = x ∨ k t = t) := by
    rintro (e|e) <;> rw [e] at st <;> omega
  refine ⟨k,gk,kq,fix kq,?_⟩
  intro i hi
  have h := step k gk {q,t,i}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq] at h
  obtain ⟨m,gm,mq⟩ := move
  obtain ⟨j,hj,eq⟩ := hit q d G step zero (X := {q,k t,k i}) (by omega) gm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with e|e|e
  · rw [e] at eq; contradiction
  · rw [e] at eq; exact (ke ((fib m gm mq _).mp eq)).elim
  · rw [e] at eq; exact (fib m gm mq _).mp eq

include step zero pair down move nx nt xt dx dt rank fib in
private lemma layers :
    ∃ A B : Finset (Fin 7), A.card ≤ 2 ∧ B.card ≤ 2 ∧ Disjoint A B ∧
      (∀ i, i ∈ A ↔ (i ≠ q ∧ i ≠ x ∧ i ≠ t) ∧ 3 ≤ d {q,t,i}) ∧
      (∀ i, i ∈ B ↔ 6 ≤ d {q,x,i}) := by
  classical
  let R : Finset (Fin 7) := Finset.univ \ {q,x,t}
  have mem (i) : i ∈ R ↔ i ≠ q ∧ i ≠ x ∧ i ≠ t := by simp [R]
  have size : R.card = 4 := by
    unfold R
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    simp [Finset.card_insert_of_notMem,xt,nx.symm,nt.symm]
  let A := R.filter fun i => 3 ≤ d {q,t,i}
  let B := R.filter fun i => 6 ≤ d {q,x,i}
  have fa (i) : i ∈ A ↔ (i ≠ q ∧ i ≠ x ∧ i ≠ t) ∧ 3 ≤ d {q,t,i} := by
    rw [← mem]; exact Finset.mem_filter
  have fb (i) : i ∈ B ↔ 6 ≤ d {q,x,i} := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
    exact (mem i).mpr (outside q d G step pair move x t fib (Or.inl rfl) (by omega))
  obtain ⟨k,gk,kq,kx,ka⟩ := exits q d G step zero down move x t dx dt fib
  have na : x ∉ A := fun h => ((fa _).mp h).1.2.1 rfl
  have smallA : A.card ≤ 2 := by
    have sub : (insert x A).image k ⊆ ({x,t} : Finset (Fin 7)) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases Finset.mem_insert.mp hi with e|h
      · rwa [e]
      · exact ka i ((fa i).mp h).2
    have a := oneLoss k (rank k gk) (insert x A)
    rw [Finset.card_insert_of_notMem na] at a
    have := (Finset.card_le_card sub).trans Finset.card_le_two
    omega
  have sep : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i ha hb
    have bi := (fb i).mp hb
    have sk := step k gk {q,x,i}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq] at sk
    have := outside q d G step pair move x t fib kx (i := k i) (by omega)
    exact (ka i ((fa i).mp ha).2).elim this.2.1 this.2.2
  have joint : A.card + B.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint sep,← size]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  obtain ⟨h,gh,eq⟩ := down {q,x} (by omega) (by omega)
  have hx := (imageX q d G step zero move x t dx fib h gh).1.resolve_left
    (fun e => by rw [e] at eq; omega)
  have sub : B.image h ⊆ A := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have big := (fb i).mp hi
    have st := step h gh {q,x,i}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton] at st
    rw [Finset.image_insert,Finset.image_singleton] at hx
    have e : ({h q,h x,h i} : Finset (Fin 7)) = {q,t,h i} := by
      rw [Finset.pair_comm (h x),Finset.insert_comm (h q),hx,
        Finset.insert_comm (h i),Finset.pair_comm (h i)]
    rw [e] at st
    exact (fa _).mpr ⟨outside q d G step pair move x t fib (Or.inr rfl) (by omega),by omega⟩
  have bound := oneLoss h (rank h gh) B
  have := Finset.card_le_card sub
  exact ⟨A,B,smallA,by omega,sep,fa,fb⟩

include step zero pair move fib in
private lemma label (X : Finset (Fin 7)) (sz : X.card ≤ 3) (hi : 6 ≤ d X) :
    ∃ i, (i ≠ q ∧ i ≠ x ∧ i ≠ t) ∧ (X = {q,x,i} ∨ X = {q,t,i}) := by
  have hq : q ∈ X := by
    by_contra out
    have := (zero _).mpr out
    omega
  obtain ⟨m,gm,mq⟩ := move
  obtain ⟨p,hp,eq⟩ := hit q d G step zero (X := X) (by omega) gm
  have ep := (fib _ gm mq p).mp eq
  have np : q ≠ p := fun e => mq (by rwa [← e] at eq)
  have cx : 2 < X.card := by
    by_contra! le
    have := pair X le
    omega
  obtain ⟨i,hi',out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({q,p} : Finset (Fin 7)).card < X.card from lt_of_le_of_lt Finset.card_le_two cx)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
  have e : X = {q,p,i} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hq
      (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hi')))
    rw [Finset.card_insert_of_notMem (by simp [np,Ne.symm out.1]),Finset.card_pair (Ne.symm out.2)]
    exact sz
  rw [e] at hi
  exact ⟨i,outside q d G step pair ⟨m,gm,mq⟩ x t fib ep (by omega),
    ep.imp (fun h => by rwa [← h]) (fun h => by rwa [← h])⟩

variable (A B : Finset (Fin 7)) (ca : A.card ≤ 2) (cb : B.card ≤ 2)
  (sep : Disjoint A B)
  (fa : ∀ i, i ∈ A ↔ (i ≠ q ∧ i ≠ x ∧ i ≠ t) ∧ 3 ≤ d {q,t,i})
  (fb : ∀ i, i ∈ B ↔ 6 ≤ d {q,x,i})

include sep fa fb in
private lemma uniqueLabel {X Y : Finset (Fin 7)} {i j : Fin 7}
    (hi : i ≠ q ∧ i ≠ x ∧ i ≠ t)
    (lx : X = {q,x,i} ∨ X = {q,t,i}) (ly : Y = {q,x,j} ∨ Y = {q,t,j})
    (hx : 6 ≤ d X) (hy : 6 ≤ d Y) (ne : d X ≠ d Y) : i ≠ j := by
  intro e
  subst j
  have no (a : 3 ≤ d {q,t,i}) (b : 6 ≤ d {q,x,i}) : False :=
    Finset.disjoint_left.mp sep ((fa i).mpr ⟨hi,a⟩) ((fb i).mpr b)
  rcases lx with rfl|rfl <;> rcases ly with rfl|rfl
  · exact ne rfl
  · exact no (by omega) hx
  · exact no (by omega) hy
  · exact ne rfl

include step fib in
private lemma afterMove {m} (gm : G m) (mq : m q ≠ q)
    {X : Finset (Fin 7)} {i : Fin 7} (lx : X = {q,x,i} ∨ X = {q,t,i}) :
    d X ≤ 1 + d {q,m q,m i} := by
  have st := step m gm X
  have ex := (fib m gm mq x).mpr (Or.inl rfl)
  have et := (fib m gm mq t).mpr (Or.inr rfl)
  rcases lx with rfl|rfl
  · rwa [Finset.image_insert,Finset.image_insert,Finset.image_singleton,ex,Finset.insert_comm (m q) q] at st
  · rwa [Finset.image_insert,Finset.image_insert,Finset.image_singleton,et,Finset.insert_comm (m q) q] at st

-- Three consecutive levels must use different outer points. Since m
-- is injective there, their images cannot all lie in a set of size two.
include step zero pair down move xt rank fib sep fa fb in
private lemma twoPrices (m) (gm : G m) (mq : m q ≠ q)
    (s : ℕ) (lo : 6 ≤ s) (U : Finset (Fin 7)) (cu : U.card ≤ 2)
    (toU : ∀ i, s ≤ 1 + d {q,m q,i} → i ∈ U)
    (X : Finset (Fin 7)) (sz : X.card ≤ 3) (hi : d X ≤ 9) : d X ≤ s + 1 := by
  by_contra! big
  obtain ⟨f,_,e₁⟩ := down X (by omega) (by omega)
  let Y := X.image f
  change d X = 1 + d Y at e₁
  obtain ⟨g,_,e₂⟩ := down Y (by omega) (by omega)
  let Z := Y.image g
  change d Y = 1 + d Z at e₂
  have cy : Y.card ≤ 3 := Finset.card_image_le.trans sz
  have cz : Z.card ≤ 3 := Finset.card_image_le.trans cy
  obtain ⟨i,ri,li⟩ := label q d G step zero pair move x t fib X sz (by omega)
  obtain ⟨j,rj,lj⟩ := label q d G step zero pair move x t fib Y cy (by omega)
  obtain ⟨k,rk,lk⟩ := label q d G step zero pair move x t fib Z cz (by omega)
  have ij : i ≠ j := uniqueLabel q d x t A B sep fa fb
    ri li lj (by omega) (by omega) (by omega)
  have ik : i ≠ k := uniqueLabel q d x t A B sep fa fb
    ri li lk (by omega) (by omega) (by omega)
  have jk : j ≠ k := uniqueLabel q d x t A B sep fa fb
    rj lj lk (by omega) (by omega) (by omega)
  have same : m x = m t :=
    ((fib m gm mq x).mpr (Or.inl rfl)).trans ((fib m gm mq t).mpr (Or.inr rfl)).symm
  have inj := offPair xt m (rank m gm) same
  have u : m i ≠ m j := fun h => ij (inj _ _ ri.2.1 rj.2.1 h)
  have v : m i ≠ m k := fun h => ik (inj _ _ ri.2.1 rk.2.1 h)
  have w : m j ≠ m k := fun h => jk (inj _ _ rj.2.1 rk.2.1 h)
  have bi := afterMove q d G step x t fib gm mq li
  have bj := afterMove q d G step x t fib gm mq lj
  have bk := afterMove q d G step x t fib gm mq lk
  have sub : ({m i,m j,m k} : Finset (Fin 7)) ⊆ U := Finset.insert_subset
    (toU (m i) (by omega)) (Finset.insert_subset (toU (m j) (by omega))
    (Finset.singleton_subset_iff.mpr (toU (m k) (by omega))))
  have cut := (Finset.card_le_card sub).trans cu
  rw [Finset.card_insert_of_notMem (by simp [u,v]),Finset.card_pair w] at cut
  omega

include step zero pair down move xt dx rank fib ca cb sep fa fb in
private lemma prices (tri : ∀ X, X.card ≤ 3 → d X ≤ 9) :
    (∀ X, X.card ≤ 3 → d X ≤ 8) ∧
    (∀ m, G m → m q ≠ q → m q = t → ∀ X, X.card ≤ 3 → d X ≤ 7) := by
  have atT (m) (gm : G m) (mq : m q ≠ q) (mt : m q = t)
      (X : Finset (Fin 7)) (sz : X.card ≤ 3) : d X ≤ 7 := by
    refine twoPrices q d G step zero pair down move x t xt rank fib A B sep fa fb
      m gm mq 6 (by decide) A ca ?_ X sz (tri X sz)
    intro i hi
    rw [mt] at hi
    exact (fa _).mpr
      ⟨outside q d G step pair move x t fib (Or.inr rfl) (by omega),by omega⟩
  refine ⟨?_,atT⟩
  intro X sz
  obtain ⟨m,gm,mq⟩ := move
  have move : ∃ n, G n ∧ n q ≠ q := ⟨m,gm,mq⟩
  rcases (imageX q d G step zero move x t dx fib m gm).2.1 mq with mx|mt
  · refine twoPrices q d G step zero pair down move x t xt rank fib A B sep fa fb
      m gm mq 7 (by decide) B cb ?_ X sz (tri X sz)
    intro i hi
    rw [mx] at hi
    exact (fb _).mpr (by omega)
  · exact (atT m gm mq mt X sz).trans (by decide)

end Costs

def H1 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      6 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card = 5) ∧
      ∀ X, d X ≤ 1 + d (X.image f)
    d Finset.univ = 13 →
    (∀ X Y, X ⊆ Y → d X ≤ d Y) →
    (∀ X, d X = 0 ↔ q ∉ X) →
    (∀ X, X.card ≤ 2 → d X ≤ 2) →
    (∀ X, X.card ≤ 3 → d X ≤ 8) →
    (∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)) →
    (∃ m, ok m ∧ m q ≠ q ∧ (Finset.univ.filter fun p => m p ≠ q).card = 5) →
    (∀ X, 0 < d X → d X < 13 → ∃ f, ok f ∧ d X = 1 + d (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) → False

def H2 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      6 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card = 5) ∧
      ∀ X, d X ≤ 1 + d (X.image f)
    d Finset.univ = 13 →
    (∀ X Y, X ⊆ Y → d X ≤ d Y) →
    (∀ X, d X = 0 ↔ q ∉ X) →
    (∀ X, X.card ≤ 2 → d X ≤ 3) →
    (∀ X, X.card ≤ 3 → d X ≤ 8) →
    (∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)) →
    (∃ m, ok m ∧ m q ≠ q ∧ (Finset.univ.filter fun p => m p ≠ q).card = 5) →
    (∀ X, 0 < d X → d X < 13 → ∃ f, ok f ∧ d X = 1 + d (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) →
    ∀ x t, d {q,x} = 3 → d {q,t} = 2 →
    (∀ m, ok m → m q ≠ q → (m q = x ∨ m q = t) ∧ (∀ p, m p = q ↔ p = x ∨ p = t)) →
    (∀ f, ok f → f q = q → f x = x ∨ f x = t) →
    (∀ m, ok m → m q ≠ q → m q = t → ∀ X, X.card ≤ 3 → d X ≤ 7) →
    ∀ A B : Finset (Fin 7), A.card ≤ 2 → B.card ≤ 2 → Disjoint A B →
    (∀ i, i ∈ A ↔ (i ≠ q ∧ i ≠ x ∧ i ≠ t) ∧ 3 ≤ d {q,t,i}) →
    (∀ i, i ∈ B ↔ 6 ≤ d {q,x,i}) → False

theorem main : H1 → H2 → OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  classical
  intro low high q d ok top mono zero pair tri count move down cuts
  have step (f) (hf : ok f) := hf.2.2
  have rank (f) (hf : ok f) := hf.1
  by_cases small : ∀ X : Finset (Fin 7), X.card ≤ 2 → d X ≤ 2
  · exact low q d top mono zero small (low_bound q d ok step zero small tri down) count move down cuts
  have mv : ∃ m, ok m ∧ m q ≠ q := by
    obtain ⟨m,gm,mq,_⟩ := move
    exact ⟨m,gm,mq⟩
  obtain ⟨x,t,nx,nt,xt,dx,dt⟩ := twoLevels q d ok step zero pair down mv small
  have fib := fibres q d ok step zero x t xt dx dt (fun _ hf => hf.2.1)
  obtain ⟨A,B,ca,cb,sep,fa,fb⟩ :=
    layers q d ok step zero pair down mv x t nx nt xt dx dt rank fib
  obtain ⟨eight,seven⟩ :=
    prices q d ok step zero pair down mv x t xt dx rank fib A B ca cb sep fa fb tri
  refine high q d top mono zero pair eight count move down cuts x t dx dt ?_ ?_ seven
    A B ca cb sep fa fb
  · intro m gm mq
    exact ⟨(imageX q d ok step zero mv x t dx fib m gm).2.1 mq,fib m gm mq⟩
  · intro f gf
    exact (imageX q d ok step zero mv x t dx fib f gf).2.2

end OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H2_R1_H2_R1
