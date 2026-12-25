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
# Seven states, minimum rank five, and a double preimage

By @yizhizhangxiu with Codex. This continues #358186 and uses the
compression argument of @Qwert-ly (#353551) from #356291. Original
formalization by @thatoneguy006.

If a triple has cost nine, the four levels six through nine must use
four distinct exterior states. A three-letter image of the entire
machine then fixes the two highest levels. The inner swap forces
the remaining two levels. A final three-letter word compresses to
three points too soon. There is no enumeration of candidate maps.
-/

namespace OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H2_R1_H1_R1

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
  (rank : ∀ f, G f → 5 ≤ (Finset.univ.image f).card)

include step zero dx dt xt in
private lemma fibres (m : Fin 7 → Fin 7) (gm : G m) (mq : m q ≠ q)
    (cnt : (Finset.univ.filter fun p => m p ≠ q).card = 5) :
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
    have other := cnt
    change (Finset.univ.filter fun p => ¬ m p = q).card = 5 at other
    omega
  intro p
  have h := Finset.ext_iff.mp eq p
  simpa using h.symm

variable (m : Fin 7 → Fin 7) (gm : G m) (mq : m q ≠ q)
  (back : ∀ p, m p = q ↔ p = x ∨ p = t)
  (mov : ∀ f, G f → f q ≠ q → f x = q ∧ f t = q)

include step zero gm mq back in
private lemma innerPair {i : Fin 7} (hi : 2 ≤ d {q,i}) : i = x ∨ i = t := by
  obtain ⟨j,hj,eq⟩ := hit q d G step zero hi gm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with e|e
  · rw [e] at eq; contradiction
  · rw [e] at eq
    exact (back _).mp eq

include step zero dx gm mq back mov in
private lemma imageX (f) (gf : G f) :
    (({q,x} : Finset (Fin 7)).image f = {q,x} ∨
     ({q,x} : Finset (Fin 7)).image f = {q,t}) ∧
    (f q ≠ q → f q = x ∨ f q = t) ∧ (f q = q → f x = x ∨ f x = t) := by
  have st := step f gf {q,x}
  rw [Finset.image_insert,Finset.image_singleton] at st ⊢
  by_cases fq : f q = q
  · rw [fq] at st ⊢
    have e := innerPair q d G step zero x t m gm mq back (i := f x) (by omega)
    exact ⟨e.imp (fun h => by rw [h]) (fun h => by rw [h]),fun h => (h rfl).elim,fun _ => e⟩
  have fx := (mov f gf fq).1
  rw [fx,Finset.pair_comm (f q) q] at st ⊢
  have e := innerPair q d G step zero x t m gm mq back (i := f q) (by omega)
  exact ⟨e.imp (fun h => by rw [h]) (fun h => by rw [h]),fun _ => e,fun h => (fq h).elim⟩

include step pair gm back in
private lemma outside {p i : Fin 7} (ep : p = x ∨ p = t) (hi : 5 ≤ d {q,p,i}) :
    i ≠ q ∧ i ≠ x ∧ i ≠ t := by
  have e := back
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

include step zero down dx dt gm mq back mov in
private lemma exits :
    ∃ k, G k ∧ k q = q ∧ (k x = x ∨ k x = t) ∧
      ∀ i, 3 ≤ d {q,t,i} → k i = x ∨ k i = t := by
  obtain ⟨k,gk,st⟩ := down {q,t} (by omega) (by omega)
  obtain ⟨_,mv,fix⟩ := imageX q d G step zero x t dx m gm mq back mov k gk
  rw [Finset.image_insert,Finset.image_singleton] at st
  have kq : k q = q := by
    by_contra ne
    rw [(mov k gk ne).2,Finset.pair_comm (k q) q] at st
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
  obtain ⟨j,hj,eq⟩ := hit q d G step zero (X := {q,k t,k i}) (by omega) gm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with e|e|e
  · rw [e] at eq; contradiction
  · rw [e] at eq; exact (ke ((back _).mp eq)).elim
  · rw [e] at eq; exact (back _).mp eq


include step zero pair gm mq back in
private lemma label (X : Finset (Fin 7)) (sz : X.card ≤ 3) (hi : 5 ≤ d X) :
    ∃ i, (i ≠ q ∧ i ≠ x ∧ i ≠ t) ∧ (X = {q,x,i} ∨ X = {q,t,i}) := by
  have hq : q ∈ X := by
    by_contra out
    have := (zero _).mpr out
    omega
  obtain ⟨p,hp,eq⟩ := hit q d G step zero (X := X) (by omega) gm
  have ep := (back p).mp eq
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
  exact ⟨i,outside q d G step pair x t m gm back ep (by omega),
    ep.imp (fun h => by rwa [← h]) (fun h => by rwa [← h])⟩

end Costs

section Five
variable (q x t : Fin 7) (d : Finset (Fin 7) → ℕ) (G : (Fin 7 → Fin 7) → Prop)
  (top : d Finset.univ = 13)
  (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
  (tri : ∀ X, X.card ≤ 3 → d X ≤ 9)
  (step : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
  (xt : x ≠ t) (nx : x ≠ q) (nt : t ≠ q)
  (dx : d {q,x} = 3) (dt : d {q,t} = 2)
  (R A B : Finset (Fin 7))
  (mem : ∀ i, i ∈ R ↔ i ≠ q ∧ i ≠ x ∧ i ≠ t)
  (size : R.card = 4)
  (fa : ∀ i, i ∈ A ↔ i ∈ R ∧ 6 ≤ d {q,t,i})
  (fb : ∀ i, i ∈ B ↔ i ∈ R ∧ 6 ≤ d {q,x,i})
  (low : ∀ i ∈ B, d {q,t,i} ≤ 2)
  (lev : ∀ j : ℕ, 5 ≤ j → j ≤ 9 → ∃ i ∈ R, d {q,x,i} = j ∨ d {q,t,i} = j)
  (cover : ∀ i ∈ R, i ∈ A ∨ i ∈ B)
  (outer : ∀ p i, (p = x ∨ p = t) → 5 ≤ d {q,p,i} → i ∈ R)
  (m h k : Fin 7 → Fin 7)
  (gm : G m) (gh : G h) (gk : G k)
  (rank : 5 ≤ (Finset.univ.image m).card)
  (mx : m q = x) (back : ∀ i, m i = q ↔ i = x ∨ i = t)
  (hq : h q = q) (hx : h x = t)
  (kq : k q = q) (kx : k x = x ∨ k x = t)
  (kt : k t ∈ R)
  (ka : ∀ i, 3 ≤ d {q,t,i} → k i = x ∨ k i = t)
  (four : d {q,x,t} = 4)
  (split : ∀ i, i = q ∨ i = x ∨ i = t ∨ i ∈ R)
  (ypos : ∀ i, 3 ≤ d {q,t,i} → i ∈ A ∨ i = x)
  (mr : ∀ i ∈ R, 5 ≤ d {q,x,m i})
  (hB : ∀ i ∈ B, h i ∈ A)
  (hD : ∀ i, 5 ≤ d {q,x,i} → h i ∈ A ∨ h i = x)
  (ht : h t = x)
  (full : ((Finset.univ.image m).image h).image k = {q,k t,x,t})
  (peak : ∃ i ∈ B, d {q,x,i} = 9)
  (a b u v : Fin 7)
  (ae : A = {a,u}) (be : B = {b,v})
  (ya : d {q,t,a} = 8) (xb : d {q,x,b} = 9)
  (yu : d {q,t,u} = 6) (xv : d {q,x,v} = 7)
  (xu : d {q,x,u} = 5)
  (hm : ∀ i ∈ R, h (m i) ∈ A)

include size fa fb low lev in
private lemma fill22 :
    (∀ i ∈ R, i ∈ A ∨ i ∈ B) ∧
    (∀ i ∈ R, ∀ j ∈ R, max (d {q,x,i}) (d {q,t,i}) = max (d {q,x,j}) (d {q,t,j}) → i = j) := by
  let F := fun i => max (d {q,x,i}) (d {q,t,i})
  have sub : Finset.Icc 6 9 ⊆ R.image F := by
    intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    obtain ⟨i,ri,e⟩ := lev j (by omega) hi
    refine Finset.mem_image.mpr ⟨i,ri,?_⟩
    unfold F
    rcases e with e|e
    · have := low i ((fb i).mpr ⟨ri,by omega⟩)
      omega
    · by_cases h : 6 ≤ d {q,x,i}
      · have := low i ((fb i).mpr ⟨ri,h⟩)
        omega
      omega
  have coverF := Finset.eq_of_subset_of_card_le sub
    (Finset.card_image_le.trans (by rw [size,Nat.card_Icc]))
  have inj : Set.InjOn F (↑R) := by
    apply Finset.card_image_iff.mp
    rw [← coverF,size,Nat.card_Icc]
  refine ⟨?_,fun _ hi _ hj => inj hi hj⟩
  intro i ri
  have v := Finset.mem_image_of_mem F ri
  rw [← coverF,Finset.mem_Icc] at v
  unfold F at v
  by_cases h : 6 ≤ d {q,x,i}
  · exact Or.inr ((fb i).mpr ⟨ri,h⟩)
  exact Or.inl ((fa i).mpr ⟨ri,by omega⟩)

include step dx dt fa fb low lev cover outer gm back kq kx gk ka in
private lemma force22 (zeroW : ∀ X, d X = 0 ↔ q ∉ X) (mov : ∀ f, G f → f q ≠ q → f x = q ∧ f t = q)
    (mq : m q ≠ q)
    (dir : ∀ f, G f → f q ≠ q → f q = x ∨ f q = t)
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f)) :
    m q = x ∧ d {q,x,t} = 4 ∧ k t ∈ R ∧
    ∃ h, G h ∧ h q = q ∧ h x = t := by
  obtain ⟨i,ri,e⟩ := lev 5 (by decide) (by decide)
  have ai : i ∈ A := (cover i ri).resolve_right (fun b => by
    have := low i b
    have := ((fb i).mp b).2
    omega)
  have yi := ((fa i).mp ai).2
  have xi : d {q,x,i} = 5 := by omega
  have ki := ka i (by omega)
  have si := step k gk {q,t,i}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq,
    Finset.pair_comm (k t) (k i)] at si
  have kt := outer (k i) (k t) ki (by omega)
  have bound : 4 ≤ d {q,x,t} := by
    have st := step k gk {q,x,i}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq] at st
    rcases kx with ex|ex <;> rcases ki with et|et <;> rw [ex,et] at st
    · simp [dx] at st
      omega
    · omega
    · rw [Finset.pair_comm t x] at st
      omega
    · simp [dt] at st
      omega
  have dest (f) (gf : G f) (fq : f q ≠ q) : f q = x ∧ d {q,x,t} = 4 := by
    have st := step f gf {q,x,t}
    obtain ⟨fx,ft⟩ := mov f gf fq
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,fx,ft] at st
    simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self q)] at st
    rw [Finset.pair_comm (f q) q] at st
    rcases dir f gf fq with e|e
    · rw [e] at st; exact ⟨e,by omega⟩
    · rw [e] at st; omega
  obtain ⟨h,gh,st⟩ := down {q,x} (by omega) (by omega)
  rw [Finset.image_insert,Finset.image_singleton] at st
  have hq : h q = q := by
    by_contra hn
    rw [(dest h gh hn).1,(mov h gh hn).1,Finset.pair_comm x q] at st
    omega
  rw [hq] at st
  have e := step m gm {q,h x}
  rw [Finset.image_insert,Finset.image_singleton] at e
  have hx : h x = t := by
    by_contra ne
    have hx : h x ≠ x := fun ex => by rw [ex] at st; omega
    have notq := fun (h' : m (h x) = q) => ((back _).mp h').elim hx ne
    have z := zeroW ({m q,m (h x)} : Finset (Fin 7))
    have := z.mpr (by simp [mq.symm, Ne.symm notq])
    omega
  exact ⟨(dest m gm mq).1,(dest m gm mq).2,kt,h,gh,hq,hx⟩

include step nx nt mem fa fb low cover outer gm mx back gh hq hx kq kt ka in
private lemma movement22 :
    (∀ i, 3 ≤ d {q,t,i} → i ∈ A ∨ i = x) ∧
    (∀ i ∈ R, 5 ≤ d {q,x,m i}) ∧
    (∀ i ∈ B, h i ∈ A) ∧
    (∀ i, 5 ≤ d {q,x,i} → h i ∈ A ∨ h i = x) := by
  have yp (i) (yi : 3 ≤ d {q,t,i}) : i ∈ A ∨ i = x := by
    by_cases e : i = x
    · exact Or.inr e
    have ri : i ∈ R := by
      apply (mem i).mpr
      refine ⟨?_,e,?_⟩
      · intro iq
        have ki := ka i yi
        rw [iq,kq] at ki
        exact ki.elim nx.symm nt.symm
      · intro it
        subst i
        obtain ⟨_,u,v⟩ := (mem _).mp kt
        exact (ka t yi).elim u v
    exact Or.inl ((cover i ri).resolve_right (fun b => by have := low i b; omega))
  have hm (i) (ri : i ∈ R) : 5 ≤ d {q,x,m i} := by
    rcases cover i ri with ai|bi
    · have hi := ((fa i).mp ai).2
      have st := step m gm {q,t,i}
      rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,mx,
        (back t).mpr (Or.inr rfl),Finset.insert_comm x q] at st
      omega
    · have hi := ((fb i).mp bi).2
      have st := step m gm {q,x,i}
      rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,mx,
        (back x).mpr (Or.inl rfl),Finset.insert_comm x q] at st
      omega
  have st (i) : d {q,x,i} ≤ 1 + d {q,t,h i} := by
    have s := step h gh {q,x,i}
    rwa [Finset.image_insert,Finset.image_insert,Finset.image_singleton,hq,hx] at s
  refine ⟨yp,hm,?_,?_⟩
  · intro i hi
    have := ((fb i).mp hi).2
    have := st i
    have ri := outer t (h i) (Or.inr rfl) (by omega)
    exact (yp (h i) (by omega)).resolve_right ((mem _).mp ri).2.1
  · intro i hi
    have := st i
    exact yp (h i) (by omega)

-- No three-letter image of the whole set fits into a triple.
include top step in
private lemma short22 (f g l : Fin 7 → Fin 7) (gf : G f) (gg : G g) (gl : G l) :
    10 ≤ d (((Finset.univ.image f).image g).image l) := by
  have s₁ := step f gf Finset.univ
  have s₂ := step g gg (Finset.univ.image f)
  have s₃ := step l gl ((Finset.univ.image f).image g)
  omega

include top mono tri step nx mem fa fb cover outer gm gh gk mx back hq hx kq kx ka four
    split ypos mr hB hD in
private lemma words22 (zeroW : ∀ X, d X = 0 ↔ q ∉ X) :
    h t = x ∧ ((Finset.univ.image m).image h).image k = {q,k t,x,t} ∧
    ∃ i ∈ B, d {q,x,i} = 9 := by
  have ax : m x = q := (back _).mpr (Or.inl rfl)
  have at' : m t = q := (back _).mpr (Or.inr rfl)
  have inA (i) (hi : i ∈ A) : k i = x ∨ k i = t :=
    ka i ((by decide : 3 ≤ 6).trans ((fa i).mp hi).2)
  have cap := short22 d G top step m h k gm gh gk
  have exactImage : ((Finset.univ.image m).image h).image k = {q,k t,x,t} := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases split i with e | e | e | hi
      · rw [e,mx,hx]
        exact Or.inr (Or.inl rfl)
      · rw [e,ax,hq,kq]
        exact Or.inl rfl
      · rw [e,at',hq,kq]
        exact Or.inl rfl
      · right; right
        rcases hD (m i) (mr i hi) with a|e
        · exact inA _ a
        · rw [e]; exact kx
    · refine le_trans Finset.card_le_four ?_
      by_contra! small
      have := tri (((Finset.univ.image m).image h).image k) (by omega)
      omega
  have ht' : h t = x := by
    have cost := step h gh {q,x,t}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,hq,hx] at cost
    refine (ypos (h t) (by omega)).resolve_left ?_
    intro ta
    obtain ⟨_,tx,tt⟩ := (mem _).mp ((fa _).mp ta).1
    have mt : m (h t) ≠ q := fun e => ((back _).mp e).elim tx tt
    have goes (i) (ai : i ∈ A) : h i = x ∨ h i = t := by
      apply (back _).mp
      by_contra ne
      have hi := ((fa i).mp ai).2
      have s := step h gh {q,t,i}
      rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,hq] at s
      have z := step m gm {q,h t,h i}
      have out : q ∉ ({q,h t,h i} : Finset (Fin 7)).image m := by
        rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,mx]
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨nx.symm,
          mt.symm,Ne.symm ne⟩
      have := (zeroW _).mpr out
      omega
    have sub : ((Finset.univ.image h).image k).image m ⊆
        ({q,x,m (k t)} : Finset (Fin 7)) := by
      intro j hj
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases split i with e | e | e | hi
      · rw [e,hq,kq,mx]
        exact Or.inr (Or.inl rfl)
      · rw [e,hx]
        exact Or.inr (Or.inr rfl)
      · rw [e]
        exact Or.inl ((back _).mpr (inA _ ta))
      · rcases cover i hi with ai|bi
        · rcases goes i ai with e|e
          · rw [e]
            exact Or.inl ((back _).mpr kx)
          · rw [e]
            exact Or.inr (Or.inr rfl)
        · exact Or.inl ((back _).mpr (inA _ (hB i bi)))
    have lo := short22 d G top step h k m gh gk gm
    have up := tri _ ((Finset.card_le_card sub).trans Finset.card_le_three)
    omega
  refine ⟨ht',exactImage,m (k t),?_⟩
  rw [exactImage] at cap
  have sub : ({q,k t,x,t} : Finset (Fin 7)).image m ⊆
      ({q,x,m (k t)} : Finset (Fin 7)) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    rcases hi with e | e | e | e
    · exact Or.inr (Or.inl ((congrArg m e).trans mx))
    · exact Or.inr (Or.inr (congrArg m e))
    · exact Or.inl ((congrArg m e).trans ax)
    · exact Or.inl ((congrArg m e).trans at')
  have st := step m gm {q,k t,x,t}
  have inc := mono _ _ sub
  have up := tri ({q,x,m (k t)} : Finset (Fin 7)) Finset.card_le_three
  have hit : d {q,x,m (k t)} = 9 := by omega
  exact ⟨(fb _).mpr ⟨outer x _ (Or.inl rfl) (by omega),by omega⟩,hit⟩

-- There is room for at most one exterior state of x-cost below five.
-- Indeed all exterior images of m have x-cost at least five.
include size outer rank mx back split mr in
private lemma oneSmall22 {i j : Fin 7} (ri : i ∈ R) (rj : j ∈ R)
    (xi : d {q,x,i} < 5) (xj : d {q,x,j} < 5) : i = j := by
  by_contra ne
  have sub : ({i,j} : Finset (Fin 7)) ⊆ R :=
    Finset.insert_subset ri (Finset.singleton_subset_iff.mpr rj)
  have left : (R \ {i,j}).card = 2 := by
    rw [Finset.card_sdiff_of_subset sub,size,Finset.card_pair ne]
  have small : Finset.univ.image m ⊆ ({q,x} : Finset (Fin 7)) ∪ (R \ {i,j}) := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    rcases split p with e|e|e|rp
    · rw [e,mx]; simp
    · rw [e,(back x).mpr (Or.inl rfl)]; simp
    · rw [e,(back t).mpr (Or.inr rfl)]; simp
    have hi := mr p rp
    apply Finset.mem_union_right
    refine Finset.mem_sdiff.mpr ⟨outer x _ (Or.inl rfl) hi,?_⟩
    intro hm
    rcases Finset.mem_insert.mp hm with e|e
    · rw [e] at hi; omega
    · rw [Finset.mem_singleton] at e
      rw [e] at hi
      omega
  have bound := (Finset.card_le_card small).trans (Finset.card_union_le _ _)
  have two : ({q,x} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
  omega

include step mem fa fb low outer gh hq hD ht in
private lemma lowerA22 (i : Fin 7) (ai : i ∈ A) (xi : 5 ≤ d {q,x,i}) :
    h i ∈ A ∧ d {q,t,i} = 6 := by
  have yi := ((fa i).mp ai).2
  have st := step h gh {q,t,i}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,hq,ht] at st
  have rh := outer x (h i) (Or.inl rfl) (by omega)
  have ah := (hD i xi).resolve_right (((mem _).mp rh).2.1)
  refine ⟨ah,?_⟩
  by_contra ne
  have bh := (fb (h i)).mpr ⟨rh,by omega⟩
  have := low _ bh
  have := ((fa _).mp ah).2
  omega

-- Identify the four labels from the peak, levels seven and five,
-- and the one remaining occurrence of level eight.
include step mem size fa fb low lev cover outer gh rank mx back hq hx split mr hB hD ht peak in
private lemma classification22 :
    ∃ a b u v : Fin 7, A = {a,u} ∧ B = {b,v} ∧
      d {q,t,a} = 8 ∧ d {q,x,b} = 9 ∧ d {q,t,u} = 6 ∧
      d {q,x,v} = 7 ∧ d {q,x,u} = 5 ∧ ∀ i ∈ R, h (m i) ∈ A := by
  have atFive := lowerA22 q x t d G step R A B mem fa fb low outer h gh hq hD ht
  have small (i : Fin 7) (ri : i ∈ R) (yi : 7 ≤ d {q,t,i}) : d {q,x,i} < 5 := by
    by_contra! hi
    have := (atFive i ((fa i).mpr ⟨ri,by omega⟩) hi).2
    omega
  have apart (i : Fin 7) (ai : i ∈ A) (bi : i ∈ B) : False := by
    have := ((fa i).mp ai).2
    have := low i bi
    omega
  obtain ⟨b,bb,xb⟩ := peak
  have rb := ((fb _).mp bb).1
  let a := h b
  have aa : a ∈ A := hB b bb
  have ra := ((fa _).mp aa).1
  have ya : 8 ≤ d {q,t,a} := by
    have st := step h gh {q,x,b}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,hq,hx,xb] at st
    change 9 ≤ 1 + d {q,t,a} at st
    omega
  have xa := small a ra (by omega)
  obtain ⟨u,ru,eu⟩ := lev 5 (by decide) (by decide)
  have au : u ∈ A := by
    rcases cover u ru with ai|bi
    · exact ai
    · have := ((fb _).mp bi).2
      have := low u bi
      omega
  have xu : d {q,x,u} = 5 := by
    have := ((fa _).mp au).2
    omega
  have yu := (atFive u au xu.ge).2
  obtain ⟨v,rv,ev⟩ := lev 7 (by decide) (by decide)
  have xv : d {q,x,v} = 7 := by
    rcases ev with ex|ey
    · exact ex
    have av := oneSmall22 q x t d R size outer m rank mx back split mr ra rv xa
      (small v rv ey.ge)
    rw [av] at ya
    omega
  have bv := (fb v).mpr ⟨rv,by omega⟩
  have nau : a ≠ u := by intro e; rw [e] at ya; omega
  have nab : a ≠ b := by intro e; rw [e] at xa; omega
  have nav : a ≠ v := by intro e; rw [e] at xa; omega
  have nub : u ≠ b := by intro e; rw [e] at xu; omega
  have nuv : u ≠ v := by intro e; rw [e] at xu; omega
  have nbv : b ≠ v := by intro e; rw [e] at xb; omega
  have all (i : Fin 7) (ri : i ∈ R) : i = a ∨ i = u ∨ i = b ∨ i = v := by
    have four : ({a,u,b,v} : Finset (Fin 7)) = R := by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset ra
        (Finset.insert_subset ru (Finset.insert_subset rb (Finset.singleton_subset_iff.mpr rv))))
      rw [size,Finset.card_insert_of_notMem (by simp [nau,nab,nav]),
        Finset.card_insert_of_notMem (by simp [nub,nuv]),Finset.card_pair nbv]
    rw [← four] at ri
    simpa only [Finset.mem_insert,Finset.mem_singleton] using ri
  have ae : A = {a,u} := by
    ext i
    rw [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro ai
      rcases all i ((fa _).mp ai).1 with e|e|e|e
      · exact Or.inl e
      · exact Or.inr e
      · rw [e] at ai; exact (apart b ai bb).elim
      · rw [e] at ai; exact (apart v ai bv).elim
    · rintro (e|e)
      · rwa [e]
      · rwa [e]
  have be : B = {b,v} := by
    ext i
    rw [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro bi
      rcases all i ((fb _).mp bi).1 with e|e|e|e
      · rw [e] at bi; exact (apart a aa bi).elim
      · rw [e] at bi; exact (apart u au bi).elim
      · exact Or.inl e
      · exact Or.inr e
    · rintro (e|e)
      · rwa [e]
      · rwa [e]
  have ya8 : d {q,t,a} = 8 := by
    obtain ⟨i,ri,e⟩ := lev 8 (by decide) (by decide)
    have := low b bb
    have := low v bv
    rcases all i ri with p|p|p|p <;> rw [p] at e <;> omega
  refine ⟨a,b,u,v,ae,be,ya8,xb,yu,xv,xu,?_⟩
  intro i ri
  have hi := mr i ri
  rcases cover _ (outer x _ (Or.inl rfl) hi) with ai|bi
  · exact (atFive _ ai hi).1
  · exact hB _ bi

include top tri step xt nx nt dx mem fa fb low cover outer gm gk mx back hq hx kq kx kt ka
    split full ae be ya xb yu xv xu hm in
private lemma finish22 : False := by
  -- Both inner states in the three-letter image must come from h(m(R)).
  have fromA (j : Fin 7) (ne : j ≠ q) (nc : k t ≠ j)
      (memj : j ∈ ({q,k t,x,t} : Finset (Fin 7))) : ∃ i ∈ A, k i = j := by
    rw [← full] at memj
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp memj
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    rcases split i with e|e|e|ri
    · rw [e,mx,hx] at eq
      exact (nc eq).elim
    · rw [(back i).mpr (Or.inl e),hq,kq] at eq
      exact (ne eq.symm).elim
    · rw [(back i).mpr (Or.inr e),hq,kq] at eq
      exact (ne eq.symm).elim
    · exact ⟨_,hm i ri,eq⟩
  have ck := (mem _).mp kt
  obtain ⟨j,ja,ej⟩ := fromA t nt ck.2.2 (by simp)
  have high := ((fa j).mp ja).2
  have sj := step k gk {q,t,j}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq,ej,
    Finset.pair_comm (k t) t] at sj
  have ca : k t ∈ A := (cover _ kt).resolve_right (fun h => by
    have := low _ h
    omega)
  have small : d {q,x,k t} < 6 := by
    by_contra! big
    have := low _ ((fb _).mpr ⟨kt,big⟩)
    omega
  have sa := step k gk {q,t,a}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq] at sa
  have eat : k a = t := (ka a (by omega)).resolve_left (fun e => by
    rw [e,Finset.pair_comm (k t) x] at sa
    omega)
  rw [eat,Finset.pair_comm (k t) t] at sa
  have eta : k t = a := by
    rw [ae,Finset.mem_insert,Finset.mem_singleton] at ca
    exact ca.resolve_right (fun e => by
      rw [e] at sa
      omega)
  obtain ⟨i,ia,ei⟩ := fromA x nx ck.2.1 (by simp)
  have eux : k u = x := by
    rw [ae,Finset.mem_insert,Finset.mem_singleton] at ia
    rcases ia with e|e
    · rw [e,eat] at ei
      exact (xt ei.symm).elim
    · rwa [← e]
  have ekt : k x = t := kx.resolve_left (fun e => by
    have su := step k gk {q,x,u}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq,e,eux] at su
    simp [dx,xu] at su)
  have goes (i : Fin 7) (ib : i ∈ B) : k i ∈ A := by
    have big : 7 ≤ d {q,x,i} := by
      rw [be,Finset.mem_insert,Finset.mem_singleton] at ib
      rcases ib with e|e <;> rw [e] <;> omega
    have si := step k gk {q,x,i}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq,ekt] at si
    exact (fa _).mpr ⟨outer t _ (Or.inr rfl) (by omega),by omega⟩
  -- k k m leaves at most three states, but its image has cost at least ten.
  have mt := (back t).mpr (Or.inr rfl)
  have sub : ((Finset.univ.image k).image k).image m ⊆
      ({q,x,m a} : Finset (Fin 7)) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hj
    rcases split p with e|e|e|pr
    · rw [e,kq,kq,mx]; simp
    · rw [e,ekt,eta]; simp
    · rw [e,eta,eat,mt]; simp
    · rcases cover p pr with pa|pb
      · rw [ae,Finset.mem_insert,Finset.mem_singleton] at pa
        rcases pa with e|e
        · rw [e,eat,eta]; simp
        · rw [e,eux,ekt,mt]; simp
      · have y := ((fa _).mp (goes p pb)).2
        rw [(back _).mpr (ka _ (by omega))]
        simp
  have small3 : ({q,x,m a} : Finset (Fin 7)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
  have fin := tri _ ((Finset.card_le_card sub).trans small3)
  have s1 := step k gk Finset.univ
  have s2 := step k gk (Finset.univ.image k)
  have s3 := step m gm ((Finset.univ.image k).image k)
  omega

end Five

section Costs
variable (q : Fin 7) (d : Finset (Fin 7) → ℕ)
  (G : (Fin 7 → Fin 7) → Prop)
  (step : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
  (zero : ∀ X, d X = 0 ↔ q ∉ X)
  (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
  (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
  (x t : Fin 7) (nx : x ≠ q) (nt : t ≠ q) (xt : x ≠ t)
  (dx : d {q,x} = 3) (dt : d {q,t} = 2)

include step zero pair down nx nt xt dx dt in
private lemma nineGone (top : d Finset.univ = 13)
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 9)
    (m : Fin 7 → Fin 7) (gm : G m) (mq : m q ≠ q)
    (rank : 5 ≤ (Finset.univ.image m).card)
    (cnt : (Finset.univ.filter fun p => m p ≠ q).card = 5) :
    (∀ f, G f → f q ≠ q → (f q = x ∨ f q = t) ∧ f x = q ∧ f t = q) ∧
    (∀ f, G f → f q = q → f x = x ∨ f x = t) ∧
    (∀ X, X.card ≤ 3 → d X ≤ 8) := by
  classical
  have back := fibres q d G step zero x t xt dx dt m gm mq cnt
  have mov (f) (gf : G f) (fq : f q ≠ q) : f x = q ∧ f t = q := by
    have ret (i) (hi : 2 ≤ d {q,i}) : f i = q := by
      obtain ⟨j,hj,eq⟩ := hit q d G step zero hi gf
      rcases Finset.mem_insert.mp hj with e|e
      · rw [e] at eq; contradiction
      · rwa [Finset.mem_singleton.mp e] at eq
    exact ⟨ret _ (by omega),ret _ (by omega)⟩
  have im := imageX q d G step zero x t dx m gm mq back mov
  have dir (f) (gf : G f) (fq : f q ≠ q) := (im f gf).2.1 fq
  refine ⟨fun f gf fq => ⟨dir f gf fq,mov f gf fq⟩,fun f gf => (im f gf).2.2,?_⟩
  intro X sz
  by_contra! hi
  have nine : d X = 9 := by have := tri X sz; omega
  let R : Finset (Fin 7) := Finset.univ \ {q,x,t}
  have mem (i) : i ∈ R ↔ i ≠ q ∧ i ≠ x ∧ i ≠ t := by simp [R]
  have size : R.card = 4 := by
    unfold R
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    simp [Finset.card_insert_of_notMem,xt,nx.symm,nt.symm]
  let A := R.filter fun i => 6 ≤ d {q,t,i}
  let B := R.filter fun i => 6 ≤ d {q,x,i}
  have fa (i) : i ∈ A ↔ i ∈ R ∧ 6 ≤ d {q,t,i} := Finset.mem_filter
  have fb (i) : i ∈ B ↔ i ∈ R ∧ 6 ≤ d {q,x,i} := Finset.mem_filter
  have split (i) : i = q ∨ i = x ∨ i = t ∨ i ∈ R := by
    rw [mem]
    by_cases a : i = q
    · exact Or.inl a
    by_cases b : i = x
    · exact Or.inr (Or.inl b)
    by_cases c : i = t
    · exact Or.inr (Or.inr (Or.inl c))
    exact Or.inr (Or.inr (Or.inr ⟨a,b,c⟩))
  have outer (p i) (ep : p = x ∨ p = t) (di : 5 ≤ d {q,p,i}) : i ∈ R :=
    (mem i).mpr (outside q d G step pair x t m gm back ep di)
  obtain ⟨k,gk,kq,kx,ka⟩ := exits q d G step zero down x t dx dt m gm mq back mov
  have low (i) (bi : i ∈ B) : d {q,t,i} ≤ 2 := by
    by_contra! no
    have xi := ((fb i).mp bi).2
    have st := step k gk {q,x,i}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq] at st
    have ri := (mem _).mp (outer _ (k i) kx (by omega))
    exact (ka i (by omega)).elim ri.2.1 ri.2.2
  have tight (l : ℕ) (bound : l ≤ 4) :
      ∃ Y : Finset (Fin 7), Y.card ≤ 3 ∧ d Y + l = 9 := by
    induction l with
    | zero => exact ⟨X,sz,by omega⟩
    | succ l ih =>
      obtain ⟨Y,sy,dy⟩ := ih (by omega)
      obtain ⟨f,_,e⟩ := down Y (by omega) (by omega)
      exact ⟨Y.image f,Finset.card_image_le.trans sy,by omega⟩
  have lev (j : ℕ) (jl : 5 ≤ j) (jh : j ≤ 9) :
      ∃ i ∈ R, d {q,x,i} = j ∨ d {q,t,i} = j := by
    obtain ⟨Y,cy,dy⟩ := tight (9-j) (by omega)
    obtain ⟨i,ri,e⟩ := label q d G step zero pair x t m gm mq back Y cy (by omega)
    refine ⟨i,(mem i).mpr ri,?_⟩
    rcases e with e|e
    · rw [e] at dy; left; omega
    · rw [e] at dy; right; omega
  have cover := (fill22 q x t d R A B size fa fb low lev).1
  obtain ⟨mx,four,kt,h,gh,hq,hx⟩ :=
    force22 q x t d G step dx dt R A B fa fb low lev cover outer m k gm gk back kq kx ka
      zero mov mq dir down
  obtain ⟨ypos,mr,hB,hD⟩ :=
    movement22 q x t d G step nx nt R A B mem fa fb low cover outer m h k gm gh mx back hq hx kq kt ka
  obtain ⟨ht,full,peak⟩ :=
    words22 q x t d G top mono tri step nx R A B mem fa fb cover outer m h k gm gh gk
      mx back hq hx kq kx ka four split ypos mr hB hD zero
  obtain ⟨a,b,u,v,ae,be,ya,xb,yu,xv,xu,hm⟩ :=
    classification22 q x t d G step R A B mem size fa fb low lev cover outer m h gh rank
      mx back hq hx split mr hB hD ht peak
  exact finish22 q x t d G top tri step xt nx nt dx R A B mem fa fb low cover outer m h k
    gm gk mx back hq hx kq kx kt ka split full a b u v ae be ya xb yu xv xu hm

end Costs

def H1 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      5 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card ∈
        Finset.Icc 4 5) ∧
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
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) →
    (∃ f, ok f ∧ (Finset.univ.image f).card = 5) → False

def H2 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      5 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card ∈
        Finset.Icc 4 5) ∧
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
    (∃ f, ok f ∧ (Finset.univ.image f).card = 5) →
    ∀ x t, d {q,x} = 3 → d {q,t} = 2 →
    (∀ f, ok f → f q ≠ q → (f q = x ∨ f q = t) ∧ f x = q ∧ f t = q) →
    (∀ f, ok f → f q = q → f x = x ∨ f x = t) → False

theorem main : H1 → H2 → OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro low high q d ok top mono zero pair tri count move down cuts minrank
  have step (f) (hf : ok f) := hf.2.2
  by_cases small : ∀ X : Finset (Fin 7), X.card ≤ 2 → d X ≤ 2
  · exact low q d top mono zero small (low_bound q d ok step zero small tri down)
      count move down cuts minrank
  obtain ⟨m,gm,mq,cnt⟩ := move
  obtain ⟨x,t,nx,nt,xt,dx,dt⟩ :=
    twoLevels q d ok step zero pair down ⟨m,gm,mq⟩ small
  obtain ⟨toE,fix,eight⟩ :=
    nineGone q d ok step zero pair down x t nx nt xt dx dt top mono tri m gm mq gm.1 cnt
  exact high q d top mono zero pair eight count ⟨m,gm,mq,cnt⟩ down cuts minrank x t dx dt toE fix

end OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H2_R1_H1_R1
