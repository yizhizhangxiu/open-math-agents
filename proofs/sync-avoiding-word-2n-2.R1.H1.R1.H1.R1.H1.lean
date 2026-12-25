import OMAReductions.R_sync_avoiding_word_2n_2_R1_H1_R1_H1_R1
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype

-- First proof on main
-- Credit: @natejohn86nh
-- Shorter proof by @yizhizhangxiu, independently submitted in #354613.

/-!
# Five-state avoidance, uniqueness of the first triple

This shorter argument proves H1 of #354239.

Relabel the target as 4 and a distinguished triple as {0,1,4}. The sets
containing 4 are indexed by the 16 subsets of {0,1,2,3}. A layer is a
16-bit number. Sets missing 4 are present in every layer.

A second bit vector tracks the 5^5 maps, indexed by their base-five
digits. Even maps of small rank may be retained. For each strict
expansion u to v, delete every map sending a set outside v into u.
Each new set in v needs at least one map sending it into u. Retest
these obligations from every earlier expansion after each deletion.

The list of 168 candidates is checked for completeness in enum_ok.
The lemma run_complete shows that a counterexample would pass all
tests. The final search is evaluated by the kernel.
-/

namespace AvoidCheckH1

def pack (w : ℕ) (h : ℕ → ℕ) : ℕ :=
  let v := fun j => ((h j &&& (2^w - 1)) <<< (w * j))
  v 0 ||| v 1 ||| v 2 ||| v 3 ||| v 4

-- At depth n, bit m says that digit x of m lies in t, for x < n.
def coord (x t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pack (5^n) fun j =>
    if x == n then (if t.testBit j then 2^(5^n) - 1 else 0) else coord x t n

def full : ℕ := 2^3125 - 1

def fits (s t : ℕ) : ℕ :=
  let pick := fun i => if s.testBit i then coord i t 5 else full
  pick 0 &&& pick 1 &&& pick 2 &&& pick 3 &&& coord 4 t 5

def cells : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def parts (u : ℕ) : List ℕ := cells.filter (fun s => u.testBit s)

-- Maps sending cell s into the family coded by u. The mask 15
-- represents the set of all four non-target states.
def cover (u s : ℕ) : ℕ :=
  (parts u).foldr (fun t v => fits s (t + 16) ||| v) (fits s 15)

def ideals : List ℕ :=
  [0, 1, 3, 5, 7, 15, 17, 19, 21, 23, 31, 51,
   55, 63, 85, 87, 95, 119, 127, 255, 257, 259, 261, 263,
   271, 273, 275, 277, 279, 287, 307, 311, 319, 341, 343, 351,
   375, 383, 511, 771, 775, 783, 787, 791, 799, 819, 823, 831,
   855, 863, 887, 895, 1023, 1285, 1287, 1295, 1301, 1303, 1311, 1335,
   1343, 1365, 1367, 1375, 1399, 1407, 1535, 1799, 1807, 1815, 1823, 1847,
   1855, 1879, 1887, 1911, 1919, 2047, 3855, 3871, 3903, 3935, 3967, 4095,
   4369, 4371, 4373, 4375, 4383, 4403, 4407, 4415, 4437, 4439, 4447, 4471,
   4479, 4607, 4883, 4887, 4895, 4915, 4919, 4927, 4951, 4959, 4983, 4991,
   5119, 5397, 5399, 5407, 5431, 5439, 5461, 5463, 5471, 5495, 5503, 5631,
   5911, 5919, 5943, 5951, 5975, 5983, 6007, 6015, 6143, 7967, 7999, 8031,
   8063, 8191, 13107, 13111, 13119, 13175, 13183, 13311, 14135, 14143, 14199, 14207,
   14335, 16191, 16255, 16383, 21845, 21847, 21855, 21879, 21887, 22015, 22359, 22367,
   22391, 22399, 22527, 24415, 24447, 24575, 30583, 30591, 30719, 32639, 32767, 65535]

def grows (u v k : ℕ) : Bool :=
  (u &&& v == u) && (u != v) && ((parts v).length ≤ 7+k)

def pool (u v K : ℕ) : ℕ :=
  let bad := (cells.filter fun s => !(v.testBit s)).foldr (fun s m => cover u s ||| m) 0
  K ^^^ (K &&& bad)

def extra (u v : ℕ) : List ℕ :=
  ((parts v).filter fun s => !(u.testBit s)).map (cover u)

def live (K : ℕ) (needs : List ℕ) : Bool :=
  needs.all fun m => K &&& m != 0

def search : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | n+1, k, u, K, needs =>
    (ideals.filter (fun v => grows u v (k+1))).any fun v =>
      let J := pool u v K
      let L := extra u v ++ needs
      live J L && search n (k+1) v J L

def run (n v : ℕ) : Bool :=
  let J := pool 0 v full
  let L := extra 0 v
  live J L && search n 1 v J L

private lemma read_pack (w : ℕ) (h : ℕ → ℕ) (j r : ℕ) (hj : j < 5) (hr : r < w) :
    (pack w h).testBit (r + w*j) = (h j).testBit r := by
  let v := fun i => ((h i &&& (2^w - 1)) <<< (w*i))
  have diag : (v j).testBit (r+w*j) = (h j).testBit r := by
    simp [v, hr]
  have other (i : ℕ) (hi : i ≠ j) : (v i).testBit (r+w*j) = false := by
    simp only [v, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    rcases lt_or_gt_of_ne hi with lt | gt
    · have hw := Nat.mul_le_mul_left w (show i+1 ≤ j from lt)
      rw [Nat.mul_succ] at hw
      rw [decide_eq_false (by omega : ¬ r+w*j-w*i < w)]
      simp
    · have hw := Nat.mul_le_mul_left w (show j+1 ≤ i from gt)
      rw [Nat.mul_succ] at hw
      rw [decide_eq_false (by omega : ¬ r+w*j ≥ w*i)]
      simp
  change (v 0 ||| v 1 ||| v 2 ||| v 3 ||| v 4).testBit _ = _
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [Nat.testBit_or, diag, other, Bool.false_or, Bool.or_false]

def code (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => code g n + 5^n * g n

private lemma code_lt (g : ℕ → ℕ) (hg : ∀ i, g i < 5) (n : ℕ) : code g n < 5^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h := Nat.mul_le_mul_left (5^n) (show g n ≤ 4 by have := hg n; omega)
    rw [code, pow_succ]
    omega

private lemma read_coord (g : ℕ → ℕ) (hg : ∀ i, g i < 5) (x t n : ℕ) (hx : x < n) :
    (coord x t n).testBit (code g n) = t.testBit (g x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [coord, code, read_pack _ _ _ _ (hg n) (code_lt g hg n)]
    by_cases eq : x = n
    · subst x
      simp only [beq_self_eq_true, if_true]
      cases h : t.testBit (g n) <;> simp [code_lt g hg n]
    · simp only [beq_iff_eq, eq, if_false]
      exact ih (by omega)

def wordSet (t : ℕ) : Finset (Fin 5) := Finset.univ.filter fun p => t.testBit p.val

def base (s : ℕ) : Finset (Fin 5) := insert 4 (wordSet s)

private lemma read_fits (g : ℕ → ℕ) (hg : ∀ i, g i < 5) (s t : ℕ) :
    (fits s t).testBit (code g 5) = true ↔
      ∀ i ∈ base s, t.testBit (g i.val) = true := by
  have hf : full.testBit (code g 5) = true := by
    unfold full
    rw [show 3125 = 5^5 by decide, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (code_lt g hg 5)
  have pick (i : ℕ) (hi : i < 5) :
      (if s.testBit i then coord i t 5 else full).testBit (code g 5) = true ↔
      (s.testBit i = true → t.testBit (g i) = true) := by
    cases e : s.testBit i <;> simp [hf, read_coord g hg i t 5 hi]
  simp only [fits, Nat.testBit_and, Bool.and_eq_true, pick 0 (by decide), pick 1 (by decide),
    pick 2 (by decide), pick 3 (by decide), read_coord g hg 4 t 5 (by decide)]
  constructor
  · rintro ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ i hi
    fin_cases i <;> simp [base, wordSet] at hi ⊢
    · exact h0 (by simpa using hi)
    · exact h1 hi
    · exact h2 hi
    · exact h3 hi
    · exact h4
  · intro h
    exact ⟨⟨⟨⟨fun h0 => h 0 (by simp [base, wordSet, h0]),
      fun h1 => h 1 (by simp [base, wordSet, h1])⟩,
      fun h2 => h 2 (by simp [base, wordSet, h2])⟩,
      fun h3 => h 3 (by simp [base, wordSet, h3])⟩, h 4 (by simp [base])⟩

abbrev State := Fin 5
abbrev Family := Finset (Finset State)

def cell (e : Equiv.Perm State) (s : ℕ) : Finset State := (base s).map e.toEmbedding

private lemma cell_mem (e : Equiv.Perm State) (s : ℕ) : e 4 ∈ cell e s :=
  Finset.mem_map.mpr ⟨4, Finset.mem_insert_self _ _, rfl⟩

private lemma cell_all (e : Equiv.Perm State) (T : Finset State) (ht : e 4 ∈ T) :
    ∃ s < 16, cell e s = T := by
  have enum : ∀ U : Finset State, (4 : State) ∈ U → ∃ s : Fin 16, base s.val = U := by
    decide +kernel
  obtain ⟨s,hs⟩ := enum (T.map e.symm.toEmbedding) (Finset.mem_map.mpr
    ⟨e 4, ht, e.symm_apply_apply _⟩)
  refine ⟨s.val,s.isLt,?_⟩
  rw [cell, hs]
  ext x
  simp

private lemma cell_inj (e : Equiv.Perm State) {s t : ℕ} (hs : s < 16) (ht : t < 16)
    (he : cell e s = cell e t) : s = t := by
  have inj : ∀ i j : Fin 16, base i.val = base j.val → i.val = j.val := by decide +kernel
  exact inj ⟨s,hs⟩ ⟨t,ht⟩ (Finset.map_injective _ he)

private lemma base_word (s : ℕ) (hs : s < 16) : wordSet (s+16) = base s := by
  have h : ∀ i : Fin 16, wordSet (i.val+16) = base i.val := by decide +kernel
  exact h ⟨s,hs⟩

def translated (e : Equiv.Perm State) (f : State → State) (i : ℕ) : ℕ :=
  (e.symm (f (e (Fin.ofNat 5 i)))).val

private lemma trans_lt (e : Equiv.Perm State) (f : State → State) (i : ℕ) :
    translated e f i < 5 := Fin.isLt _

def key (e : Equiv.Perm State) (f : State → State) := code (translated e f) 5

private lemma fits_iff (e : Equiv.Perm State) (f : State → State) (s t : ℕ) :
    (fits s t).testBit (key e f) = true ↔
      (cell e s).image f ⊆ (wordSet t).map e.toEmbedding := by
  rw [key, read_fits _ (trans_lt e f)]
  have mem (i : State) : f (e i) ∈ (wordSet t).map e.toEmbedding ↔
      t.testBit (translated e f i.val) = true := by
    rw [← Finset.mem_map' e.symm.toEmbedding]
    simp [wordSet, translated]
  constructor
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact (mem i).2 (h i hi)
  · intro h i hi
    exact (mem i).1 (h (Finset.mem_image.mpr
      ⟨e i, Finset.mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩))

private lemma absent (e : Equiv.Perm State) (T : Finset State) :
    T ⊆ (wordSet 15).map e.toEmbedding ↔ e 4 ∉ T := by
  have hh : ∀ i : State, i ∈ wordSet 15 ↔ i ≠ 4 := by decide +kernel
  constructor
  · intro h hx
    have ht : e.toEmbedding 4 ∈ (wordSet 15).map e.toEmbedding := h hx
    exact (hh _).1 ((Finset.mem_map' _).1 ht) rfl
  · intro h x hx
    refine Finset.mem_map.mpr ⟨e.symm x,(hh _).2 ?_,e.apply_symm_apply _⟩
    intro he
    exact h (by rw [← he, e.apply_symm_apply]; exact hx)

private lemma union_bit (a j : ℕ) (f : ℕ → ℕ) (L : List ℕ) :
    (L.foldr (fun x y => f x ||| y) a).testBit j = true ↔
    a.testBit j = true ∨ ∃ x ∈ L, (f x).testBit j = true := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih]
    simp only [List.mem_cons]
    grind

private lemma cells_range : cells = List.range 16 := by decide

private lemma mem_parts (s u : ℕ) : s ∈ parts u ↔ s < 16 ∧ u.testBit s = true := by
  rw [parts, cells_range, List.mem_filter, List.mem_range]

structure Layer (e : Equiv.Perm State) (D : Family) (u : ℕ) : Prop where
  free : ∀ T : Finset State, e 4 ∉ T → T ∈ D
  down : ∀ S ∈ D, ∀ T, T ⊆ S → T ∈ D
  spec : ∀ s : ℕ, u.testBit s = true ↔ s < 16 ∧ cell e s ∈ D

private lemma read_cover {e : Equiv.Perm State} {D : Family} {u : ℕ} (h : Layer e D u)
    (s : ℕ) (f : State → State) :
    (cover u s).testBit (key e f) = true ↔ (cell e s).image f ∈ D := by
  rw [cover, union_bit _ _ (fun t => fits s (t+16)), fits_iff, absent]
  constructor
  · rintro (hn | ⟨t,ht,hm⟩)
    · exact h.free _ hn
    · have p := (h.spec t).1 ((mem_parts t u).1 ht).2
      rw [fits_iff, base_word t p.1] at hm
      exact h.down _ p.2 _ hm
  · intro hT
    by_cases hq : e 4 ∈ (cell e s).image f
    · obtain ⟨t,lt,he⟩ := cell_all e _ hq
      refine .inr ⟨t,(mem_parts _ _).2 ⟨lt,(h.spec t).2 ⟨lt,he.symm ▸ hT⟩⟩,?_⟩
      rw [fits_iff, base_word _ lt]
      exact le_of_eq he.symm
    · exact .inl hq

private lemma layer_count {e : Equiv.Perm State} {D : Family} {u : ℕ} (h : Layer e D u) :
    (parts u).length + 16 ≤ D.card := by
  let X := (parts u).toFinset
  let Y := (Finset.univ.erase (e 4)).powerset
  have cy : Y.card = 16 := by simp [Y, Finset.card_erase_of_mem, State]
  have cx : (X.image (cell e)).card = (parts u).length := by
    rw [Finset.card_image_iff.mpr, List.toFinset_card_of_nodup]
    · unfold parts
      rw [cells_range]
      exact (List.nodup_range.filter _)
    · intro s hs t ht he
      exact cell_inj e ((mem_parts s u).1 (List.mem_toFinset.mp hs)).1
        ((mem_parts t u).1 (List.mem_toFinset.mp ht)).1 he
  have dis : Disjoint (X.image (cell e)) Y := by
    rw [Finset.disjoint_left]
    intro T ht hy
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.subset_erase.mp (Finset.mem_powerset.mp hy)).2 (cell_mem e s)
  have sub : X.image (cell e) ∪ Y ⊆ D := by
    intro T ht
    rcases Finset.mem_union.mp ht with hx | hy
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
      exact ((h.spec _).1 ((mem_parts s u).1 (List.mem_toFinset.mp hs)).2).2
    · exact h.free _ (Finset.subset_erase.mp (Finset.mem_powerset.mp hy)).2
  have hh := Finset.card_le_card sub
  rwa [Finset.card_union_of_disjoint dis, cx, cy] at hh

private lemma grows_ok {e : Equiv.Perm State} {D E : Family} {u v : ℕ} (hu : Layer e D u)
    (hv : Layer e E v) (ss : D ⊂ E) (k : ℕ) (cap : E.card ≤ 23 + k) :
    grows u v k = true := by
  have inc : u &&& v = u := by
    apply Nat.eq_of_testBit_eq
    intro s
    rw [Nat.testBit_and]
    cases eq : u.testBit s with
    | false => rfl
    | true =>
      obtain ⟨hs,hx⟩ := (hu.spec s).1 eq
      rw [(hv.spec s).2 ⟨hs,ss.1 hx⟩]
      rfl
  have ne : u ≠ v := by
    intro eq
    subst v
    obtain ⟨T,ht,hn⟩ := Finset.exists_of_ssubset ss
    obtain ⟨s,hs,rfl⟩ := cell_all e T (by by_contra h; exact hn (hu.free T h))
    exact hn ((hu.spec s).1 ((hv.spec s).2 ⟨hs,ht⟩)).2
  have ct := layer_count hv
  simp only [grows, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
  exact ⟨⟨inc,ne⟩,by omega⟩

-- Generate all down-sets one position at a time. A new bit may be set
-- only if all its proper subsets are already present.
def build : ℕ → List ℕ
  | 0 => [0]
  | n+1 => (build n).flatMap fun u =>
    if (List.range n).all (fun j => !(j &&& n == j) || u.testBit j)
    then [u, u ||| 2^n] else [u]

private lemma enum_ok : (build 16).all (fun u => ideals.contains u) = true := by
  decide +kernel

private lemma base_sub (s t : ℕ) (h : s &&& t = s) : base s ⊆ base t := by
  apply Finset.insert_subset_insert
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  have he := congrArg (fun m : ℕ => m.testBit i.val) h
  change (s &&& t).testBit i.val = s.testBit i.val at he
  rw [Nat.testBit_and,hi', Bool.true_and] at he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩

private lemma build_ok (e : Equiv.Perm State) (D : Family)
    (down : ∀ S ∈ D, ∀ T, T ⊆ S → T ∈ D) (n : ℕ) :
    ∃ u ∈ build n, ∀ s : ℕ, u.testBit s = true ↔ s < n ∧ cell e s ∈ D := by
  induction n with
  | zero => exact ⟨0,by simp [build],by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,spec⟩ := ih
    by_cases h : cell e n ∈ D
    · have pass : (List.range n).all (fun j => !(j &&& n == j) || u.testBit j) = true := by
        rw [List.all_eq_true]
        intro j hj
        by_cases he : j &&& n = j
        · rw [Bool.or_eq_true]
          exact .inr ((spec _).2 ⟨List.mem_range.mp hj,
            down _ h _ (Finset.map_subset_map.mpr (base_sub _ _ he))⟩)
        · simp [he]
      refine ⟨u ||| 2^n, ?_, ?_⟩
      · rw [build, List.mem_flatMap]
        exact ⟨u,hu,by simp [pass]⟩
      · intro s
        rw [Nat.testBit_or, Bool.or_eq_true, spec, Nat.testBit_two_pow, decide_eq_true_eq]
        by_cases hs : n = s
        · subst s; simp [h]
        · have ht : s < n+1 ↔ s < n := by omega
          simp [hs,ht]
    · refine ⟨u, ?_, ?_⟩
      · rw [build, List.mem_flatMap]
        exact ⟨u,hu,by split <;> simp⟩
      · intro s
        rw [spec]
        by_cases hs : n = s
        · subst s; simp [h]
        · have ht : s < n+1 ↔ s < n := by omega
          rw [ht]

private lemma make_layer (e : Equiv.Perm State) (D : Family)
    (free : ∀ S : Finset State, e 4 ∉ S → S ∈ D)
    (down : ∀ S ∈ D, ∀ T, T ⊆ S → T ∈ D) :
    ∃ u ∈ ideals, Layer e D u := by
  obtain ⟨u,hu,spec⟩ := build_ok e D down 16
  have he := List.all_eq_true.mp enum_ok u hu
  exact ⟨u,by simpa using he,⟨free,down,spec⟩⟩

-- An admissible map survives every filter. Each obligation has some
-- admissible witness, which must survive even the later filters.
def Safe {k : ℕ} (D : Fin (k+1) → Family) (f : State → State) : Prop :=
  ∀ j : Fin k, ∀ T : Finset State, T.image f ∈ D j.castSucc → T ∈ D j.succ

structure Chain (k : ℕ) where
  e : Equiv.Perm State
  D : Fin (k+1) → Family
  U : Fin (k+1) → ℕ
  mem : ∀ i, U i ∈ ideals
  layer : ∀ i, Layer e (D i) (U i)
  cap : ∀ i, (D i).card ≤ 23 + i.val
  step : ∀ i : Fin k, D i.castSucc ⊂ D i.succ
  maps : ∀ i : Fin k, ∀ S ∈ D i.succ, S ∉ D i.castSucc →
    ∃ f : State → State, S.image f ∈ D i.castSucc ∧ Safe D f

def Good {k : ℕ} (c : Chain k) (K : ℕ) (L : List ℕ) : Prop :=
  (∀ f, Safe c.D f → K.testBit (key c.e f) = true) ∧
  (∀ m ∈ L, ∃ f, Safe c.D f ∧ m.testBit (key c.e f) = true)

private lemma good_live {k : ℕ} (c : Chain k) (K : ℕ) (L : List ℕ) (h : Good c K L) :
    live K L = true := by
  rw [live, List.all_eq_true]
  intro m hm
  obtain ⟨f,hf,he⟩ := h.2 m hm
  rw [bne_iff_ne]
  intro eq
  have hb : (K &&& m).testBit (key c.e f) = true := by
    rw [Nat.testBit_and, h.1 f hf, he]; rfl
  simp [eq] at hb

private lemma advance {k : ℕ} (c : Chain k) (i : Fin k) (K : ℕ) (L : List ℕ)
    (h : Good c K L) :
    Good c (pool (c.U i.castSucc) (c.U i.succ) K)
      (extra (c.U i.castSucc) (c.U i.succ) ++ L) := by
  let u := c.U i.castSucc
  let v := c.U i.succ
  have hu : Layer c.e (c.D i.castSucc) u := c.layer _
  have hv : Layer c.e (c.D i.succ) v := c.layer _
  constructor
  · intro f hf
    let bad := (cells.filter fun s => !(v.testBit s)).foldr
      (fun s m => cover u s ||| m) 0
    have off : bad.testBit (key c.e f) = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      rcases (union_bit 0 _ (cover u) _).1 hit with h0 | ⟨s,hs,hm⟩
      · simp at h0
      · obtain ⟨hc,nn⟩ := List.mem_filter.mp hs
        rw [cells_range,List.mem_range] at hc
        have hh := hf i _ ((read_cover hu s f).1 hm)
        rw [(hv.spec _).2 ⟨hc,hh⟩] at nn
        contradiction
    change (K ^^^ (K &&& bad)).testBit (key c.e f) = true
    rw [Nat.testBit_xor, Nat.testBit_and, off, h.1 f hf]
    rfl
  · intro m hm
    rcases List.mem_append.mp hm with hx | hx
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hp,hn⟩ := List.mem_filter.mp hs
      obtain ⟨lt,hv'⟩ := (hv.spec s).1 ((mem_parts s v).1 hp).2
      have nh : cell c.e s ∉ c.D i.castSucc := by
        intro hin
        rw [(hu.spec _).2 ⟨lt,hin⟩] at hn
        contradiction
      obtain ⟨f,hi,hf⟩ := c.maps i _ hv' nh
      exact ⟨f,hf,(read_cover hu s f).2 hi⟩
    · exact h.2 _ hx

private lemma search_complete {k : ℕ} (c : Chain k) (n i : ℕ) (eq : i+n = k)
    (K : ℕ) (L : List ℕ) (h : Good c K L) :
    search n i (c.U ⟨i,by omega⟩) K L = true := by
  induction n generalizing i K L with
  | zero => rfl
  | succ n ih =>
    let j : Fin k := ⟨i,by omega⟩
    have next := advance c j K L h
    rw [search,List.any_eq_true]
    refine ⟨c.U j.succ,List.mem_filter.mpr ⟨c.mem _,?_⟩,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · exact grows_ok (c.layer j.castSucc) (c.layer j.succ) (c.step j) _ (c.cap j.succ)
    · exact good_live c _ _ next
    · exact ih (i+1) (by omega) _ _ next

private lemma run_complete {k : ℕ} (c : Chain (k+1)) (hz : c.U 0 = 0) :
    run k (c.U 1) = true := by
  have init : Good c full [] := by
    refine ⟨fun f _ => ?_, by simp⟩
    unfold full key
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (code_lt _ (trans_lt c.e f) 5)
  have next := advance c 0 full [] init
  change Good c (pool (c.U 0) (c.U 1) full) (extra (c.U 0) (c.U 1) ++ []) at next
  rw [hz,List.append_nil] at next
  rw [run, Bool.and_eq_true]
  exact ⟨good_live c _ _ next, search_complete c k 1 (by omega) _ _ next⟩

private lemma normalize (q : State) (A : Finset State) (hq : q ∈ A) (ca : A.card = 3) :
    ∃ e : Equiv.Perm State, e 4 = q ∧ cell e 3 = A := by
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_map_finset_eq (base 3) A
    ((by decide : (base 3).card = 3).trans ca.symm)
  have h4 : σ 4 ∈ A := hs ▸ cell_mem σ 3
  let e := σ.trans (Equiv.swap (σ 4) q)
  refine ⟨e,Equiv.swap_apply_left _ _,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    change Equiv.swap (σ 4) q (σ y) ∈ A
    by_cases h : σ y = σ 4
    · rw [h,Equiv.swap_apply_left]; exact hq
    by_cases g : σ y = q
    · rw [g,Equiv.swap_apply_right]; exact h4
    rw [Equiv.swap_apply_of_ne_of_ne h g]
    exact hs ▸ (show σ y ∈ (base 3).map σ.toEmbedding from Finset.mem_map.mpr ⟨y,hy,rfl⟩)
  · rw [cell,Finset.card_map,ca]
    decide

private lemma realize (k : ℕ) (e : Equiv.Perm State) (D : Fin (k+2) → Family)
    (zero : ∀ S, S ∈ D 0 ↔ e 4 ∉ S)
    (cap : ∀ i, (D i).card ≤ 23 + i.val)
    (down : ∀ i, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i)
    (step : ∀ i : Fin (k+1), D i.castSucc ⊂ D i.succ)
    (maps : ∀ i : Fin (k+1), ∀ S ∈ D i.succ, S ∉ D i.castSucc →
      ∃ f : State → State, 4 ≤ (Finset.univ.image f).card ∧
        S.image f ∈ D i.castSucc ∧ Safe D f) :
    ∃ v ∈ ideals, Layer e (D 1) v ∧ (parts v).length ≤ 8 ∧ run k v = true := by
  have free (i : Fin (k+2)) (T : Finset State) (hn : e 4 ∉ T) : T ∈ D i := by
    induction i using Fin.induction with
    | zero => exact (zero T).2 hn
    | succ j ih => exact (step j).1 ih
  choose U hm hl using fun i => make_layer e (D i) (free i) (down i)
  let c : Chain (k+1) := ⟨e,D,U,hm,hl,cap,step,by
    intro i S hin hn
    obtain ⟨f,_,hs,hf⟩ := maps i S hin hn
    exact ⟨f,hs,hf⟩⟩
  have z : U 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro s
    rw [Nat.zero_testBit]
    apply Bool.eq_false_iff.mpr
    intro h
    exact (zero _).1 (((hl 0).spec _).1 h).2 (cell_mem e s)
  have bound := layer_count (hl 1)
  have h1 : (D 1).card ≤ 24 := cap 1
  exact ⟨U 1,hm _,hl _,by omega,run_complete c z⟩

def rival (v : ℕ) : Bool :=
  v.testBit 3 && ((parts v).length ≤ 8) &&
    ((parts v).any fun t => t != 3 && (base t).card == 3) &&
    ((parts v).all fun t => (base t).card ≤ 3)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private lemma reject :
    (ideals.filter rival).all (fun v => !(run 4 v)) = true := by decide +kernel

end AvoidCheckH1

open AvoidCheckH1

theorem OMA.solution : OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H1_R1.H1 := by
  intro q D zero cap down step maps small A ha qa ca B hb qb cb
  by_contra ne
  obtain ⟨e,rfl,hA⟩ := normalize q A qa ca
  obtain ⟨v,hm,hv,size,ok⟩ := realize 4 e D zero cap down step maps
  obtain ⟨t,lt,hB⟩ := cell_all e B qb
  have test : rival v = true := by
    simp only [rival,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true,
      bne_iff_ne,beq_iff_eq]
    refine ⟨⟨⟨(hv.spec _).2 ⟨by decide,hA.symm ▸ ha⟩,size⟩,⟨t,?_,?_,?_⟩⟩,?_⟩
    · exact (mem_parts t v).2 ⟨lt,(hv.spec _).2 ⟨lt,hB.symm ▸ hb⟩⟩
    · intro ht; subst t; exact ne (hA.symm.trans hB)
    · rw [← hB,cell,Finset.card_map] at cb
      exact cb
    · intro s hs
      have h := small _ ((hv.spec s).1 ((mem_parts s v).1 hs).2).2 (cell_mem e s)
      rwa [cell,Finset.card_map] at h
  have bad := List.all_eq_true.mp reject v (List.mem_filter.mpr ⟨hm,test⟩)
  simp [ok] at bad
