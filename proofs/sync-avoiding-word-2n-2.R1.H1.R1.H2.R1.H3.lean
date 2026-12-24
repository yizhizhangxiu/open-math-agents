import OMAReductions.R_sync_avoiding_word_2n_2_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-!
# Six states, with a largest first-round set of size 3

Credit: @yizhizhangxiu. This proves step H3 of #355176. The bit masks for
all 6^6 maps use the coordinate construction of #355458.

Assign each subset its first appearance time, capped at eleven. Fix a
letter m witnessing a largest new set through the target in round one.
Push lower bounds forward under m and pull upper bounds back by m.
Whenever the lower bound on S exceeds the upper bound on T by at least
two, every map taking S inside T is forbidden. A nonempty closed family
of sets through the target would contradict the escape condition on
ordered pairs, by looking at the members of smallest cardinality.

The finite certificates split on integer time inequalities. Each leaf
exhibits either inconsistent bounds or a closed family. Every split,
cut, relabeling and bitset computation is checked by the Lean kernel.
-/

namespace SixDepth


abbrev State := Fin 6
abbrev Sub := Finset State
abbrev Family := Finset Sub
abbrev Letter := State → State

def Ok (D : Fin 11 → Family) (f : Letter) : Prop :=
  4 ≤ (Finset.univ.image f).card ∧
    ∀ j : Fin 10, ∀ T : Sub, T.image f ∈ D j.castSucc → T ∈ D j.succ

def Cuts (D : Fin 11 → Family) : Prop :=
  ∀ r : State, ∀ C : Finset (State × State), C.Nonempty → (r,r) ∉ C →
    ∃ p ∈ C, ∃ f : Letter, 4 ≤ (Finset.univ.image f).card ∧
      (f p.1,f p.2) ∉ C ∧ ∀ j : Fin 10, ∀ T : Sub,
        T.image f ∈ D j.castSucc → T ∈ D j.succ

-- Choose a smallest member of a hypothetically closed family. All letters
-- would be injective on each such member. The pairs of distinct elements
-- in minimal members would constitute a closed set missing the diagonal.
lemma escapes (q : State) (D : Fin 11 → Family) (cuts : Cuts D)
    (m : Letter) (hm : Ok D m) (moves : m q ≠ q)
    (C : Family) (ne : C.Nonempty) (through : ∀ S ∈ C, q ∈ S) :
    ∃ S ∈ C, ∃ f : Letter, Ok D f ∧ S.image f ∉ C := by
  classical
  by_contra! closed
  obtain ⟨S,hS,minS⟩ := Finset.exists_min_image C Finset.card ne
  have qS := through S hS
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp (through _ (closed S hS m hm))
  have aq : a ≠ q := by intro h; subst a; exact moves ea
  let P := (Finset.univ : Finset (State × State)).filter fun p =>
    p.1 ≠ p.2 ∧ ∃ T ∈ C, T.card = S.card ∧ p.1 ∈ T ∧ p.2 ∈ T
  have hP : P.Nonempty :=
    ⟨(a,q),Finset.mem_filter.mpr ⟨Finset.mem_univ _,aq,S,hS,rfl,ha,qS⟩⟩
  have diag : (q,q) ∉ P := fun h => (Finset.mem_filter.mp h).2.1 rfl
  obtain ⟨p,hp,f,rk,out,safe⟩ := cuts q P hP diag
  obtain ⟨diff,T,ht,size,hx,hy⟩ := (Finset.mem_filter.mp hp).2
  have hit := closed T ht f ⟨rk,safe⟩
  have eq : (T.image f).card = T.card :=
    Nat.le_antisymm Finset.card_image_le (size ▸ minS _ hit : T.card ≤ (T.image f).card)
  have inj : Set.InjOn f (T : Set State) := Finset.card_image_iff.mp eq
  apply out
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => diff (inj hx hy h),
    T.image f,hit,eq.trans size,Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hy⟩

structure Instance (b : ℕ) where
  q : State
  m : Letter
  d : Sub → ℕ
  cap : ∀ S, d S ≤ 11
  top : d Finset.univ = 11
  zero : ∀ S, q ∉ S → d S = 0
  lower : ∀ S, q ∈ S → b < S.card → 2 ≤ d S
  mono : Monotone d
  pair : ∀ S, S.card ≤ 2 → d S ≤ 7-b
  triple : ∀ S, S.card ≤ 3 → d S ≤ 12-b
  rank : 4 ≤ (Finset.univ.image m).card
  moves : m q ≠ q
  preimage : (Finset.univ.filter fun x => m x ≠ q).card = b
  step : ∀ S, d S ≤ d (S.image m) + 1
  escape : ∀ C : Family, C.Nonempty → (∀ S ∈ C, q ∈ S) →
    ∃ S ∈ C, ∃ f : Letter, (∀ T, d T ≤ d (T.image f) + 1) ∧ S.image f ∉ C

noncomputable def dist (D : Fin 11 → Family) (S : Sub) : ℕ := by
  classical
  exact Nat.find (p := fun i : ℕ => ∀ h : i < 11, S ∈ D ⟨i,h⟩)
    ⟨11, fun h => False.elim (Nat.lt_irrefl _ h)⟩

lemma dist_le (D : Fin 11 → Family) (S : Sub) (n : ℕ)
    (h : ∀ he : n < 11, S ∈ D ⟨n,he⟩) : dist D S ≤ n := by
  classical
  unfold dist
  exact Nat.find_min' _ h

lemma dist_mem (D : Fin 11 → Family) (S : Sub) (h : dist D S < 11) :
    S ∈ D ⟨dist D S,h⟩ := by
  classical
  unfold dist at *
  exact Nat.find_spec (p := fun i : ℕ => ∀ e : i < 11, S ∈ D ⟨i,e⟩)
    (show ∃ i : ℕ, ∀ e : i < 11, S ∈ D ⟨i,e⟩ from
      ⟨11, fun e => False.elim (Nat.lt_irrefl _ e)⟩) h

lemma realize {b : ℕ} (hb : b = 3 ∨ b = 4) (q : State) (D : Fin 11 → Family)
    (zero : ∀ S, S ∈ D 0 ↔ q ∉ S)
    (cap : ∀ i, (D i).card ≤ 53 + i.val)
    (down : ∀ i, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i)
    (step : ∀ i : Fin 10, D i.castSucc ⊂ D i.succ)
    (maps : ∀ i : Fin 10, ∀ S ∈ D i.succ, S ∉ D i.castSucc →
      ∃ f : Letter, 4 ≤ (Finset.univ.image f).card ∧ S.image f ∈ D i.castSucc ∧
        ∀ j : Fin 10, ∀ T : Sub, T.image f ∈ D j.castSucc → T ∈ D j.succ)
    (cuts : Cuts D)
    (pair : ∀ S : Sub, S.card ≤ 2 → S ∈ D ⟨7-b,by omega⟩)
    (triple : ∀ S : Sub, S.card ≤ 3 → S ∈ D ⟨12-b,by omega⟩)
    (maximum : ∀ S ∈ D 1, q ∈ S → S.card ≤ b)
    (anchor : ∃ S ∈ D 1, q ∈ S ∧ S.card = b) : Nonempty (Instance b) := by
  classical
  have mon : Monotone D := Fin.monotone_iff_le_succ.mpr fun i => (step i).1
  have bound (S : Sub) : dist D S ≤ 11 :=
    dist_le D S 11 fun e => False.elim (Nat.lt_irrefl _ e)
  have trans (f : Letter) (hf : Ok D f) (S : Sub) :
      dist D S ≤ dist D (S.image f) + 1 := by
    apply dist_le
    intro h
    exact hf.2 ⟨dist D (S.image f),by omega⟩ S (dist_mem D _ (by omega))
  obtain ⟨A,ha,qa,ca⟩ := anchor
  have an : A ∉ D 0 := fun h => (zero A).1 h qa
  obtain ⟨m,rk,av,valid⟩ := maps 0 A ha an
  have avoid := (zero _).1 av
  have sub : A ⊆ Finset.univ.filter (fun x => m x ≠ q) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e => avoid (Finset.mem_image.mpr ⟨x,hx,e⟩)⟩
  have move : m q ≠ q := (Finset.mem_filter.mp (sub qa)).2
  have exactSize : (Finset.univ.filter fun x => m x ≠ q).card = b := by
    apply Nat.le_antisymm _ (ca ▸ Finset.card_le_card sub)
    apply maximum _ _ (sub qa)
    apply valid 0
    apply (zero _).2
    intro hn
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_filter.mp hx).2 he
  refine ⟨⟨q,m,dist D,bound,?_,?_,?_,?_,?_,?_,rk,move,exactSize,trans m ⟨rk,valid⟩,?_⟩⟩
  · apply Nat.le_antisymm (bound _)
    by_contra! small
    let i : Fin 11 := ⟨dist D Finset.univ,small⟩
    have all : D i = Finset.univ := Finset.eq_univ_of_forall fun T =>
      down i _ (dist_mem D _ small) T (Finset.subset_univ _)
    have h := cap i
    rw [all,Finset.card_univ,Fintype.card_finset,Fintype.card_fin] at h
    omega
  · intro S h
    exact Nat.eq_zero_of_le_zero (dist_le D S 0 fun _ => (zero _).2 h)
  · intro S hs hcard
    by_contra! small
    have hit := dist_mem D S (by omega)
    exact (Nat.not_le_of_gt hcard) (maximum S (mon (show (⟨dist D S,by omega⟩ : Fin 11) ≤ 1
      from Nat.le_of_lt_succ small) hit) hs)
  · intro S T sub'
    exact dist_le D S _ fun h => down _ _ (dist_mem D T h) S sub'
  · intro S hs
    exact dist_le D S _ fun _ => pair S hs
  · intro S hs
    exact dist_le D S _ fun _ => triple S hs
  · intro C hc hq
    obtain ⟨S,hs,f,hf,out⟩ := escapes q D cuts m ⟨rk,valid⟩ move C hc hq
    exact ⟨S,hs,f,trans f hf,out⟩

open OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H2_R1

theorem caseThree (h : Instance 3 → False) : H3 := by
  intro q D z c d s _grow maps cuts _early pairs triples mx a
  obtain ⟨x⟩ := realize (b := 3) (.inl rfl) q D z c d s maps cuts pairs triples mx a
  exact h x

theorem caseFour (h : Instance 4 → False) : H2 := by
  intro q D z c d s _grow maps cuts _early pairs triples mx a
  obtain ⟨x⟩ := realize (b := 4) (.inr rfl) q D z c d s maps cuts pairs triples mx a
  exact h x

def pack (w : ℕ) (h : ℕ → ℕ) : ℕ :=
  let v := fun j => ((h j &&& (2^w - 1)) <<< (w * j))
  v 0 ||| v 1 ||| v 2 ||| v 3 ||| v 4 ||| v 5

def coord (x t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pack (6^n) fun j =>
    if x == n then (if t.testBit j then 2^(6^n) - 1 else 0) else coord x t n

def full : ℕ := 2^46656 - 1

def fits (s t : ℕ) : ℕ :=
  let pick := fun i => if s.testBit i then coord i t 6 else full
  pick 0 &&& pick 1 &&& pick 2 &&& pick 3 &&& pick 4 &&& pick 5

def cache (g : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t < 64 then
    (if t < 32 then (if t < 16 then (if t < 8 then (if t < 4 then (if t < 2 then (if t < 1 then g 0 else g 1) else (if t < 3 then g 2 else g 3)) else (if t < 6 then (if t < 5 then g 4 else g 5) else (if t < 7 then g 6 else g 7))) else (if t < 12 then (if t < 10 then (if t < 9 then g 8 else g 9) else (if t < 11 then g 10 else g 11)) else (if t < 14 then (if t < 13 then g 12 else g 13) else (if t < 15 then g 14 else g 15)))) else (if t < 24 then (if t < 20 then (if t < 18 then (if t < 17 then g 16 else g 17) else (if t < 19 then g 18 else g 19)) else (if t < 22 then (if t < 21 then g 20 else g 21) else (if t < 23 then g 22 else g 23))) else (if t < 28 then (if t < 26 then (if t < 25 then g 24 else g 25) else (if t < 27 then g 26 else g 27)) else (if t < 30 then (if t < 29 then g 28 else g 29) else (if t < 31 then g 30 else g 31))))) else (if t < 48 then (if t < 40 then (if t < 36 then (if t < 34 then (if t < 33 then g 32 else g 33) else (if t < 35 then g 34 else g 35)) else (if t < 38 then (if t < 37 then g 36 else g 37) else (if t < 39 then g 38 else g 39))) else (if t < 44 then (if t < 42 then (if t < 41 then g 40 else g 41) else (if t < 43 then g 42 else g 43)) else (if t < 46 then (if t < 45 then g 44 else g 45) else (if t < 47 then g 46 else g 47)))) else (if t < 56 then (if t < 52 then (if t < 50 then (if t < 49 then g 48 else g 49) else (if t < 51 then g 50 else g 51)) else (if t < 54 then (if t < 53 then g 52 else g 53) else (if t < 55 then g 54 else g 55))) else (if t < 60 then (if t < 58 then (if t < 57 then g 56 else g 57) else (if t < 59 then g 58 else g 59)) else (if t < 62 then (if t < 61 then g 60 else g 61) else (if t < 63 then g 62 else g 63)))))) else g t

def table (s t : ℕ) : ℕ := cache (fun x => cache (fits x) t) s

abbrev Lit := ℕ × ℕ
abbrev Values := List Lit
abbrev Fence := List ℕ × List ℕ

def incl (s t : ℕ) : Bool := s &&& t == s

def push (m : Letter) (s : ℕ) : ℕ :=
  let bit := fun i : State => if s.testBit i.val then 2^(m i).val else 0
  bit 0 ||| bit 1 ||| bit 2 ||| bit 3 ||| bit 4 ||| bit 5

def pull (m : Letter) (s : ℕ) : ℕ :=
  let bit := fun i : State => if s.testBit (m i).val then 2^i.val else 0
  bit 0 ||| bit 1 ||| bit 2 ||| bit 3 ||| bit 4 ||| bit 5

def lows (m : Letter) : ℕ → List ℕ → ℕ → ℕ → Values
  | 0, _, _, _ => []
  | n+1, seen, s, l =>
    if l ≤ 1 || seen.any (fun t => incl t s) then [] else
      (s,l) :: lows m n (s::seen) (push m s) (l-1)

def highs (m : Letter) : ℕ → List ℕ → ℕ → ℕ → Values
  | 0, _, _, _ => []
  | n+1, seen, t, u =>
    if 10 ≤ u || seen.any (fun s => incl t s) then [] else
      (t,u) :: highs m n (t::seen) (pull m t) (u+1)

def unionBits {α : Type} (l : List α) (g : α → ℕ) : ℕ :=
  l.foldr (fun a r => g a ||| r) 0

def ban (x y : Lit) : ℕ :=
  if x.2 ≤ y.2 then 0 else
    if incl x.1 y.1 then full else
    if y.2 + 1 < x.2 then table x.1 y.1 else 0

def trim (K : ℕ) (lo hi : Values) : ℕ :=
  K &&& (full ^^^ unionBits lo (fun x => unionBits hi (ban x)))

structure Pool where
  lo : Values
  hi : Values
  K : ℕ

def descend (m : Letter) (P : Pool) (j : ℕ) (left : Bool) : Pool :=
  let s := j%32 + 32
  let k := j/32
  if left then
    let a := lows m 6 [] s k
    ⟨a ++ P.lo,P.hi,trim P.K a P.hi⟩
  else
    let a := highs m 6 [] s (k-1)
    ⟨P.lo,a ++ P.hi,trim P.K P.lo a⟩

def large : List ℕ := [39,43,45,46,51,53,54,57,58,60]
def pairs : List ℕ := [33,34,36,40,48]
def triples : List ℕ := [35,37,38,41,42,44,49,50,52,56]

def initial (m : Letter) : Pool :=
  let lo := lows m 6 [] 63 11 ++ large.map (fun i => (i,2))
  let hi := highs m 6 [] 31 0 ++ pairs.flatMap (fun i => highs m 6 [] i 4) ++
    triples.flatMap (fun i => highs m 6 [] i 9)
  ⟨lo,hi,trim full lo hi⟩

def exits (c : Fence) : ℕ := unionBits c.1 fun s => unionBits c.2 (table s)

def book : List Fence := [
  ([41,42,44,49,50,52],[31,39,56]),
  ([41,42,49,50],[31,39,60]),
  ([41,42,52],[31,39,44,51,56]),
  ([41,42],[31,55,60]),
  ([41,42,44],[31,55,56]),
  ([41,44],[31,55,58]),
  ([41],[31,55,62]),
  ([57,58,60],[31,47,55,56]),
  ([57,58],[31,47,55,60]),
  ([57,60],[31,47,55,58]),
  ([57],[31,47,55,62]),
  ([49,50,52],[31,47,56]),
  ([33,34,36],[31,56]),
  ([49,50],[31,47,60]),
  ([50,52],[31,47,57]),
  ([50],[31,47,61]),
  ([41,46],[31,55,58,60]),
  ([41,44,49,52],[31,39,58]),
  ([41,49],[31,39,62]),
  ([41,46,49,54],[31,39,58,60]),
  ([33,34,52],[31,44,56]),
  ([33,42,52],[31,38,44,50,56]),
  ([33,34,60],[31,44,52,56]),
  ([33,34],[31,60]),
  ([33,36,50],[31,42,56]),
  ([33,44,50],[31,38,42,52,56]),
  ([33,36,58],[31,42,50,56]),
  ([33,36],[31,58]),
  ([33,38,50,52],[31,42,44,56]),
  ([33,46,50,60],[31,38,42,44,52,56]),
  ([33,62],[31,46,54,58,60]),
  ([33,46,54,58,60],[31,38,42,44,50,52,56]),
  ([33],[31,62]),
  ([33,58],[31,46,54,60]),
  ([33,38],[31,58,60]),
  ([33,50],[31,46,60]),
  ([33,38,42,52],[31,44,50,56]),
  ([33,52,58],[31,46,50,56]),
  ([33,60],[31,46,54,58]),
  ([33,58,60],[31,46,54,56]),
  ([33,34,44],[31,52,56]),
  ([49,54],[31,47,58,60]),
  ([49],[31,47,62]),
  ([33,36,42],[31,50,56]),
  ([49,52],[31,47,58])]

def fence (i : ℕ) := book[i]?.getD ([32],[31])

-- A node takes 24 bits. A token below 128 ends a path, otherwise
-- the next 15 bits specify how many nodes belong to the left child.
def inspect (m : Letter) : ℕ → Pool → ℕ → Bool
  | 0, _, _ => false
  | n+1, P, w =>
    let tag := w % 512
    if tag < 128 then
      if tag == 0 then P.K == 0 else P.K &&& exits (fence (tag-1)) == 0
    else
      inspect m n (descend m P (tag-128) true) (w >>> 24) &&
      inspect m n (descend m P (tag-128) false) (w >>> (24*(1+((w >>> 9) % 32768))))

def walk (m : Letter) : List ℕ → Pool
  | [] => initial m
  | a::p => descend m (walk m p) (a/2) (a%2 == 0)

def test (m : Letter) (p : List ℕ) (w : ℕ) := inspect m 52 (walk m p) w

def rep0 : Letter := ![5,5,5,0,1,2]
def rep1 : Letter := ![5,5,5,0,1,3]
def rep2 : Letter := ![5,5,5,0,3,1]
def rep3 : Letter := ![5,5,5,0,3,4]
def rep4 : Letter := ![5,5,5,0,4,1]
def rep5 : Letter := ![5,5,5,0,4,3]
def rep6 : Letter := ![5,5,5,3,4,0]
def rep7 : Letter := ![5,5,5,4,3,0]

private lemma read_pack (w : ℕ) (h : ℕ → ℕ) (j r : ℕ) (hj : j < 6) (hr : r < w) :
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
  change (v 0 ||| v 1 ||| v 2 ||| v 3 ||| v 4 ||| v 5).testBit _ = _
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [Nat.testBit_or, diag, other, Bool.false_or, Bool.or_false]

def code (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => code g n + 6^n * g n

private lemma code_lt (g : ℕ → ℕ) (hg : ∀ i, g i < 6) (n : ℕ) : code g n < 6^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h := Nat.mul_le_mul_left (6^n) (show g n ≤ 5 by have := hg n; omega)
    rw [code, pow_succ]
    omega

private lemma read_coord (g : ℕ → ℕ) (hg : ∀ i, g i < 6) (x t n : ℕ) (hx : x < n) :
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

def wordSet (t : ℕ) : Finset (Fin 6) := Finset.univ.filter fun p => t.testBit p.val

def cell (e : Equiv.Perm State) (s : ℕ) : Sub := (wordSet s).map e.toEmbedding

private lemma read_fits (g : ℕ → ℕ) (hg : ∀ i, g i < 6) (s t : ℕ) :
    (fits s t).testBit (code g 6) = true ↔
      ∀ i ∈ wordSet s, t.testBit (g i.val) = true := by
  have hf : full.testBit (code g 6) = true := by
    unfold full
    rw [show 46656 = 6^6 by decide, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (code_lt g hg 6)
  have pick (i : ℕ) (hi : i < 6) :
      (if s.testBit i then coord i t 6 else full).testBit (code g 6) = true ↔
      (s.testBit i = true → t.testBit (g i) = true) := by
    cases e : s.testBit i <;> simp [hf, read_coord g hg i t 6 hi]
  simp only [fits, Nat.testBit_and, Bool.and_eq_true, pick 0 (by decide), pick 1 (by decide),
    pick 2 (by decide), pick 3 (by decide), pick 4 (by decide), pick 5 (by decide)]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ i hi
    fin_cases i <;> simp [wordSet] at hi ⊢
    · exact h0 (by simpa using hi)
    · exact h1 hi
    · exact h2 hi
    · exact h3 hi
    · exact h4 hi
    · exact h5 hi
  · intro h
    exact ⟨⟨⟨⟨⟨fun h0 => h 0 (by simp [wordSet,h0]),fun h1 => h 1 (by simp [wordSet,h1])⟩,
      fun h2 => h 2 (by simp [wordSet,h2])⟩,fun h3 => h 3 (by simp [wordSet,h3])⟩,
      fun h4 => h 4 (by simp [wordSet,h4])⟩,fun h5 => h 5 (by simp [wordSet,h5])⟩

def translated (e : Equiv.Perm State) (f : State → State) (i : ℕ) : ℕ :=
  (e.symm (f (e (Fin.ofNat 6 i)))).val

private lemma trans_lt (e : Equiv.Perm State) (f : State → State) (i : ℕ) :
    translated e f i < 6 := Fin.isLt _

def key (e : Equiv.Perm State) (f : State → State) := code (translated e f) 6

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

private lemma full_ok (e : Equiv.Perm State) (f : Letter) :
    full.testBit (key e f) = true := by
  unfold full key
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (code_lt _ (trans_lt e f) 6)

private lemma incl_ok {s t : ℕ} (h : incl s t) : wordSet s ⊆ wordSet t := by
  intro i hi
  have a := (Finset.mem_filter.mp hi).2
  have c : s &&& t = s := beq_iff_eq.mp h
  have h' := congrArg (fun x : ℕ => x.testBit i.val) c
  simp only [Nat.testBit_and,a,Bool.true_and] at h'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩

private lemma union_ok {α : Type} (l : List α) (f : α → ℕ) (j : ℕ) :
    (unionBits l f).testBit j = true ↔ ∃ x ∈ l, (f x).testBit j = true := by
  unfold unionBits
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih]
    simp only [List.mem_cons]
    grind

set_option maxHeartbeats 2500000 in
private lemma cached (g : ℕ → ℕ) (t : ℕ) : cache g t = g t := by
  by_cases h : t < 64
  · suffices hh : ∀ i : Fin 64, cache g i.val = g i.val from hh ⟨t,h⟩
    intro i
    fin_cases i <;> rfl
  · simp [cache,h]

private lemma table_eq (s t : ℕ) : table s t = fits s t := by
  rw [table,cached,cached]

private lemma push_image (m : Letter) (s : ℕ) :
    (wordSet s).image m ⊆ wordSet (push m s) := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
  have b := (Finset.mem_filter.mp hi).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  simp only [push,Nat.testBit_or,Bool.or_eq_true]
  have goal : (if s.testBit i.val then 2^(m i).val else 0 : ℕ).testBit (m i).val = true := by
    simp [b]
  fin_cases i
  · exact .inl (.inl (.inl (.inl (.inl goal))))
  · exact .inl (.inl (.inl (.inl (.inr goal))))
  · exact .inl (.inl (.inl (.inr goal)))
  · exact .inl (.inl (.inr goal))
  · exact .inl (.inr goal)
  · exact .inr goal

private lemma pull_image (m : Letter) (s : ℕ) :
    (wordSet (pull m s)).image m ⊆ wordSet s := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
  have b := (Finset.mem_filter.mp hi).2
  have aux (a : State) (h : (if s.testBit (m a).val then 2^a.val else 0 : ℕ).testBit i.val = true) :
      m i ∈ wordSet s := by
    split at h
    next g =>
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
      have e : a = i := Fin.ext h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e ▸ g⟩
    next => simp at h
  simp only [pull,Nat.testBit_or,Bool.or_eq_true] at b
  rcases b with ((((h|h)|h)|h)|h)|h
  · exact aux 0 h
  · exact aux 1 h
  · exact aux 2 h
  · exact aux 3 h
  · exact aux 4 h
  · exact aux 5 h

variable {b : ℕ}

structure Frame (b : ℕ) (m : Letter) where
  x : Instance b
  e : Equiv.Perm State
  q : e 5 = x.q
  move : ∀ i, e (m i) = x.m (e i)

variable {m : Letter}

def time (c : Frame b m) (s : ℕ) := c.x.d (cell c.e s)

private lemma jump (c : Frame b m) (s t : ℕ)
    (h : (wordSet s).image m ⊆ wordSet t) : time c s ≤ time c t + 1 := by
  have hh : (cell c.e s).image c.x.m ⊆ cell c.e t := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_map.mpr ⟨m i,h (Finset.mem_image_of_mem m hi),c.move i⟩
  exact (c.x.step _).trans (Nat.add_le_add_right (c.x.mono hh) 1)

def Low (c : Frame b m) (L : Values) := ∀ x ∈ L, x.2 ≤ time c x.1
def High (c : Frame b m) (L : Values) := ∀ x ∈ L, time c x.1 ≤ x.2
def Adequate (c : Frame b m) (K : ℕ) :=
  ∀ f : Letter, (∀ S, c.x.d S ≤ c.x.d (S.image f) + 1) → K.testBit (key c.e f) = true

structure Valid (c : Frame b m) (P : Pool) : Prop where
  lo : Low c P.lo
  hi : High c P.hi
  kept : Adequate c P.K

private lemma lows_ok (c : Frame b m) (n : ℕ) (seen : List ℕ) (s k : ℕ)
    (hk : k ≤ time c s) : Low c (lows m n seen s k) := by
  induction n generalizing seen s k with
  | zero => simp [Low,lows]
  | succ n ih =>
    rw [lows]
    split
    · simp [Low]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact hk
    have hh := jump c _ _ (push_image m s)
    exact ih _ _ _ (by omega) x h

private lemma highs_ok (c : Frame b m) (n : ℕ) (seen : List ℕ) (s k : ℕ)
    (hk : time c s ≤ k) : High c (highs m n seen s k) := by
  induction n generalizing seen s k with
  | zero => simp [High,highs]
  | succ n ih =>
    rw [highs]
    split
    · simp [High]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact hk
    have hh := jump c _ _ (pull_image m s)
    exact ih _ _ _ (by omega) x h

private lemma ban_sound (c : Frame b m) (x y : Lit)
    (hl : x.2 ≤ time c x.1) (hh : time c y.1 ≤ y.2) (f : Letter)
    (hf : ∀ S, c.x.d S ≤ c.x.d (S.image f) + 1) :
    (ban x y).testBit (key c.e f) = false := by
  unfold ban
  split
  · simp
  next bad =>
    split
    next sub =>
      have le : time c x.1 ≤ time c y.1 := c.x.mono (Finset.map_subset_map.mpr (incl_ok sub))
      exact (bad (hl.trans (le.trans hh))).elim
    split
    next lt =>
      apply Bool.eq_false_iff.mpr
      intro h
      rw [table_eq] at h
      have sub : (cell c.e x.1).image f ⊆ cell c.e y.1 := (fits_iff c.e f _ _).1 h
      have le : time c x.1 ≤ time c y.1 + 1 :=
        (hf _).trans (Nat.add_le_add_right (c.x.mono sub) _)
      omega
    · simp

private lemma trim_ok {c : Frame b m} {K : ℕ} {lo hi : Values}
    (hk : Adequate c K) (hl : Low c lo) (hh : High c hi) : Adequate c (trim K lo hi) := by
  intro f hf
  have ok : (unionBits lo (fun x => unionBits hi (ban x))).testBit (key c.e f) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨x,hx,h⟩ := (union_ok _ _ _).1 h
    obtain ⟨y,hy,h⟩ := (union_ok _ _ _).1 h
    rw [ban_sound c x y (hl _ hx) (hh _ hy) f hf] at h
    contradiction
  rw [trim,Nat.testBit_and,Nat.testBit_xor,full_ok,hk f hf,ok]
  rfl

private lemma low_cat {c : Frame b m} {l r : Values} (h : Low c l) (k : Low c r) :
    Low c (l++r) := fun x hx => (List.mem_append.mp hx).elim (h x) (k x)

private lemma high_cat {c : Frame b m} {l r : Values} (h : High c l) (k : High c r) :
    High c (l++r) := fun x hx => (List.mem_append.mp hx).elim (h x) (k x)

private lemma fork {c : Frame b m} {P : Pool} (h : Valid c P) (j : ℕ) :
    Valid c (descend m P j true) ∨ Valid c (descend m P j false) := by
  by_cases l : j/32 ≤ time c (j%32+32)
  · have hl := lows_ok c 6 [] _ _ l
    exact .inl ⟨low_cat hl h.lo,h.hi,trim_ok h.kept hl h.hi⟩
  · have hh := highs_ok c 6 [] (j%32+32) (j/32-1) (by omega)
    exact .inr ⟨h.lo,high_cat hh h.hi,trim_ok h.kept h.lo hh⟩

private lemma initial_ok (c : Frame 3 m) : Valid c (initial m) := by
  have huniv : cell c.e 63 = Finset.univ := by
    rw [cell,show wordSet 63 = Finset.univ by decide +kernel]
    ext x
    simp
  have hu : 11 ≤ time c 63 := by rw [time,huniv,c.x.top]
  have hz : time c 31 ≤ 0 := by
    rw [time,c.x.zero]
    rw [← c.q,cell]
    change c.e.toEmbedding 5 ∉ _
    rw [Finset.mem_map']
    decide +kernel
  have lh : Low c (large.map fun i => (i,2)) := by
    have value : large.all (fun s =>
        decide ((5 : State) ∈ wordSet s ∧ 3 < (wordSet s).card)) = true := by decide +kernel
    intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hq,hc⟩ := of_decide_eq_true (List.all_eq_true.mp value _ hs)
    apply c.x.lower
    · exact Finset.mem_map.mpr ⟨5,hq,c.q⟩
    · simpa [cell] using hc
  have ph : High c (pairs.flatMap fun i => highs m 6 [] i (7-3)) := by
    have value : pairs.all (fun i => decide ((wordSet i).card ≤ 2)) = true := by decide +kernel
    intro x hx
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hx
    have l : (wordSet s).card ≤ 2 := of_decide_eq_true (List.all_eq_true.mp value s hs)
    exact highs_ok c 6 [] s _ (c.x.pair _ (by simpa [cell] using l)) x h
  have th : High c (triples.flatMap fun i => highs m 6 [] i (12-3)) := by
    have value : triples.all (fun i => decide ((wordSet i).card ≤ 3)) = true := by decide +kernel
    intro x hx
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hx
    have l : (wordSet s).card ≤ 3 := of_decide_eq_true (List.all_eq_true.mp value s hs)
    exact highs_ok c 6 [] s _ (c.x.triple _ (by simpa [cell] using l)) x h
  have hl := low_cat (lows_ok c 6 [] _ _ hu) lh
  have hh := high_cat (high_cat (highs_ok c 6 [] _ _ hz) ph) th
  exact ⟨hl,hh,trim_ok (fun f _ => full_ok c.e f) hl hh⟩

def sound (r : Fence) : Bool :=
  (!r.1.isEmpty) && (r.1.all (fun s => s.testBit 5)) &&
  (List.range 64).all fun i => r.1.any (fun s => incl s i) || r.2.any (incl i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma sound_book : book.all sound = true := by decide +kernel

private lemma sound_fence (i : ℕ) : sound (fence i) = true := by
  unfold fence
  cases he : book[i]? with
  | none => decide +kernel
  | some r => exact List.all_eq_true.mp sound_book r (List.mem_of_getElem? he)

set_option maxHeartbeats 3000000 in
private lemma represented (e : Equiv.Perm State) (S : Sub) :
    ∃ i < 64, cell e i = S := by
  have all : ∀ T : Sub, ∃ j : Fin 64, wordSet j.val = T := by decide +kernel
  obtain ⟨i,hi⟩ := all (S.map e.symm.toEmbedding)
  refine ⟨i.val,i.isLt,?_⟩
  rw [cell,hi]
  ext x
  simp

private lemma escape_bit (c : Frame b m) (r : Fence) (hr : sound r = true)
    (K : ℕ) (hk : Adequate c K) : K &&& exits r ≠ 0 := by
  rw [sound,Bool.and_eq_true,Bool.and_eq_true] at hr
  obtain ⟨⟨ne,focus⟩,cover⟩ := hr
  let C : Family := Finset.univ.filter (fun S : Sub => ∃ i ∈ r.1, cell c.e i ⊆ S)
  have hc : C.Nonempty := by
    have ex : ∃ i, i ∈ r.1 := by
      cases h : r.1 with
      | nil => simp [h] at ne
      | cons a as => exact ⟨a,by simp⟩
    obtain ⟨i,hi⟩ := ex
    exact ⟨cell c.e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,Finset.Subset.refl _⟩⟩
  have through (S : Sub) (h : S ∈ C) : c.x.q ∈ S := by
    obtain ⟨i,hi,sub⟩ := (Finset.mem_filter.mp h).2
    exact sub (Finset.mem_map.mpr
      ⟨5,Finset.mem_filter.mpr ⟨Finset.mem_univ _,List.all_eq_true.mp focus i hi⟩,c.q⟩)
  obtain ⟨S,hS,f,hf,out⟩ := c.x.escape C hc through
  obtain ⟨s,hs,ss⟩ := (Finset.mem_filter.mp hS).2
  obtain ⟨i,li,eq⟩ := represented c.e (S.image f)
  have dich := List.all_eq_true.mp cover i (List.mem_range.mpr li)
  rw [Bool.or_eq_true] at dich
  rcases dich with hit|hit
  · obtain ⟨j,hj,sub⟩ := List.any_eq_true.mp hit
    apply False.elim
    apply out
    rw [← eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj,
      Finset.map_subset_map.mpr (incl_ok sub)⟩
  obtain ⟨t,ht,sub⟩ := List.any_eq_true.mp hit
  have imp : (cell c.e s).image f ⊆ cell c.e t := by
    apply Finset.Subset.trans (Finset.image_mono f ss)
    rw [← eq]
    exact Finset.map_subset_map.mpr (incl_ok sub)
  have bit : (exits r).testBit (key c.e f) = true := by
    apply (union_ok _ _ _).2
    refine ⟨s,hs,(union_ok _ _ _).2 ⟨t,ht,?_⟩⟩
    rw [table_eq]
    exact (fits_iff c.e f s t).2 imp
  intro hzero
  have h := congrArg (fun a : ℕ => a.testBit (key c.e f)) hzero
  simp only [Nat.testBit_and,hk f hf,bit,Nat.zero_testBit] at h
  contradiction

private lemma inspect_ok (c : Frame b m) (n : ℕ) (P : Pool) (w : ℕ)
    (h : Valid c P) : inspect m n P w = false := by
  induction n generalizing P w with
  | zero => rfl
  | succ n ih =>
    rw [inspect]
    split
    · split
      · apply beq_eq_false_iff_ne.mpr
        intro e
        have hit := h.kept _ c.x.step
        rw [e,Nat.zero_testBit] at hit
        contradiction
      · exact beq_eq_false_iff_ne.mpr (escape_bit c _ (sound_fence _) _ h.kept)
    · rcases fork h (w%512-128) with ht|hf
      · rw [ih _ _ ht,Bool.false_and]
      · rw [ih _ _ hf,Bool.and_false]

def Ruled (m : Letter) (p : List ℕ) : Prop :=
  ∀ c : Frame 3 m, Valid c (walk m p) → False

private lemma done {p : List ℕ} (w : ℕ) (h : test m p w = true) : Ruled m p := by
  intro c hv
  rw [test,inspect_ok c _ _ _ hv] at h
  contradiction

private lemma branch {p : List ℕ} (j : ℕ)
    (l : Ruled m ((j*2)::p)) (r : Ruled m ((j*2+1)::p)) : Ruled m p := by
  intro c h
  rcases fork h j with ht|hf
  · apply l c
    rw [walk,show (j*2)/2 = j by omega,show ((j*2)%2 == 0) = true by simp]
    exact ht
  · apply r c
    rw [walk,show (j*2+1)/2 = j by omega,show ((j*2+1)%2 == 0) = false by simp]
    exact hf

-- Sort the states into the preimage of the target, the other
-- non-target states, and finally the target itself.
private lemma arrange (x : Instance 3) :
    ∃ e : Equiv.Perm State, e 5 = x.q ∧
      ∀ i : State, x.m (e i) ≠ x.q ↔ 6-3 ≤ i.val := by
  let v : State → ℕ := fun i => if i = x.q then 2 else if x.m i = x.q then 0 else 1
  let e := Tuple.sort v
  have last : e 5 = x.q := by
    have le : v (e (e.symm x.q)) ≤ v (e 5) :=
      Tuple.monotone_sort v (show e.symm x.q ≤ 5 by omega)
    rw [e.apply_symm_apply] at le
    by_contra ne
    simp [v,ne] at le
    split at le <;> omega
  let B := Finset.univ.filter (fun i : State => x.m (e i) ≠ x.q)
  have large : B.card = 3 := by
    have move : B.map e.toEmbedding = Finset.univ.filter (fun i => x.m i ≠ x.q) := by
      ext i
      simp [B]
    rw [← Finset.card_map (f := e.toEmbedding), move, x.preimage]
  have upwards : ∀ i j : State, i ≤ j → i ∈ B → j ∈ B := by
    intro i j le hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro bad
    have good := (Finset.mem_filter.mp hi).2
    have ne : e j ≠ x.q := by intro h; rw [h] at bad; exact x.moves bad
    have ord : v (e i) ≤ v (e j) := Tuple.monotone_sort v le
    simp only [v,good,ne,bad,if_true,if_false] at ord
    split at ord <;> omega
  have count : ∀ A : Sub, A.card = 3 → (∀ i j : State, i ≤ j → i ∈ A → j ∈ A) →
      ∀ i : State, i ∈ A ↔ 6-3 ≤ i.val := by decide +kernel
  exact ⟨e,last,fun i => by simpa [B] using count B large upwards i⟩

private lemma rank_change (e : Equiv.Perm State) (m : Letter) :
    (Finset.univ.image (fun i => e.symm (m (e i)))).card = (Finset.univ.image m).card := by
  have hh : Finset.univ.image (fun i => e.symm (m (e i))) =
      (Finset.univ.image m).map e.symm.toEmbedding := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_map.mpr ⟨m (e i),Finset.mem_image_of_mem m (Finset.mem_univ _),rfl⟩
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨e.symm u,Finset.mem_univ _,by simp⟩
  rw [hh,Finset.card_map]

-- Simultaneous relabeling of inputs and outputs. For each tuple,
-- ten bits select a permutation and a representative. The table is
-- certified by the equations in orbit_check.
def reps : List Letter := [rep0,rep1,rep2,rep3,rep4,rep5,rep6,rep7]
def rotations : List Letter := [![0,1,2,3,4,5],
  ![0,1,2,4,3,5],
  ![0,2,1,3,4,5],
  ![0,2,1,4,3,5],
  ![1,0,2,3,4,5],
  ![1,0,2,4,3,5],
  ![1,2,0,3,4,5],
  ![1,2,0,4,3,5],
  ![2,0,1,3,4,5],
  ![2,0,1,4,3,5],
  ![2,1,0,3,4,5],
  ![2,1,0,4,3,5]]

def representative (i : ℕ) : Letter := reps[i%64]?.getD rep0
def rotation (i : ℕ) : Letter := rotations[i/64]?.getD id

private lemma rep_mem (i : ℕ) : representative i ∈ reps := by
  unfold representative
  cases h : reps[i%64]? with
  | none => exact List.mem_cons_self
  | some m => exact List.mem_of_getElem? h

private lemma rot_ok (i : ℕ) : rotation i 5 = 5 ∧ Function.Injective (rotation i) := by
  have check : rotations.all (fun p => decide (p 5 = 5 ∧
      ∀ x y : State, p x = p y → x = y)) = true := by decide +kernel
  unfold rotation
  cases h : rotations[i/64]? with
  | none => exact ⟨rfl,Function.injective_id⟩
  | some p =>
    have k : p 5 = 5 ∧ ∀ x y : State, p x = p y → x = y :=
      of_decide_eq_true (List.all_eq_true.mp check p (List.mem_of_getElem? h))
    exact ⟨k.1,fun {x y} => k.2 x y⟩

def tuple (u0 u1 u2 : Fin 5) : Letter := ![5,5,5,u0.castSucc,u1.castSucc,u2.castSucc]

def indexOfTuple (u0 u1 u2 : Fin 5) : ℕ :=
  (0x80d0300c0091400b0641001457040050400114c110400000008150501400000000000090c000018120543002810000110c008050100000818006108481c0000182208000000000000709c400000000c2310001000000106a1000011070028200002b0ac40000020000000000000010844300000000001a044100001c00809020024291000600005094470000000000000000000 >>> (10*(u0.val*1+u1.val*5+u2.val*25))) % 1024

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma orbit_check : ∀ u0 u1 u2 : Fin 5,
    4 ≤ (Finset.univ.image (tuple u0 u1 u2)).card →
    let j := indexOfTuple u0 u1 u2
    ∀ i : State, tuple u0 u1 u2 (rotation j i) = rotation j (representative j i) := by
  decide +kernel

private lemma normalize (x : Instance 3) : ∃ m ∈ reps, Nonempty (Frame 3 m) := by
  obtain ⟨e,eq,arr⟩ := arrange x
  let g := fun i => e.symm (x.m (e i))
  have nz (i : State) : g i ≠ 5 ↔ 3 ≤ i.val := by
    change e.symm (x.m (e i)) ≠ 5 ↔ _
    rw [Ne,Equiv.symm_apply_eq,eq]
    exact arr i
  let t : State → Fin 5 := fun i => ⟨(g i).val%5,by omega⟩
  have left (i : State) (hi : i.val < 3) : g i = 5 := by
    by_contra ne
    exact Nat.not_le_of_gt hi ((nz i).1 ne)
  have right (i : State) (hi : 3 ≤ i.val) : g i = (t i).castSucc := by
    have u := (nz i).2 hi
    apply Fin.ext
    change (g i).val = (g i).val % 5
    have less : ∀ a : State, a ≠ 5 → a.val < 5 := by decide
    exact (Nat.mod_eq_of_lt (less _ u)).symm
  have gt : g = tuple (t 3) (t 4) (t 5) := by
    funext i
    fin_cases i
    · exact left 0 (by decide)
    · exact left 1 (by decide)
    · exact left 2 (by decide)
    · exact right 3 (by decide)
    · exact right 4 (by decide)
    · exact right 5 (by decide)
  have rk : 4 ≤ (Finset.univ.image g).card := by
    rw [show g = (fun i => e.symm (x.m (e i))) from rfl,rank_change]
    exact x.rank
  rw [gt] at rk
  let j := indexOfTuple (t 3) (t 4) (t 5)
  have ho : ∀ i : State, g (rotation j i) = rotation j (representative j i) := by
    rw [gt]
    exact orbit_check (t 3) (t 4) (t 5) rk
  let p := Equiv.ofBijective (rotation j)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨(rot_ok j).2,rfl⟩)
  refine ⟨representative j,rep_mem j,⟨x,p.trans e,?_,?_⟩⟩
  · change e (rotation j 5) = x.q
    rw [(rot_ok j).1,eq]
  intro i
  change e (rotation j (representative j i)) = x.m (e (rotation j i))
  rw [← ho]
  exact e.apply_symm_apply _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf0_0 : Ruled rep0 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled0 : Ruled rep0 [] :=
  leaf0_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf1_0 : Ruled rep1 [558,572] :=
  done 0x400000100034c00000400000400000400000200000100033c00000200000100030c000731000f350000040003aa0017ba001b5200000200000100032c00000200000100032c0007ba000f5100000100034c00335300000300000100035300000100037300000100034c00000300000100034c00000100035300000100036c00000100037300139400000100038c00279c00000200000100037c00000200000100037c0007ba00000100034c00000200000100037c00079200000100038c00000200000100035c00000100038c00000200000100034c0000020003ba00000100037c00000200000100037c0007920000020000020003b700000100034c00000200000100035c0007dd0000020003ba00000200000100034c0000020003ba000b7200000100037c00000200000100037c000792002f9100000100039c004b96005795007793 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf1_1 : Ruled rep1 [559,572] :=
  done 0x70000070000060000010003750000050000010003510000050000010003510007ae0000050000010003550000050000010003510000050000010003550007bc000fae0017de0000050000050000010003540000050000010003540007ae000fbe0000010003510000050000050000050000050000060003ac0007bc000bae000fbe0000010003510017cd0000050000010003550007de0037dd00000100037500636a006b8c00000400000400000200000100034c00000200000100035c00000200000100032c000751000f5500177200000200000100034c0007710023730000050000050000040003aa0007ae0000010003510000050000010003530007de000001000373001b6c00000500000100037700078c004b8a00bb8e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf1_2 : Ruled rep1 [573] :=
  done 0x700000200000100034c00000100037c000b91 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled1 : Ruled rep1 [] :=
  (branch 286 (branch 279 leaf1_0
    leaf1_1)
    leaf1_2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf2_0 : Ruled rep2 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled2 : Ruled rep2 [] :=
  leaf2_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf3_0 : Ruled rep3 [] :=
  done 0xb00000b00000a00000800039a0007bc00000900000800039c0000080003bc000bba0017be (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled3 : Ruled rep3 [] :=
  leaf3_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf4_0 : Ruled rep4 [] :=
  done 0x1000001000000f00000c00000d00034e000771000b9400000e00000c00000d00034b00077400000c000394000f91001f95 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled4 : Ruled rep4 [] :=
  leaf4_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf5_0 : Ruled rep5 [] :=
  done 0xb00000b00000a00000800000500036f00079a00000600000500039a00078f0013bc00000900000800000500036f00079c0000080003bc00000400000500039c0000050003bc000b8f001bba0033be00000700001100000700000600000500032a00000600000500032a0007cd000f4c00135c00000700000400000500032c00000400000500032c0007cb000f4a00000700000600000500034a00076c00000400000500034c00076a00135c00275a003f6e00000700000700000600000500034a00076c00000400000500034c00000500036c000b6a00176e001bbe005faf (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled5 : Ruled rep5 [] :=
  leaf5_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_0 : Ruled rep6 [622,606,636] :=
  done 0x1400001300001200000100000d00032700075a000b7400001200000100000d00032700075a000b6c001b5c0000120003bc00000200000100000d00032700075c0000020003ba00000100037c00137a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_1 : Ruled rep6 [472,468,476,623,606,636] :=
  done 0x500000100000d000327000757 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_2 : Ruled rep6 [262,430,473,468,476,623,606,636] :=
  done 0x1800001500000d00037100001500000d0003710000150003cf00001500000d00037100001500001500000d00037100001500000d00030c0007320000150003ad00135400001500038a00000d0003930000150003cf0023ab002bba0037ae00000d00032c0000180003cb00001700001500000d00037100001600001500000d0002ec000712000b2500001500000d00037100001500000d0002ec000712000f260023540000150003cb00001700001500000d00030c0007540000150003cb000f3200000d00032c00001500000d00037100001600001500000d0002ec000712000b2500001500000d00037100001500000d0002ec000712000f2600001500000d00030c00073200000d00032c0000150003cb00001500000d00032c000752003b7400000d000372007f7600000d00034c00cb5c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_3 : Ruled rep6 [428,263,430,473,468,476,623,606,636] :=
  done 0x18000002000018000307000002000018000306000018000305000002000018000306000018000305000bcb0017cf0000020003930000040000020003930007ba002bab00000100000200039700000200000100033c0000070000040003ae000002000395000ae50013cf0000010000010003950000020003930000040000020003710007cf0013ba00000d0002e300330c00001500000d000371000001000015000307000001000395000bab0000040000010003710007ba00000100030c00000100034c00235c00000200000200000100000700000d0003050007cf0000020003970000020000020003970007ba00173400000100000d00030600000d00030500000200039300000100000d0003070007cf00000100000d0003050007340000010003740000010000040000020003930007ab00000100000400000100039c00001100000400038a0007ae000fcf00000100000d00030500000200000100037c00000d00030500000200000100037c00000100000d00030500079300000200000100037c00000d000305000002000392000faa001f96002bae00000100039c003797004b34000001000374005bba007f2c009b3c009f52 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_4 : Ruled rep6 [429,263,430,473,468,476,623,606,636] :=
  done 0x1800000200001800030700000200001800030600001800030500000200000400000200037300079a000018000305000fcb001bcf0000020003930000040000020003930007ba002fab00000100000200039700000400000200000100032c0007510000070000040003ae000002000395000ae50017cf0000010000010003950000020003930000040000020003710007cf0013ba00000d0002e300370c00000100034c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_5 : Ruled rep6 [431,473,468,476,623,606,636] :=
  done 0x400000500000100000d000307000737000b4c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_6 : Ruled rep6 [266,430,472,469,476,623,606,636] :=
  done 0x1c00001900000d00037100001900000d0003930000190003cf000bae00000d00032a00001c0003cd00001b00001900000d00037100000d000393000b520000190003cd00001b00001900000d00030a0007520000190003cd000f3400000d00032a00001900000d00037100001a00001900000d0002ea000714000b2300001900000d00037100001900000d0002ea000714000f2600001900000d00030a00073400000d00032a0000190003cd00001900000d00032a000754003b7200000d00037400677600000d00034a00875a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_7 : Ruled rep6 [428,267,430,472,469,476,623,606,636] :=
  done 0x1c00001200001c00030700001200001c00030600001c00030300001200001c00030600001c000303000bcd0017cf0000120003950000060000120003950007bc002bad00000100001200039700001200000100033a0000070000060003ae000012000393000ae30013cf0000010000120003950000120003930000060000120003710007cf0013bc00000d0002e500330a00001900000d000371000001000019000307000001000393000bad0000060000010003710007bc00000100030a00000100034a00235a00001200001200000100000700000d0003030007cf0000120003970000120000120003970007bc00173200000100000d00030600000d00030300001200039500000100000d0003070007cf00000100000d0003030007320000010003720000010000060000120003950007ad00000100000600000100039a00001100000600038c0007ae000fcf00000100000d00030300001200000100037a00000d00030300001200000100037a00000100000d00030300079500001200000100037a00000d000303000012000394000fac001f96002bae00000100039a003797004b32000001000372005bbc007f2a009b3a009f54 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_8 : Ruled rep6 [429,267,430,472,469,476,623,606,636] :=
  done 0x1c00001200001c00030700001200001c00030600001c00030300001200000600001200037500079c00001c000303000fcd001bcf0000120003950000060000120003950007bc002fad00000100001200039700000600001200000100032a0007510000070000060003ae000012000393000ae30017cf0000010000120003950000120003930000060000120003710007cf0013bc00000d0002e500370a00000100034a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_9 : Ruled rep6 [431,472,469,476,623,606,636] :=
  done 0x600000500000100000d000307000737000b4a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_10 : Ruled rep6 [564,492,494,473,469,476,623,606,636] :=
  done 0x200002100032700000100000d000305000022000303000b2c0000180000070000020003930007ab00000100000d00030500000d000303000b2c00000200000100000d00030500000d000303000b2c000f7200272a00000100002100032700000100002000032700000100032c00000100001f00032700000100032c00000100001500032700000100032c000b5200174a00000100034c00277400000100001e00032300000100032a00000100001d00000d00039500072700000100032a000f5400000100001a00032300000100039500000100032a00000700000100039500000100032a000b54000001000374001f4c00000100034a003f72006f7c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_11 : Ruled rep6 [565,492,494,473,469,476,623,606,636] :=
  done 0x1400002100032700001300002100032700079c0000210000070000180000180003050000070003a900000200037a000f930000070003cf00000200035200000700000100000200000100035c00077a000b930000070003cf00000d00000d0003050000070003cf000ae3001f0c00000700001800000200037a00079300000d00000200000d00000d000306000734000b4a00000200000100035c00077a00000d00000200000100035c00077a000b9300231c0000070000130003910007a90037950000210003030077ab007b2a00002100001200001200000d00001200000100000d000306000732000b4c0000120003a900139300000100000700001400001200000d00000d000306000732000b4c000f930012e300170a002f1a0000070003cf00001200000d00000100001200000d00035a0006e3000b7c000f0a00001200000d00001200000d00035a00077c000b1a000f930000070000130003910007a9002b9500002100030300000700001200000d00001200034c00000d000305000b320000070000140003910007a900001200000100037a0000070000130003910007a9000f9c002795000021000327002f540097ad00000100000100000100000d000305000795000b5400000100000d00030500000700000100000d0003050007930000070003cf00000100000d0003050007540017ad001fab00000d00030300332a00001200000100000d00032700000100000d00032700074a000f5a00137400e32c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_12 : Ruled rep6 [493,494,473,469,476,623,606,636] :=
  done 0x1400002100032700001f00001200001200000d00001200000100000d000306000732000b4c0000120003a900139300000100000700001400001200000d00000d000306000732000b4c000f930012e300170a002f1a0000070003cf00002300001200000100035a00077c00001400001200001400039100077c0000070000140003910000070000140003910006e3000f0a001ba90027950000210003030063ad00672c00001f00000700000700000d00000200000d00000d000306000734000b4a00000200000100035c00077a001795001b1c00001800001800030500000d00000d00030500070c00002300039500000200000100035c00077a001b930000070000140003910007a90000210003030047ab00000100000d00030500000d000303000b2c00572a00001300002100032700002100001200000100037a00002100032700001200000100037a0007950013ad00172c00000100000d00030500000100000d00030500079500002100030300000100000d00030500000d000303000b2c001f2a003f9c00000200002100032700000100000d000305000022000303000b2c0000180000070000020003930007ab00000100000d00030500000d000303000b2c00172a00000100002100032700077c00339a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_13 : Ruled rep6 [495,473,469,476,623,606,636] :=
  done 0x7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_14 : Ruled rep6 [564,492,348,494,477,623,606,636] :=
  done 0x200002200032700000100000d000305000022000303000b2c0000180000070000020003930007ab00000100000d00030500000d000303000b2c00000200000100000d00030500000d000303000b2c000f7200272a0000010000210003270000010000260003250000010003930000070000010003930007520000010000250003250000110003cb00000100039300000700000100039300075200174a00000100032c002f7400000100002400032300000100032a00000100002100032700000700000100039500000100030a000b2c00000100032a00175400000100001a00032300000100039500000100032a00000700000100039500000100032a000b54000001000374001f4c00000100034a004772007f7c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_15 : Ruled rep6 [565,492,348,494,477,623,606,636] :=
  done 0x1400001f00032700001200002700032700000100002100032700077a000f9c0000210000070000070000010000070003a900079500000d000305000f1c0000070003cf00000200000d00000100000200000d00035c0006e5000b7a000f0c00000200000d00000200000d00035c00077a00000d00000d0002e100070c00131c00179500000200000d00000200034a000734000b52000007000014000391000007000014000391000752000fa900479300001f00030300000100000d000305000021000303000b9c006fab00732a0000210000120000120000010000120003a90007930000010000070000140003930006e3000b0a00171a0000070003cf00001200000d00000100001200000d00035a0006e3000b7c000f0a00001200000d00000d0002e500071a000b9300001200000100037a00079c00000700001400039100001200000100037a00079c000fa900379500002100030300000700001200000d00001200034c00000d000305000b320000070000140003910007a900001200000100037a0000070000130003910007a9000f9c002795000021000327002f54008bad00000100000d00030500000100000d00030500075400000d00030300132a00001200000100000d00032700000100000d00032700074a000f5a00137400b72c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_16 : Ruled rep6 [493,348,494,477,623,606,636] :=
  done 0x1400001f00032700001f0000120000120000010000120003a90007930000010000070000140003930006e3000b0a00171a0000070003cf00001400001200000100035a00077c000b9500001f000303002fad00332c00001f0000070000070000010000070003a900079500000d000305000f1c0000070003cf00001400000200000100035c00077a000b9300001f0003030027ab00000100000d00030500000d000303000b2c00372a00001200002700032700000100002100032700077a00002100000700000100002100032700077a00001200000100037a0007950013ad00172c00000100000d00030500000100000d00030500079500002100030300000100000d00030500000d000303000b2c001f2a00479c00000200002200032700000100000d000305000022000303000b2c0000180000070000020003930007ab00000100000d00030500000d000303000b2c00172a00000100002100032700077c00339a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_17 : Ruled rep6 [349,494,477,623,606,636] :=
  done 0x1400001f00032700001300002100032700079c00000200001800032500000200039300002200032300000100002800032700077c00179a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_18 : Ruled rep6 [495,477,623,606,636] :=
  done 0x7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_19 : Ruled rep6 [488,484,492,622,607,636] :=
  done 0xc00000100000d00032700074f (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_20 : Ruled rep6 [262,414,489,484,492,622,607,636] :=
  done 0x1800001700002900000d00036900074c00001700002900000d0003690000290003d7000b4c000f2700002900000d00036900002900000d0003690000290003d700002900000d00036900002900002900000d0002f400002900000d00031400072a0000290003b500134c00002900039200000d00038b0000290003d70023b3002bba0037b6003f0a00000d0003340000180003d300001700002900000d00036900001a00002900000d0002f400070a000b2500002900000d00036900002900000d0002f400070a000f2600234c0000290003d300001700002900000d00031400074c0000290003d3000f2a00000d00033400002900000d00036900001a00002900000d0002f400070a000b2500002900000d00036900002900000d0002f400070a000f2600000d00033400002900000d00031400000d000334000b2a0000290003d300002900000d00033400074a003f6c00000d00036a00836e00000d00035400eb5c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_21 : Ruled rep6 [412,263,414,489,484,492,622,607,636] :=
  done 0x18000002000018000307000002000018000306000018000305000002000018000306000018000305000bd30017d700000200038b00000e00000200038b0007ba002bb300000100000200038f00000200000100033c00002b00000e0003b600000200038d000ae50013d700000100000100038d00000200038b00000e0000020003690007d70013ba00000d0002e300331400002900000d00036900000100002900030700000100038d000bb300000e0000010003690007ba00000100031400000100035400235c00000200000200000100002b00000d0003050007d700000200038f00000200000200038f0007ba00172c00000100000d00030600000d00030500000200038b00000100000d0003070007d700000100000d00030500072c00000100036c00000100000e00000200038b0007b300000100000e00000100039c00002a00000e0003920007b6000fd700000100000d00030500000200000100037c00000d00030500000200000100037c00000100000d00030500078b00000100000d00030700000200038a000bb2001b8e0027b600000100039c00338f00472c00000100036c0057ba007b3400973c009b4a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_22 : Ruled rep6 [413,263,414,489,484,492,622,607,636] :=
  done 0x1800000200001800030700000200001800030600001800030500000200000e00000200036b00079a000018000305000fd3001bd700000200038b00000e00000200038b0007ba002fb300000100000200038f00000200000100033c00002b00000e0003b600000200038d000ae50013d700000100000100038d00000200038b00000e0000020003690007d70013ba00000d0002e3003314000001000354 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_23 : Ruled rep6 [415,489,484,492,622,607,636] :=
  done 0xe00000c00000100000d00030700072f000b54 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_24 : Ruled rep6 [266,414,488,485,492,622,607,636] :=
  done 0x1c00002c00000d00036900002c00000d00038b00002c0003d7000bb600000d00033200001c0003d500001b00002c00000d00036900001600002c00000d0002f200070c000b2300000d00038b00002c00000d00036900000d00038b00002c00000d0002f200002c00000d0002f200002c00000d0002e2000704000f2500000d00038b001b0c002726003f4a00002c0003d500001b00002c00000d00031200074a00002c0003d5000f2c00000d00033200002c00000d00036900001600002c00000d0002f200070c000b2300002c00000d00036900002c00000d0002f200070c000f2600000d00033200002c00000d00031200000d000332000b2c00002c0003d500002c00000d00033200074c003f6a00000d00036c009f6e00000d00035200bf5a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_25 : Ruled rep6 [412,267,414,488,485,492,622,607,636] :=
  done 0x1c00001200001c00030700001200001c00030600001c00030300001200001c00030600001c000303000bd50017d700001200038d00002d00001200038d0007bc002bb500000100001200038f00001200000100033a00002b00002d0003b600001200038b000ae30013d700000100001200038d00001200038b00002d0000120003690007d70013bc00000d0002e500331200002c00000d00036900000100002c00030700000100038b000bb500002d0000010003690007bc00000100031200000100035200235a00001200001200000100002b00000d0003030007d700001200038f00001200001200038f0007bc00172a00000100000d00030600000d00030300001200038d00000100000d0003070007d700000100000d00030300072a00000100036a00000100002d00001200038d0007b500000100002d00000100039a00002a00002d0003940007b6000fd700000100000d00030300001200000100037a00000d00030300001200000100037a00000100000d00030300078d00000100000d00030700001200038c000bb4001b8e0027b600000100039a00338f00472a00000100036a0057bc007b3200973a009b4c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_26 : Ruled rep6 [413,267,414,488,485,492,622,607,636] :=
  done 0x1c00001200001c00030700001200001c00030600001c00030300001200002d00001200036d00079c00001c000303000fd5001bd700001200038d00002d00001200038d0007bc002fb500000100001200038f00001200000100033a00002b00002d0003b600001200038b000ae30013d700000100001200038d00001200038b00002d0000120003690007d70013bc00000d0002e5003312000001000352 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_27 : Ruled rep6 [415,488,485,492,622,607,636] :=
  done 0x2d00000c00000100000d00030700072f000b52 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_28 : Ruled rep6 [564,476,478,489,485,492,622,607,636] :=
  done 0x200002100032700000100000d000305000022000303000b3400001800002b00000200038b0007b300000100000d00030500000d000303000b3400000200000100000d00030500000d000303000b34000f6a00273200000100002000032700000100002100032700000100036c000b3400000100002100032700000100036a000001000334000f3200237c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_29 : Ruled rep6 [360,565,476,478,489,485,492,622,607,636] :=
  done 0x2100001200002b00001200000d00000100001200000d00000d00030600072a000ae6000f540000120003b100178b00000100002b00001400001200000d00000d00030600072a000b54000f8b0012e300171200330a00371a00002b0003d700002300001200000100035a00077c00001200000d00001200000d00035a00077c000b1a000f8b00002b0000130003890007b100238d00002100030300002b00001200000d00001200035400000d000305000b2a00002b0000140003890007b100001200000100037a00002b0000130003890007b1000f9c00278d000021000327002f4c0097b500000100000100000d00001200035400000100038b00000100000d00030400072a00138d00174c00002b00000d00000d00030500000100000d00030500077a000f8b00000d00000d00030500000200000100035c00077a000f8d00002b00000100000d00030500002b00000100000d00030500078d000b7a00138b00002b0003d700000100000d00030500074c0023b50047b300000d00030300673200001200000100000d00032700000100000d000327000752000f5a00136c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_30 : Ruled rep6 [361,565,476,478,489,485,492,622,607,636] :=
  done 0x1400002100032700001300002100032700079c00002100002b00001800001800030500002b0003b100000200037a000f8b00002b0003d700000200034a00002b00000100000200000100035c00077a000b8b00002b0003d700000d00000d00030500002b0003d7000ae3001f1400002b00001800000200037a00078b00000d00000200000d00000d00030600072c000b5200000200000100035c00077a00171c00002b0000130003890007b1002b8d000021000303006bb3006f32 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_31 : Ruled rep6 [477,478,489,485,492,622,607,636] :=
  done 0x1400002100032700001f00001200002b00001200000d00000100001200000d00000d00030600072a000ae6000f540000120003b100178b00000100002b00001400001200000d00000d00030600072a000b54000f8b0012e300171200330a00371a00002b0003d700001400001200000100035a00077c000b8d000021000303004fb500533400001f00002b00002b00000d00000200000d00000d00030600072c000b5200000200000100035c00077a00178d001b1c00001800001800030500000d00000d00030500071400002300038d00000200000100035c00077a001b8b00002b0000140003890007b10000210003030047b300000100000d00030500000d000303000b3400573200001300002100032700002100001200000100037a00002100032700001200000100037a00078d0013b500173400000100000d00030500000100000d00030500078d00002100030300000100000d00030500000d000303000b34001f32003f9c00000200002100032700000100000d000305000022000303000b3400001800002b00000200038b0007b300000100000d00030500000d000303000b3400173200000100002100032700077c00339a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_32 : Ruled rep6 [479,489,485,492,622,607,636] :=
  done 0x2b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_33 : Ruled rep6 [564,476,364,478,493,622,607,636] :=
  done 0x200002200032700000100000d000305000022000303000b3400001800002b00000200038b0007b300000100000d00030500000d000303000b3400000200000100000d00030500000d000303000b34000f6a00273200000100002100032700000100002100032700000100036c000b3400000100002100032700000100038b00000100036a00000100033400133200277c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_34 : Ruled rep6 [565,476,364,478,493,622,607,636] :=
  done 0x1400001f00032700001200002700032700000100002100032700077a000f9c00002100002b00002b00000100002b0003b100078d00000d000305000f1c00002b0003d700002300000200000100035c00077a00000200000d00000200000d00035c00077a000b1c000f8d00000200000d00000200035200072c000b4a00002b00001400038900002b00001400038900074a000fb100378b00001f00030300000100000d000305000021000303000b9c005fb30063320000210000120000120000010000120003b100078b00000100002b00001400038b0006e3000b1200171a00002b0003d700002300001200000100035a00077c00001200000d00000d0002e500071a000b8b00001200000100037a00079c00002b00001400038900001200000100037a00079c000fb1002f8d00002100030300002b00001200000d00001200035400000d000305000b2a00002b0000140003890007b100001200000100037a00002b0000130003890007b1000f9c00278d000021000327002f4c0083b500000100000d00030500000100000d00030500074c00000d00030300133200001200000100000d00032700000100000d000327000752000f5a00136c00af34 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_35 : Ruled rep6 [477,364,478,493,622,607,636] :=
  done 0x1400001f00032700001f0000120000120000010000120003b100078b00000100002b00001400038b0006e3000b1200171a00002b0003d700001400001200000100035a00077c000b8d00001f000303002fb500333400001f00002b00002b00000100002b0003b100078d00000d000305000f1c00002b0003d700001400000200000100035c00077a000b8b00001f0003030027b300000100000d00030500000d000303000b3400373200001200002700032700000100002100032700077a00002100002b00000100002100032700077a00001200000100037a00078d0013b500173400000100000d00030500000100000d00030500078d00002100030300000100000d00030500000d000303000b34001f3200479c00000200002200032700000100000d000305000022000303000b3400001800002b00000200038b0007b300000100000d00030500000d000303000b3400173200000100002100032700077c00339a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_36 : Ruled rep6 [365,478,493,622,607,636] :=
  done 0x1400001f00032700001300002100032700079c00000200001800032500000200038b00002200032300000100002800032700077c00179a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_37 : Ruled rep6 [479,493,622,607,636] :=
  done 0x2b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_38 : Ruled rep6 [623,607,636] :=
  done 0xb00000a00000800000c00000d00032d00000d00034f000b7700000500000d00033500000d000357000b6f001b9a00002d00000c00039a00001c00000d00039a00074d000f9700000600000500039a00001c00000d00039a000755000f8f003fbc00000900000800000c00000d00032b00000d00034f000b7700000500000d00033300000d000357000b6f001b9c00000e00000c00039c00001800000d00039c00074b000f9700000400000500039c00001800000d00039c000753000f8f00000800000c00000d00034f00079700000500000d00035700078f0013bc0053ba (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_39 : Ruled rep6 [622,606,637] :=
  done 0x1300001400001300001200037400001200036c000b5c00001300000200037200000200036a00000100035c00002100032700135a00237e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_40 : Ruled rep6 [270,430,476,623,606,637] :=
  done 0x2300002100001c00002100037100000d00032a00001c00000d00032a0007cd00134c00175c00002100001800002100037100000d00032c00001800000d00032c0007cb00134a00002100001b00001900000d00037100075600000d00032a00001c0003cd00000d00034a00176c00001700001500000d00037100075600000d00032c0000180003cb00000d00034c00176a00335c004b5a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_41 : Ruled rep6 [436,271,430,476,623,606,637] :=
  done 0x2100000200000100033c0000070003a9000021000002000002000001000334000021000391000b95000f4a00001300000200001300039100074a000ba900000200000100033c0000070000130003910007a900001300000200034a0007320017560037930043ab00000700000d00037100000700000d00000700000100033400074a000b950000070003ad00000200000100033c0000070000130003910007a9000f930023ab00000d0002e3002f0c00001800000700000d00039700070c0000020000010000070002e50000020003910000070003cf00000d0002e300130c0017ab0000070000180003710000020000020000010000020002e500000100000200037300079a0000010003340000070003cf000002000395001bad00000d0002e300230c0027ab002f5200536a00000100035c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_42 : Ruled rep6 [437,271,430,476,623,606,637] :=
  done 0x1400002300000700000700002300037100000700002300037100073c000f550000070003a9000014000393001bad001f0c00002300000700000700002300037100000200000700000d00037100000d0002e3000b1c000f3a0017550000070003a90000140003930023ab00000700000d00037100000700000700000d00037100000700000d00037100000d0002e3000b3a00135500000d0003930000070000140003930000070000140003930006e3000fad002bab00330c005b0a00002100001200000100033a0000070003a9000021000012000012000001000332000021000391000b93000f4c00001300001200001300039100074c000ba900001200000100033a0000070000130003910007a900001300001200034c0007340017560037950043ad00000700000700000d00000d00001200037c000001000332000b4c000f9700137100000700000d0003930000070003ad00000d00000d00001200037c0000010003930000070000130003910007a90013ad0017950023ab00000700000d00001300000700000700000d00001200037c00079500000d000332000f970000070000130003910000070003cf000ba9001f4c0023ad002771002ae300670a0000120000010000070002e30000120003970000070003cf00000d0002e500130a00000700001c00037100001200001200000100000100001200037500079c0000120002e30000010003320000070003cf000012000393001bab00000d0002e500230a0027ad002f5400476c00f75c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_43 : Ruled rep6 [431,476,623,606,637] :=
  done 0x1100000700000600036c00075c00000700000600000500000100033700000500000100000d000307000737000bcf00134a00176c00000400000500000100033700000500000100000d000307000737000bcf00134c00176a00335a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_44 : Ruled rep6 [477,623,606,637] :=
  done 0x700001300001300001200000100000d00030700000d000305000b3a00002100032700134c00000200000100000d00030700000d000303000b3c00002100032700000100000d00032700074c001b4a00334e003771 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_45 : Ruled rep6 [270,414,492,622,607,637] :=
  done 0x2300002100001c00002100036900000d00033200001c00000d0003320007d500135400175c00002100001800002100036900000d00033400001800000d0003340007d300135200002100001b00002c00000d00036900074e00000d00033200001c0003d500000d00035200177400001700002900000d00036900074e00000d0003340000180003d300000d00035400177200335c004b5a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_46 : Ruled rep6 [436,271,414,492,622,607,637] :=
  done 0x2100000200000100033c00002b0003b100002100000200000200000100032c000021000389000b8d000f52000013000002000013000389000752000bb100000200000100033c00002b0000130003890007b100001300000200035200072a00174e00378b0043b300002b00000d00036900002b00000d00002b00000100032c000752000b8d00002b0003b500000d00000d00000200037a00000100032c000b5200002b0000130003890007b100178b002bb300000d0002e300371400001800002b00000d00038f00071400000200000100002b0002e500000200038900002b0003d700000d0002e30013140017b300002b0000180003690000020000020000010000020002e500000100000200036b00079a00000100032c00002b0003d700000200038d001bb500000d0002e30023140027b3002f4a00537200000100035c (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_47 : Ruled rep6 [440,437,271,414,492,622,607,637] :=
  done 0x2100001200000100033a00002b0003b100002100001200001200000100032a000021000389000b8b000f54000013000012000013000389000754000bb100001200000100033a00002b0000130003890007b100001300001200035400072c00174e00378d0043b500002b00002b00000d00000d00001200037c00000100032a000b54000f8f00136900002b00000d00038b00002b0003b500000d00000d00000d00001200037c00000100032a000b5400002b0000130003890007b10017b5001b8d0027b300002b00000d00001300002b00002b00000d00001200037c00078d00000d00032a000f8f00002b00001300038900002b0003d7000bb1001f540023b5002769002ae3006b1200001200000100002b0002e300001200038f00002b0003d700000d0002e500131200002b00001c00036900001200001200000100000100001200036d00079c0000120002e300000100032a00002b0003d700001200038b001bb300000d0002e50023120027b5002f4c004774 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_48 : Ruled rep6 [441,437,271,414,492,622,607,637] :=
  done 0x1400002300002b00002b00002300036900002b00002300036900073c000f4d00002b0003b100001400038b001bb5001f1400002300002b00002b00002300036900000200002b00000d00036900000d0002e3000b1c000f3a00174d00002b0003b100001400038b0023b300002b00000d00036900002b00002b00000d00036900002b00000d00036900000d0002e3000b3a00134d00000d00038b00002b00001400038b00002b00001400038b0006e3000fb5002bb3003314005b12 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_49 : Ruled rep6 [415,492,622,607,637] :=
  done 0x2a00002b00002d00037400075c00002b00002d00000c00000100032f00000c00000100000d00030700072f000bd700135200177400000e00000c00000100032f00000c00000100000d00030700072f000bd700135400177200335a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_50 : Ruled rep6 [493,622,607,637] :=
  done 0x2b00001300001300001200000100000d00030700000d000305000b3a00002100032700135400000200000100000d00030700000d000303000b3c00002100032700000100000d000327000754001b52003356003769 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_51 : Ruled rep6 [623,607,637] :=
  done 0xb (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled6 : Ruled rep6 [] :=
  (branch 318 (branch 303 (branch 311 leaf6_0
    (branch 238 (branch 234 (branch 236 leaf6_1
    (branch 215 (branch 131 leaf6_2
    (branch 214 leaf6_3
    leaf6_4))
    leaf6_5))
    (branch 236 (branch 215 (branch 133 leaf6_6
    (branch 214 leaf6_7
    leaf6_8))
    leaf6_9)
    (branch 247 (branch 246 (branch 282 leaf6_10
    leaf6_11)
    leaf6_12)
    leaf6_13)))
    (branch 247 (branch 174 (branch 246 (branch 282 leaf6_14
    leaf6_15)
    leaf6_16)
    leaf6_17)
    leaf6_18)))
    (branch 311 (branch 246 (branch 242 (branch 244 leaf6_19
    (branch 207 (branch 131 leaf6_20
    (branch 206 leaf6_21
    leaf6_22))
    leaf6_23))
    (branch 244 (branch 207 (branch 133 leaf6_24
    (branch 206 leaf6_25
    leaf6_26))
    leaf6_27)
    (branch 239 (branch 238 (branch 282 leaf6_28
    (branch 180 leaf6_29
    leaf6_30))
    leaf6_31)
    leaf6_32)))
    (branch 239 (branch 182 (branch 238 (branch 282 leaf6_33
    leaf6_34)
    leaf6_35)
    leaf6_36)
    leaf6_37))
    leaf6_38))
    (branch 303 (branch 311 leaf6_39
    (branch 238 (branch 215 (branch 135 leaf6_40
    (branch 218 leaf6_41
    leaf6_42))
    leaf6_43)
    leaf6_44))
    (branch 311 (branch 246 (branch 207 (branch 135 leaf6_45
    (branch 218 leaf6_46
    (branch 220 leaf6_47
    leaf6_48)))
    leaf6_49)
    leaf6_50)
    leaf6_51)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf7_0 : Ruled rep7 [606,636] :=
  done 0x140000230000140003b300075200001200000100000d00030700073a000023000327000f5c0000230000140003b500001400002300032700075a0000140003ad0013ab00001200000100000d00032700075a00001200000100000d00032700075a0000120003ad000fbc001b7c00000200000100000d00032700075c00000200000100000d00032700075c0000020003ab000fba00000100037c001f7a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf7_1 : Ruled rep7 [492,622,607,636] :=
  done 0x2300001c00001c00001c0003030007b500000d00000d00000d0003030007b5000b3a00175400002300001800001800030500000d00000d00030500073c000f520000140003b50017b300001c00000d00000d00030500075200000d00037a00001200000100037a0007b500179c00001800000d00000d0003030007540000020003b300000100037c00139a00001200000100000100000d0003270007b500000100000d00032700000d00000d00032500000100039a00000100000d0003270007b5001352001b4a00275a002b7400000200000100000100000d0003270007b300000100000d00032700000d00000d00032300000100039c00000100000d0003270007b3001354001b4c000001000374002b5c002f7200001c00000d00000d00030500075200001c00000d00000d000305000752000b950000120003b500000100037200000100039a00001200000100000100000d0003270007b500000100037200000100000d00032700000d00000d00032500000100039a00000100000d0003270007b5001352000001000372001f4a002f5a0033740057bc00001800000d00000d00030300075400001800000d00000d000303000754000b930000020003b300000100037400000100039c00000200000100000100000d0003270007b300000100037400000100000d00032700000d00000d00032300000100039c00000100000d0003270007b3001354000001000374001f4c002f5c0033720000010003bc005bba (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf7_2 : Ruled rep7 [493,622,607,636] :=
  done 0x2300001c00001c00001c0003250007b500000d00000d00000d0003250007b5000b3a00175400002300001800001800032300000d00000d00032300073c000f520000230003910000140003b5001bb300001c00000d00000d00030500075200000d00037a00001200000100037a0007b500179c00001800000d00000d0003030007540000020003b300000100037c00139a00001300002100001c00001c00032500000d00000d00032500073a00001200000100037a00079c0000130003b100000100000d0003250000130003b1000b9a0027b500001200000d00000100000d0003270007b5000b4a000f6c003b5400002100001800001800032300000d00000d00032300073c00000200000100037c00079a0000130003b100000100000d0003230000130003b1000b9c0027b300000200000d00000100000d0003270007b3000b4c000f6a00000d00000d00000d00032500000100000d00030300079c000fb500000d00000d00032300000100000d00030500079a00000100000d0003010000130003b1000bb5001bb300000d00000100000d0003030007b500000100000d00032300000100000d0003270007b5000fb3001b6c00000d00000100000d0003250007b500000100000d0003270007b300136a005f54009b5200db6e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf7_3 : Ruled rep7 [623,607,636] :=
  done 0xb00000a00000800000d00037700000d00036f000b9a00001c00000d00039a00079700001c00000d00039a00078f001fbc00000900000800000d00037700000d00036f000b9c00001800000d00039c00079700001800000d00039c00078f00000800000d00039700000d00038f000bbc002bba (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf7_4 : Ruled rep7 [606,637] :=
  done 0x130000140000210000130003b50000130000210003050000130003a9000bad00133c0000210000130003b300001300000100000d00030300075200000d000305000f3c00001300002100030300000d00001300038d00000d000303000b3c0000130003ad0017ab002f3a000021000327004b5e0000140000130000210000130003b500075400001300002100032700001200039c0000130003a9000fad000012000374001f5c0000210000130003b300001300000200039a0000130003a9000bab00000200037200000100035c000021000327001f5a0000140000130000210000130003b50000210000130003b500074c000f5400001200037400001300001200039c0000210003270000130003a900001200037400001200036c0017ad002f5c0000210000130003b300000200037200001300000200039a0000130003a900000200037200000200036a0013ab00000100035c00002100032700275a005b6e009f7e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf7_5 : Ruled rep7 [492,622,607,637] :=
  done 0x1400002100001c00001c00030300001200039c00000d00000d00030300001200039c000b3a0000130003b1000012000374001fb500235c00002100000d00000d00000d00000d00030300001200000100037a00000d000325000b9c0013b5001754001b5c00000100000d00032700000d000325000b7400001800001800030500000200039a00000d00000d00030500000200000100037c00079a000f3c00000200000100000d00032700000d000323000b5c000f7200001300000200001800030500000d00000200039a00000d00030500000100000d00030500072c00133c0000130003b1001f5200000100000d00032700075c00000100000d00032700077400000200000100000d00032700075c000b72003fb5006bb300975a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf7_6 : Ruled rep7 [493,622,607,637] :=
  done 0x2100001200001c00032500000d00000d00030500000d000325000b3a00135400002100001800001800032300000d00000d00032300073c000f520000210003910000130003b5001bb300002300001c00001c00001c0003250007b500000d00000d00000d0003250007b5000b3a00175400002300001800001800032300000d00000d00032300072c000f520000230003950000140003b5001bb300002100001c00000d00000d00032300075a0000130003b1000fb300001c00000d00000d00000d00030500072a000b3a00001200000100000d00030300000d000325000b5a0000130003b10013b500235400377c00000200000d00000100000d0003270007b300000d00000100000d0003250007b500000100000d0003270007b3001354001f5c00237a00939e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf7_7 : Ruled rep7 [623,607,637] :=
  done 0xb (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled7 : Ruled rep7 [] :=
  (branch 318 (branch 303 leaf7_0
    (branch 311 (branch 246 leaf7_1
    leaf7_2)
    leaf7_3))
    (branch 303 leaf7_4
    (branch 311 (branch 246 leaf7_5
    leaf7_6)
    leaf7_7)))

set_option maxHeartbeats 3000000 in
private theorem impossible (x : Instance 3) : False := by
  obtain ⟨m,hm,⟨c⟩⟩ := normalize x
  have hv : Valid c (walk m []) := initial_ok c
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ruled0 c hv
  · exact ruled1 c hv
  · exact ruled2 c hv
  · exact ruled3 c hv
  · exact ruled4 c hv
  · exact ruled5 c hv
  · exact ruled6 c hv
  · exact ruled7 c hv

end SixDepth

theorem OMA.solution : OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H2_R1.H3 :=
  SixDepth.caseThree SixDepth.impossible
