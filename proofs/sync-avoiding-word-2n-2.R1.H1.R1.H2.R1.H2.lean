import OMAReductions.R_sync_avoiding_word_2n_2_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-!
# Six states, with a largest first-round set of size 4

Credit: @yizhizhangxiu. This proves step H2 of #355176. The bit masks for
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

namespace SixDepthFour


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

def large : List ℕ := [47,55,59,61,62]
def pairs : List ℕ := [33,34,36,40,48]
def triples : List ℕ := [35,37,38,41,42,44,49,50,52,56]

def initial (m : Letter) : Pool :=
  let lo := lows m 6 [] 63 11 ++ large.map (fun i => (i,2))
  let hi := highs m 6 [] 31 0 ++ pairs.flatMap (fun i => highs m 6 [] i 3) ++
    triples.flatMap (fun i => highs m 6 [] i 8)
  ⟨lo,hi,trim full lo hi⟩

def exits (c : Fence) : ℕ := unionBits c.1 fun s => unionBits c.2 (table s)

def book : List Fence := [
  ([53,54,57,58],[31,47,51,60]),
  ([53,58],[31,47,51,54,57,60]),
  ([53,57],[31,47,51,62]),
  ([53],[31,47,59,62]),
  ([53,54],[31,47,59,60]),
  ([37,38,41,42],[31,51,60]),
  ([37,42],[31,51,54,57,60]),
  ([37,41,54,58],[31,46,51,60]),
  ([37],[31,59,62]),
  ([37,38,57,58],[31,43,51,60]),
  ([37,41],[31,51,62]),
  ([37,38],[31,59,60]),
  ([41,42],[31,55,60]),
  ([42],[31,55,61]),
  ([45,46,53,54],[31,39,59,60]),
  ([45,54],[31,39,46,53,59,60]),
  ([45,53],[31,39,59,62]),
  ([45],[31,55,59,62]),
  ([45,46],[31,55,59,60]),
  ([61,62],[31,47,55,59,60]),
  ([61],[31,47,55,59,62]),
  ([33,34],[31,60]),
  ([49,50],[31,47,60]),
  ([50],[31,47,61]),
  ([41,42,49,50],[31,39,60]),
  ([33],[31,62]),
  ([41],[31,55,62]),
  ([49],[31,47,62]),
  ([57,58],[31,47,55,60]),
  ([57],[31,47,55,62]),
  ([34],[31,61]),
  ([42,45,50,53],[31,39,57,60]),
  ([42,45,57],[31,41,55,60]),
  ([58],[31,47,55,61]),
  ([34,37,57],[31,41,49,60]),
  ([34,37],[31,57,60]),
  ([42,50],[31,39,61]),
  ([42,45],[31,55,57,60]),
  ([34,61],[31,45,53,57,60]),
  ([42,61],[31,45,55,57,60]),
  ([50,53,57],[31,47,49,60]),
  ([50,53],[31,47,57,60]),
  ([50,61],[31,47,53,57,60]),
  ([58,61],[31,47,55,57,60]),
  ([34,57],[31,45,53,60]),
  ([45,62],[31,46,55,59,60]),
  ([37,54],[31,46,59,60]),
  ([37,46],[31,54,59,60]),
  ([53,62],[31,47,54,59,60]),
  ([37,38,41,42,49,50],[31,35,60]),
  ([37,38,49,50],[31,43,60]),
  ([33,50],[31,46,60]),
  ([33,42],[31,54,60]),
  ([49,58],[31,47,54,60]),
  ([33,62],[31,46,54,58,60]),
  ([33,58],[31,46,54,60]),
  ([37,57],[31,43,51,62]),
  ([37,59],[31,43,51,57,62]),
  ([37,43],[31,51,57,62]),
  ([41,42,53,54],[31,39,51,60]),
  ([33,38],[31,58,60]),
  ([41,46,49,54],[31,39,58,60]),
  ([41,49],[31,39,62]),
  ([45,46,49,54],[31,39,43,58,60]),
  ([45,46,49,50],[31,39,43,60]),
  ([41,46,53,54],[31,39,51,58,60]),
  ([37,46,49,58],[31,43,54,60]),
  ([37,49],[31,43,62]),
  ([33,46],[31,54,58,60]),
  ([45,46,49,58],[31,39,43,54,60]),
  ([45,46,49],[31,39,43,54,58,60]),
  ([41,58],[31,46,55,60]),
  ([41,53,54],[31,39,46,51,58,60]),
  ([37,57,58],[31,43,46,51,54,60]),
  ([37,46,54],[31,38,59,60]),
  ([37,62],[31,46,54,59,60]),
  ([33,46,54,58],[31,38,42,50,60]),
  ([45,46,57,58],[31,43,55,60]),
  ([41,62],[31,46,55,58,60]),
  ([33,54],[31,46,58,60]),
  ([41,46],[31,55,58,60]),
  ([49,54],[31,47,58,60]),
  ([41,53,54,58],[31,39,46,51,60]),
  ([37,54,57,58],[31,43,46,51,60]),
  ([49,62],[31,47,54,58,60]),
  ([57,62],[31,47,55,58,60]),
  ([41,53],[31,39,51,62]),
  ([45,49],[31,39,43,62]),
  ([37,46,57,58],[31,43,51,54,60]),
  ([45,57],[31,43,55,62])]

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

def rep0 : Letter := ![5,5,0,0,1,2]
def rep1 : Letter := ![5,5,0,0,1,4]
def rep2 : Letter := ![5,5,0,0,2,1]
def rep3 : Letter := ![5,5,0,0,2,3]
def rep4 : Letter := ![5,5,0,0,2,4]
def rep5 : Letter := ![5,5,0,0,4,1]
def rep6 : Letter := ![5,5,0,0,4,2]
def rep7 : Letter := ![5,5,0,1,2,0]
def rep8 : Letter := ![5,5,0,1,2,1]
def rep9 : Letter := ![5,5,0,1,2,2]
def rep10 : Letter := ![5,5,0,1,2,3]
def rep11 : Letter := ![5,5,0,1,2,4]
def rep12 : Letter := ![5,5,0,1,4,0]
def rep13 : Letter := ![5,5,0,1,4,2]
def rep14 : Letter := ![5,5,0,1,4,4]
def rep15 : Letter := ![5,5,0,2,2,1]
def rep16 : Letter := ![5,5,0,2,2,3]
def rep17 : Letter := ![5,5,0,2,3,0]
def rep18 : Letter := ![5,5,0,2,3,1]
def rep19 : Letter := ![5,5,0,2,3,2]
def rep20 : Letter := ![5,5,0,2,3,3]
def rep21 : Letter := ![5,5,0,2,3,4]
def rep22 : Letter := ![5,5,0,2,4,0]
def rep23 : Letter := ![5,5,0,2,4,1]
def rep24 : Letter := ![5,5,0,2,4,2]
def rep25 : Letter := ![5,5,0,2,4,3]
def rep26 : Letter := ![5,5,0,2,4,4]
def rep27 : Letter := ![5,5,0,3,3,1]
def rep28 : Letter := ![5,5,0,3,3,2]
def rep29 : Letter := ![5,5,0,3,3,4]
def rep30 : Letter := ![5,5,0,3,4,0]
def rep31 : Letter := ![5,5,0,3,4,1]
def rep32 : Letter := ![5,5,0,3,4,2]
def rep33 : Letter := ![5,5,0,3,4,3]
def rep34 : Letter := ![5,5,0,4,3,0]
def rep35 : Letter := ![5,5,0,4,3,1]
def rep36 : Letter := ![5,5,0,4,3,2]
def rep37 : Letter := ![5,5,0,4,3,3]
def rep38 : Letter := ![5,5,2,2,3,0]
def rep39 : Letter := ![5,5,2,2,3,4]
def rep40 : Letter := ![5,5,2,2,4,0]
def rep41 : Letter := ![5,5,2,2,4,3]
def rep42 : Letter := ![5,5,2,3,4,0]
def rep43 : Letter := ![5,5,2,3,4,2]
def rep44 : Letter := ![5,5,2,4,3,0]
def rep45 : Letter := ![5,5,2,4,3,2]
def rep46 : Letter := ![5,5,2,4,3,3]
def rep47 : Letter := ![5,5,3,2,2,0]
def rep48 : Letter := ![5,5,3,2,2,4]
def rep49 : Letter := ![5,5,3,4,2,0]
def rep50 : Letter := ![5,5,3,4,2,2]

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

private lemma initial_ok (c : Frame 4 m) : Valid c (initial m) := by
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
        decide ((5 : State) ∈ wordSet s ∧ 4 < (wordSet s).card)) = true := by decide +kernel
    intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hq,hc⟩ := of_decide_eq_true (List.all_eq_true.mp value _ hs)
    apply c.x.lower
    · exact Finset.mem_map.mpr ⟨5,hq,c.q⟩
    · simpa [cell] using hc
  have ph : High c (pairs.flatMap fun i => highs m 6 [] i (7-4)) := by
    have value : pairs.all (fun i => decide ((wordSet i).card ≤ 2)) = true := by decide +kernel
    intro x hx
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hx
    have l : (wordSet s).card ≤ 2 := of_decide_eq_true (List.all_eq_true.mp value s hs)
    exact highs_ok c 6 [] s _ (c.x.pair _ (by simpa [cell] using l)) x h
  have th : High c (triples.flatMap fun i => highs m 6 [] i (12-4)) := by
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
  ∀ c : Frame 4 m, Valid c (walk m p) → False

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
private lemma arrange (x : Instance 4) :
    ∃ e : Equiv.Perm State, e 5 = x.q ∧
      ∀ i : State, x.m (e i) ≠ x.q ↔ 6-4 ≤ i.val := by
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
  have large : B.card = 4 := by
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
  have count : ∀ A : Sub, A.card = 4 → (∀ i j : State, i ≤ j → i ∈ A → j ∈ A) →
      ∀ i : State, i ∈ A ↔ 6-4 ≤ i.val := by decide +kernel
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
def reps : List Letter := [rep0,rep1,rep2,rep3,rep4,rep5,rep6,rep7,rep8,rep9,rep10,rep11,rep12,rep13,rep14,rep15,rep16,rep17,rep18,rep19,rep20,rep21,rep22,rep23,rep24,rep25,rep26,rep27,rep28,rep29,rep30,rep31,rep32,rep33,rep34,rep35,rep36,rep37,rep38,rep39,rep40,rep41,rep42,rep43,rep44,rep45,rep46,rep47,rep48,rep49,rep50]
def rotations : List Letter := [![0,1,2,3,4,5],
  ![0,1,2,4,3,5],
  ![0,1,3,2,4,5],
  ![0,1,3,4,2,5],
  ![0,1,4,2,3,5],
  ![0,1,4,3,2,5],
  ![1,0,2,3,4,5],
  ![1,0,2,4,3,5],
  ![1,0,3,2,4,5],
  ![1,0,3,4,2,5],
  ![1,0,4,2,3,5],
  ![1,0,4,3,2,5]]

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

def tuple (u0 u1 u2 u3 : Fin 5) : Letter := ![5,5,u0.castSucc,u1.castSucc,u2.castSucc,u3.castSucc]

def indexOfTuple (u0 u1 u2 u3 : Fin 5) : ℕ :=
  (0x4ade1184004b4006681a0021a9840003800268e123800000001b9e519400000e96741d5c8b009d9505654942598120b350d03648b210004c800750543b8a71a5d9164000c00074050996158758402ce52549d62c04002d3b6000a2698b72a0a1a8da4ea4a71c31280090ec6002c0b24cab36800040054d58424004615c4810d419134911c728435264a535814000030d4650000000005a5dd17400000ab6842149d6e0a5990665c8622081a0d370982808d218000002e694250000000000000b2000006501494c0096000824d3000d8224004c0f219dd5154ad000007685a1c000001900422484e1c60c0a290932718a00ed0b52d9a128ba6800b840013a95b969d7104bb0c0091800902ca324cd70480541545650b4111a001614380045565475cb1114a9264d8004150c00318c00000059c007705c4a4a90ada0080004b800660189761988586034dd264a1634065c0f00b5a4090e7000006701c1c8000019304e558425a80e0a354903688a20c000c80074c532b800001d81600000000000008961400000024a52500062400a42d5b6a83a2a99b76a17184da52a500000126c49100000241b2ccb339c0001105555a429034655d485cd11914494007240052e4b53980101443100030400002e6ba00016ea88a1aa6781fa9aac6a19605c0085a1e0020c36c9727d8c016ef9bdac68823998009a00006df18bda664412944009580081cd223cd722082abdb1799d114a2c899e8758577bdaf0000003e22844000000828c9226d8700800b46d600287a5800a7800a3291a8800000480000000000002c7322cc0000043d5255d084091756d1f730454492346dc71094891e4c00000508c231400000005996876c004a0a80a99f079264b02865c1696e1787d85030002589e230005bcef0b1a3088e6000e866c001c4af099920465283e5780a0834400358870012f0c466748512b0a61a1d71586f0bc0063c0088e1286d8201ca22440062000a3ed2b5e82a2297b6e9f7144ca4aa3a6dc211ec290a4500000b20c733000000005455641c00458004790c00111488007200051e4853000000000000000000 >>> (10*(u0.val*1+u1.val*5+u2.val*25+u3.val*125))) % 1024

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma orbit_check : ∀ u0 u1 u2 u3 : Fin 5,
    4 ≤ (Finset.univ.image (tuple u0 u1 u2 u3)).card →
    let j := indexOfTuple u0 u1 u2 u3
    ∀ i : State, tuple u0 u1 u2 u3 (rotation j i) = rotation j (representative j i) := by
  decide +kernel

private lemma normalize (x : Instance 4) : ∃ m ∈ reps, Nonempty (Frame 4 m) := by
  obtain ⟨e,eq,arr⟩ := arrange x
  let g := fun i => e.symm (x.m (e i))
  have nz (i : State) : g i ≠ 5 ↔ 2 ≤ i.val := by
    change e.symm (x.m (e i)) ≠ 5 ↔ _
    rw [Ne,Equiv.symm_apply_eq,eq]
    exact arr i
  let t : State → Fin 5 := fun i => ⟨(g i).val%5,by omega⟩
  have left (i : State) (hi : i.val < 2) : g i = 5 := by
    by_contra ne
    exact Nat.not_le_of_gt hi ((nz i).1 ne)
  have right (i : State) (hi : 2 ≤ i.val) : g i = (t i).castSucc := by
    have u := (nz i).2 hi
    apply Fin.ext
    change (g i).val = (g i).val % 5
    have less : ∀ a : State, a ≠ 5 → a.val < 5 := by decide
    exact (Nat.mod_eq_of_lt (less _ u)).symm
  have gt : g = tuple (t 2) (t 3) (t 4) (t 5) := by
    funext i
    fin_cases i
    · exact left 0 (by decide)
    · exact left 1 (by decide)
    · exact right 2 (by decide)
    · exact right 3 (by decide)
    · exact right 4 (by decide)
    · exact right 5 (by decide)
  have rk : 4 ≤ (Finset.univ.image g).card := by
    rw [show g = (fun i => e.symm (x.m (e i))) from rfl,rank_change]
    exact x.rank
  rw [gt] at rk
  let j := indexOfTuple (t 2) (t 3) (t 4) (t 5)
  have ho : ∀ i : State, g (rotation j i) = rotation j (representative j i) := by
    rw [gt]
    exact orbit_check (t 2) (t 3) (t 4) (t 5) rk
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
private lemma leaf1_0 : Ruled rep1 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled1 : Ruled rep1 [] :=
  leaf1_0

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
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled3 : Ruled rep3 [] :=
  leaf3_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf4_0 : Ruled rep4 [] :=
  done 0x400000500000100039b0007b600000400000300000100039e0007b9000002000001000399000001000396000bbe0017bb (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled4 : Ruled rep4 [] :=
  leaf4_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf5_0 : Ruled rep5 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled5 : Ruled rep5 [] :=
  leaf5_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf6_0 : Ruled rep6 [] :=
  done 0x400000900000b00000600034e00076900000900000900036b00000c00000600034b000766000f6e001baf00000500000100000600036f00079b00000900000800000600032e00074900000900000600034b00000c00000600032b000746000f4e001b8f0027b600000400000900000a00000600034b00076600000900000900036e00000b00000600034e000769000f6b001baf00000300000100000600036f00079e00000900000a00000600032b00074600000900000600034e00000b00000600032e000749000f4b001b8f0027b900000200000100000600036f00079900000100000600036f000796000007000006000399000006000396000b8f00000900000a00000600034b00076600000900000800000600034e000769000007000006000399000006000396000b6e00176b0023af0043be008bbb (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled6 : Ruled rep6 [] :=
  leaf6_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf7_0 : Ruled rep7 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled7 : Ruled rep7 [] :=
  leaf7_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf8_0 : Ruled rep8 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled8 : Ruled rep8 [] :=
  leaf8_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf9_0 : Ruled rep9 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled9 : Ruled rep9 [] :=
  leaf9_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf10_0 : Ruled rep10 [] :=
  done 0xe00000d000006000347000769000006000367 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled10 : Ruled rep10 [] :=
  leaf10_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf11_0 : Ruled rep11 [] :=
  done 0x400000100039b00000500000100037a000001000379000b96 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled11 : Ruled rep11 [] :=
  leaf11_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf12_0 : Ruled rep12 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled12 : Ruled rep12 [] :=
  leaf12_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf13_0 : Ruled rep13 [] :=
  done 0x400000100000600034f00079b00000500000100000600034f00077a00000100000600034f00077900000c00000600037b00076f001b9600000900000c00000600030b00072600000600032b000f8f (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled13 : Ruled rep13 [] :=
  leaf13_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf14_0 : Ruled rep14 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled14 : Ruled rep14 [] :=
  leaf14_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf15_0 : Ruled rep15 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled15 : Ruled rep15 [] :=
  leaf15_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf16_0 : Ruled rep16 [] :=
  done 0x1200001300000f0003970007ae00001200001100000f00039e0007b500001000000f00039500000f00038e000bbe0017b7 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled16 : Ruled rep16 [] :=
  leaf16_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf17_0 : Ruled rep17 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled17 : Ruled rep17 [] :=
  leaf17_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf18_0 : Ruled rep18 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled18 : Ruled rep18 [] :=
  leaf18_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf19_0 : Ruled rep19 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled19 : Ruled rep19 [] :=
  leaf19_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf20_0 : Ruled rep20 [] :=
  done 0x120000130003ae (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled20 : Ruled rep20 [] :=
  leaf20_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf21_0 : Ruled rep21 [] :=
  done 0x150000140003be (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled21 : Ruled rep21 [] :=
  leaf21_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf22_0 : Ruled rep22 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled22 : Ruled rep22 [] :=
  leaf22_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf23_0 : Ruled rep23 [] :=
  done 0x1800001700001600034b000771 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled23 : Ruled rep23 [] :=
  leaf23_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf24_0 : Ruled rep24 [] :=
  done 0x400000900000c0003660007af00000500000900000c00034600078f000bb6 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled24 : Ruled rep24 [] :=
  leaf24_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf25_0 : Ruled rep25 [] :=
  done 0x1500001400001300038f0007be00001200001300036e0007af (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled25 : Ruled rep25 [] :=
  leaf25_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf26_0 : Ruled rep26 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled26 : Ruled rep26 [] :=
  leaf26_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf27_0 : Ruled rep27 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled27 : Ruled rep27 [] :=
  leaf27_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf28_0 : Ruled rep28 [] :=
  done 0x1200001300000f00000c000367000797000bae00001200000900000c0003660007a700001100000f00000c00036700079e00000900000c0003460007870013b500001000000f00000900000c000326000767000b9500000f00000c00036700078e00000900000c000346000787001fbe003fb7 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled28 : Ruled rep28 [] :=
  leaf28_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf29_0 : Ruled rep29 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled29 : Ruled rep29 [] :=
  leaf29_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf30_0 : Ruled rep30 [] :=
  done 0x1e00001c00001700001900034b00077200001e0000190003520007690013b700001b00000d00001900035300076a00001b00001e00037100001900035a000b730017af00001d00001c00001700035200001a00001900031200074b000f9700001b00000d00034a00001a00001900030a0000190003b3000b5300138f0027ba (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled30 : Ruled rep30 [] :=
  leaf30_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_0 : Ruled rep31 [558,542,634] :=
  done 0x200000190000160000160002e6000707000b3900001f000326000019000016000327000759 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_1 : Ruled rep31 [562,559,542,634] :=
  done 0xe00001f00033200000e00002200000e00036a0007de000b8e00000d00001600031200000e00000d0003690007ab00000d00000e00000d00036900078a000bae001b2900001900001f000016000309000707000b5300002100001600000e00038b00073300000e00002100038a0007ae00000d00000d0003af00000d00000d00036e0007de00000d00000d0003de00000d000369000bd900001900001600030700073300000d00000d0003de00000d000389000bcf002f2900001900001f000016000309000707000b77004f8d (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_2 : Ruled rep31 [563,559,542,634] :=
  done 0x2600002800036e00002800000d000019000333000729000b5900002800002800032900002800000d00032900002800000d00036900078a000f7900002800000d0003690007cf001f8e0000280000250003320000280000190003320000280003ab000b190000190000160002e700072900002700001600032900070700233600002600000e00038e00000d0000160003060000190000160002e700071300000e00000d0003690007cf0017290000260000200003320000190000260003ab0007190000190000160002e700072900002400000e00000d00034900076a00001f0000260003ab000025000019000329000776000f32001bde0000190000160002e700077900002400002400002300033900077700001f00038e000016000329001307004f36006f8d (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_3 : Ruled rep31 [562,558,543,634] :=
  done 0x1800001f00032a0000180000220000180003720007de000b9600001700001600030a0000180000170003710007b3000017000018000017000371000792000bb6001b3100001900001f000016000311000707000b4b00002900001600001800039300072b0000180000290003920007b60000170000170003b70000170000170003760007de0000170000170003de000017000371000bd900001900001600030700072b0000170000170003de000017000391000bd7002f3100001900001f000016000311000707000b6f004f95 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_4 : Ruled rep31 [563,558,543,634] :=
  done 0x2a00002b00037600002b00001700001900032b000731000b5900002b00002b00033100002b00001700033100002b000017000371000792000f7900002b0000170003710007d7001f9600002b00001f00032a00001900001f0002e700071900001f0000180003b300002400001800001f00034e000776000b6f0013de0000190000160002e7000731002b2e00002a0000180003960000170000160003060000190000160002e700070b0000180000170003710007d700173100002a00002000032a00001900002a0003b30007190000190000160002e700073100002400001800001700035100077200001f00002a0003b300002500001900033100076e000f2a001bde0000190000160002e700077900002400002400001f00033900076f00001f000396000016000331001307004f2e006f95 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_5 : Ruled rep31 [559,543,634] :=
  done 0x2c00001d00001700001700035600001600032b000b7700000d00000d00034e000016000333000b6f001b99 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_6 : Ruled rep31 [558,542,635] :=
  done 0x2500001f000326000019000016000016000303000707000b39 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_7 : Ruled rep31 [540,559,542,635] :=
  done 0xe00001f00035300000e00038b00000e00001f00033200000e00001f000019000016000306000729000b52000f6a00000e00038a001bde00000e00000e00038b00002200000e00000e00032d00076a000bde00000e00038a00001f00000e00038b00000e0003cf000b5700002200000e00036a00000e00035600000d00000e00000d0003690007ab00000d000316000f2900002d00001900030900000e00038a00001f000016000309000727000019000016000327000729001b53003779005b7d00001f00000e00002500001f000326000025000329000b73000f8b00000e00002500035600001f00000e0003af00070700002500001f00030300001900001600000e0003ab000707000b0900133900235d00001f00000e00002500037200078a00000e000025000356000019000339000b5d00001f00000e0003ab00001f00002500038a000016000349000b72001307002bde00002700000e00002000037200078a00001600000e0000250000190002e6000773000b8b000f0900001900001f000016000309000707000b5900277d008b77 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_8 : Ruled rep31 [541,559,542,635] :=
  done 0xe00000d00001600030700001600000e00001900037d00078b0000190000160002e700079d001313001b2900001f00001600000e00038b0006e900001f0000160000160002e6000709000b7700001f0000190000160003070006e9000b39002333 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf31_9 : Ruled rep31 [543,635] :=
  done 0x2200001d00001d00001600032e00077600001d00001600033600076e00001700001600032a00077300000d00001600033200076b00239900001800001700001600030700001600001800001900037d0007930000190000160002e700079d00130b001b3100001f0000160000180003930006f100001f0000160000160002e6000711000b6f00001f0000190000160003070006f1000b3900232b00001800001f00034b00001800039300001800001f00032a00001800001f000019000016000306000731000b4a000f72000018000392001bde000018000018000393000022000018000018000335000772000bde00001800039200001f0000180003930000180003d7000b4f00002200001800037200001800034e0000170000180000170003710007b300001700030e000f3100002d00001900031100001800039200001f000016000311000727000019000016000327000731001b4b003779005b7d00001f00001800002500036a0007920000190000190002e60000160003270000180003b3000f1100001900001f000016000311000707000b7900276f00ab9600ef97 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled31 : Ruled rep31 [] :=
  (branch 317 (branch 271 (branch 279 leaf31_0
    (branch 281 leaf31_1
    leaf31_2))
    (branch 279 (branch 281 leaf31_3
    leaf31_4)
    leaf31_5))
    (branch 271 (branch 279 leaf31_6
    (branch 270 leaf31_7
    leaf31_8))
    leaf31_9))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf32_0 : Ruled rep32 [606] :=
  done 0x1200000900000f00034e0007750000120003ad00001300000f00000c00032700003000000c000306000747000f5700136e00001100000f00000c00032700074e00000900000c00036e00074700000900000c000326000767001b9700002e00002f00037500002e0003cf00001300000c0003550000130000130003570007cf000f6e00000f00000900000c00034e00074700000900000c00032600076700139700001300000c0003770000130003cf00000f00000900000c000326000767000b970017ae0047be00001100000f00000c00034700077600001100000f00000c00034700076e0000110003b5000fad00000f00039e00000900000c0003260007670027b7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf32_1 : Ruled rep32 [607] :=
  done 0x1500001400000500000c00034d00079700001300000c00035500078f0013be0000140003de00000400000900000f00035600076d0000040003b500000500000f00000c00032700002f00000c000306000747000f4f00137600001100000f00000c00032700075600000900000c00037600074700000900000c000326000767001b8f00003100003000036d0000310003d700000500000c00034d00000500000500034f0007d7000f7600000f00000900000c00035600074700000900000c00032600076700138f00000500000c00036f0000050003d700000f00000900000c000326000767000b8f0017b60047be0087b7 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled32 : Ruled rep32 [] :=
  (branch 303 leaf32_0
    leaf32_1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf33_0 : Ruled rep33 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled33 : Ruled rep33 [] :=
  leaf33_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf34_0 : Ruled rep34 [] :=
  done 0x1e00001e0000190003520007b700001e00001900035a0007af00001d00001600039700001900038f000bba (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled34 : Ruled rep34 [] :=
  leaf34_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf35_0 : Ruled rep35 [] :=
  done 0x2200001d00001600037600001600036e00001600037300001600036b00139900002500001f000307000016000019000393000739000f9700001f00002500036b00001f00001f00036b00070700002500001f00032600079600001900001600002500036b0000160000160003030007b700001600001f0000160002e900070300001f0000160003950000160002e9000b2500001600001f0000160002e9000703000016000395000f9900272d003707003b3900538f00002c000025000019000359000027000307000027000016000331000019000023000016000331000703000b590000240003de00173500239700001d00001600037700001600036f00001f00001900031100001f0000160003110007de000f97001b9900001f00002500036b00002700002700037600070700001f00002500038b00001f00001f000376000727000f8d00002000001f00032600079600001600001900036b0000190000160000160002e6000707000b8b001339003b8f007fbd (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled35 : Ruled rep35 [] :=
  leaf35_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf36_0 : Ruled rep36 [] :=
  done 0x1500001400000c00039700000c00038f000bbe00001100000f00037e00000900000c00032e00074700000900000c0003260007670017b70000110000110003b700000f00036e00000f00039e00001100000f0003760000110003cf00000f00039e000fd700000900000c00033600000900038d000b4700000900000c00032600076700000f00000900000c000306000747000bbe003faf (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled36 : Ruled rep36 [] :=
  leaf36_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf37_0 : Ruled rep37 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled37 : Ruled rep37 [] :=
  leaf37_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf38_0 : Ruled rep38 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled38 : Ruled rep38 [] :=
  leaf38_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf39_0 : Ruled rep39 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled39 : Ruled rep39 [] :=
  leaf39_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_0 : Ruled rep40 [620,636,630] :=
  done 0x100001c00001600001c0003b300074f00001700003300001600030b00074f000b5200179300000900000a00000a00033300000600001600031300072b000f4600000900000800003400033100000600001600031300072e000f4900000600001600033300074e001b4b0000330000320000160002e300001a000016000306000034000016000351000799000f0300170b00001600003300039300003300003200001600030300072b000b2600132e00003200001a00001a000016000306000016000399000b0e0000160003b300001600001600037900072e001b03001f4b004f53007f8f (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_1 : Ruled rep40 [626,621,636,630] :=
  done 0x100001c00001c00039100001700001600001c0003b300001600030b000b2d000f520000040000360003b300001a00001600033200072b000f6f00001700001c00039100001600001c0003b300076f00001700001700034f00003300001600032b00076f000f52001f9600479300000900000a00000600001600031300072b00003300001600030b00073300134600000900000800001a00033100000600001600031100072e000f4900000600001600001600031600073300000600001600033300074900134e00274b00003300003500003300032600075100003500039100001a00003500039300072b00003300003200001a0002e300070b00003300003200001600030300072b000b460000340000160003510000330000330003290007b300003300001600003300039300072b000b2e001b5200335600001a00001a0003730000350003b3000035000032000032000032000309000732000b36000016000035000351000032000336000b29001b4a00003200001a00001600034a000703000b4900001a00003200035100003200034e000b56003f4b008b5300cb8f (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_2 : Ruled rep40 [606,628,627,621,636,630] :=
  done 0x900000a00000600001600033300074b00003300001600032b000753001366000009000008000006000016000331000746000b6900003800035300000900000800000900000600001600033200074a000b4e000f69000009000008000006000016000331000746000016000351000f6900139900279600000700000600039900000600039600003500001600031600075300136e004f6b000037000033000032000016000016000016000346000771000016000399000ee300130b00173600001a0000040000040003b3000032000346000b71000032000349000035000035000399000032000349000032000032000326000032000349000016000016000032000352000771000032000326000032000349001332001f36002b6a003f6b00003300003200034b000776006373 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_3 : Ruled rep40 [607,628,627,621,636,630] :=
  done 0x2000001000006000035000016000312000753000b6f00003600001700001600030500001600030b000b320000350000160002f200072f00177300279900000100000600001600035300076f00001700001600032f00077300139600001c00001a00001600001c0003b3000712000b4f0000170000330000160002eb00072f000b52001b9300000700000600039900000600039600001a0000160000160003b300071200001600003300003300032b00003200034a000bb30000160000320003b300078b001752002353002f8f (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_4 : Ruled rep40 [629,627,621,636,630] :=
  done 0x400001c00001700003300001600034b000016000303000b4f000f7200001a00003300003300032900003200038b000b5200003300003200034b000772001765002bb300000900000a00000600001600033300074b00003300001600032b00075300136600000900000800000600001600033300074e000016000351000f6900000900001a000016000306000753000b6e001f6b0000370000330000320000160000160002e90006e3000b0b000f360000350000160000320003260000320000160003b3000799000f36000037000032000336000035000035000399000032000336000b6a001329000032000369002bab00003300003200001600030300072b000b76004b730083af (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_5 : Ruled rep40 [542,626,637,630] :=
  done 0x900000a00000900032b00003300003200030b000733000f460000090000060000320000320003090000320000320002e9000736000f3300134e00000b00000900000b0003690007ad00000600003200031300072e001349002b4b00001a0000090003af00001a00037100000900003300035100003200001a00030300072b00003300003200001600030300072b000b46000016000016000385000033000366000033000032000016000303000729000033000366000f52000033000372001fb3003b5600001a0000090003af00001a00037100003500003500039100001a00000400034a00070300003200001a00001a00034a0006e3000b0900003200001a00001600034a000703000b3600003200001a0000160003b300001600034e000b03000f5600375e00000b00003200034e00000900000b0003690007ad00001a00003200032e00075100001a00003200035e00079100003200001a0000160003b300001600034e000b03000f7e002f4900734b00bb53 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_6 : Ruled rep40 [543,626,637,630] :=
  done 0x300000100000300037300000600001600033100076f000f9e00001c00001c0003b300001a00001600001c0003b3000712000b4d00001c00001c00034f0000170000160003450000030003db00001c0000170003960000170000330000160002eb00072d000bdb001391001f5200000400001c0003b300003300003200001600030300072a000b5200003200001a000303000729001b6f00439e005793 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_7 : Ruled rep40 [606,627,637,630] :=
  done 0x900000a00000900034b00003300003200032b000753000f6600000900000900003b0000320000350002e3000709000032000356000f5300136e00000b00000600003200033300074e00001a00003200030e000753001369002b6b00003a00003200036600001a00003300034600001a000032000346000749000f7100000900003200036600001a00003200034600001a00001a00039100079300003300003300039100003300003200034a000772000f7600001a000032000356000749002771002f9900000900001a00003200035600077100003200037600000900003200001a00030300076e00001a00003200035600077100132900003a00003200036600001a00003200034600077100003900003200036600001a000032000356000771000f99001f4900001a00003200035e000769004b6b0000370000330000320000160000160002e90006e3000b0b000f360000350000160000320003260000320000160003b3000799000f36000032000037000303000729001bab00003300003200034b00077600379e00cb73 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_8 : Ruled rep40 [607,627,637,630] :=
  done 0x400001c00001700003300001600030300003200001600030300074b000f4f00137200001a000033000032000016000303000729000b5200003300003200034b000772001765002fb3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_9 : Ruled rep40 [636,631] :=
  done 0x400000900000900001a000016000306000753000b6a00000c00000600034b00003300001600030b000733000f6600000900000800000600001600033300074e000b6900000900001a00036900075300000900000600036b00000a00000600001600033300074b000b6600000900001a000035000035000016000326000751000b6a000f6b00003300001600032b000756001b53002f6e00001a00003300003300032900003200034900003200036b000f4600003300003200034b000766001b710063790083af00000500000100000500001600034d0000050003de000b7300000600001600033300076f000017000016000347000793001f9b00000900000800000600001600031300072e000034000331000f4900000900000600001a00001a00001600030600001a000016000306000731000f4a00133300174b00000c00000c00033300000600001600031300072b000f46002b4e00001a00003300003200001600030300072b000b06000f53004f8f0073b6 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf40_10 : Ruled rep40 [637,631] :=
  done 0x400000900000c00000600034b00003300001600030b00073300003300003200001600030300072b000b53001b6600000900000b00000600003200033300074e000b6900000a00000a000006000016000331000749000b4b000f6600000900001a00000900033600001a000032000326000751000f6900003300003200001600030300072b000b66001f5300001a000033000033000329000032000349000b4600003300003200034b0007660017710057790077af (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled40 : Ruled rep40 [] :=
  (branch 315 (branch 318 (branch 310 leaf40_0
    (branch 313 leaf40_1
    (branch 314 (branch 303 leaf40_2
    leaf40_3)
    leaf40_4)))
    (branch 313 (branch 271 leaf40_5
    leaf40_6)
    (branch 303 leaf40_7
    leaf40_8)))
    (branch 318 leaf40_9
    leaf40_10))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf41_0 : Ruled rep41 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled41 : Ruled rep41 [] :=
  leaf41_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_0 : Ruled rep42 [500,492,476,502,494,606,636] :=
  done 0x160000170000190000160002e700070b0000330000160002eb00070700135300003c0000190000160002e7000713000016000307000f4b00000a0000330000160002eb00071300001600030b000f4700001700001900001600030700072b00003300001600030b00072700137300003c00003c0003270000060003470000190000320000160002e3000707000b3300176b00000a00003300001600030b000033000393000b3300000600001600031300000600038b00003200001600030300073300132b002367 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_1 : Ruled rep42 [462,501,492,476,502,494,606,636] :=
  done 0xa0000330000320000160002e300070b000b3300000600001600031300000600038b00003200001600030300073300132b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_2 : Ruled rep42 [470,463,501,492,476,502,494,606,636] :=
  done 0x190000190003cf00001b00039900003c00003c00032700075a00001a00000600030a00000600003d0003cf00000600033a00001b000389000fb900001a00000600030a0007cd001f4700003e00001900031a00003d0002e500001900001600030700073a00003d00001b00036900003f00035100001900033a00003d00001600035a0006e700003e00001900001900032700075a000b930023db00001a00001600030a00003200003d0003030007db00001600003d00003d0003510007bb000bd700001600003200035100073a002347005b33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_3 : Ruled rep42 [486,471,463,501,492,476,502,494,606,636] :=
  done 0x400000170000190000160002e7000709000017000307000f320000330000160000160000160000160002f2000709000b260000160003b500130b00172700004100003300001600030b000727000b5a00001c00001c0003270000410000170003050000190000160002e700070b000f320017d700003e00001900031a00003d00030500003d00001600031a00072700003d00001900004000039100001a000305000b95000fb900001900001600030700073a002b2b0000330000160000160002fa00001a00001600031a000729000f0b00003300001c00039100001a00001600031a00072b000fd7002347 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_4 : Ruled rep42 [487,471,463,501,492,476,502,494,606,636] :=
  done 0x1600001600032500001c00001600033a0000190000160003990007b70000160002e500003e00001600033a0000190000160003b90007b70000160002e500130b0027330000190000160003990000160002e7000b2b0000160000160003270000160000190003330000160002e7000b2b00135a0000400000330000160002e90007070000190000160002e50007090000410000330000160002e9000707000016000309000fb90000410000330000160002eb0007070000190000160002e700070b00133a00375300004200003c0000190000160002e7000713000b3a0000160003070000190000160003bb000016000307000b33001f4b00000a0000330000160002eb00071300001600032b000f47 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_5 : Ruled rep42 [470,493,476,502,494,606,636] :=
  done 0x1b00000d0000190000160002e700071300000d000307000f2a00003e00001900031a00003d00030500003d00001900031a00003d00030500003e00039300001b00003e0003710007890017b900001900001600030700073a002b3300001b00003c00003c0003070000190000160002e7000713000f2a00003d00001b00036900003f000351000019000016000307000019000019000307000793000f3a001b33002fdb00001b00000600034700001a00001a00034700001600031a000b1300000600036700003200001a00001a00034700001600031a000016000367000ee300133100000600001600031300000600038700003200001600030300073300133a003f27 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_6 : Ruled rep42 [462,471,493,476,502,494,606,636] :=
  done 0x330000160003290000330000160003290007cf00000900039500000a00000a00032b00075600001a000006000306000045000006000399000006000336000009000385000fb500001a0000060003060007cd001f4b0000430000330003160000350002eb00003300001600030b0007360000350000090003650000440003510000330003360000350000160003560006eb00004300003300003300032b000756000b930023d700001a00001600031600003200001a0003030007d700001600003200035100073600174b004f33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_7 : Ruled rep42 [486,463,471,493,476,502,494,606,636] :=
  done 0x1c0000170000190000160002e700070b0000330000160002eb00070700133200003300001600030b000043000033000316000035000309000b5a00001a000047000391000035000033000016000309000046000391000b99000f5a0017b500003300001a0000160003320000160000160000160002f20007090000160000160003b500079900001600031a001726001f0b00003300003300033200001600001600031a00070b000fd7003336005f2700003e00003f00001900030a00003e0003b9000b2900001a0003070000190000160000160002f60000160003b9000016000332000f0700133a00003e00001a00030700001900001a0000190002f200079a00001a0000160002f6000707000019000016000307000732001b3a0023db00001a0000350000160002e6000016000316000b2a00001a0000160002ea00001600031a00001600001600033a0007d700133600001a00001600032a00001600003d00039700001600031a000b3600001a00001600032a00074900001a0000160002f600079a0023db00472700932b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_8 : Ruled rep42 [487,463,471,493,476,502,494,606,636] :=
  done 0x1600001900001600039900000d00033a0000190000160003b900001900033a0000160002e7000f13000016000307001f2b00003300001600039500000c0003360000330000160003b5000033000336000b130000160002eb001b270000160000160003bb0000160000160003b700001600033a000b3600001600001900032b00001600001900032b00079500001600001900030b00073a0016eb0000160000160003360000160003990000330000330003360007270000160002eb0016e70000330000160003950000160002eb000bb90000190000160002e7000016000399000bb5005b330000160000160003290000460000330000160003950007bb0000330000160003b50007070000160002e90017330000330000160003950000160002e9000b2700001600001600032b0000160000160002eb0000330000160002eb000707000f3300000c0000330003130000160002eb000b270023360000460000190000160002e500070b0000330000160002e90007050000410000190000160002e500070b000016000305000fb50000410000190000160002e700070b0000330000160002eb00070700133600375300003c0000190000160002e7000713000016000327000f4b00977a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_9 : Ruled rep42 [334,486,477,502,494,606,636] :=
  done 0x4300003300031600003500003300031600001c0000430003650007910000430003850013b500001a00030b0000330000160000160000160003450007b70000160000160003b7000016000345000b9900170b00003300001600030b00077a00233600003500003300031600001c00039100004300036500001a00004300036500070b00003300001a0000330002f2000033000345000b9600001a0000160002f200070b0000330000160002eb00073200003300003300030b000787002736003fd700003700003700001600031a0007160000370000370003bb00076900001a0000320003490007670000370000370003160000160000370003bb0007690000320000370002e30007670017d700003200003700003700038b0006e300003200001600001a0003b700001600038b000ae3000f9a001bdb00003200001a00001600031a00001600036700001a00001600034500076b0012e300003200001600001a0003bb000016000387000ae3000fd700003200001600030300073a002f36007f2b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_10 : Ruled rep42 [335,486,477,502,494,606,636] :=
  done 0x1c0000170000190000160002e700070b0000330000160002eb00070700133200003e00001900031a00003d00001900031a00001c00003e00036900079100003e0003890013b900001a0003070000190000160000160000160003490007bb0000160000160003bb000016000349000b9500170700001900001600030700077600233a00432b00001c0000410000190000160002e700070b0000330000160002eb00070700133200003d00001900031a00001c00039100003e00036900001a00003e00036900070700001900001a0000190002f2000019000349000b9a00001a0000160002f20007070000190000160002e700073200001900001900030700078b00273a003f2b0057db (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_11 : Ruled rep42 [342,462,487,477,502,494,606,636] :=
  done 0x900000800000600030e000034000006000306000009000385000bad00132900000800036900001a00000800038b0007130000060000060003260000060000060003260007cd00000600036b00003200001a00001600034b00001600036b000016000326000ee300131300272e00003200003700003700001600036b00072a000ae300001a00001600032a0000370003b700003200001a0002e300078b0013db00003200003700003700003700036b0007bb00001a0003b700001600032e00001600001a00039500001a00001600030e00078b000fdb0022e3002736004b33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_12 : Ruled rep42 [343,462,487,477,502,494,606,636] :=
  done 0x900000c0000060000160002f30007090000330000160002eb00071300132600000900000a0000330000160002eb00071100000a00030b000f2600134e000043000033000316000035000033000316000009000385000bb500001a00030b00003300001600001a00039500001600030e000b0b000f3600273300000900000a0000090000090003a70007110000090000060000160002f1000796000b0b001726000043000033000336000043000351000035000009000365000044000351000033000336000f2e00003700001600001600034e000776000038000385000f0b00001600002f00038700003300032600001a00001600032e00070b001396003f33005bd7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_13 : Ruled rep42 [470,463,487,477,502,494,606,636] :=
  done 0x1b00000d0000060000160002f30007050000190000160002e700071300132a00001b00003c0000190000160002e700071100003c000307000f2a00134e00001b00000b00000600030a00003400000600030a00001b000389000bad00132500001a00031300000600000600032a00000600000600032a0007cd00001a00001600031a0000160003d700001600035a00001600032a00131300232e003f2700003e00001900031a00003d00001900031a00001b000389000bb900001900033a00003e00001900033a00003e00035100003d00001b00036900003f00035100001900033a000f2e00001600004800038b00001900032a000b9a0027db0000370000370003b700001600001a0003450000160003bb000bd700001a0000160002ee0000160000160003990007d700001a00001600032e0007db00173a002b07006b33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_14 : Ruled rep42 [500,492,471,463,487,477,502,494,606,636] :=
  done 0x160000160003990000160000160003950000340003090000160002ee000f2700000d0000340003270000190000160000160003990006e700001a0000160002ee0007070000160003db001713001f4b00000c00003400032b0000330000160000160003950006eb00001a0000160002ee00070b0000160003d7001713001f4700004100001900032b0000330000160002eb0000340000160002ee0000160003db0000160003d7000f0b001707001f53 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_15 : Ruled rep42 [501,492,471,463,487,477,502,494,606,636] :=
  done 0x1600001b00001900003e00039500001900033a0000160002e7000f1300001600030700172b00001600001600033a00001900001600039900001600035a000bb70000160003070000160000160003970000400000190000160002e5000709000b950000160000160003970000160000190000160002e5000709000b9500135a00001600001600039900070700001600001600033a0000160000190000160003990007b70000190000160002e500070900001600001900032b00075a001b9700001600030700274e0056eb00004100001600030b0000330000160002eb000707000fb9007f3300000a0000330000160002eb00071300001a00001600032e0006e900003300001a00001600039500001600032e000aeb000f3300232700001b00001900001900033a0000160000160003990006e7000f130000160003b900001a0000160002e6000727001f4b000016000019000016000399000016000307000b330000160003270000490000190000160002e70000160003b9000b130000160003070013290027d7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_16 : Ruled rep42 [500,493,471,463,487,477,502,494,606,636] :=
  done 0x160000090000330000430003990000330003360000160002eb000f1300001600030b001727000016000016000336000033000016000395000016000356000bbb00001600030b0000160000330000330003360007270000460000330000160002e9000705000b9900001600001600039b0000160000330000160002e9000705000b9900135600001600001600039500070b0000160000160003360000160000330000160003950007bb0000330000160002e9000705000016000033000327000756001b9b00001600030b00274e005ae70000410000190000160002e700070b000016000307000fb500833300003c0000190000160002e700071300001a00001600032e0006e500001900001a00001600039900001600032e000ae7000f3300232b0000090000330000330003360000160000160003950006eb000f130000160003b500001a0000160002ea00072b001f4700001600003300001600039500001600030b000b3300001600032b00004a0000330000160002eb0000160003b5000b1300001600030b0013250027db (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_17 : Ruled rep42 [501,493,471,463,487,477,502,494,606,636] :=
  done 0x160000160000160003bb0000160003b70000470000190000160002e700070b000016000307000fb5001b3300001b00001900001900033a00001a0002e7000b1300001a00030700132b000016000033000016000309000016000395000b310000160003290013b90000090000330000160002eb000016000395000b1300001a00030b001327 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_18 : Ruled rep42 [476,462,503,494,606,636] :=
  done 0x900000900032900000900039500001200000c0000090003850007b7000bcd0000090000090003850007d700000c00004c00039500000c00000c0003cd00001600032b00000c0000090003850007b70013cf00004c00000c0003cf000009000385000bd700272600000900000900035300000900039500000a0000090003a7000033000016000309000731000f2600000600001a0002f300001600001600000c0003b70007cf000b2600132b00003000000a00035600004300003300031600003500001600001a000385000756000aeb00133300000600001a0000160003260006f3000b2b0027d700000600001a000016000306000713000b4b00635b00004b00000a00004b00030b00073900000c00004b0003850007d700000c00001600033b00000c00001600032b00000c00000c0003870007b7000fcf00000c00000c0003870007d7001f2600000900000900039700001600003300000a0003b70007cf00001600001600000c0003b70007cf000b2b00172600001a00000600001600033300070600001a000006000016000333000706000bcd00174b00001600000900038700000a00003300001600030b00073300000600001600031300072b001326001bd700535b008776 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_19 : Ruled rep42 [477,462,503,494,606,636] :=
  done 0x2f00004c00039700000c00000c0003110000060000160002f300070b000f2600001200004c00004c0003850007b700001200004c00004c0003850007b7000b4e0017cd00004c0000330000300003b700073100004c00003700031300070b00000900000900039700000c00004c0003b700003300001600030b00073300004c00001a0000160002e600075300000600001600031300072600132b00234e002b3600000b00000600032e00003700031300001a00000900039700003400001a0000090003850007b7000bcd00000600004d00031300001600035300000600001600031300072600134e00273600332900735b00004c00004c00038700003800000900038700075900004c00038500002f00002f00038500000c00002f00038500072600002f00000a00034e00000800003400031300000600001600031300070600002f00038500132b000016000009000387000033000326000016000034000387000016000326000b0b00173300335b0043960057d7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_20 : Ruled rep42 [463,503,494,606,636] :=
  done 0x900000f00001900031900072e0000120003cf00000f00039500000f00000f00039500000f00000c00001600030900074700000f0003b5000fcf00000f000396001b6e00001200001900039700000a00003300001a0002eb00071300003700030b0000330000160003b700003700030b000b330000160003d5001f27000012000019000397000016000016000395000009000033000332000033000331000b4500000a0000330000160002eb000713000b2e00001a00001a00035900001600039500001600032e000f0b002f2700000f0003d7003b7600001300000f00039700076e006b5b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_21 : Ruled rep42 [630,495,606,636] :=
  done 0x4e00004f00005000035500004f00001a00001b00038b000755000b6900004800003400001600001b00038b0007db000b5700004e00001b00038b00001600003400038b000753000fd900004800003400004800038900072700001900003400001600003400038b0007db000ae7000f33001bcd003b9a00001b00001b00036900001a0000160003ad00001b00038b000b5700001b00001b00038900001b00001b00001600001b0003890007db000b3300000600001600001a0003ab000713000b27001b5700000d0000190000160002e70007130000060000160002f300070700132a00373a004b2e009b6b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_22 : Ruled rep42 [631,495,606,636] :=
  done 0x2e00002e00003400035500077900002e0003cf00001300001300001600033500075900001300001600033900075500000d00001600035700077b00001300001300001300033700075b00001300001300033b0007570013cf0000120003cd00336e00004e00003300035500001b00001a00033500000d00001600033500074e000f4b0000120003cd00004e00004e00035700076e00004f00003c00004f00030700073500000d0000160003110000480003cf00003c00000d00030700073500132a00005100003d00033500005100000d00032a00004500001600032a000725000fcf00000d00005100000d00037a00079900001600035700000d0000160003250007cf00175a002f8e0000120003cd00536b00779b00001300000d00001600035700077b0000130003cf00004e00001b00001a0000160003cf00072700000d00001600031100004e00039a0000130000130003550000130003de000bcf00172a00236b00005100003d0003550000510000160003450007cf00000d00005100000d00037a00079900000d00039a00001600035700000d00000d0003cd00000d00036a000016000347000fcf00235a00338b005b9b006bae (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_23 : Ruled rep42 [414,486,630,622,607,636] :=
  done 0x1c0000430000330000160000430003870006eb000b1600001a00004300038700070b00172500003e00001900001600001600003e00038b0007db000ae7000f1a00004500003700001a00001a0002e600070300003700003e0003690007db00138f00170700003200003700003500001600031600072a000b03000f2500001900003200003500001a0000160003120007db00001a00001600034900078f0012e3001707001b9a00574b00001c00003e00001900001600003e00038b0006e7000b1a00003d00003e00036b00003200030500001a0002e3000f07001f2900003300003200001a00001a0000160003120007d700001a00001600034500078f0012e300170b001b4700001c00001900003200001a00001600038f00001a0000160003120007db000ee300130700174b00003300003200001a00001600038f00001a0000160003120007d7000ee300130b00001a00003200031200074b001f470000410000190000160002e700070b00001900034b00003300001600003300001600030300003200001600030300072b000f470012eb0000320000160002e300074b001f07002f32006b3a00ab36 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_24 : Ruled rep42 [415,486,630,622,607,636] :=
  done 0x1c00001c00039100001700001700030900001700030700001c0000170003720007b30000170000170003090000330000160002eb000707000017000036000017000372000791000bdb0000170000170003930007960023ba0000170000170003050000190000160002e700070b000017000052000017000372000791000bd7000017000017000391000017000392000b9a0027b6005f32 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_25 : Ruled rep42 [422,542,487,630,622,607,636] :=
  done 0x1600001a00001a00035a00003e00003f00034a00076900001600001900036b00077a00170b00001a00001a00035600001a00003700001600035600071a000b2b00004300004400034600003700001600035600072b000f6500001600003300001600032b000767000b7600003700001a00001600031a00074700001600033a000f6b003f07 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_26 : Ruled rep42 [492,423,542,487,630,622,607,636] :=
  done 0x1600004900001600036e0000060000160003130007250000160003330013490000540000160000060000160002f100070b000b2e00001600034e00001600033300000600001600031300072b001f4700004900004900000d00036e00075a00000600001600031300072700136b00005400000a00034e00000600001600031300072b000f670000160000530000160000060000160002f1000707000b2e000016000331000006000016000311000727001b4b00005400001600032e0000160003310000060000160002f100070b001347000016000016000006000016000313000727000b4b0000160000060000160002f300070b000b47001b4e00005300000600001600031100072500003c000006000016000313000727000b4e00176b00000900000c0000060000160002f300070b000b2600000600001600033300074b001767007f7a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_27 : Ruled rep42 [493,423,542,487,630,622,607,636] :=
  done 0x1600004a00001600036e0000060000160003130007290000160003330013450000490000530000160000060000160002f1000707000b2e00001600034e00137a00001600033300000600001600031300072700234b00004a00004a00000c00036e00075600000600001600031300072b00136700004900001b00035a00005300003c00034e00077a00000600001600031300072700176b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_28 : Ruled rep42 [543,487,630,622,607,636] :=
  done 0x10000010000010003db00079a00000600004500003800001600036b00079a000b53000f6d00000100000600003800001600034b00001600036b000016000332000f5300136f0017ba00000100000600001a0000160003b5000753000b6f00000100000100036f00077a001776 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_29 : Ruled rep42 [566,542,620,631,622,607,636] :=
  done 0x160000190000160003990000400000170000190000160002e500070a000b320000190000160002e700070900177300004100039a00001900001600030700072b00001600001600032b00072700335300005400000600032b00000c0000060000160002f100070b00000c00036e00000600032b00132e00001a00001600001600033100072b00001600003700032b0000160003d7000b7300001600001a00001600034600072b00001600003700032b0000160003d7000b7300001600001600038b00071a001f0e00371300534700004000001900036b00004100001900001600030700072b000b5a00001a00001a00001a000016000312000729000b4600003700038b0000160000160003670007d700003300001600032b00075a00234700379300005400000600036b00000a00000600001600031300072b000b4e00001600001a00001600030e00072b0000160000330003730007d7001353002787 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_30 : Ruled rep42 [567,542,620,631,622,607,636] :=
  done 0xf00000900001a0000160003d700073300000c00001600030900000f00038e0000050000050003590000050003de000bd70017260023670000160000190000160002e700071300001600034700002f00000600001600033100074900000a00000600001600033300074b000b2e00176700001900001600001a0000160002fa00070b00001a00001a0000160002e60006fa000b2b0000160003d7001b27001f5300477b00002f00000600003400033100074900000c00002f00000c00001600035900076e000b8d00000c00001600037b00078e00001600034b00000c00000c00034b00000c0003d500000c000366000fd7002b4e00001a00001a0003d70000160000160003d7000706000f53004787 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_31 : Ruled rep42 [543,620,631,622,607,636] :=
  done 0x500001700001600034f00077b00000c00001600035b00076f0000050003d700000100001c00001a0000160003d700072700001700001600030900000100039a00000500000500034d0000050003de000bd70017320023730000160000060000160002f300070700001600035300005200001900001600032500074900004100001900001600032700074b000b3a00177300000600001600001a0000160002ee00070b00001a00001a0000160002f20006ee000b2b0000160003d7001b33001f4700476f00005200001900003d00032500074900001700005200001700001600034d00077a000b9900001700001600036f00079a00001600034b00001700001700034b0000170003d5000017000372000fd7002b5a00001a00001a0003d70000160000160003d7000712000f4700479300b79b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_32 : Ruled rep42 [566,542,621,631,622,607,636] :=
  done 0x1600001c00001600037a00001600032700001900001600030700072b00135300000900001600036e00000600032b00003700001600035600071300134700001600001c00001900001600030700072b000016000327000f530000540000160000060000160002f100070b000b2e00000600032b0000160003110017470000160000160003470000400000160000190000160002e500070b000b3a000016000305001353000016000006000347000016000019000353000016000305000af300132b0000160000160000190003130000160000060000160002f3000707000016000313000ee700172b001b5a004b4e00777600001c00001900034b00004700001900034b0000410000190000160002e700070b000b5600133a00004300003700030b0000350003d50000330000330003960000160003d500001a00030b00003300001600030b00073a001736002327003f7300000900000a0000060000160002f300070b000b2600000600034b00004300003700030b0000350003d50000160000160000330003730007d700001a00001600037300001600032e000b0b001736002333003767 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_33 : Ruled rep42 [567,542,621,631,622,607,636] :=
  done 0xf00001900035900000900001a00033900000c000016000339000756000f470000040003d500000f00000f00035b00077600004c00000a00004c00031300073900000c0000160003090000300003d700000a00000c00031300073900132600002f00003400033900002f00000c000326000050000016000326000731000fd700000c00002f00000c00036e00078d00001600035b00000c0000160003310007d700174e002f960000040003d500536700001600001900001a000016000336000707000b3300001a000016000336000745000016000019000016000307000733000016000347000f7600000a00000600034b00000900001a00030900073300000900000600001a000016000336000733000b4b00000a00000600001600033300074b000b26001b4e002b6700001900003700001600003300036700001a0000160002ee00003700001a0003d700076700001600001600036700070e00170b001f1600001a0003d5002727002b53007f7b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_34 : Ruled rep42 [543,621,631,622,607,636] :=
  done 0x3100003100003500034d00077900003100003500035900076d0000310003d700000500000500001600032d00075900000500001600033900074d00001700001600034f00077b00000c00001600035b00076f00000500000500000500032f00075b00000500000500033b00074f0013d70037760000040003d500000100000600034d00001c00001a00032d00001700001600032d000756000f530000040003d500000100000100034f00077600005500004100005500030700072d0000170000160003090000360003d700004100001700030700072d00133200005200003d00032d000052000017000332000050000016000332000725000fd700001700005200001700037a00079900001600034f0000170000160003250007d700175a002f960000040003d500537300001600000600001600031300072700001a00001600033600075300004100001900034b00001c00001a00030900072700001a0000160003360000360003d500004100001900001600032700074b000b5600175a00277300000600003700001600003300037300001a0000160002fa00003700001a0003d700077300001600001600037300071a00170b001f1600001a0003d5002733002b4700676f00df9b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_35 : Ruled rep42 [694,623,607,636] :=
  done 0x5600001e00001c00005200035200077100001e00001a000016000352000771000b0900001e00001e00001a000016000332000751000b4b000f6f00279700001e00001b00005100034a00076900001e00001a00001600034a000769000b1100001e00001e00001a00001600032a000749000b53000f7700001e00001e00003f00001600001600001900035100076b000b7a000f5300134b001797003f8f00001d00001d00001d00032b00077700001d00001d00033300001d000357000b6f00000100001d00000600001600031300072b000b6f00003600003600032d00001700003300036f00001c0000170003ba0007d900001600032b00001700003300036d0000170003d9000017000376000fda00233600001a00001600031200074b00337300439700004e00001d00003300001600030b000733000b7700004800004800033500000d00000600037700001b00000d0003ba0007d900001600033300000d00000600037500000d0003d900000d00036e000fda00232e00001a00001600030a00075300336b00001600000600001600033300074b00003300001600030b000753000006000016000019000373000753000b6b001f9700638f00bf9a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_36 : Ruled rep42 [500,542,630,695,623,607,636] :=
  done 0x4e00004800036b00004e00004f00000d00001600032500074a000b6900000d00004f00000d00036e00078d00000d00038e000fde001f4e0000160000160003750000330000160002eb000713000016000395000046000033000325000016000309000b53000053000006000325000016000311000b4b00001600001600035100005300001600031300074b0000160000160000160003530000060000160002f100074b000f0700132e00003300001600037700003300031100001600000600034b000016000311000aeb001727003b5600001b00000600003400031100074700001600001a00001600030e000707000b3300176b00001c000033000347000038000016000356000038000016000356000747000f2b00177300001600001600001600034b0007750000330000160003950000160002eb000b1300001600001600000600034b0006eb0000160000330003130000160002eb000af30017270000460000160000330000160002e9000705000b32000033000347000016000016000347000729001b730000160000060000160002f3000707000b6b00001600001600003300031300001600000600034b0000160002f3000aeb001327001756006f4e010757 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_37 : Ruled rep42 [501,542,630,695,623,607,636] :=
  done 0x4e00003300035500001b00001a00033500000d00001600033500075a000f4b00004f00004f00000d00004f00038d00072a000b5a00005000001600032a00073500176b00001600003300003700003700003700034e00076b00001a00001600033a00076e00130b00173300003300003700003700003700034e00076b00003d00001600035a00003d00001600035a00076b00003d00001600033a00075600176e00230b00275300437700001600001c00001600037600001600032b00003300001600030b00072700135300001b00001600036e00000600032700003700001600035a00071300134b00004700001c00001600037600003300001600030b000727000f5a00003300034700003e00001600035a00003700001a00001600033600075a000b0700132b002b7300004900001b00001600036e000006000016000313000727000f5a00000600034700003e00001600035a00003700001600001600035100001600032e000b5a000f07001733002f6b008797 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_38 : Ruled rep42 [543,630,695,623,607,636] :=
  done 0x5600005600003d00034d00077500005600003d00035500076d00001d00001700001600032f00075700000d00001600033700074f00137a00000100000600034d00001c00001a00032d00001700001600032d00075a000f53000055000055000017000055000395000732000b5a00004500001600033200072d00177300000100005500001a00030b00001a00034d0000170000160002e500000100039600001600034f000f12001b53001f7a00001600000600003700003700003700035600077300001a00001600033a00077600131300172b00000600003700003700003700035600077300003d00001600035a00003d00001600035a00077300003d00001600033a00074e00177600231300274b00001600000600001600031300072b00001600001a00001600033600072b000b7300177a005b6f00ab97 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_39 : Ruled rep42 [631,695,623,607,636] :=
  done 0x1400001d00001700001600032f00075700000d00001600033700074f0000170000170003750000170003de00001600034f000f7700000d00000d00036d00000d0003de000016000357000f6f00339b00000500001700001600032f00075b00000c00001600033b00074f00001700001600032f00077b00000c00000c00036d00000c0003de00001600035b000f6f002b9700001300000d00001600033700075b00000c00001600033b00075700000d00001600033700077b00000c00001600033b00077700238f (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_40 : Ruled rep42 [462,630,622,606,637] :=
  done 0x900000a0000330000320002eb0007130000060000320002f3000032000313000b0b00172600001a00003500003300031600079e00001a00030b0000090000440003510007650000440003710000330000330000090000330003710007850000330003260000330003930013d700003200001a00001600037300001600030e000ae3000f0b00273600433300001a00003400000600030e00079e00001a00031300000900000b00034900076500000b00036900000600000600000900000600036900078500000600032600000600038b0013cf00003200001a00001600036b000016000316000ae3000f1300272e00001a00003900038500004400001a000032000316000729000b7300000b00003200032e00001a00003200030e00073100001a00003200033e00075100174900001a0002e300003200001a00001a000016000336000773000ae300003200001a00001600036b000016000336000ae3000f2e001f5e004f3300932b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_41 : Ruled rep42 [463,630,622,606,637] :=
  done 0x1a00001a00001c00003f00034900077100001a00001c00004400034500077100001a00005800039100072900132500004700003e00001600032700074b00004300001600032b00074700001c00004300003300001600030900073600001a00032b000f4700001900005800039100001a000327000b4b001f7a00001c00003e00001900001600030500073a00003d00032500001900001600032700075a00174b00003300001c00039100001a00032b000b47002776005b9e0000410000190000320002e700070b0000330000320002eb00003200030b000b0700173200937300001a00001b00000b00034500076900001b00000800000600001600031100072e000b4700001b00000600001b000389000747000b6e001b9e00003c0000190000320002e70007130000060000320002f3000032000313000b0700172a00001a00003d00001900031a00079e00001a00030700001b00003f00035100076900001a00001b00038900072500003f00001a00003200031a00001a000303000b25000f7100001900001900001b00001900037100078900001900032a0000190003930013db00001600005700038900003200032a0000320000160002e3000773001307002b3a005b33009b6b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_42 : Ruled rep42 [342,370,462,631,622,606,637] :=
  done 0x900000b00032900000600030e00001a00000b00000900031600000900001a0000090003a70007ad000af10013d700001a00000900000b000369000785000bcf00000900000b00003200030600000b00036b000b29000f9b00001a0000320002e600071100000b00000900031600001a00000900000b000369000785000bcf00000b00003400035600001a00000900038500000b00036b000bcf00139b00001a0002f1002ae30066f300000600000600001a0002e300000600000900038500000600036b000b9b0000060003260017cf00003200001a00001a00034b00001a00001600038b0007cf0000160003260012e300171300332e00001a0000320002e600001a0002e300003200001a00001a0003730006e300003200001a00001600036b00001a00001600032600001600039b000b360012e300172e00235e002f33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_43 : Ruled rep42 [343,370,462,631,622,606,637] :=
  done 0x900000a0000330000160002eb0000330000160002eb0000090000160002e300000c000396000ba70013d7001b130000060000160000090000160003660007a70000160000160003130006e30012f300170b00372600000900004400033100003300031600001a00000900004400035100076500000900004400003200030600004400037300001a000009000044000371000785000b09001731001b9b00004400000900030e00001a000009000044000371000785000bd700004400003500034e00001a000009000385000044000373000bd700139b00001a0002e9002ae30052eb00003300003300001a0002e3000033000009000385000033000373000b9b0000330003260017d700003200001a00001a00035300001a0000160003930007d70000160003260012e300170b003336009333 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_44 : Ruled rep42 [371,462,631,622,606,637] :=
  done 0x900000c0000330000160000090000160003660007a7000aeb000f130000060000160000090000160003660007a70000160000160002f10006e30012f300170b002b26 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_45 : Ruled rep42 [566,463,631,622,606,637] :=
  done 0x1a0000580000400000160000190000160002e500070b000b3a00001600035a00137600003f00001900037600001a0002e5000b0900001a00030500275300005700004200001600033a00076e00001a0003050000570000190000160002e700076e00003f00001900039e00001a0002e5000b1100001a000305001b13002b4b00005800005800035600004400001c00035600001a000309000b2500004000004100035a00077600001a00001c0003b500003f00001900037600072900001a00030700001900001600030700079e001b2b00377300005700005700034e00000b00001b00034e00001a000311000b2500004200003c00035a00076e00003f00001900036e00001a0002e500003f00001900037e00075100001a00030700001900001600030700079e001f33003b6b00001a00004400003300035600077300001a00000b00000b00034e00001a00031100000600001600033300076e00136b00001a000016000336000773001f0b002b47 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_46 : Ruled rep42 [567,463,631,622,606,637] :=
  done 0x1100000f00001100034700001900001600030700075b000f7600001100000f00001100034700001900001600030700075b000f6e0000110003b50017ad00001a00001a00003f00001a000305000019000376000bb5000f3300001a00003f00001900036e00001a000305000bad00003f00001a00030500001900037e000b33001b2b00001a00004400003300035600077300001a00000b00000600034e00076b00001a0002f1000ee9001b27004b7b00000f00001900001600001a00001600037600077300001a00001600034600076b00132700177b001b9e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_47 : Ruled rep42 [334,362,470,630,623,606,637] :=
  done 0x1b00000b00032500000600030e00001a00000b00001b00031a00001b00001a00001b0003ab0007ad000af10013db00001a00001b00000b000365000789000bcf00001b00000b00003200030a00000b000367000b25000f9700001a0000320002ea00071100000b00001b00031a00001a00001b00000b000365000789000bcf00000b00003400035a00001a00001b00038900000b000367000bcf00139700001a0002f1002ae30066f300000600000600001a0002e300000600001b000389000006000367000b9700000600032a0017cf00003200001a00001a00034700001a0000160003870007cf00001600032a0012e300171300332e00001a0000320002ea00001a0002e300003200001a00001a0003730006e300003200001a00001600036700001a00001600032a000016000397000b3a0012e300172e00235e002f33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_48 : Ruled rep42 [335,362,470,630,623,606,637] :=
  done 0x1b00003c0000190000160002e70000190000160002e700001b0000160002e300000d00039a000bab0013db001b1300000600001600001b00001600036a0007ab0000160000160003130006e30012f300170700372a00001b00003f00033100001900031a00001a00001b00003f00035100076900001b00003f00003200030a00003f00037300001a00001b00003f000371000789000b05001731001b9700003f00001b00030e00001a00001b00003f000371000789000bdb00003f00003d00034e00001a00001b00038900003f000373000bdb00139700001a0002e5002ae30052e700001900001900001a0002e300001900001b000389000019000373000b9700001900032a0017db00003200001a00001a00035300001a0000160003930007db00001600032a0012e300170700333a009333 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_49 : Ruled rep42 [363,470,630,623,606,637] :=
  done 0x1b00000d00001900001600001b00001600036a0007ab000ae7000f1300000600001600001b00001600036a0007ab0000160000160002f10006e30012f3001707002b2a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_50 : Ruled rep42 [558,471,630,623,606,637] :=
  done 0x1a0000580000460000160000330000160002e9000707000b3600001600035600137a00001a00030900004400003300037a00001a0002e9000b0500275300003900005900001600033600076e00001a0003090000390000330000160002eb00076e00004400003300039e00001a0002e9000b1100001a000309001b13002b4700005800005800035a00003f00001c00035a00001a000305000b2900004600004100035600077a00001a00001c0003b900004400003300037a00072500001a00030b00003300001600030b00079e001b2700377300003900003900034e00000b00000900034e00001a000311000b2900005900000a00035600076e00004400003300036e00001a0002e900004400003300037e00075100001a00030b00003300001600030b00079e001f33003b6700001a00003f00001900035a00077300001a00000b00000b00034e00001a00031100000600001600033300076e00136700001a00001600033a000773001f07002b4b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_51 : Ruled rep42 [559,471,630,623,606,637] :=
  done 0x5a00004e00005a00034b00003300001600030b000757000f7a00005a00004e00005a00034b00003300001600030b000757000f6e00005a0003b90017ad00001a00001a00004400001a00030900003300037a000bb9000f3300001a00004400003300036e00001a000309000bad00004400001a00030900003300037e000b33001b2700001a00003f00001900035a00077300001a00000b00000600034e00076700001a0002f1000ee5001b2b004b7700004e00003300001600001a00001600037a00077300001a00001600034a00076700132b001777001b9e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_52 : Ruled rep42 [566,558,631,623,606,637] :=
  done 0x1a00001b0000420000160000190000160002e5000713000b3a00001600035a00136e00003f00001900034e00001a0002e5000b1100001a00030500274b0000090000590000160000330000160002e9000713000b3600001600035600136e00004400003300034e00001a0002e9000b1100001a00001600036e00070b002b4700005700003f00001a00030500073100001b00003c0000190000160002e7000713000b5a00001900035300134e00005700000b00032500001a00031300000600000600030a00001a00031300000600001600031300072a00132e00001a0003cd00232700436b00003900004400001a00030900073100000900000a0000330000160002eb000713000b5600003300035300134e00000900001600034e00000b00001600034e00072900001a000016000016000037000016000316000733000b4b000f2e00131300001a00000600000600036b00072e00001a0003cd000fcf00332b005367 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_53 : Ruled rep42 [462,567,558,631,623,606,637] :=
  done 0x900003900004400001a00030900073100000900000900035300072e00135900000900000c00000600030b0007cf00003300001600000900001600038e0007cf000aeb000f13001b2600001a00000900031600001a000009000316000009000385000bad00000900001a000006000306000729000bcf00000900000b00032900001a000313000b7b00001600003700031300000900000600004500030300074b00001600036b000fcf000006000016000313000726001f2e00001a0003cd004f2b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_54 : Ruled rep42 [463,567,558,631,623,606,637] :=
  done 0x1100000f0000110003270000190000160000120003cf0006e7000b3b00134e00001a00001200003f0003950007ad00001900034e00001a00001a00034b00070700175b00000900000900039500001a000309000b4700000f0000110003470000190000160003070000590000160000330000160002e9000713000b3600001600032b00001600003300001600030b000733000b5600001600034b002347002b5b00336e00001a00001a00001900034e00001b00003f00001900034e000711000b2900001a0002e500001900036e00001a000307001f2b00001a0000090000330000160002eb000713000b2e000033000016000395000016000033000333000756000f6e00000900005900001600003300031300072600001600003300033300075600136e00004400003300032e000731001f4500001a00001600036e0006e900472700005700001900034e00001a00001600034e00070500001a00003f0003ad00001900034e00001a000305000f110000120003cd00001a00001a0003ad0000160000160003cf00076e000f2700334b009f7b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_55 : Ruled rep42 [470,566,559,631,623,606,637] :=
  done 0x1b00005700003f00001a00030500073100001b00001b00035300072e00135500001b00000d0000060003070007cf00001900001600001b00001600038e0007cf000ae7000f13001b2a00001a00001b00031a00001a00001b00031a00001b000389000bad00001b00001a00000600030a000725000bcf00001b00000b00032500001a000313000b7700001600003700031300001b000006000045000303000747000016000367000fcf00000600001600031300072a001f2e00001a0003cd004f27 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_56 : Ruled rep42 [471,566,559,631,623,606,637] :=
  done 0x5a00004e00005a00032b0000330000160000120003cf0006eb000b3700134e00001a0000120000440003990007ad00003300034e00001a00001a00034700070b00175700001b00001b00039900001a000305000b4b00004e00005a00034b0000160000160000420000160000190000160002e5000713000b3a00001600001900033300075a00174b001b0b00003300001600030b000707002757002f6e00001a00001a00003300034e00000900004400003300034e000711000b2500001a0002e900003300036e00001a00030b001f2700001a00001b0000190000160002e7000713000b2e00001900001600039900001600001900033300075a000f6e00001b00004200001600001900031300072a00001600001900033300075a00136e00003f00001900032e000731001f4900001a00001600036e0006e500472b00003900003300034e00001a00001600034e00070900001a0000440003ad00003300034e00001a000309000f110000120003cd00001a00001a0003ad0000160000160003cf00076e000f2b003347009f77 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_57 : Ruled rep42 [567,559,631,623,606,637] :=
  done 0x1200001b00001200001200033500074e00001a00001200034e00074700001a00001200032e000755001b7900000900001200001200033900074e00001a00001200034e00074b00001a00001200032e000759001b750000120003ad00001300004e00000d0000160002e500072b00001200001300039e00004e0000130003350007590000330000160002eb00070700001900001600030700072b001f3700001500000d0003cf00003d00001600030a0007070000160000160003cf00072700174b00435b00000f00000c0000160002e900072700001200001300039e00000f0000130003390007550000190000160002e700070b00003300001600030b000727001f3b00001500000c0003cf00003500001600030600070b0000160000160003cf00072b0017470000160000330000160002eb0007070000190000160002e700070b0000190000160003070000160000160003cf000727000f4b0000330000160000160003cf00070b000b47002f5b00735700bb6e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_58 : Ruled rep42 [334,346,486,630,622,607,637] :=
  done 0x1c00004400032500003300031600001a00004400001c00031a00001c00001a00001c0003b30007b5000ae90013db00001a00001c000044000365000791000bd700001c000044000032000312000044000367000b25000f8f00001a0000320002f200070900004400001c00031a00001a00001c000044000365000791000bd700004400003500035a00001a00001c000391000044000367000bd700138f00001a0002e9002ae30066eb00003300003300001a0002e300003300001c000391000033000367000b8f0000330003320017d700003200001a00001a00034700001a0000160003870007d70000160003320012e300170b00333600001a0000320002f200001a0002e300003200001a00001a00036b0006e300003200001a00001600036700001a00001600033200001600038f000b3a0012e300173600235e002f2b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_59 : Ruled rep42 [335,346,486,630,622,607,637] :=
  done 0x1c0000410000190000160002e70000190000160002e700001c0000160002e300001700039a000bb30013db001b0b00003300001600001c0000160003720007b300001600001600030b0006e30012eb00170700373200001c00003f00032900001900031a00001a00003f00001c00031600001c00001a00001c0003b30007b9000ae50013d700001a00001c00003f000369000791000bdb00001c00003f00003200031200003f00036b000b29000f8f00001a0000320002f200070500003f00001c00031600001a00001c00003f000369000791000bdb00003f00003d00035600001a00001c00039100003f00036b000bdb00138f00001a0002e5002ae30066e700001900001900001a0002e300001900001c00039100001900036b000b8f0000190003320017db00003200001a00001a00034b00001a00001600038b0007db0000160003320012e300170700333a00a72b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_60 : Ruled rep42 [347,486,630,622,607,637] :=
  done 0x1c00001700001900001600001c0000160003720007b3000ae7000f0b00003300001600001c0000160003720007b30000160000160002e90006e30012eb001707002b32 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_61 : Ruled rep42 [542,487,630,622,607,637] :=
  done 0x1a0000570000530000160000060000160002f1000707000b2e00001600034e00137a00001a00031100000b00000600037a00001a0002f1000b0500274b00003900005400001600032e00077600001a0003110000390000060000160002f300077600000b00000600039e00001a0002f1000b0900001a000311001b0b002b4700005700005700035a00003f00001b00035a00001a000305000b3100005300003c00034e00077a00001a00001b0003b900000b00000600037a00072500001a00031300000600001600031300079e001b2700376b00003900003900035600004400000900035600001a000309000b3100005400000a00034e00077600000b00000600037600001a0002f100000b00000600037e00074900001a00031300000600001600031300079e001f2b003b6700001a00003f00001900035a00076b00001a00004400004400035600001a00030900003300001600032b00077600136700001a00001600033a00076b001f07002b53 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_62 : Ruled rep42 [543,487,630,622,607,637] :=
  done 0x300000100000300035300000600001600031300074f000f7a00000300000100000300035300000600001600031300074f000f760000030003b90017b500001a00001a00000b00000600037a00001a000311000bb9000f2b00001a00000b00000600037600001a000311000bb500000b00001a00031100000600037e000b2b001b2700001a00001600001600001900001600034700076b000b3a00001600001600001900001600030700073a000b6b00003300001600030b00076700173600275e002b33005b6f00001e0000030003b50007d90000040000030003b90007d500000100000600001a00001a0003db00001a0000160003d700001600035a000b7600133300176f001b9e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_63 : Ruled rep42 [566,542,631,622,607,637] :=
  done 0x1a00001c0000400000160000190000160002e500070b000b3a00001600035a00137600003f00001900035600001a0002e5000b0900001a0003050027530000090000540000160000060000160002f100070b000b2e00001600034e00137600000b00000600035600001a0002f1000b0900001a000016000376000713002b4700005800003f00001a00030500072900001c0000410000190000160002e700070b000b5a00001900034b00135600005800004400032500001a00030b00003300003300031200001a00030b00003300001600030b00073200133600001a0003d500232700437300003900000b00001a00031100072900000900000a0000060000160002f300070b000b4e00000600034b00135600000900001600035600004400001600035600073100001a00001600001600003700001600030e00072b000b53000f3600130b00001a00003300003300037300073600001a0003d5000fd7003333005367 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_64 : Ruled rep42 [462,567,542,631,622,607,637] :=
  done 0x900003900000b00001a00031100072900000900000900034b00073600135900000900000c0000330003130007d70000060000160000090000160003960007d7000af3000f0b001b2600001a00000900030e00001a00000900030e000009000385000bb500000900001a000033000306000731000bd700000900004400033100001a00030b000b7b00001600003700030b000009000033000050000303000753000016000373000fd700003300001600030b000726001f3600001a0003d5004f33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_65 : Ruled rep42 [463,567,542,631,622,607,637] :=
  done 0x1100000f0000110003270000190000160000040003d70006e7000b3b00135600001a00003f00001a0002e5000019000356000b1300001a00001a00035300070700175b00000900000900038d00001a000311000b4700000f0000110003470000190000160003070000090000160003330000090000160000060000160002f300070b000b2e000f5a000016000353001b4700235b002b760000040003d500001a00001a00001900035600001c00003f000019000356000709000b3100001a0002e500001900037600001a000307001f3300001a0000090000060000160002f300070b000b3600000600001600038d00001600000600032b00074e000f7600000900005400001600000600030b00072600001600000600032b00074e00137600000b000006000336000729001f4500001a0000160003760006f100472700005800001900035600001a00001600035600070500001a00003f0003b500001900035600001a000305000f090000040003d500001a00001a0003b50000160000160003d7000776000f27003353009f7b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_66 : Ruled rep42 [486,566,543,631,622,607,637] :=
  done 0x1c00005800003f00001a00030500072900001c00001c00034b00073600134d00001c0000170000330003070007d700001900001600001c0000160003960007d7000ae7000f0b001b3200001a00001c00031a00001a00001c00031a00001c000391000bb500001c00001a000033000312000725000bd700001c00004400032500001a00030b000b6f00001600003700030b00001c000033000050000303000747000016000367000fd700003300001600030b000732001f3600001a0003d5004f27 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_67 : Ruled rep42 [487,566,543,631,622,607,637] :=
  done 0x30000010000030003330000060000160000040003d70006f3000b2f00135600001a00000400000b0003990007b500000600035600001a00001a00034700071300174f00001c00001c00039900001a000305000b530000010000030003530000160000160000400000160000190000160002e500070b000b3a00001600001900032b00075a001753001b1300000600001600031300070700274f002f7600001a00001a00000600035600000900000b000006000356000709000b2500001a0002f100000600037600001a000313001f2700001a00001c0000190000160002e700070b000b3600001900001600039900001600001900032b00075a000f7600001c00004000001600001900030b00073200001600001900032b00075a00137600003f000019000336000729001f5100001a0000160003760006e500473300003900000600035600001a00001600035600071100001a00000b0003b500000600035600001a000311000f090000040003d500001a00001a0003b50000160000160003d7000776000f33003347009f6f (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_68 : Ruled rep42 [567,543,631,622,607,637] :=
  done 0x400001c00000400000400032d00075600001a00000400035600074700001a00000400033600074d001b7900000900000400000400033900075600001a00000400035600075300001a000004000336000759001b6d0000040003b50000050000010000170000160002e500073300000400000500039e00000100000500032d0007590000060000160002f3000707000019000016000307000733001f2f0000150000170003d700003d0000160003120007070000160000160003d700072700175300435b00000f00000c0000160002f100072700000400000500039e00000f00034d0000050003390000190000160002e7000713000006000016000313000727001f3b00001500000c0003d70000340000160003060007130000160000160003d70007330017470000160000060000160002f30007070000190000160002e70007130000190000160003070000160000160003d7000727000f530000060000160000160003d7000713000b47002f5b00734f00bb76 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_69 : Ruled rep42 [558,542,630,623,607,637] :=
  done 0x1a00001c0000460000160000330000160002e9000707000b3600001600035600137a00004400003300035a00001a0002e9000b0500001a00030900275300001b0000530000160000060000160002f1000707000b2e00001600034e00137a00000b00000600035a00001a0002f1000b0500001a00001600037a000713002b4b00005800004400001a00030900072500001c0000410000330000160002eb000707000b5600003300034700135a00005800003f00032900001a00030700001900001900031200001a00030700001900001600030700073200133a00001a0003d900232b00437300005700000b00001a00031100072500001b00003c0000060000160002f3000707000b4e00000600034700135a00001b00001600035a00003f00001600035a00073100001a00001600001600003700001600030e000727000b53000f3a00130700001a00001900001900037300073a00001a0003d9000fdb00333300536b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_70 : Ruled rep42 [470,559,542,630,623,607,637] :=
  done 0x1b00005700000b00001a00031100072500001b00001b00034700073a00135500001b00000d0000190003130007db00000600001600001b00001600039a0007db000af3000f07001b2a00001a00001b00030e00001a00001b00030e00001b000389000bb900001b00001a00001900030a000731000bdb00001b00003f00033100001a000307000b7700001600003700030700001b000019000038000303000753000016000373000fdb00001900001600030700072a001f3a00001a0003d9004f33 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_71 : Ruled rep42 [471,559,542,630,623,607,637] :=
  done 0x5a00004e00005a00032b00003300001600001e0003db0006eb000b3700135a00001a00004400001a0002e900003300035a000b1300001a00001a00035300070b00175700001b00001b00038d00001a000311000b4b00004e00005a00034b00003300001600001b00001600033300001b0000160000060000160002f3000707000b2e000f56000016000353001b4b001f0b002357002b7a00001e0003d900001a00001a00003300035a00001c00004400003300035a000705000b3100001a0002e900003300037a00001a00030b001f3300001a00001b0000060000160002f3000707000b3a00000600001600038d00001600000600032700074e000f7a00001b00005300001600000600030700072a00001600000600032700074e00137a00000b00000600033a000725001f4900001a00001600037a0006f100472b00005800003300035a00001a00001600035a00070900001a0000440003b900003300035a00001a000309000f0500001e0003d900001a00001a0003b90000160000160003db00077a000f2b003353009f77 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_72 : Ruled rep42 [486,558,543,630,623,607,637] :=
  done 0x1c00005800004400001a00030900072500001c00001c00034700073a00134d00001c00001700001900030b0007db00003300001600001c00001600039a0007db000aeb000f07001b3200001a00001c00031600001a00001c00031600001c000391000bb900001c00001a000019000312000729000bdb00001c00003f00032900001a000307000b6f00001600003700030700001c00001900003800030300074b00001600036b000fdb000019000016000307000732001f3a00001a0003d9004f2b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_73 : Ruled rep42 [487,558,543,630,623,607,637] :=
  done 0x300000100000300033300000600001600001e0003db0006f3000b2f00135a00001a00001e00000b0003950007b900000600035a00001a00001a00034b00071300174f00001c00001c00039500001a000309000b530000010000030003530000160000160000460000160000330000160002e9000707000b36000016000033000327000756001753001b1300000600001600031300070b00274f002f7a00001a00001a00000600035a00001b00000b00000600035a000705000b2900001a0002f100000600037a00001a000313001f2b00001a00001c0000330000160002eb000707000b3a000033000016000395000016000033000327000756000f7a00001c00004600001600003300030700073200001600003300032700075600137a00004400003300033a000725001f5100001a00001600037a0006e900473300005700000600035a00001a00001600035a00071100001a00000b0003b900000600035a00001a000311000f0500001e0003d900001a00001a0003b90000160000160003db00077a000f3300334b009f6f (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_74 : Ruled rep42 [559,543,630,623,607,637] :=
  done 0x1e00001c00001e00001e00032d00075a00001a00001e00035a00074b00001a00001e00033a00074d001b7500001b00001e00001e00033500075a00001a00001e00035a00075300001a00001e00033a000755001b6d00001e0003b900001d0000010000170000160002e900073300001e00001d00039e00000100035500001d00032d0000060000160002f300070b00003300001600030b000733001f2f0000150000170003db00003500001600031200070b0000160000160003db00072b00175300435700004e00000d0000160002f100072b00001e00001d00039e00004e00034d00001d0003350000330000160002eb00071300000600001600031300072b001f3700001500000d0003db00003400001600030a0007130000160000160003db00073300174b0000160000060000160002f300070b0000330000160002eb00071300003300001600030b0000160000160003db00072b000f530000060000160000160003db000713000b4b002f5700734f00bb7a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf42_75 : Ruled rep42 [631,623,607,637] :=
  done 0x15 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled42 : Ruled rep42 [] :=
  (branch 318 (branch 303 (branch 247 (branch 251 (branch 238 (branch 246 (branch 250 leaf42_0
    (branch 231 leaf42_1
    (branch 235 leaf42_2
    (branch 243 leaf42_3
    leaf42_4))))
    (branch 235 leaf42_5
    (branch 231 leaf42_6
    (branch 243 leaf42_7
    leaf42_8))))
    (branch 243 (branch 167 leaf42_9
    leaf42_10)
    (branch 231 (branch 171 leaf42_11
    leaf42_12)
    (branch 235 leaf42_13
    (branch 246 (branch 250 leaf42_14
    leaf42_15)
    (branch 250 leaf42_16
    leaf42_17))))))
    (branch 231 (branch 238 leaf42_18
    leaf42_19)
    leaf42_20))
    (branch 315 leaf42_21
    leaf42_22))
    (branch 311 (branch 315 (branch 243 (branch 207 leaf42_23
    leaf42_24)
    (branch 271 (branch 211 leaf42_25
    (branch 246 leaf42_26
    leaf42_27))
    leaf42_28))
    (branch 310 (branch 271 (branch 283 leaf42_29
    leaf42_30)
    leaf42_31)
    (branch 271 (branch 283 leaf42_32
    leaf42_33)
    leaf42_34)))
    (branch 347 leaf42_35
    (branch 315 (branch 271 (branch 250 leaf42_36
    leaf42_37)
    leaf42_38)
    leaf42_39))))
    (branch 303 (branch 311 (branch 315 (branch 231 leaf42_40
    leaf42_41)
    (branch 231 (branch 185 (branch 171 leaf42_42
    leaf42_43)
    leaf42_44)
    (branch 283 leaf42_45
    leaf42_46)))
    (branch 315 (branch 235 (branch 181 (branch 167 leaf42_47
    leaf42_48)
    leaf42_49)
    (branch 279 leaf42_50
    leaf42_51))
    (branch 279 (branch 283 leaf42_52
    (branch 231 leaf42_53
    leaf42_54))
    (branch 283 (branch 235 leaf42_55
    leaf42_56)
    leaf42_57))))
    (branch 311 (branch 315 (branch 243 (branch 173 (branch 167 leaf42_58
    leaf42_59)
    leaf42_60)
    (branch 271 leaf42_61
    leaf42_62))
    (branch 271 (branch 283 leaf42_63
    (branch 231 leaf42_64
    leaf42_65))
    (branch 283 (branch 243 leaf42_66
    leaf42_67)
    leaf42_68)))
    (branch 315 (branch 271 (branch 279 leaf42_69
    (branch 235 leaf42_70
    leaf42_71))
    (branch 279 (branch 243 leaf42_72
    leaf42_73)
    leaf42_74))
    leaf42_75))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf43_0 : Ruled rep43 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled43 : Ruled rep43 [] :=
  leaf43_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_0 : Ruled rep44 [492,476,502,606,636] :=
  done 0x160000160003270000190000160003b90000160002e50000190000160002e500073a0013330000190000160003990000160003050000190000160002e700073a00132b00003e00001900001600030700073a00003d00001600038d00001600033a000b2700177300003e00003d00032500001900001600030700073a00003d00003d00001900001600030600072a000b7300003e00001900034a00078900003e00001900035a00079300003200003d00001600035a0006e3000b27002bdb00001600003d0003bb00003200033a000b4700476b00000a0000320000160002e300072b000b6700001600001900001600030700075300001900001600030700074b00001600001600032b00074700001600001600030b0000190000320000160002e3000707000b6b0013db00000a0000320000160002e300072b000b67003b7a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_1 : Ruled rep44 [470,493,476,502,606,636] :=
  done 0x3e00001900001600030700073a00003e00001600003f00037300001900001900030700079300001900001600030500001900001900030700079300001900001900030700071600172a00273a002bdb00003200004500001600003d00039900001600034500001600030a000f2600001600003d000399000016000345000b56001ee300003200001a0000160002e60007030000320000350000160003690007030000320000160003030007160013db001f3a004327 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_2 : Ruled rep44 [471,493,476,502,606,636] :=
  done 0x16000016000327000019000016000399000016000307000b2b00001600001600030700075a00001900001900035a0000160002e50000160003b900001900001900035a0000160003b90000160002e5000f5600001a000016000336000727000019000035000016000336000016000399000ae7000f7a00373300003e00001900030a00001900033a00001600001600039b000037000399000b070000370003b900001900001600030700001a000016000349000016000316000b270000160003db00177a00334b00001600000900000a00035600076700003500001600035600073300000900000c000016000331000746000b8700001a000016000016000387000736000b2b00001a0000160000160003a700001600031a000b36000f5300001a00001600001600033a00070600001a000016000336000038000385000bd700001a000016000306000035000016000356000787000fcf00003500001600031600077a002f4b00001a0000160003a700001600031a000b73007747 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_3 : Ruled rep44 [486,477,502,606,636] :=
  done 0x3e00001900001600030700073a00003e00001600003f00036b00001900001900030700078b00001600001900001600030500076b00001900001900030700078b00001900001900030700070e001b32002b3a002fdb00001a00001a00034700003200001a00001600001600035100003400001600038900074500001600030e0013320016e3001bd700003200001a00001a00036b00001a00001600036900077a000ee30013db000032000037000016000367000037000050000016000016000312000726000b9600001a0003990000160003870017d700001600033a0022e300272e005f27 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_4 : Ruled rep44 [487,477,502,606,636] :=
  done 0x1600001900001600035a00003e00001900030a0007290000160002e700132b00001600037a00001600000900034700001600032e00001600030b00001a00001600033600071300172700001900001900035a0000370002e70000160003b900001900001a000016000336000016000399000ae7000f7a00001900001900035a0000160002e50000160003b90000190000160002e700077a00177600373300000900000900000a00001600031300001600030b000b36000f2e00003700003700039900001a00001600032e000736000f3300236700003e00001600003700039b00072700001900001a0003070000190000160003070007760000160003db00133a00001a00001a00032a00003700001600039a0007db00001a0000160003450000160000160003870007d700001600033a00133600234700436b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_5 : Ruled rep44 [503,606,636] :=
  done 0xf00001900035900000f0003cf00000f0003d500000900001a00031100000c00000f00038d00070600001a00001600038d000016000306000b0b001b4700000f00000f00031b00077600000900000900038500000900001a000016000306000733000b5b00000900000900035900001a0000160002e600072b00000900001600000900038700075b000009000385000fd700000900001a00033300001600001a0003a700072b00000c00001600031100001600030b00000c00000c0003ad00003000000c00036600078500001600030b00000c00001600033300001600032b000b96001fae00000c00000c0003b500000c00036600000c00001600033300075b00000900000c000016000333000766000b8500000c00000c00001600032b00075b00000900000c00001600032b000766000b8500000c00000c00038500000c00038600000c00001600032b00075b001396002b8e004bd700772600873600a72e00bb67 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_6 : Ruled rep44 [564,694,607,636] :=
  done 0x1d00001d00037700001d00036f00001600001600033300001a00001600030a000773000f8f00001600001600032b00001600004a00001600032900074500001600004a00001600032900074500001600036e00004a00001600032b00001600001600032b00076e000f67001f5600001600005400001600001600030b00072e00001600032b000f47001376003f950000160003330000160000160003b700005400001600001600030900072600001600033300001600032900001600001600033300001600032b000b4e001f6700279600001600034b00001600001600001600037300076b000b53000019000032000016000303000727000b93008f97 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_7 : Ruled rep44 [565,694,607,636] :=
  done 0x5600001e00003d00003d000373000751000b8f00001e00001600000900001600001600030b00072e00001600032b000f4700004a00004a00001600035600001600032b000b4e000f6700239500003700034b00001600005400001600001600030b00072e0000160003330000160000160002f200001600037a000b2b001b4700001a00001600031200001600035a000b4b002b9600001a0000160002f200001a000016000332000771000f5300003d00003d00037500003e000032000345000795000019000032000016000303000727000b5a001b93008397 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_8 : Ruled rep44 [492,502,622,695,607,636] :=
  done 0x1600001600035a0000160003b900001600032700000900001600001600030b000726000b6700001900001900035a0000160003b900001a00001a00034700001600032e000ae700173300003e00001900001900035a00071a00003d00003f00001900035a00076b000bb900001a00001600030600001a00001a000016000306000712000b2500001a00001600030600074500001a00001a00001a00033100005000001600031200001600033a000b0600132500179900330700003f00001900031200003d00003e00036b0007b900001900033a00003d00001600031200001600033a000b07001f4e006b530000160000160003470000540003670000190000160002e700001600001600039900070700003400001600032e00074700173300001900001600030700003400001600030e000727000f5300001600001900001600030700074b00001600001600030b00074700134e00477a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_9 : Ruled rep44 [493,502,622,695,607,636] :=
  done 0x1600001600039900004a0003450000160000160003bb000016000307000b2b00001600001600035a0000160003b900001600032700001600001600030b00074700000900001600032600001600030b000b6700233600001900003e00001600035a0007bb00003700001600036e0000370003bb00003800001600001600032e00075600003700003700001600031200072e000b310017670022e700001900001600001600036b0006e700001600001600001600036b00079900001600001600036b00074e00130700003800001600001a00001600030a000729000b9900003500001600033600003500001600033600076b000f4e001f470000190000160002e700003400001600039900001600035100001600032e000f0700175600577a00873300003e00001900001600030700073a00003700003700001600037a0007bb00003700001600031a00076e00132700003700001a00001600030e00073a000b47002b73 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_10 : Ruled rep44 [503,622,695,607,636] :=
  done 0xf00001900035900004c00000c00036e00000f0003b500003800001600036e00075900134700004c00003800035900000c00000c00032e00001600001600032e000759000f5600004c0000380003590007b5001f6700000f00001900035900001500001500032e00000f00000f00032e00001600001600032e00075900004c0003850013b5001b4700000f00001900033900000f00038e00001900035b000f4e003376 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_11 : Ruled rep44 [623,695,607,636] :=
  done 0x1400001d00001600035700001600034f000b9b00000c0000160003390000140003de000b9700000c00001600033b00078f00005600003d00037500003d00036d00001d00001600035700001600034f000b7a00001600001a00001600033a00072b00003700001600001a0000160002e6000703000b5a00003700001a00001a00030e00077300003d00001600001600030e00075a00003d00001600033a00074e001376001f27002f4b00001600001600032b00001600001a00001600032e000747000b7300137a004f9700001600001600033100001600032900003700001600033a00075300003700001600033a00074b00001600001600030b00075a00003f00001600001600030500073200001600035a00003700001600035a00072700003700001a00001600030e00073a000b4700237300003e00001600001600030700073a00003700001600033a00072700003700003700001600031600073a000b47001f6b00678f00cfbb (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_12 : Ruled rep44 [630,606,637] :=
  done 0x1a00001600036e00001a00038d00001a00035300001a00034b00001a00001a00037600001900001600030700073a00003f000019000016000305000732000019000352000f7100001a00001600033a00072700277300003f00003f00038e00003f00037300001a00001a00003f00038b00001a000345000b93000f070000190000320000160002e300001600001a000016000349000016000316000b4700001600001600039300001a000016000336000016000393000b470013db002303002b07002f3a004b6b00000900001a00033100000900038500000a00003200031300003200001600030300070b000f2600001a0000390003850000390000320002e600072e00001a0000390003a700001a00003200032600076b00003200003200034b00003700001a00035300070300003200003200036b00001a0000160002f6000703000f2e001f5e00001a00003900003200036600001a000032000326000769000f8500001a00001a0000160003860007cf00001a0000160003860007d700001a00001600035600076b001ae3002fad005f2900001a00001a00038900003200032e00003200035e00001a00030300001a00003200037100003200030e000b9e001f73008f2b00ab67 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_13 : Ruled rep44 [462,631,606,637] :=
  done 0x900001a00030900000900038500000c000016000313000016000016000303000009000016000366000785000f0b00000c000016000009000016000366000785000b1300001600000900001600039e0000160000160003130006e3000fa700130b0023d7003b2600001a00000900001a00003200032600077100001a000032000326000769001385000009000032000309000032000326000b4e00001a00000900001600036600001a0000320002e6000709000f850013d700001a0000090003a70000090000320002e600076e00001a0000090003a700003200034e00001a00003200030600003200032e000b5300172900001a00000900003200036600001a00003200032600077100001a000032000326000769001785001bd700439b00001a00001a00001a00001a00035300074b000bb700001a0000160002e600001a00036b00001a00001600037b000016000326000b3600172e00001a00001600032600001a00001600032600077300001a00001600032600076e00001a00001a00034e00001a00001600032600077300001a00001a00036b000016000356000b6e001b9b0033d7005ae300d72b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_14 : Ruled rep44 [502,463,631,606,637] :=
  done 0x1a00001a00001900037600001900039e00003f00001900037600001900039e000b3100001a0002e5001b3300001a00001a00003f00030900078d00001a0002e50000190000160002e500077e00172b00001a00000900035e00001600000900034700001600032e000b7e00000900001600032600074500001a00031300001a00001600031600070b00001a00001a00039b00001a000016000306000747000f4b00001a00001a00001600032e00078d000b7300001a00001600001a000016000316000725000b1a00001a00001600031a00073600176b005b27 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_15 : Ruled rep44 [503,463,631,606,637] :=
  done 0x1100000f00000f0003b700001900001600001600038d0006e7000b3b00135e00001a00003f00038d00001900035e00001a00001a00034b00070700135b00001100000f00001900001600030700075b000b76000fad00000f00001900001600001a00001600030600074b000b07000f5b00136e00001100000f00001900001600030700075b000b760000110003cf00000f00039e0017d700000900000900000c00033600000c00038d000b7e00000900001a00000900032e00075900001a00038d00000900001600038d00001a00001600030600001a00001600030600075300001a00001600030600074b00176e001f7e002f19003f47 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_16 : Ruled rep44 [694,607,637] :=
  done 0x1e00001d00001e00001600032b00077700001e00001600032b00076f00139a00001a00001a00033300001a00032b00001a00001600039a00001a00001600001900034900073a000b6b001353001f8f00001e0003d900001a00001a00032b00001a00000900001600001600030b00072e00001a000309000f4700000900001600001600030b00072600001a000329000f6700239500001a00033300001a00001600039a00003f00001900035a00001a00001a00037300001600001600037300079a000f07001751001f5300001a00001a00037500001a00001a0003750007d900001900001900032700075a00001a00003f00039100001a0003d900001a000032000332000745000019000032000016000303000727000b5a001f95003793008797 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_17 : Ruled rep44 [502,622,695,607,637] :=
  done 0x1a00001a00039900001a00032700000900001600037600001a00031100001a000309000f4700000900001600001600030b00072600001a000329000f6700001a00003f00033100001900001900037a00077e00001900001900035a00079e00001a0003b900001a00001a00001600032e00074700001a00037900001a00003700001600035600074e000b67001ae700373300003f00003f00003f00033200076b00001a00001a00001600033200076b000ae500003e00001900001900037a00071a000b7e00003e0000190000160002e700071a000b9e00001a00001600039a0007b900001a00001600030600001a00001a00001600033a000706000b2500001a0000160000160002fa00070600001a0000160003320007510013bb002707005f5300003f00001a00030500001900001600030700073a00001a00003700030e00001a00001600030e00073a000f27001f73 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_18 : Ruled rep44 [503,622,695,607,637] :=
  done 0x900000f00039e00000f00001900001600030700075b000b7600001a00001900039e000019000016000327000776000f5900001100000f00001900035b000019000016000327000759000f7600000f0003960017b500000900000900000900032e00001600001600032e00074b000f7600001a00000900033600001600001600032e00001600001600032e00074b000f760017590000110003b5002f4700000900001a00000900033600075900004c00000c00035600000900001600001600030b000726000b3b00134e00000900001a00033300000900000900037600000900001600037600003800001600039600072b000f3900174e001fb5003f67 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf44_19 : Ruled rep44 [623,695,607,637] :=
  done 0x1500001e00001d00001600001600001600030b0006eb000b5700001e00001e0000160003130006f300001600001600030b000016000313000b5600174f00277a00001a00001e00035a00001a00035300001a00034b00001600001600033300001600032b000b7a001b7500001a00001a00034d000016000016000307000037000016000336000747000f3a00176b00001e00001e00001600001600032b00001e000016000309000747000f7600001e00001600001600032b00077600001e00001600033300001e00001600031100074700001600001e000016000309000747000b76001b6e00276f003b9a00001a00001600001600030600072a000b8b004bb900001a00001a00033300001a00032b00001a00001600037a00075300001a00001600037a00074b00001a00001600001600030700073a00001a00001600039a0007b900001a00001a0000160002ee00073a000b47001f7300003f00001600032a00001a00030500003f00001a00030500079700003e00001600001600030700073a000b5e00001a00001600037a00072500001a00003700001600031600073a000b4700336b006f6d011bbb (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled44 : Ruled rep44 [] :=
  (branch 318 (branch 303 (branch 251 (branch 238 (branch 246 leaf44_0
    (branch 235 leaf44_1
    leaf44_2))
    (branch 243 leaf44_3
    leaf44_4))
    leaf44_5)
    (branch 347 (branch 282 leaf44_6
    leaf44_7)
    (branch 311 (branch 251 (branch 246 leaf44_8
    leaf44_9)
    leaf44_10)
    leaf44_11)))
    (branch 303 (branch 315 leaf44_12
    (branch 231 leaf44_13
    (branch 251 leaf44_14
    leaf44_15)))
    (branch 347 leaf44_16
    (branch 311 (branch 251 leaf44_17
    leaf44_18)
    leaf44_19))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf45_0 : Ruled rep45 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled45 : Ruled rep45 [] :=
  leaf45_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf46_0 : Ruled rep46 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled46 : Ruled rep46 [] :=
  leaf46_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf47_0 : Ruled rep47 [636,622] :=
  done 0x1000000f00003400001600030600077b00003400001600030600076700139500000f00001600037b000016000367000b8e00001200001600032600078700001a0000160000160003a7000726000006000006000331000032000016000303000732000032000393001346001f9b00001a000006000032000016000303000733000b4e00003400003200035100003200034e000b73001bbb00000f00001a00001600032600078700001a0000160000060000060000060002f1000713000bab0000160000160000060003660007a700000600000600031100001600000600038b000731000f2a001b26002b2e00001600000600038b00078e00003400003200001600030300072e00003200001a00030300003200032e000b31001753004f9b005bb5 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf47_1 : Ruled rep47 [637,622] :=
  done 0x12000012000006000032000016000303000732000b460000060000320003530007660017a700001a00001600001600001600037600078b000b4e000006000006000389000006000032000352000766000f6e00001a00003200034e00075100001a00003200034e00001a00003200034e00003200037e000b5100001a00003200035e000771001b73000037000006000032000016000303000733000b4e00003400003200034e000032000351000bb3001b9e005fbb00001100000f00001600036700001600037b000b9e00001a00038700001a00001a00001a00001600034a00078700001a00001a00038700079900138b00001a00001200000600000600033300074e000b69000f7e00001a00001a00036900003200034e00001a00003200032600001a0003bb00003200035e000f51001b5300439b0057b5 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf47_2 : Ruled rep47 [623] :=
  done 0x1200001a0000160000060000060003320007ab000032000373000f4a00000600003200035300076a001bbb00001300000f00001600036700001600037b000b970000160000060000320003730007ab000b9b001bae (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled47 : Ruled rep47 [] :=
  (branch 311 (branch 318 leaf47_0
    leaf47_1)
    leaf47_2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf48_0 : Ruled rep48 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled48 : Ruled rep48 [] :=
  leaf48_0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_0 : Ruled rep49 [476,606,636] :=
  done 0x1600001a00001600033a00075300001a00001600030a00001600035a000b4700001a00001600035600077300001a00001a00030a00001a00033a00004500038d00001600001a00039700003d00001600031a000747000f5600001600001600001600038d000016000336000b73000f5a00001a00001600033a00003d00001600001a00032500078d00001600031a000f2600174900474b00003200001a00001a00039500001a000349000ae300003200003500001600038d00001600034900001600031600003500003500038a000016000349000016000316000fdb001ee300233a00336b00001600001600039700003d00001600033a00075300003d00003d00033300001600031a000b4700003200003d00001600030a00001600003d00032500001600034500001600031a000f8d00001600033a001ae3001f67003b76 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_1 : Ruled rep49 [477,606,636] :=
  done 0x1600001600032b00001600032700001600033300001a00001600033a00074b00001a00001600038d00001600033a000b4700003700001a00038d00001a00001600032e00073a000f6700001a00001600038d00001600033a00001a00001a00001600030e00071a000b6700003700003700034900001a0003d70000370000160000370003470007970000370003db00001600033600133a001f6b00375300001a00003700034b00003200001600003700034b0006e3000bdb00001a00001a00034b00003200003800003800036b00001600001600035100001600030e000b760012e30017db001f9a00003200001a00001a00039500001a00036b000ae300001a00001a00036700003200036b000b7600001a00003200035100001a00001a000351000703000fdb0000320000500000500003670006e300003200003400001a00001600030600076700001600036b00001600001600034b000016000351000bdb001ae3001f7a002b960057d700001a00003200034900003200001a00001a00038b000703000bdb000032000016000303000736001b2e00a773 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_2 : Ruled rep49 [694,607,636] :=
  done 0x1600001600036700003700001600039600003700001600039600075100003700001600033600078e00175300003700001a00001600035600072e000b7300001600003200036b00003200032e000b9300001600001600036700001a00001600033600076b00003800003800033200001600037600001600001a0003510007b900003500001a00036b000016000316000b2e001f7300001a00003200036b00003200032e000b93003b9a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_3 : Ruled rep49 [622,695,607,636] :=
  done 0x1600001600037500001600032b00001600001600039b00073300003700003700003700033a00076700001600004500036700003500001600033600075a00001600001600033a00075600176e00003700001600033200075100001a00001a00036700003800039500003500001600033600074e00003700001600033600075100001600001600001600035100079500001600032e000f56002b7a00575300003700003700030e00003700001600033600072e000f7300001600001600034700001600001600039b00073300001600001a00001a00001600033a00070e000b2b000f5300001a00001a00034b00001600032e000b73002b76 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_4 : Ruled rep49 [623,695,607,636] :=
  done 0x1400001600039b00001600039700001600038f00001600001a000379000016000016000351000016000349000bb900001600001a00032700001600001600034b000016000327000b36000016000016000351000016000349000bb9001f5a00003700001a00001600030e000736000b7300003700003700001600033a000736000b6b00001600001600001600038f00075300001600001600031200001a000016000312000725000f4b00001600036b00001a00001a00001600030a0007360000160000160000160002e6000703000b2e00174700001600001600035300001600034b00001a00001600030e00074700001600036b00175600001600001a00001600031600074b000016000016000016000316000733000b4700001a000016000312000016000336000b5300234e00737a00bfbb (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_5 : Ruled rep49 [686,462,606,637] :=
  done 0x1a00003200035600001a00001a00001a00003200034a00003200036e000b65000f8b0013cf00001a00003200033600001a00003200032e00003200037e000bcf00138500001a00003200036600001a00003200034600001a00001a00003200034a000789000bcf00136500001a00001a00003200035e000773000b8500001a00001a00003200034600076500001a00001a00003200034e000769000b9100001a00001a00003200035e000773000b850023db004bb500001a00001a00031a00001a00038b000ae300003200001a00001600031a00001600038b000ae300001a00001a0000160003b300074500001a00001600031a00001600038b000016000385000f2e001b03002b9e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_6 : Ruled rep49 [687,462,606,637] :=
  done 0x1a00001a00035300003200032e00001a0000160002ea00001a00001a00031a00001600001a00032500001600034500001600031a000f4e00178d001ee300001a00001a00003200034600078900001a00001a00003200035a00076b00003200032e000f93001bdb00001a00001a00003200034e00078b00001a00001a00031a00001a00038b000ae300001a00001a00001a00003200035a00076b000b9300001a00003200035e00078b0017db002fad00001a00003200034500003200031a00003700003700003700034500078d00001a00001600035100077a00001600001a00001a00035100079700001600001a000325000016000345000b8d00001600031a001b2e002f03003b9e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_7 : Ruled rep49 [463,606,637] :=
  done 0x1a00001a00033300001a00032b00001a00032700001a00001a00036d00075300001a00001a00001a000395000797000b4b00001a0000160002fa00074700001a00001a0002fa00001a00001600031600073a000f6b00001a00001a00034b00001a00001600033600072e00001a00001600033200001600035600001a00001600035200078b0013db002373 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf49_8 : Ruled rep49 [607,637] :=
  done 0x1500001a00001a00001a00035300001a00034b000b7900001600001600034700001600001600038f00075300001a00001600031200001a000016000312000725000f4b001f7a00001a00003700001600031600070e000b7300001a00003700001600031600073a000b6b0047bb00001a00001a00032b00001a00032700001a00001a00037500073300001a00001a00001a00003700033a00076700001a00001600001600033a00070e000b7600172b00001a00001600030600001a000016000336000751000fbb002b5300001a00003700001600030e00073600001a00001a00034b00001a00001600030e000736000fbb001b73005bb700001a00001a00034b00001a00001600039600075300001a00001600033200076b00001a00001a00036b00001a00031200001a00001600032600077600137300001a00001600033200078b00001a00003200033200001a00001600034e00070300003200001a0000160002ea000703000b7a001b93004fdb (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled49 : Ruled rep49 [] :=
  (branch 318 (branch 303 (branch 238 leaf49_0
    leaf49_1)
    (branch 347 leaf49_2
    (branch 311 leaf49_3
    leaf49_4)))
    (branch 303 (branch 231 (branch 343 leaf49_5
    leaf49_6)
    leaf49_7)
    leaf49_8))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma leaf50_0 : Ruled rep50 [] :=
  done 0x0 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ruled50 : Ruled rep50 [] :=
  leaf50_0

set_option maxHeartbeats 3000000 in
private theorem impossible (x : Instance 4) : False := by
  obtain ⟨m,hm,⟨c⟩⟩ := normalize x
  have hv : Valid c (walk m []) := initial_ok c
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ruled0 c hv
  · exact ruled1 c hv
  · exact ruled2 c hv
  · exact ruled3 c hv
  · exact ruled4 c hv
  · exact ruled5 c hv
  · exact ruled6 c hv
  · exact ruled7 c hv
  · exact ruled8 c hv
  · exact ruled9 c hv
  · exact ruled10 c hv
  · exact ruled11 c hv
  · exact ruled12 c hv
  · exact ruled13 c hv
  · exact ruled14 c hv
  · exact ruled15 c hv
  · exact ruled16 c hv
  · exact ruled17 c hv
  · exact ruled18 c hv
  · exact ruled19 c hv
  · exact ruled20 c hv
  · exact ruled21 c hv
  · exact ruled22 c hv
  · exact ruled23 c hv
  · exact ruled24 c hv
  · exact ruled25 c hv
  · exact ruled26 c hv
  · exact ruled27 c hv
  · exact ruled28 c hv
  · exact ruled29 c hv
  · exact ruled30 c hv
  · exact ruled31 c hv
  · exact ruled32 c hv
  · exact ruled33 c hv
  · exact ruled34 c hv
  · exact ruled35 c hv
  · exact ruled36 c hv
  · exact ruled37 c hv
  · exact ruled38 c hv
  · exact ruled39 c hv
  · exact ruled40 c hv
  · exact ruled41 c hv
  · exact ruled42 c hv
  · exact ruled43 c hv
  · exact ruled44 c hv
  · exact ruled45 c hv
  · exact ruled46 c hv
  · exact ruled47 c hv
  · exact ruled48 c hv
  · exact ruled49 c hv
  · exact ruled50 c hv

end SixDepthFour

theorem OMA.solution : OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H2_R1.H2 :=
  SixDepthFour.caseFour SixDepthFour.impossible
