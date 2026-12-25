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
# Seven states with a pair of cost four

By @yizhizhangxiu with Codex. A triple of cost at least eight
determines the cost of its inner pair from its external point.
Compare the words avoiding the pairs of cost two and three.
Saturation of the three external points is impossible.
-/

namespace OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H1_R1_H2_R1

private lemma coverSeven {q x y z a b c : Fin 7} (E R : Fin 7 → Prop)
    (fibre : ∀ p, E p ↔ p = x ∨ p = y ∨ p = z)
    (nq : ¬ E q) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (out : ∀ p, R p ↔ p ≠ q ∧ ¬ E p)
    (ra : R a) (rb : R b) (rc : R c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∀ t, R t → t = a ∨ t = b ∨ t = c := by
  have full : ({a,b,c,q,x,y,z} : Finset (Fin 7)) = Finset.univ := by
    have na := (out a).mp ra
    have nb := (out b).mp rb
    have nc := (out c).mp rc
    simp only [fibre,not_or] at na nb nc nq
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_insert_of_notMem,ab,ac,bc,na.1,nb.1,nc.1,na.2.1,na.2.2.1,na.2.2.2,
      nb.2.1,nb.2.2.1,nb.2.2.2,nc.2.1,nc.2.2.1,nc.2.2.2,nq.1,nq.2.1,nq.2.2,xy,xz,yz]
  intro t rt
  have h : t ∈ ({a,b,c,q,x,y,z} : Finset (Fin 7)) := full.symm ▸ Finset.mem_univ t
  have n := (out t).mp rt
  simp only [fibre,not_or] at n
  simpa [n.1,n.2.1,n.2.2.1,n.2.2.2] using h

private lemma separate (d : Finset (Fin 7) → ℕ) (q : Fin 7)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 4)
    (w : Fin 7 → Fin 7) (n : ℕ)
    (pay : ∀ X, d X ≤ n + d (X.image w))
    (p s r : Fin 7) (miss : q ∉ ({q,p} : Finset (Fin 7)).image w)
    (ds : n < d {q,s}) (large : n < d {q,p,r}) :
    d {q,s,r} ≤ n + 4 := by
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
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 4)
    (m : Fin 7 → Fin 7) (mq : m q ≠ q)
    (pay : ∀ X, d X ≤ 1 + d (X.image m))
    (X : Finset (Fin 7)) (size : X.card ≤ 3) (rich : 6 ≤ d X) :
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

-- Distinct high levels have distinct external points. This gives
-- a preferred inner partner for every external point in the tight case.
set_option maxHeartbeats 750000 in
private lemma partners (d : Finset (Fin 7) → ℕ) (q x y z : Fin 7)
    (G : (Fin 7 → Fin 7) → Prop)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 4)
    (pay : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (m : Fin 7 → Fin 7) (gm : G m) (mq : m q ≠ q)
    (dx : d {q,x} = 4) (dy : d {q,y} = 3) (dz : d {q,z} = 2)
    (fib : ∀ p, m p = q ↔ p = x ∨ p = y ∨ p = z)
    (X : Finset (Fin 7)) (cx : X.card ≤ 3) (hX : d X = 10) :
    (∀ r, r ≠ q ∧ ¬ m r = q → ∃ p, m p = q ∧ 8 ≤ d {q,p,r}) ∧
    (∀ p s r, m p = q → m s = q → 6 ≤ d {q,p,r} → 8 ≤ d {q,s,r} →
      d {q,s} ≤ d {q,p} ∧ (7 ≤ d {q,p,r} → p = s ∨ p = x ∧ s = y)) ∧
    (∀ p r u v, m p = q → m u = q → 8 ≤ d {q,p,r} → 8 ≤ d {q,u,v} →
      d {q,p,r} = d {q,u,v} → r = v) := by
  have xy : x ≠ y := by intro e;subst x;omega
  have xz : x ≠ z := by intro e;subst x;omega
  have yz : y ≠ z := by intro e;subst y;omega
  have unique (p s) (ep : m p = q) (es : m s = q) (e : d {q,p} = d {q,s}) : p = s := by
    rcases (fib p).mp ep with rfl|rfl|rfl <;>
      rcases (fib s).mp es with rfl|rfl|rfl <;> first | rfl | omega
  have sep (p s r) (_ep : m p = q) (_es : m s = q)
      (hp : 6 ≤ d {q,p,r}) (hs : 8 ≤ d {q,s,r}) (lt : d {q,p} < d {q,s}) : False := by
    have := pair _ (show ({q,s} : Finset (Fin 7)).card ≤ 2 from Finset.card_le_two)
    obtain ⟨w,miss,cost⟩ := descendWord d q G zero pay down {q,p} (by omega)
    have := separate d q zero pair w _ cost p s r miss lt (by omega)
    omega
  have compareP (p s r) (ep : m p = q) (es : m s = q)
      (hp : 6 ≤ d {q,p,r}) (hs : 8 ≤ d {q,s,r}) : d {q,s} ≤ d {q,p} ∧
      (7 ≤ d {q,p,r} → p = s ∨ p = x ∧ s = y) := by
    have le := le_of_not_gt (sep p s r ep es hp hs)
    refine ⟨le,fun rich => ?_⟩
    by_cases eq : d {q,p} = d {q,s}
    · exact .inl (unique p s ep es eq)
    have lt : d {q,s} < d {q,p} := by omega
    have := pair _ (show ({q,p} : Finset (Fin 7)).card ≤ 2 from Finset.card_le_two)
    obtain ⟨w,miss,cost⟩ := descendWord d q G zero pay down {q,s} (by omega)
    have := separate d q zero pair w _ cost s p r miss lt (by omega)
    right
    constructor
    · rcases (fib p).mp ep with e|e|e
      · exact e
      all_goals rw [e] at lt;omega
    rcases (fib s).mp es with e|e|e
    · rw [e] at lt;omega
    · exact e
    subst s
    omega
  have same (p s r) (ep : m p = q) (es : m s = q)
      (hp : 8 ≤ d {q,p,r}) (hs : 8 ≤ d {q,s,r}) : p = s :=
    unique p s ep es (le_antisymm (le_of_not_gt (sep s p r es ep (by omega) hp))
      (le_of_not_gt (sep p s r ep es (by omega) hs)))
  obtain ⟨f,_,ef⟩ := down X (by omega) (by omega)
  obtain ⟨g,_,eg⟩ := down (X.image f) (by omega) (by omega)
  have cy : (X.image f).card ≤ 3 := Finset.card_image_le.trans cx
  obtain ⟨p,a,ep,ra,ea⟩ := shape d q zero pair m mq (pay m gm) X cx (by omega)
  obtain ⟨s,b,es,rb,eb⟩ := shape d q zero pair m mq (pay m gm) _ cy (by omega)
  obtain ⟨t,c,et,rc,ec⟩ := shape d q zero pair m mq (pay m gm) ((X.image f).image g)
    (Finset.card_image_le.trans cy) (by omega)
  have da : d {q,p,a} = 10 := by rw [← ea];omega
  have db : d {q,s,b} = 9 := by rw [← eb];omega
  have dc : d {q,t,c} = 8 := by rw [← ec];omega
  have ab : a ≠ b := by
    intro e;rw [e] at da;rw [same p s b ep es (by omega) (by omega)] at da;omega
  have ac : a ≠ c := by
    intro e;rw [e] at da;rw [same p t c ep et (by omega) (by omega)] at da;omega
  have bc : b ≠ c := by
    intro e;rw [e] at db;rw [same s t c es et (by omega) (by omega)] at db;omega
  have cover := coverSeven (q := q) (fun i => m i = q) (fun i => i ≠ q ∧ ¬ m i = q)
    fib mq xy xz yz (fun i => Iff.rfl) ra rb rc ab ac bc
  have classify (u r) (eu : m u = q) (hu : 8 ≤ d {q,u,r}) :
      (r = a ∧ d {q,u,r} = 10) ∨ (r = b ∧ d {q,u,r} = 9) ∨ (r = c ∧ d {q,u,r} = 8) := by
    have rr : r ≠ q ∧ ¬ m r = q := by
      have h := pay m gm {q,u,r}
      rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,eu] at h
      have bnd := pair _ (show ({m q,q} : Finset (Fin 7)).card ≤ 2 from Finset.card_le_two)
      constructor
      · intro e
        rw [e,Finset.pair_comm q,Finset.insert_idem] at h
        rw [e] at hu;omega
      intro e
      rw [e,Finset.pair_eq_singleton] at h;omega
    rcases cover r rr with e|e|e
    · subst r;rw [same u p a eu ep hu (by omega)];exact .inl ⟨rfl,da⟩
    · subst r;rw [same u s b eu es hu (by omega)];exact .inr (.inl ⟨rfl,db⟩)
    subst r;rw [same u t c eu et hu (by omega)];exact .inr (.inr ⟨rfl,dc⟩)
  refine ⟨?_,compareP,?_⟩
  · intro r rr
    rcases cover r rr with e|e|e
    · exact ⟨p,ep,by rw [e];omega⟩
    · exact ⟨s,es,by rw [e];omega⟩
    exact ⟨t,et,by rw [e];omega⟩
  intro i r j v ei ej hi hj eq
  rcases classify i r ei hi with h|h|h <;> rcases classify j v ej hj with k|k|k <;>
    first | exact h.1.trans k.1.symm | omega

private lemma outer (d : Finset (Fin 7) → ℕ) (q : Fin 7)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 4)
    (m : Fin 7 → Fin 7) (pay : ∀ X, d X ≤ 1 + d (X.image m))
    (u r : Fin 7) (eu : m u = q) (hu : 6 ≤ d {q,u,r}) :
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

private lemma smallImage (d : Finset (Fin 7) → ℕ)
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (bound : ∀ X, X.card ≤ 3 → d X ≤ 10)
    (q p r : Fin 7) (X : Finset (Fin 7)) (high : 11 ≤ d X)
    (sub : ∀ s ∈ X, s = q ∨ s = p ∨ s = r) : False := by
  have u := mono X {q,p,r} (by simpa [Finset.subset_iff] using sub)
  have := bound {q,p,r} ((Finset.card_insert_le q _).trans (Nat.add_le_add_right Finset.card_le_two 1))
  omega

set_option maxHeartbeats 1500000 in
private lemma threeLayers (d : Finset (Fin 7) → ℕ) (q x y z : Fin 7)
    (G : (Fin 7 → Fin 7) → Prop)
    (top : d Finset.univ = 13)
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (bound : ∀ X, X.card ≤ 3 → d X ≤ 10)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 4)
    (pay : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (m : Fin 7 → Fin 7) (gm : G m) (mq : m q ≠ q)
    (dx : d {q,x} = 4) (dy : d {q,y} = 3) (dz : d {q,z} = 2)
    (move : ∀ f, G f → f q ≠ q → (f q = x ∨ f q = y) ∧
      (∀ p, f p = q ↔ p = x ∨ p = y ∨ p = z))
    (X : Finset (Fin 7)) (cx : X.card ≤ 3) (hX : d X = 10) :
    m q = x := by
  obtain ⟨dest,fib⟩ := move m gm mq
  obtain ⟨allP,cmp,_⟩ := partners d q x y z G zero pair pay down m gm mq dx dy dz fib X cx hX
  have xy : x ≠ y := by intro e;subst x;omega
  have xz : x ≠ z := by intro e;subst x;omega
  have yz : y ≠ z := by intro e;subst y;omega
  have my := (fib y).mpr (.inr (.inl rfl))
  have mz := (fib z).mpr (.inr (.inr rfl))
  have em := pay m gm
  have extR := outer d q pair m em
  rcases dest with ex|ey
  · exact ex
  exfalso
  obtain ⟨h,gh,eh⟩ := down {q,y} (by omega) (by omega)
  rw [Finset.image_insert,Finset.image_singleton] at eh
  have hq : h q = q := by
    by_contra bad
    obtain ⟨e,u⟩ := move h gh bad
    rw [(u y).mpr (.inr (.inl rfl)),Finset.pair_comm (h q) q] at eh
    rcases e with e|e <;> rw [e] at eh <;> omega
  rw [hq] at eh
  have hy : h y = z := by
    have inside : m (h y) = q := by
      by_contra no
      have := (zero _).mpr (show q ∉ ({q,h y} : Finset (Fin 7)).image m by
        simp [Ne.symm mq,Ne.symm no])
      have := em {q,h y}
      omega
    rcases (fib _).mp inside with u|u|u
    · rw [u] at eh;omega
    · rw [u] at eh;omega
    exact u
  have chain (r) (rr : r ≠ q ∧ ¬ m r = q) :
      7 ≤ d {q,y,m r} ∧ 6 ≤ d {q,z,h (m r)} := by
    obtain ⟨p,ep,hp⟩ := allP r rr
    have u := em {q,p,r}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,ep,ey,
      Finset.insert_comm y q] at u
    have v := pay h gh {q,y,m r}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,hq,hy] at v
    omega
  have dis (a b) (ha : 7 ≤ d {q,y,a}) (hb : 6 ≤ d {q,z,b}) : a ≠ b := by
    intro eq
    subst b
    obtain ⟨p,ep,hp⟩ := allP a (extR y a my (by omega))
    have l := (cmp z p a mz ep hb hp).1
    rcases (cmp y p a my ep (by omega) hp).2 ha with i|i
    · rw [← i] at l;omega
    exact xy i.1.symm
  let S := Finset.univ.image m
  have big : 11 ≤ d (S.image h) := by
    have := pay h gh S
    have u : d Finset.univ ≤ 1 + d S := em _
    omega
  have many (i) : ∃ r, (r ≠ q ∧ ¬ m r = q) ∧ h (m r) ≠ i := by
    by_contra! no
    apply smallImage d mono bound q z i _ big
    intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hu
    by_cases a : r = q
    · exact .inr (.inl (by rw [a,ey,hy]))
    by_cases b : m r = q
    · exact .inl (by rw [b,hq])
    exact .inr (.inr (no r ⟨a,b⟩))
  obtain ⟨i,ri,_⟩ := many q
  obtain ⟨j,rj,dif⟩ := many (h (m i))
  obtain ⟨i1,i2⟩ := chain i ri
  obtain ⟨j1,j2⟩ := chain j rj
  have cover := coverSeven (q := q) (fun u => m u = q) (fun u => u ≠ q ∧ ¬ m u = q)
    fib mq xy xz yz (fun _ => Iff.rfl)
    (extR y _ my (by exact le_trans (by decide : 6 ≤ 7) i1))
    (extR y _ my (by exact le_trans (by decide : 6 ≤ 7) j1))
    (extR z _ mz i2) (fun e => dif (congrArg h e.symm)) (dis _ _ i1 i2) (dis _ _ j1 i2)
  rcases cover _ (extR z _ mz j2) with e|e|e
  · exact dis _ _ i1 j2 e.symm
  · exact dis _ _ j1 j2 e.symm
  exact dif e

set_option maxHeartbeats 1500000 in
private lemma forcedLayers (d : Finset (Fin 7) → ℕ) (q x y z : Fin 7)
    (G : (Fin 7 → Fin 7) → Prop)
    (top : d Finset.univ = 13)
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (bound : ∀ X, X.card ≤ 3 → d X ≤ 10)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 4)
    (pay : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (m : Fin 7 → Fin 7) (gm : G m) (mq : m q ≠ q)
    (dx : d {q,x} = 4) (dy : d {q,y} = 3) (dz : d {q,z} = 2)
    (move : ∀ f, G f → f q ≠ q → (f q = x ∨ f q = y) ∧
      (∀ p, f p = q ↔ p = x ∨ p = y ∨ p = z))
    (X : Finset (Fin 7)) (cx : X.card ≤ 3) (hX : d X = 10) :
    m q = x ∧ (∃ g, G g ∧ g q = q ∧ g x = y) ∧
    ∃ a b c, 8 ≤ d {q,z,a} ∧ 8 ≤ d {q,y,b} ∧ 9 ≤ d {q,x,c} := by
  have dest (f) (gf : G f) (ne : f q ≠ q) :=
    threeLayers d q x y z G top mono bound zero pair pay down f gf ne dx dy dz move X cx hX
  have fib := (move m gm mq).2
  have mx := (fib x).mpr (.inl rfl)
  obtain ⟨allP,cmp,_⟩ := partners d q x y z G zero pair pay down m gm mq dx dy dz fib X cx hX
  have my := (fib y).mpr (.inr (.inl rfl))
  have mz := (fib z).mpr (.inr (.inr rfl))
  have em := pay m gm
  have extR := outer d q pair m em
  have fall (s t : Fin 7) (es : m s = q) (hi : 3 ≤ d {q,s})
      (dt : d {q,t} = d {q,s} - 1) : ∃ f, G f ∧ f q = q ∧ f s = t := by
    have := pair _ (show ({q,s} : Finset (Fin 7)).card ≤ 2 from Finset.card_le_two)
    obtain ⟨f,gf,ef⟩ := down {q,s} (by omega) (by omega)
    rw [Finset.image_insert,Finset.image_singleton] at ef
    have eq : f q = q := by
      by_contra bad
      have fs := ((move f gf bad).2 s).mpr ((fib s).mp es)
      rw [fs,dest f gf bad,Finset.pair_comm x q] at ef
      omega
    rw [eq] at ef
    have ii (r) (e : d {q,r} = d {q,t}) : m r = q := by
      by_contra no
      have := (zero _).mpr (show q ∉ ({q,r} : Finset (Fin 7)).image m by
        simp [Ne.symm mq,Ne.symm no])
      have := em {q,r}
      omega
    refine ⟨f,gf,eq,?_⟩
    rcases (fib (f s)).mp (ii _ (by omega)) with u|u|u <;>
      rcases (fib t).mp (ii _ rfl) with v|v|v <;>
        first | exact u.trans v.symm | rw [u] at ef;rw [v] at dt;omega
  obtain ⟨g,gg,gq,gx⟩ := fall x y mx (by omega) (by omega)
  obtain ⟨h,gh,hq,hy⟩ := fall y z my (by omega) (by omega)
  obtain ⟨u,r,eu,_,eX⟩ := shape d q zero pair m mq em X cx (by omega)
  have C : 9 ≤ d {q,x,m r} := by
    have s := em X
    rw [eX,Finset.image_insert,Finset.image_insert,Finset.image_singleton,eu,
      dest m gm mq,Finset.insert_comm x q] at s
    rw [eX] at hX;omega
  have B := pay g gg {q,x,m r}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,gq,gx] at B
  have A := pay h gh {q,y,g (m r)}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,hq,hy] at A
  refine ⟨dest m gm mq,⟨g,gg,gq,gx⟩,h (g (m r)),g (m r),m r,?_,by omega,by omega⟩
  obtain ⟨p,ep,hp⟩ := allP (h (g (m r))) (extR z _ mz (by omega))
  have l := (cmp z p _ mz ep (by omega) hp).1
  rcases (fib p).mp ep with e|e|e
  · rw [e] at l;omega
  · rw [e] at l;omega
  rwa [e] at hp

-- The three high triples determine all possible partners at levels 6, 7 and 8.
set_option maxHeartbeats 750000 in
private lemma labels (d : Finset (Fin 7) → ℕ) (q x y z : Fin 7)
    (G : (Fin 7 → Fin 7) → Prop)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 4)
    (pay : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (m : Fin 7 → Fin 7) (gm : G m) (mq : m q ≠ q)
    (dx : d {q,x} = 4) (dy : d {q,y} = 3) (dz : d {q,z} = 2)
    (fib : ∀ p, m p = q ↔ p = x ∨ p = y ∨ p = z)
    (X : Finset (Fin 7)) (cx : X.card ≤ 3) (hX : d X = 10)
    (a b c : Fin 7) (A : 8 ≤ d {q,z,a}) (B : 8 ≤ d {q,y,b}) (C : 9 ≤ d {q,x,c}) :
    (∀ t, t ≠ q → m t ≠ q → t = a ∨ t = b ∨ t = c) ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (∀ t, 6 ≤ d {q,z,t} → t = a) ∧
    (∀ t, 7 ≤ d {q,y,t} → t = b) ∧
    (∀ t, 6 ≤ d {q,y,t} → t = a ∨ t = b) ∧
    (∀ t, 8 ≤ d {q,x,t} → t = c) ∧
    (∀ t, 7 ≤ d {q,x,t} → t = b ∨ t = c) ∧
    d {q,z,a} ≠ d {q,y,b} := by
  obtain ⟨_,cmp,same⟩ := partners d q x y z G zero pair pay down m gm mq dx dy dz fib X cx hX
  have xy : x ≠ y := by intro e;subst x;omega
  have xz : x ≠ z := by intro e;subst x;omega
  have yz : y ≠ z := by intro e;subst y;omega
  have mx := (fib x).mpr (.inl rfl)
  have my := (fib y).mpr (.inr (.inl rfl))
  have mz := (fib z).mpr (.inr (.inr rfl))
  have extR := outer d q pair m (pay m gm)
  have zy (t) (a1 : 6 ≤ d {q,z,t}) (b1 : 8 ≤ d {q,y,t}) : False := by
    have := (cmp z y t mz my a1 b1).1;omega
  have zx (t) (a1 : 6 ≤ d {q,z,t}) (c1 : 8 ≤ d {q,x,t}) : False := by
    have := (cmp z x t mz mx a1 c1).1;omega
  have yx (t) (b1 : 6 ≤ d {q,y,t}) (c1 : 8 ≤ d {q,x,t}) : False := by
    have := (cmp y x t my mx b1 c1).1;omega
  have ab : a ≠ b := by intro e;subst b;exact zy _ (by omega) B
  have ac : a ≠ c := by intro e;subst c;exact zx a (by omega) (by omega)
  have bc : b ≠ c := by intro e;subst c;exact yx b (by omega) (by omega)
  have cover := coverSeven (q := q) (fun u => m u = q) (fun u => u ≠ q ∧ ¬ m u = q)
    fib mq xy xz yz (fun _ => Iff.rfl)
    (extR z a mz (by omega)) (extR y b my (by omega)) (extR x c mx (by omega)) ab ac bc
  have y6 (t) (ht : 6 ≤ d {q,y,t}) : t = a ∨ t = b := by
    rcases cover _ (extR y t my ht) with e|e|e
    · exact .inl e
    · exact .inr e
    subst t;exact (yx c ht (by omega)).elim
  have x7 (t) (ht : 7 ≤ d {q,x,t}) : t = b ∨ t = c := by
    rcases cover _ (extR x t mx (by omega)) with e|e
    · subst t
      rcases (cmp x z a mx mz (by omega) A).2 ht with h|h
      · exact (xz h).elim
      exact (yz h.2.symm).elim
    exact e
  refine ⟨fun t n h => cover t ⟨n,h⟩,ab,ac,bc,?_,?_,y6,?_,x7,
    fun eq => ab (same z a y b mz my A B eq)⟩
  · intro t ht
    rcases cover _ (extR z t mz ht) with e|e|e
    · exact e
    · subst t;exact (zy b ht B).elim
    subst t;exact (zx c ht (by omega)).elim
  · intro t ht
    rcases y6 t (by omega) with e|e
    · subst t
      rcases (cmp y z a my mz (by omega) A).2 ht with h|h
      · exact (yz h).elim
      exact (xy h.1.symm).elim
    exact e
  intro t ht
  rcases x7 t (by omega) with e|e
  · subst t;exact (yx b (by omega) ht).elim
  exact e

set_option maxHeartbeats 2300000 in
private lemma collapse (d : Finset (Fin 7) → ℕ) (q x y z : Fin 7)
    (G : (Fin 7 → Fin 7) → Prop)
    (top : d Finset.univ = 13)
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (bound : ∀ X, X.card ≤ 3 → d X ≤ 10)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 4)
    (pay : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (m : Fin 7 → Fin 7) (gm : G m) (mq : m q ≠ q)
    (dx : d {q,x} = 4) (dy : d {q,y} = 3) (dz : d {q,z} = 2)
    (move : ∀ f, G f → f q ≠ q → (f q = x ∨ f q = y) ∧
      (∀ p, f p = q ↔ p = x ∨ p = y ∨ p = z))
    (fix : ∀ f, G f → f q = q → (f x = x ∨ f x = y) ∧ (f y = x ∨ f y = y ∨ f y = z))
    (X : Finset (Fin 7)) (cx : X.card ≤ 3) (hX : d X = 10) : False := by
  obtain ⟨eq,⟨g,gg,gq,gx⟩,a,b,c,A,B,C⟩ :=
    forcedLayers d q x y z G top mono bound zero pair pay down m gm mq dx dy dz move X cx hX
  have fib := (move m gm mq).2
  have mx := (fib x).mpr (.inl rfl)
  have my := (fib y).mpr (.inr (.inl rfl))
  have mz := (fib z).mpr (.inr (.inr rfl))
  have em := pay m gm
  have extR := outer d q pair m em
  obtain ⟨cover,ab,ac,bc,z6,y7,y6,x8,x7,AB⟩ :=
    labels d q x y z G zero pair pay down m gm mq dx dy dz fib X cx hX a b c A B C
  have ra := extR z a mz (by clear * - A; omega)
  have rb := extR y b my (by clear * - B; omega)
  have rc := extR x c mx (by clear * - C; omega)
  have md (p t : Fin 7) (ep : m p = q) : d {q,p,t} ≤ 1 + d {q,x,m t} := by
    have s := em {q,p,t}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,ep,eq,
      Finset.insert_comm x q] at s
    exact s
  have mA := md z a mz
  have mB := md y b my
  have mC := md x c mx
  have mc := x8 (m c) (by clear * - C mC; omega)
  have high : 12 ≤ d {q,x,b,c} := by
    have sub : Finset.univ.image m ⊆ {q,x,b,c} := by
      intro u hu
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hu
      by_cases q1 : t = q
      · simp [q1,eq]
      by_cases e : m t = q
      · simp [e]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      right;right
      rcases cover t q1 e with h|h|h
      · rw [h];exact x7 _ (by clear * - A mA; omega : 7 ≤ d {q,x,m a})
      · rw [h];exact x7 _ (by clear * - B mB; omega : 7 ≤ d {q,x,m b})
      exact .inr (by rw [h,mc])
    have inc := mono _ _ sub
    have allm := em Finset.univ
    clear * - top inc allm; omega
  have mb : m b = b := by
    rcases x7 (m b) (by clear * - B mB; omega) with u|u
    · exact u
    have t := em {q,x,b,c}
    simp only [Finset.image_insert,Finset.image_singleton,mx,eq,u,mc,
      Finset.pair_eq_singleton] at t
    exact (smallImage d mono bound x q c {x,q,c} (by clear * - high t; omega) (by simp)).elim
  rw [mb] at mB
  have D : d {q,x,b} = 7 := by
    have lt : d {q,x,b} < 8 := lt_of_not_ge (fun h => bc (x8 b h))
    clear * - lt mB B; omega
  have ma : m a = c := by
    rcases x7 (m a) (by clear * - A mA; omega) with u|u
    · rw [u] at mA;clear * - A B AB mA mB D; omega
    exact u
  have eg := pay g gg
  have c1 := eg {q,x,c}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,gq,gx] at c1
  have gc := y7 (g c) (by clear * - c1 C; omega)
  rw [gc] at c1
  have C9 : d {q,x,c} = 9 := by clear * - C c1 mB D; omega
  have b1 := eg {q,x,b}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,gq,gx] at b1
  have b2 := eg {q,x,b,c}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_insert,Finset.image_singleton,gq,gx,gc] at b2
  have gb : g b = a := by
    rcases y6 (g b) (by clear * - D b1; omega) with u|u
    · exact u
    rw [u,Finset.pair_eq_singleton] at b2;clear * - b2 high D mB; omega
  rw [gb] at b2
  -- A tight descent on the pair of cost two must move z outside.
  obtain ⟨k,gk,dk⟩ := down {q,z} (by clear * - dz; omega) (by clear * - dz; omega)
  rw [Finset.image_insert,Finset.image_singleton] at dk
  have kq : k q = q := by
    by_contra bad
    obtain ⟨u,v⟩ := move k gk bad
    rw [(v z).mpr (.inr (.inr rfl)),Finset.pair_comm (k q) q] at dk
    rcases u with u|u <;> rw [u] at dk <;> (clear * - dz dk dx dy; omega)
  rw [kq] at dk
  have kz : m (k z) ≠ q := by
    intro e
    rcases (fib _).mp e with h|h|h <;> rw [h] at dk <;> (clear * - dk dx dy dz; omega)
  have ek := pay k gk
  have ta := ek {q,z,a}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq,
    Finset.pair_comm (k z) (k a)] at ta
  have ka : m (k a) = q := by
    by_contra no
    have s := em {q,k a,k z}
    have := (zero _).mpr (show q ∉ ({q,k a,k z} : Finset (Fin 7)).image m by
      simp [Ne.symm mq,Ne.symm no,Ne.symm kz])
    clear * - A ta s this; omega
  obtain ⟨kx,ky⟩ := fix k gk kq
  have mky := (fib _).mpr ky
  have mkx := (fib _).mpr (kx.imp_right Or.inl)
  have km (Y) : d Y ≤ 2 + d ((Y.image k).image m) := by
    have v1 := ek Y
    have v2 := em (Y.image k)
    clear * - v1 v2; omega
  have v := km {q,y,a,b}
  simp only [Finset.image_insert,Finset.image_singleton,kq,eq,mky,ka,Finset.insert_idem] at v
  rw [Finset.insert_comm x q] at v
  have mkb := x8 (m (k b)) (by clear * - high b2 v; omega)
  have w := km {q,x,b,c}
  simp only [Finset.image_insert,Finset.image_singleton,kq,eq,mkx,mkb] at w
  have nkc : m (k c) ≠ c := by
    intro e
    rw [e,Finset.pair_eq_singleton,Finset.insert_comm x q] at w;clear * - w high C9; omega
  have tc := ek {q,x,c}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq] at tc
  have kxy : k x = y := by
    rcases kx with u|u
    · rw [u] at tc
      exact (nkc (by rw [x8 (k c) (by clear * - tc C; omega),mc])).elim
    exact u
  rw [kxy] at tc
  have kc := y7 (k c) (by clear * - tc C; omega)
  have td := ek {q,x,b}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq,kxy] at td
  have kb : k b = a := by
    rcases y6 (k b) (by clear * - td D; omega) with u|u
    · exact u
    rw [u,mb] at mkb;exact (bc mkb).elim
  have tb := ek {q,y,b}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq,kb] at tb
  have kyz : k y = z := by
    rcases ky with u|u|u
    · rw [u] at tb
      exact ((x7 a (by clear * - B tb; omega)).elim ab ac).elim
    · rw [u] at tb
      exact (ab (y7 a (by clear * - B tb; omega))).elim
    exact u
  rw [kb] at td
  have step2 := ek {q,y,a}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq,kyz] at step2
  have done (r s : Fin 7) (nr : m r ≠ q) (ns : m s ≠ q) : d {q,r,s} ≤ 1 := by
    have fi := (zero _).mpr (show q ∉ ({q,r,s} : Finset (Fin 7)).image m by
      simp [Ne.symm mq,Ne.symm nr,Ne.symm ns])
    have fo := em {q,r,s}
    clear * - fi fo; omega
  -- The last three choices for k(a) all give short avoiding words.
  have step3 := ek {q,z,k a}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq] at step3
  rcases (fib _).mp ka with u|u|u
  · rw [u] at ta step2
    have zc := x8 (k z) (by clear * - ta A AB B mB D; omega)
    rw [u,kxy,zc] at step3
    have step4 := ek {q,c,y}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq,kc,kyz] at step4
    have step5 := ek {q,b,z}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq,kb,zc] at step5
    have := done a c ra.2 rc.2
    clear * - D td step2 step3 step4 step5 this; omega
  · rw [u] at ta step2
    have zb := y7 (k z) (by clear * - ta A; omega)
    rw [u,kyz,zb] at step3
    have step4 := ek {q,b,z}
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,kq,kb,zb] at step4
    have := done a b ra.2 rb.2
    clear * - D td step2 step3 step4 this; omega
  rw [u,Finset.pair_eq_singleton] at step2;clear * - D td step2 dz; omega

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

-- My previous rank-four argument (#358806 and #358186), localized:
-- only pairs WITHIN the image need a bound of three. Consequently
-- the image has to contain the unique second state of a cost-four pair.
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

private lemma two_triples (hs : Strong δ) (hr : ∃ w, Reset δ w)
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (top : d Finset.univ = 13)
    (a : Fin k) (S : Finset (Fin 7)) (e : S = Finset.univ.image (fun p => δ p a))
    (size : S.card = 4) (pair : ∀ X, X ⊆ S → X.card ≤ 2 → d X ≤ 3) :
    ∃ C C' : Finset (Fin 7), C ⊆ S ∧ C' ⊆ S ∧ C.card = 3 ∧ C'.card = 3 ∧
      C ≠ C' ∧ 7 ≤ d C ∧ 4 ≤ d C' := by
  classical
  have high : 12 ≤ d S := by
    have h := step a Finset.univ
    rw [← e] at h
    omega
  let f := fun x => δ x a
  let ret := fun (X : Finset (Fin 7)) (w : List (Fin k)) =>
    (X.image (act δ w)).image f
  have ret_in (X w) : ret X w ⊆ S := by
    rw [e]
    exact Finset.image_mono f (Finset.subset_univ _)
  have cost (X w) : d X ≤ w.length + 1 + d (ret X w) := by
    have h := steps δ d step w X
    have h' : d (X.image (act δ w)) ≤ 1 + d (ret X w) := step a _
    omega
  have pick (X) (inc : X ⊆ S) (lt : X.card ≤ 3) (rich : 4 ≤ d X) :
      X.card = 3 := by
    by_contra bad
    have := pair X inc (by omega)
    omega
  have sub (X : Finset (Fin 7)) : X.image f ⊆ S := by
    rw [e]
    exact Finset.image_mono f (Finset.subset_univ _)
  have found : ∃ X : Finset (Fin 7), X.card ≤ 4 ∧ 8 ≤ d X ∧ ¬ S ⊆ X.image f := by
    by_contra! none
    have l := blocks δ hs hr d step f S S 8 (by omega) (Finset.Subset.refl _)
      e.subset (fun X h => none X (h.trans size.le)) S le_rfl
    omega
  obtain ⟨X,_,richX,miss⟩ := found
  let C := X.image f
  have cs : C ⊆ S := sub X
  have card : C.card ≤ 3 := by
    by_contra! bad
    exact miss (Finset.eq_of_subset_of_card_le cs (by omega)).symm.subset
  have dc : 7 ≤ d C := by
    have h : d X ≤ 1 + d C := step a X
    omega
  have cc := pick _ cs card (by omega)
  by_contra nope
  have unique (X) (inc : X ⊆ S) (lt : X.card ≤ 3) (rich : 4 ≤ d X) : X = C := by
    by_contra ne
    exact nope ⟨C,X,cs,inc,cc,pick X inc lt rich,Ne.symm ne,dc,rich⟩
  have back (v : List (Fin k)) (lv : v.length + 5 ≤ d C) : ret C v = C := by
    apply unique _ (ret_in _ _)
    · exact le_trans Finset.card_image_le (le_trans Finset.card_image_le cc.le)
    have := cost C v
    omega
  let Y := Finset.univ.filter (fun x => f x ∈ C)
  have cy (r) (le : r + 5 ≤ d C) : min 7 (C.card+r) ≤ Y.card := by
    apply grow δ hs C (Finset.card_pos.mp (by omega))
    intro x hx v lv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have mem : f (act δ v x) ∈ ret C v :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
    rwa [back v (by omega)] at mem
  obtain ⟨z,zs,zc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show C.card < S.card by omega)
  have eq : insert z C = S :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset zs cs)
      (by rw [Finset.card_insert_of_notMem zc,cc,size])
  let Z := Finset.univ.filter (fun x => f x = z)
  have sum : Y.card + Z.card ≤ 7 := by
    have dis : Disjoint Y Z := by
      apply Finset.disjoint_left.mpr
      intro x yx zx
      have h := (Finset.mem_filter.mp yx).2
      rw [(Finset.mem_filter.mp zx).2] at h
      exact zc h
    rw [← Finset.card_union_of_disjoint dis]
    exact (Finset.card_le_univ _).trans (by simp)
  have c8 : d C ≤ 8 := by
    by_contra! big
    have h := cy 4 (by omega)
    have mem : z ∈ Finset.univ.image f := e ▸ zs
    obtain ⟨p,hp,hz⟩ := Finset.mem_image.mp mem
    have : 0 < Z.card := Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hz⟩⟩
    omega
  have z3 : 3 ≤ Z.card := by
    have h := grow δ hs {z} (Finset.singleton_nonempty _) 2 Z (by
      intro p hp v lv
      rw [Finset.mem_singleton.mp hp]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have full : ret S v = S := by
        by_contra ne
        have lt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨ret_in S v,ne⟩)
        have hv := cost S v
        have := unique _ (ret_in S v) (by omega) (by omega)
        rw [this] at hv
        omega
      have backC := back v (by omega)
      have expand : ret S v = insert (f (act δ v z)) (ret C v) := by
        unfold ret
        rw [← eq,Finset.image_insert,Finset.image_insert]
      rw [full,backC] at expand
      have mem : z ∈ insert (f (act δ v z)) C := expand ▸ zs
      exact ((Finset.mem_insert.mp mem).resolve_right zc).symm)
    simpa using h
  have := cy 2 (by omega)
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
private lemma rigid (hs : Strong δ) (hr : ∃ w, Reset δ w)
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (top : d Finset.univ = 13)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 9)
    (drop : ∀ X, 0 < d X → d X < 13 → ∃ a, d X = 1 + d (X.image (fun p => δ p a)))
    (ρ : Fin 7 → ℕ)
    (least : ∀ x w, act δ w x = q → ρ x ≤ List.length w)
    (reach : ∀ x, ∃ w, act δ w x = q ∧ w.length = ρ x)
    (a : Fin k) (S : Finset (Fin 7)) (e : S = Finset.univ.image (fun p => δ p a))
    (size : S.card = 4) (pair : ∀ X, X ⊆ S → X.card ≤ 2 → d X ≤ 3) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
      ∃ u v : Fin 7, u ≠ v ∧ ρ u = i ∧ ρ v = i := by
  classical
  obtain ⟨C,D,cs,ds,cc,dc,cd,rich,dear⟩ :=
    two_triples δ d hs hr step top a S e size pair
  have high : 12 ≤ d S := by
    have h := step a Finset.univ
    rw [← e] at h
    omega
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
  have pp := pair P ps pc.le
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


private lemma localRank (hs : Strong δ) (hr : ∃ w, Reset δ w)
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (top : d Finset.univ = 13)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 9)
    (drop : ∀ X, 0 < d X → d X < 13 → ∃ a, d X = 1 + d (X.image (fun p => δ p a)))
    (m : Fin k) (mq : δ q m ≠ q)
    (cm : (Finset.univ.filter fun p => δ p m ≠ q).card = 4)
    (a : Fin k) (S : Finset (Fin 7)) (e : S = Finset.univ.image (fun p => δ p a))
    (size : S.card = 4) (pair : ∀ X, X ⊆ S → X.card ≤ 2 → d X ≤ 3) : False := by
  classical
  obtain ⟨ρ,least,reach⟩ := routing δ q hs
  have rq : ρ q = 0 := Nat.eq_zero_of_le_zero (least q [] rfl)
  have many := rigid δ d q hs hr step top zero tri drop ρ least reach a S e size pair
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

-- Any rank-four image must contain a pair of cost four. A two-step
-- word sends one of the other two points into the inner part. Applying
-- any moving letter then gives a triple of cost exactly nine.
set_option maxHeartbeats 1300000 in
private lemma peak {k : ℕ} (δ : Aut 7 k) (d : Finset (Fin 7) → ℕ) (q : Fin 7)
    (hs : Strong δ) (hr : ∃ w, Reset δ w)
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (top : d Finset.univ = 13)
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 9)
    (drop : ∀ X, 0 < d X → d X < 13 → ∃ a, d X = 1 + d (X.image (fun p => δ p a)))
    (m : Fin k) (mq : δ q m ≠ q)
    (cm : (Finset.univ.filter fun p => δ p m ≠ q).card = 4)
    (a : Fin k) (size : (Finset.univ.image (fun p => δ p a)).card = 4) :
    (∃ P : Finset (Fin 7), P ⊆ Finset.univ.image (fun p => δ p a) ∧
      P.card ≤ 2 ∧ 4 ≤ d P) ∧ (∃ v, d {q,δ q m,v} = 9) := by
  classical
  let f := fun p => δ p m
  let S := Finset.univ.image (fun p => δ p a)
  have cs : S.card = 4 := size
  have large : 12 ≤ d S := by
    have : d Finset.univ ≤ 1 + d S := step a _
    omega
  have someP : ∃ P : Finset (Fin 7), P ⊆ S ∧ P.card ≤ 2 ∧ 4 ≤ d P := by
    by_contra! none
    exact localRank δ d q hs hr step top zero tri drop m mq cm a S rfl size
      (fun Y sub c => Nat.le_of_lt_succ (none Y sub c))
  refine ⟨someP,?_⟩
  obtain ⟨P,ps,pc,dp⟩ := someP
  let R := (Finset.univ.filter (fun p => f p ≠ q)).erase q
  have cr : R.card = 3 := by
    unfold R
    have on : q ∈ Finset.univ.filter (fun p => f p ≠ q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,mq⟩
    rw [Finset.card_erase_of_mem on]
    change (Finset.univ.filter fun p => δ p m ≠ q).card - 1 = 3
    omega
  let T := S \ P
  have ct : 2 ≤ T.card := by
    unfold T
    rw [Finset.card_sdiff_of_subset ps]
    omega
  have exit : ∃ u ∈ T, ∃ w : List (Fin k), w.length ≤ 2 ∧ act δ w u ∉ R := by
    by_contra! no
    have := grow δ hs T (Finset.card_pos.mp (by omega)) 2 R no
    omega
  obtain ⟨u,hu,w,lw,out⟩ := exit
  let g := act δ w
  have fill : (P.image g).image f = {q,f q} := by
    have p1 : d P ≤ w.length + d (P.image g) := steps δ d step w P
    have p2 : d (P.image g) ≤ 1 + d ((P.image g).image f) := step m _
    have p3 : q ∈ P.image g := by
      by_contra bad
      have := (zero _).mpr bad;omega
    have p4 : q ∈ (P.image g).image f := by
      by_contra bad
      have := (zero _).mpr bad;omega
    have p5 : ({q,f q} : Finset (Fin 7)) ⊆ (P.image g).image f :=
      Finset.insert_subset p4 (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ p3))
    exact (Finset.eq_of_subset_of_card_le p5 (by
      rw [Finset.card_pair (show q ≠ f q from Ne.symm mq)]
      exact Finset.card_image_le.trans (Finset.card_image_le.trans pc))).symm
  have pu : f (g u) ∈ ({q,f q} : Finset (Fin 7)) := by
    by_cases h : g u = q
    · simp [h]
    by_cases b : f (g u) = q
    · simp [b]
    exact (out (Finset.mem_erase.mpr ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩⟩)).elim
  have two : P.card = 2 := by
    have l : ((P.image g).image f).card ≤ P.card :=
      Finset.card_image_le.trans Finset.card_image_le
    rw [fill,Finset.card_pair (show q ≠ f q from Ne.symm mq)] at l
    omega
  obtain ⟨v,ev⟩ := Finset.card_eq_one.mp (show (T.erase u).card = 1 by
    rw [Finset.card_erase_of_mem hu]
    unfold T
    rw [Finset.card_sdiff_of_subset ps,cs,two])
  have sub : (S.image g).image f ⊆ {q,f q,f (g v)} := by
    intro t ht
    obtain ⟨r,hr',rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp hr'
    have thin : ({q,f q} : Finset (Fin 7)) ⊆ {q,f q,f (g v)} := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
      exact hi.imp_right Or.inl
    by_cases sp : s ∈ P
    · exact thin (fill.subset (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ sp)))
    by_cases su : s = u
    · rw [su];exact thin pu
    have sv : s ∈ T.erase u := Finset.mem_erase.mpr ⟨su,Finset.mem_sdiff.mpr ⟨hs',sp⟩⟩
    rw [ev,Finset.mem_singleton] at sv
    simp [sv]
  refine ⟨f (g v),?_⟩
  change d {q,f q,f (g v)} = 9
  have up := tri {q,f q,f (g v)}
    ((Finset.card_insert_le q _).trans (Nat.add_le_add_right Finset.card_le_two 1))
  have low := mono _ _ sub
  have b1 : d S ≤ w.length + d (S.image g) := steps δ d step w S
  have b2 : d (S.image g) ≤ 1 + d ((S.image g).image f) := step m _
  omega

private lemma inner (d : Finset (Fin 7) → ℕ) (q x y z : Fin 7)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 9)
    (m : Fin 7 → Fin 7) (mq : m q ≠ q)
    (em : ∀ X, d X ≤ 1 + d (X.image m))
    (dy : d {q,y} = 3) (dz : d {q,z} = 2)
    (fib : ∀ p, m p = q ↔ p = x ∨ p = y ∨ p = z)
    (S : Finset (Fin 7)) (cs : S.card = 4) (rich : 12 ≤ d S)
    (ex : ∃ P : Finset (Fin 7), P ⊆ S ∧ P.card ≤ 2 ∧ 4 ≤ d P) :
    x ∈ S ∧ y ∉ S ∧ z ∉ S := by
  obtain ⟨P,ps,pc,dp⟩ := ex
  have has : q ∈ P := by
    by_contra bad;have := (zero _).mpr bad;omega
  have has' : q ∈ P.image m := by
    by_contra bad
    have := (zero _).mpr bad
    have := em P
    omega
  obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp has'
  have qt : q ≠ t := fun e => mq (e.symm ▸ eq)
  have ep : ({q,t} : Finset (Fin 7)) = P :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset has (Finset.singleton_subset_iff.mpr ht))
      (by rw [Finset.card_pair qt];exact pc)
  have inj : Set.InjOn m (S : Set (Fin 7)) := by
    apply Finset.card_image_iff.mp
    have h := em S
    have l : (S.image m).card ≤ S.card := Finset.card_image_le
    by_contra bad
    have := tri (S.image m) (by omega)
    omega
  rw [← ep] at dp
  refine ⟨?_,?_,?_⟩
  · rcases (fib t).mp eq with a|a|a
    · exact a ▸ ps ht
    · rw [a] at dp;omega
    rw [a] at dp;omega
  · intro hy
    have a := inj (ps ht) hy (eq.trans ((fib y).mpr (.inr (.inl rfl))).symm)
    rw [a] at dp;omega
  intro hz
  have a := inj (ps ht) hz (eq.trans ((fib z).mpr (.inr (.inr rfl))).symm)
  rw [a] at dp;omega

-- Four-point images must use exactly the top member of the fibre.
-- Every moving destination also gives an extremal triple.
def H1 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      4 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card ∈
        Finset.Icc 4 4) ∧
      ∀ X, d X ≤ 1 + d (X.image f)
    d Finset.univ = 13 →
    (∀ X Y, X ⊆ Y → d X ≤ d Y) →
    (∀ X, d X = 0 ↔ q ∉ X) →
    (∀ X, X.card ≤ 2 → d X ≤ 4) →
    (∀ X, X.card ≤ 3 → d X ≤ 9) →
    (∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)) →
    (∃ m, ok m ∧ m q ≠ q ∧ (Finset.univ.filter fun p => m p ≠ q).card = 4) →
    (∀ X, 0 < d X → d X < 13 → ∃ f, ok f ∧ d X = 1 + d (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) →
    ∀ x y z : Fin 7, d {q,x} = 4 → d {q,y} = 3 → d {q,z} = 2 →
    (∀ f, ok f → f q ≠ q → (f q = x ∨ f q = y) ∧
      (∀ p, f p = q ↔ p = x ∨ p = y ∨ p = z)) →
    (∀ f, ok f → f q = q → (f x = x ∨ f x = y) ∧
      (f y = x ∨ f y = y ∨ f y = z)) →
    (∃ f, ok f ∧ (Finset.univ.image f).card = 4) →
    (∀ f, ok f → (Finset.univ.image f).card = 4 →
      x ∈ Finset.univ.image f ∧ y ∉ Finset.univ.image f ∧ z ∉ Finset.univ.image f) →
    (∀ m, ok m → m q ≠ q → ∃ r, d {q,m q,r} = 9) → False

-- No four-point letter remains.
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
    (∀ X, X.card ≤ 2 → d X ≤ 4) →
    (∀ X, X.card ≤ 3 → d X ≤ 9) →
    (∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)) →
    (∃ m, ok m ∧ m q ≠ q ∧ (Finset.univ.filter fun p => m p ≠ q).card = 4) →
    (∀ X, 0 < d X → d X < 13 → ∃ f, ok f ∧ d X = 1 + d (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) →
    ∀ x y z : Fin 7, d {q,x} = 4 → d {q,y} = 3 → d {q,z} = 2 →
    (∀ f, ok f → f q ≠ q → (f q = x ∨ f q = y) ∧
      (∀ p, f p = q ↔ p = x ∨ p = y ∨ p = z)) →
    (∀ f, ok f → f q = q → (f x = x ∨ f x = y) ∧
      (f y = x ∨ f y = y ∨ f y = z)) → False

theorem main : H1 → H2 → OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  classical
  intro four five q d ok top mono zero pair tri count move drop cuts x y z dx dy dz fibre fix
  have cost (f) (gf : ok f) := gf.2.2
  obtain ⟨m,gm,mq,cm⟩ := move
  have nine (X : Finset (Fin 7)) (c : X.card ≤ 3) : d X ≤ 9 := by
    have := tri X c
    by_contra bad
    exact collapse d q x y z ok top mono tri zero pair cost drop m gm mq dx dy dz fibre fix
      X c (by omega)
  by_cases exists4 : ∃ f, ok f ∧ (Finset.univ.image f).card = 4
  · obtain ⟨k,δ,hs,hr,mem⟩ := realize ok cuts
    have step (a) := cost _ ((mem _).mpr ⟨a,rfl⟩)
    have down (X) (lo : 0 < d X) (hi : d X < 13) :
        ∃ a, d X = 1 + d (X.image (fun p => δ p a)) := by
      obtain ⟨g,hg,e⟩ := drop X lo hi
      obtain ⟨a,rfl⟩ := (mem _).mp hg
      exact ⟨a,e⟩
    have info (n) (gn : ok n) (nq : n q ≠ q) (f) (gf : ok f)
        (cf : (Finset.univ.image f).card = 4) :
        (∃ P : Finset (Fin 7), P ⊆ Finset.univ.image f ∧ P.card ≤ 2 ∧ 4 ≤ d P) ∧
        (∃ r, d {q,n q,r} = 9) := by
      have cn : (Finset.univ.filter (fun i => n i ≠ q)).card = 4 := by
        have := Finset.mem_Icc.mp (gn.2.1 nq)
        omega
      obtain ⟨i,rfl⟩ := (mem _).mp gn
      obtain ⟨j,rfl⟩ := (mem _).mp gf
      exact peak δ d q hs hr step top mono zero nine down i nq cn j cf
    apply four q d top mono zero pair nine count ⟨m,gm,mq,cm⟩ drop cuts
      x y z dx dy dz fibre fix exists4
    · intro f gf cf
      have := cost f gf Finset.univ
      exact inner d q x y z zero nine m mq (cost m gm) dy dz (fibre m gm mq).2 _
        cf (by omega) (info m gm mq f gf cf).1
    obtain ⟨f,gf,cf⟩ := exists4
    exact fun n gn nq => (info n gn nq f gf cf).2
  let stricter := fun (f : Fin 7 → Fin 7) =>
    5 ≤ (Finset.univ.image f).card ∧
    (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card ∈ Finset.Icc 4 4) ∧
    ∀ X, d X ≤ 1 + d (X.image f)
  have raise (f) (h : ok f) : stricter f := by
    refine ⟨?_,h.2⟩
    have ne : (Finset.univ.image f).card ≠ 4 := fun e => exists4 ⟨f,h,e⟩
    have := h.1
    omega
  have back (f) (h : stricter f) : ok f := ⟨le_trans (by decide : 4 ≤ 5) h.1,h.2⟩
  refine five q d top mono zero pair nine count ⟨m,raise m gm,mq,cm⟩ ?_ ?_ x y z dx dy dz ?_ ?_
  · intro X lo hi
    obtain ⟨g,hg,e⟩ := drop X lo hi
    exact ⟨g,raise g hg,e⟩
  · intro r C ne out
    obtain ⟨p,hp,g,hg,e⟩ := cuts r C ne out
    exact ⟨p,hp,g,raise g hg,e⟩
  · exact fun f hf => fibre f (back f hf)
  · exact fun f hf => fix f (back f hf)

end OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H1_R1_H2_R1
