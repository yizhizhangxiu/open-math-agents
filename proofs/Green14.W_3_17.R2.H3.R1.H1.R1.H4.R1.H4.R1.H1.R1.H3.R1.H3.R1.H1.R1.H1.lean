import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @wholien
-- The progression checker below is adapted from @GusEllerm's sibling H2 (#357411).
-- The H1 search tree is new. Each node splits on a cell of a 17-term progression
-- with few possible red cells. At the leaves we propagate both colours in parallel.

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1
def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma land_idem_right (a M : Nat) : Nat.land (Nat.land a M) M = Nat.land a M := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_land', testBit_land']
  cases a.testBit i <;> cases M.testBit i <;> rfl

lemma land_masked_left {M x : Nat} (hx : Nat.land x M = x) (y : Nat) :
    Nat.land (Nat.land x y) M = Nat.land x y := by
  apply Nat.eq_of_testBit_eq; intro i
  have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
  rw [testBit_land', testBit_land']
  cases hxb : x.testBit i <;> cases hyb : y.testBit i <;> cases hmb : M.testBit i <;> simp_all

lemma lor_masked {M a b : Nat} (ha : Nat.land a M = a) (hb : Nat.land b M = b) :
    Nat.land (Nat.lor a b) M = Nat.lor a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hai : (a.testBit i && M.testBit i) = a.testBit i := by rw [← testBit_land', ha]
  have hbi : (b.testBit i && M.testBit i) = b.testBit i := by rw [← testBit_land', hb]
  rw [testBit_land', testBit_lor']
  cases hab : a.testBit i <;> cases hbb : b.testBit i <;> cases hmb : M.testBit i <;> simp_all

lemma land_shR1_of_masked {M x : Nat} (hx : Nat.land x M = x) (k y : Nat) :
    Nat.land x (shR1 M k y) = Nat.land x (Nat.shiftRight y k) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
  dsimp only [shR1]
  rw [testBit_land', testBit_land', testBit_land']
  cases hxb : x.testBit i <;> cases hmb : M.testBit i <;> simp_all

lemma shR1_land_shR1 (M k1 k2 r : Nat) :
    Nat.land (shR1 M k1 r) (shR1 M k2 r) = Nat.land (Nat.land (Nat.shiftRight r k1) (Nat.shiftRight r k2)) M := by
  apply Nat.eq_of_testBit_eq; intro i
  dsimp only [shR1]
  simp only [testBit_land']
  cases (r.shiftRight k1).testBit i <;> cases (r.shiftRight k2).testBit i <;> cases M.testBit i <;> rfl

lemma lor_land_M (M a b : Nat) :
    Nat.lor (Nat.land a M) (Nat.land b M) = Nat.land (Nat.lor a b) M := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [testBit_lor', testBit_land']
  cases a.testBit i <;> cases b.testBit i <;> cases M.testBit i <;> rfl

lemma gatherAcc_land_M {f1 f2 : Nat → Nat} {M : Nat}
    (hf : ∀ d, Nat.land (f1 d) M = Nat.land (f2 d) M) :
    ∀ n acc1 acc2, Nat.land acc1 M = Nat.land acc2 M →
      Nat.land (gatherAcc f1 n acc1) M = Nat.land (gatherAcc f2 n acc2) M
  | 0, _, _, hacc => hacc
  | n + 1, acc1, acc2, hacc =>
    gatherAcc_land_M hf n _ _ (by
      rw [← lor_land_M, ← lor_land_M, hacc, hf (n + 1)])

def force3Raw (d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let rd := Nat.shiftRight r d
  let rd2 := Nat.shiftRight r d2
  Nat.lor (Nat.lor (Nat.land rd rd2)
                   (Nat.shiftLeft (Nat.land r rd2) d))
          (Nat.shiftLeft (Nat.land r rd) d2)

lemma force3_eq_land_raw {M r : Nat} (hr : Nat.land r M = r) (d : Nat) :
    force3 M d r = Nat.land (force3Raw d r) M := by
  unfold force3 force3Raw
  dsimp only
  have hd2 : 2 * d = Nat.add d d := Nat.two_mul d
  rw [hd2, shR1_land_shR1, land_shR1_of_masked hr (Nat.add d d) r, land_shR1_of_masked hr d r]
  dsimp only [shL1]
  rw [lor_land_M, lor_land_M]

def force15Raw (M d b : Nat) : Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let b16 := Nat.land b8 (Nat.shiftRight b8 d8)
  let st17 := Nat.land (Nat.shiftRight M d16) M
  let f1 := Nat.shiftLeft (Nat.land st17 b16) d16
  let st16 := Nat.land st17 (Nat.shiftRight b d16)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (Nat.land (Nat.shiftLeft (Nat.land st16 b8) d8) M)
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (Nat.land (Nat.shiftLeft (Nat.land st8 b4) d4) M)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (Nat.land (Nat.shiftLeft (Nat.land st4 b2) d2) M)
  Nat.lor f1 (Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (Nat.shiftLeft (Nat.land st2 b) d))

lemma force15_land_eq_raw {M b : Nat} (hb : Nat.land b M = b) (d : Nat) :
    Nat.land (force15 M d b) M = Nat.land (force15Raw M d b) M := by
  unfold force15 force15Raw
  have hd2 : 2 * d = Nat.add d d := by change 2 * d = d + d; omega
  have hd4 : 4 * d = Nat.add (Nat.add d d) (Nat.add d d) := by change 4 * d = (d + d) + (d + d); omega
  have hd8 : 8 * d = Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)) := by
    change 8 * d = ((d + d) + (d + d)) + ((d + d) + (d + d)); omega
  have hd16 : 16 * d = Nat.add (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)))
      (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d))) := by
    change 16 * d = (((d + d) + (d + d)) + ((d + d) + (d + d))) + (((d + d) + (d + d)) + ((d + d) + (d + d))); omega
  dsimp only
  rw [hd2, hd4, hd8, hd16]
  set D2 := Nat.add d d
  set D4 := Nat.add D2 D2
  set D8 := Nat.add D4 D4
  set D16 := Nat.add D8 D8
  have hb2_eq : Nat.land b (shR1 M d b) = Nat.land b (Nat.shiftRight b d) := land_shR1_of_masked hb d b
  rw [hb2_eq]
  set b2 := Nat.land b (Nat.shiftRight b d)
  have hb2 : Nat.land b2 M = b2 := land_masked_left hb _
  have hb4_eq : Nat.land b2 (shR1 M D2 b2) = Nat.land b2 (Nat.shiftRight b2 D2) := land_shR1_of_masked hb2 D2 b2
  rw [hb4_eq]
  set b4 := Nat.land b2 (Nat.shiftRight b2 D2)
  have hb4 : Nat.land b4 M = b4 := land_masked_left hb2 _
  have hb8_eq : Nat.land b4 (shR1 M D4 b4) = Nat.land b4 (Nat.shiftRight b4 D4) := land_shR1_of_masked hb4 D4 b4
  rw [hb8_eq]
  set b8 := Nat.land b4 (Nat.shiftRight b4 D4)
  have hb8 : Nat.land b8 M = b8 := land_masked_left hb4 _
  have hb16_eq : Nat.land b8 (shR1 M D8 b8) = Nat.land b8 (Nat.shiftRight b8 D8) := land_shR1_of_masked hb8 D8 b8
  rw [hb16_eq]
  set b16 := Nat.land b8 (Nat.shiftRight b8 D8)
  have hst17_eq : shR1 M D16 M = Nat.land (Nat.shiftRight M D16) M := rfl
  rw [hst17_eq]
  set st17 := Nat.land (Nat.shiftRight M D16) M
  have hst17 : Nat.land st17 M = st17 := land_idem_right _ _
  have hst16_eq : Nat.land st17 (shR1 M D16 b) = Nat.land st17 (Nat.shiftRight b D16) := land_shR1_of_masked hst17 D16 b
  rw [hst16_eq]
  set st16 := Nat.land st17 (Nat.shiftRight b D16)
  have hst16 : Nat.land st16 M = st16 := land_masked_left hst17 _
  have hst8_eq : Nat.lor (Nat.land st16 (shR1 M D8 b8)) (shL1 M D8 (Nat.land st16 b8)) =
      Nat.lor (Nat.land st16 (Nat.shiftRight b8 D8)) (Nat.land (Nat.shiftLeft (Nat.land st16 b8) D8) M) := by
    rw [land_shR1_of_masked hst16 D8 b8]; rfl
  rw [hst8_eq]
  set st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 D8)) (Nat.land (Nat.shiftLeft (Nat.land st16 b8) D8) M)
  have hst8 : Nat.land st8 M = st8 := lor_masked (land_masked_left hst16 _) (land_idem_right _ _)
  have hst4_eq : Nat.lor (Nat.land st8 (shR1 M D4 b4)) (shL1 M D4 (Nat.land st8 b4)) =
      Nat.lor (Nat.land st8 (Nat.shiftRight b4 D4)) (Nat.land (Nat.shiftLeft (Nat.land st8 b4) D4) M) := by
    rw [land_shR1_of_masked hst8 D4 b4]; rfl
  rw [hst4_eq]
  set st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 D4)) (Nat.land (Nat.shiftLeft (Nat.land st8 b4) D4) M)
  have hst4 : Nat.land st4 M = st4 := lor_masked (land_masked_left hst8 _) (land_idem_right _ _)
  have hst2_eq : Nat.lor (Nat.land st4 (shR1 M D2 b2)) (shL1 M D2 (Nat.land st4 b2)) =
      Nat.lor (Nat.land st4 (Nat.shiftRight b2 D2)) (Nat.land (Nat.shiftLeft (Nat.land st4 b2) D2) M) := by
    rw [land_shR1_of_masked hst4 D2 b2]; rfl
  rw [hst2_eq]
  set st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 D2)) (Nat.land (Nat.shiftLeft (Nat.land st4 b2) D2) M)
  have hst2 : Nat.land st2 M = st2 := lor_masked (land_masked_left hst4 _) (land_idem_right _ _)
  rw [land_shR1_of_masked hst2 d b]
  apply Nat.eq_of_testBit_eq; intro i
  have hst2i : (st2.testBit i && M.testBit i) = st2.testBit i := by rw [← testBit_land', hst2]
  dsimp only [shL1]
  simp only [testBit_land', testBit_lor']
  cases hst2b : st2.testBit i <;> cases hmb : M.testBit i <;>
    cases ((st17.land b16).shiftLeft D16).testBit i <;>
    cases (b.shiftRight d).testBit i <;>
    cases ((st2.land b).shiftLeft d).testBit i <;> simp_all

def stepFast (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3Raw d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15Raw M d b) 17 s.1) M
  (r, b)

lemma stepFast_eq {M : Nat} {s : Nat × Nat} (hr : Nat.land s.1 M = s.1) :
    stepFast M s = step M s := by
  unfold stepFast step
  dsimp only
  have hb_eq : Nat.land (gatherAcc (fun d => force3Raw d s.1) 139 s.2) M =
      Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M := by
    apply gatherAcc_land_M _ 139 s.2 s.2 rfl
    intro d
    rw [force3_eq_land_raw hr d, land_idem_right]
  rw [hb_eq]
  set b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have hb : Nat.land b M = b := land_idem_right _ _
  have hr_eq : Nat.land (gatherAcc (fun d => force15Raw M d b) 17 s.1) M =
      Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M := by
    apply gatherAcc_land_M _ 17 s.1 s.1 rfl
    intro d
    exact (force15_land_eq_raw hb d).symm
  rw [hr_eq]

def advanceFast (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advanceFast M n (stepFast M s)

lemma advanceFast_eq (M : Nat) : ∀ k (s : Nat × Nat), Nat.land s.1 M = s.1 →
    advanceFast M k s = advance M k s
  | 0, _, _ => rfl
  | k + 1, s, hr => by
    rw [advanceFast, advance, stepFast_eq hr]
    exact advanceFast_eq M k (step M s) (land_idem_right _ _)

lemma advance_masked (M : Nat) : ∀ k (s : Nat × Nat),
    Nat.land s.1 M = s.1 → Nat.land s.2 M = s.2 →
    Nat.land (advance M k s).1 M = (advance M k s).1 ∧ Nat.land (advance M k s).2 M = (advance M k s).2
  | 0, _, h1, h2 => ⟨h1, h2⟩
  | k + 1, s, _, _ => advance_masked M k (step M s) (land_idem_right _ _) (land_idem_right _ _)

def two15AtFast (M u b d : Nat) : Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let bd := Nat.shiftRight b d
  let ud := Nat.shiftRight u d
  let b2 := Nat.land b bd
  let u2 := Nat.lor (Nat.land u bd) (Nat.land b ud)
  let t2 := Nat.land u ud
  let b2d := Nat.shiftRight b2 d2
  let u2d := Nat.shiftRight u2 d2
  let b4 := Nat.land b2 b2d
  let u4 := Nat.lor (Nat.land u2 b2d) (Nat.land b2 u2d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 b2d) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 u2d)
  let b4d := Nat.shiftRight b4 d4
  let u4d := Nat.shiftRight u4 d4
  let b8 := Nat.land b4 b4d
  let u8 := Nat.lor (Nat.land u4 b4d) (Nat.land b4 u4d)
  let t8 := Nat.lor (Nat.lor (Nat.land t4 b4d) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 u4d)
  let b8d := Nat.shiftRight b8 d8
  let u8d := Nat.shiftRight u8 d8
  let u16 := Nat.lor (Nat.land u8 b8d) (Nat.land b8 u8d)
  let t16 := Nat.lor (Nat.lor (Nat.land t8 b8d) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 u8d)
  let r := Nat.lor (Nat.land t16 (Nat.shiftRight b d16)) (Nat.land u16 (Nat.shiftRight u d16))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))

lemma two15AtFast_eq {M u b : Nat} (hu : Nat.land u M = u) (hb : Nat.land b M = b) (d : Nat) :
    two15AtFast M u b d = two15At M u b d := by
  unfold two15AtFast two15At
  have hd2 : 2 * d = Nat.add d d := by change 2 * d = d + d; omega
  have hd4 : 4 * d = Nat.add (Nat.add d d) (Nat.add d d) := by change 4 * d = (d + d) + (d + d); omega
  have hd8 : 8 * d = Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)) := by
    change 8 * d = ((d + d) + (d + d)) + ((d + d) + (d + d)); omega
  have hd16 : 16 * d = Nat.add (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)))
      (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d))) := by
    change 16 * d = (((d + d) + (d + d)) + ((d + d) + (d + d))) + (((d + d) + (d + d)) + ((d + d) + (d + d))); omega
  dsimp only
  rw [hd2, hd4, hd8, hd16]
  set D2 := Nat.add d d
  set D4 := Nat.add D2 D2
  set D8 := Nat.add D4 D4
  set D16 := Nat.add D8 D8
  rw [land_shR1_of_masked hb d b, land_shR1_of_masked hu d b, land_shR1_of_masked hb d u, land_shR1_of_masked hu d u]
  set b2 := Nat.land b (Nat.shiftRight b d)
  set u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  set t2 := Nat.land u (Nat.shiftRight u d)
  have hb2 : Nat.land b2 M = b2 := land_masked_left hb _
  have hu2 : Nat.land u2 M = u2 := lor_masked (land_masked_left hu _) (land_masked_left hb _)
  have ht2 : Nat.land t2 M = t2 := land_masked_left hu _
  rw [land_shR1_of_masked hb2 D2 b2, land_shR1_of_masked hu2 D2 b2, land_shR1_of_masked hb2 D2 u2,
      land_shR1_of_masked ht2 D2 b2, land_shR1_of_masked hb2 D2 t2, land_shR1_of_masked hu2 D2 u2]
  set b4 := Nat.land b2 (Nat.shiftRight b2 D2)
  set u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 D2)) (Nat.land b2 (Nat.shiftRight u2 D2))
  set t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 D2)) (Nat.land b2 (Nat.shiftRight t2 D2))) (Nat.land u2 (Nat.shiftRight u2 D2))
  have hb4 : Nat.land b4 M = b4 := land_masked_left hb2 _
  have hu4 : Nat.land u4 M = u4 := lor_masked (land_masked_left hu2 _) (land_masked_left hb2 _)
  have ht4 : Nat.land t4 M = t4 := lor_masked (lor_masked (land_masked_left ht2 _) (land_masked_left hb2 _)) (land_masked_left hu2 _)
  rw [land_shR1_of_masked hb4 D4 b4, land_shR1_of_masked hu4 D4 b4, land_shR1_of_masked hb4 D4 u4,
      land_shR1_of_masked ht4 D4 b4, land_shR1_of_masked hb4 D4 t4, land_shR1_of_masked hu4 D4 u4]
  set b8 := Nat.land b4 (Nat.shiftRight b4 D4)
  set u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 D4)) (Nat.land b4 (Nat.shiftRight u4 D4))
  set t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 D4)) (Nat.land b4 (Nat.shiftRight t4 D4))) (Nat.land u4 (Nat.shiftRight u4 D4))
  have hb8 : Nat.land b8 M = b8 := land_masked_left hb4 _
  have hu8 : Nat.land u8 M = u8 := lor_masked (land_masked_left hu4 _) (land_masked_left hb4 _)
  have ht8 : Nat.land t8 M = t8 := lor_masked (lor_masked (land_masked_left ht4 _) (land_masked_left hb4 _)) (land_masked_left hu4 _)
  rw [land_shR1_of_masked hu8 D8 b8, land_shR1_of_masked hb8 D8 u8,
      land_shR1_of_masked ht8 D8 b8, land_shR1_of_masked hb8 D8 t8, land_shR1_of_masked hu8 D8 u8]
  set u16 := Nat.lor (Nat.land u8 (Nat.shiftRight b8 D8)) (Nat.land b8 (Nat.shiftRight u8 D8))
  set t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 D8)) (Nat.land b8 (Nat.shiftRight t8 D8))) (Nat.land u8 (Nat.shiftRight u8 D8))
  have hu16 : Nat.land u16 M = u16 := lor_masked (land_masked_left hu8 _) (land_masked_left hb8 _)
  have ht16 : Nat.land t16 M = t16 := lor_masked (lor_masked (land_masked_left ht8 _) (land_masked_left hb8 _)) (land_masked_left hu8 _)
  rw [land_shR1_of_masked ht16 D16 b, land_shR1_of_masked hu16 D16 u]

def pickMaskFast (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15AtFast M u s.2 d) 17 0
  let guard := tiles g (Nat.shiftLeft 1 279)
  let t1 := tiles g 1
  let p2g := Nat.lor pool2 guard
  let m2 := Nat.land pool2 (Nat.xor p2g (Nat.sub p2g t1))
  let ug := Nat.lor u guard
  let mu := Nat.land u (Nat.xor ug (Nat.sub ug t1))
  let has2 := Nat.land (diffuse 9 m2) t1
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

lemma gatherAcc_ext {f1 f2 : Nat → Nat} (hf : ∀ d, f1 d = f2 d) :
    ∀ n acc, gatherAcc f1 n acc = gatherAcc f2 n acc
  | 0, _ => rfl
  | n + 1, acc => by rw [gatherAcc, gatherAcc, hf (n + 1)]; exact gatherAcc_ext hf n _

lemma pickMaskFast_eq (g M : Nat) (s : Nat × Nat) (hb : Nat.land s.2 M = s.2) :
    pickMaskFast g M s = pickMask g M s := by
  unfold pickMaskFast pickMask firstPerLane
  dsimp only
  set u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  have hu : Nat.land u M = u := by
    apply Nat.eq_of_testBit_eq; intro i
    dsimp only [u]
    simp only [testBit_land']
    cases M.testBit i <;> cases (Nat.xor M s.1).testBit i <;> cases (Nat.xor M s.2).testBit i <;> rfl
  rw [gatherAcc_ext (fun d => two15AtFast_eq hu hb d)]

def splitLanesFast (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMaskFast g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

lemma splitLanesFast_eq (g M : Nat) (s : Nat × Nat) (hb : Nat.land s.2 M = s.2) :
    splitLanesFast g M s = splitLanes g M s := by
  unfold splitLanesFast splitLanes
  dsimp only
  rw [pickMaskFast_eq g M s hb]

lemma splitLanes_masked (N g : Nat) (s : Nat × Nat)
    (h1 : Nat.land s.1 (tiles g (low N)) = s.1) (h2 : Nat.land s.2 (tiles g (low N)) = s.2) :
    let M := tiles g (low N)
    let off := Nat.shiftLeft 560 g
    let M' := Nat.lor M (Nat.shiftLeft M off)
    Nat.land (splitLanes g M s).1 M' = (splitLanes g M s).1 ∧
    Nat.land (splitLanes g M s).2 M' = (splitLanes g M s).2 := by
  set M := tiles g (low N)
  dsimp only [splitLanes]
  set mask := pickMask g M s
  set off := Nat.shiftLeft 560 g
  set M' := Nat.lor M (Nat.shiftLeft M off)
  have hm : Nat.land mask M = mask := by
    apply Nat.eq_of_testBit_eq; intro i; rw [testBit_land']
    cases hmk : mask.testBit i
    · rfl
    · have hmi : M.testBit i = true := pickMask_sub_M (N := N) (g := g) s hmk
      simp [hmi]
  have hshl : ∀ x, Nat.land x M = x → Nat.land (Nat.shiftLeft x off) M' = Nat.shiftLeft x off := by
    intro x hx
    apply Nat.eq_of_testBit_eq; intro i
    dsimp only [M']
    rw [testBit_land', testBit_lor', testBit_shl', testBit_shl']
    by_cases hi : off ≤ i
    · have hxi : (x.testBit (i - off) && M.testBit (i - off)) = x.testBit (i - off) := by
        rw [← testBit_land', hx]
      simp only [hi, decide_true, Bool.true_and]
      cases hxb : x.testBit (i - off) <;> cases hmb : M.testBit (i - off) <;> cases M.testBit i <;> simp_all
    · simp [hi]
  have hlo : ∀ x, Nat.land x M = x → Nat.land x M' = x := by
    intro x hx
    apply Nat.eq_of_testBit_eq; intro i
    have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
    dsimp only [M']
    rw [testBit_land', testBit_lor']
    cases hxb : x.testBit i <;> cases hmb : M.testBit i <;> cases (Nat.shiftLeft M off).testBit i <;> simp_all
  constructor
  · exact lor_masked (lor_masked (hlo s.1 h1) (hlo mask hm)) (hshl s.1 h1)
  · exact lor_masked (hlo s.2 h2) (hshl _ (lor_masked h2 hm))

lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : ClosedState 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (fact_bit fr hl) (fact_bit fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (fact_bit fr hr) (fact_bit fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (fact_bit fr hl) fb
  | false => exact h2 c hn hq hne fr (fact_bit fb hl)
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact fact_bit (fact_bit (fact_bit fact_zero h0) hl) (hs ▸ hl)
  have f2 : Fact 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact fact_bit fact_zero (right_blue hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact fact_bit fact_zero h0
  have f2 : Fact 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact fact_bit (fact_bit (fact_bit fact_zero (right_blue hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2


private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e0 : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e0
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560 * l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560 * l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560 * j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k, hk, hfr, hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560 * k + x < 560 * l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560 * k + x < 560 * l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560 * j' + x + off = 560 * j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560 * j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560 * j' + x + off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k, hk, hfr, hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count + k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560 * l.count ≤ 560 * (l.count + k) + x)).mp h
        exact hfr x hx (by
          change Bit r.red (560 * (l.count + k) + x - 560 * l.count) at hc
          rwa [show 560 * (l.count + k) + x - 560 * l.count = 560 * k + x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560 * l.count ≤ 560 * (l.count + k) + x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560 * (l.count + k) + x - 560 * l.count) at hc
          rwa [show 560 * (l.count + k) + x - 560 * l.count = 560 * k + x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n - 1) (by omega)).mp (Nat.lt_succ_self (n - 1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n - 1).log2 + 1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560 * j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private lemma stateOk_land_fst {g j c s} (hs : StateOk 279 g j c s) :
    Nat.land s.1 (tiles g (low 279)) = s.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (s.1 &&& tiles g (low 279)).testBit i = s.1.testBit i
  rw [Nat.testBit_and]
  cases h : s.1.testBit i with
  | false => simp
  | true =>
    have hi : i < 560 * 2 ^ g := bit_lt_bound hs.2.2.2.2.1 h
    have hq : i / 560 < 2 ^ g := Nat.div_lt_of_lt_mul (by omega)
    have hr : i % 560 < 560 := Nat.mod_lt _ (by decide)
    have heq : 560 * (i / 560) + i % 560 = i := by omega
    have hlt279 : i % 560 < 279 := by
      by_contra! hge
      exact hs.2.2.1 (i / 560) (i % 560) hq hge hr (by simpa [AtBit, Bit, heq] using h)
    have hM : Bit (tiles g (low 279)) i := by
      rw [← heq]
      exact (tile_bit g (low_lt_512 (by decide)) hq hr).mpr (bit_low.mpr hlt279)
    simp [Bit] at hM
    simp [hM]

private lemma stateOk_land_snd {g j c s} (hs : StateOk 279 g j c s) :
    Nat.land s.2 (tiles g (low 279)) = s.2 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (s.2 &&& tiles g (low 279)).testBit i = s.2.testBit i
  rw [Nat.testBit_and]
  cases h : s.2.testBit i with
  | false => simp
  | true =>
    have hi : i < 560 * 2 ^ g := bit_lt_bound hs.2.2.2.2.2 h
    have hq : i / 560 < 2 ^ g := Nat.div_lt_of_lt_mul (by omega)
    have hr : i % 560 < 560 := Nat.mod_lt _ (by decide)
    have heq : 560 * (i / 560) + i % 560 = i := by omega
    have hlt279 : i % 560 < 279 := by
      by_contra! hge
      exact hs.2.2.2.1 (i / 560) (i % 560) hq hge hr (by simpa [AtBit, Bit, heq] using h)
    have hM : Bit (tiles g (low 279)) i := by
      rw [← heq]
      exact (tile_bit g (low_lt_512 (by decide)) hq hr).mpr (bit_low.mpr hlt279)
    simp [Bit] at hM
    simp [hM]

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advanceFast (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanesFast g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let M := tiles g (low 279)
    have hadv_eq : advanceFast M fuel s = advance M fuel s :=
      advanceFast_eq M fuel s (stateOk_land_fst hs)
    let t := advanceFast M fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := by
      dsimp only [t]; rw [hadv_eq]
      exact advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    have hsplit_eq : splitLanesFast g' (tiles g' (low 279)) (clipped g' z.red z.blue) =
        splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue) :=
      splitLanesFast_eq g' (tiles g' (low 279)) (clipped g' z.red z.blue) (stateOk_land_snd hclip)
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    dsimp only at h
    change trail rounds (g' + 1) (u.lor (u.shiftLeft (Nat.shiftLeft 560 g')))
      (splitLanesFast g' (tiles g' (low 279)) (clipped g' z.red z.blue)) = true at h
    rw [hsplit_eq] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectCompact (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [4, 3, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectCompact_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectCompact g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h + 1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [4, 3, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail


private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h code s = true := by decide +kernel) : ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, false), (196, false), (188, false)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(vacF 131)
(brp 156
(vacF 156)
(brp 154
(vacF 154)
(brp 152
(vacF 152)
(brp 162
(vacF 162)
(brp 158
(vacF 158)
(brp 160
(brp 120
(vacF 120)
(brp 84
(vacF 84)
(brp 78
(vacF 78)
(brp 80
(vacF 80)
(brp 82
(vacF 82)
(brp 184
(vacF 184)
(brp 86
(vacF 86)
(brp 88
(vacF 88)
(brp 196
(vacF 196)
(brp 188
(vacF 188)
(up (br 114
(br 174
(br 116
(br 92
(pk 7 11 0x7d82c26c9f6b38d09b16a430c43c6190e8f85845b0d90812f5ab6140ba5b85b8499969d8e683425b8ba3c84ecb713b1b22e92a7d84284a8f24ecff2cc1a69d84ecd904bb665e9f616e35412e16b18c9558c5b9b27fa7e09b21416ed28f29850c313f18532cb7694bd0c29329d8b9bf230826c850b9bf2764de8ec9bd1a425c0cb0d585185764996cc616c42dc30c50c2e8765e51344ddab1831a5342269ab1f4b725c10a1f5a50bb58493364eb)
(br 94
(br 52
(pk 5 7 0x31c23e1259551c0cf2058510f30a4d86e8132c6b62c2b52b58578810b999e16f364dd77d59)
(pk 7 10 0x1b104dda137431c234759b2c2ab2342204375c90611de0eb70424da904d9bae48aaca86e8ba8b989b8b9902e4b2a75875ac21860eb2043ac1d64d8931c449725a91f5871370eb14746db1081173375c911b0cf2041ba19e5790224b520993ac35675a6e46c5fcd48654d9375df5645ac72426da165c2364989b0b7b2a16f654510cbb7a16e23649b2a308cae081ba6188d936248996a419e1737e4eb655611f47f))
(br 90
(pk 6 9 0x3e2c284d1d90f22541fe0e26aa226a446b0aca8365851320d9644955646a42ed610144d93fc34c4d9aa9f831ccb09b364d486cac21b22c218e5848724cc33ac7d)
(pk 7 10 0x16b42c598858584831fe2487face05ac7d205910a1b8e68d7b43caf1590678dd644690fb2cc1f66ea766181846c91a0f210e6784ee0d0ca89fb227fa225b834cd905ad916f53f0d90c7167364ff11f43ccf2bc7d35409f9763e90a0b096e309ba2160ff374410eb2220fe176758dd58404096e75818cb7375c17247d0ff0b31e56959104fc7d19110b1feca9baef81d6c8a6e0d50d56157f7b5b37055936499))))
(br 140
(br 136
(br 117
(pk 6 10 0x6393f2cc0fe6583f98e3623096e18611e59823cb32dccd0205590ac82c226b4ae88478b7882d889248b0a040b92ca85bc5bccf205bd1f4b5)
(pk 7 13 0x5fb0a09b2f416e5396a6781b24083382ac67134912f418c993741a2558316071245852d4cf22c0f65583d8ab33dbf3bc16e19e08707d2dc49374ab0b307d0b331c26c3220b32c64db2ac58d2166214912adbf3649502496618e9f823e6396e12227e245611a72f66396619618ec589f88558c31cb32acdd264e7))
(br 141
(br 117
(pk 6 9 0x2be50c5dc8f0b716d24c19e5a8126af9365b89a0d882ddb16355f026d8b2dd8324d3f5cc0bf9862ee57cb72e5751431775bc62c23c3098b6cd5f26565)
(pk 7 10 0xb7166659721325e847d6b05991f5ad8516b173715771770b31a747d6b1fd8d05f9660bf2ccab04a9662f4cf5ec54c32d7708f94732c10e6591f5dcb303447d5d4cf2d42dc2f45858b51c30c5b8bfaca1861225ba3ebb816e48a3e2ca5c824c2d68fac24897a0b99652dd5f0c30d8b1a5ba3ebb96609333418e66a3e19a31d734fcfb))
(br 101
(pk 7 11 0x1b1332c29590af9772e437ad3899aeed2b8230a16ebbac22eab285c9652e608f2e423c9939c2de4c82dd772e415f2e4b73ac54c30aaf97273aea0b7b56c286ad8579451daf0b73ac33ce7584b301bad8aee1ce1ce2eb0aa9839db12e42e45bc374c2aa61d82e4b313606396e6e932d3aea0b90caaa6328bdadabb8264bd02dc4d2d4264bd5b466b0ab0a3e17a2d42e65bd533ac264584b719a0e72ac19e4d902df82dc8d0bd204bb37543)
(br 161
(pk 6 8 0xb30b3584f704a9ce1611f4d906c83658b39cab6f4dd02e57559408f2e5b12c26c8e73ac3dc156df8136b19562cdaf39c186b28e73ac99)
(pk 7 11 0xb382f58307d172599ee3ac3742c63eb1617a599ce13f20c27ebb85998362ceb0990d92cc2cc245471b15dcfb2f40b32e41b27b97aa38664166dfb62bbac616362c58c30ad9aee59a7e73b562fe3062540b33dc306d88faca8cd375af05c98b66431667b2a60d771ab0c5b2abb8c5ad69fae61220b3244bd0b334ebb8b5977016b644b9364b30bbb662e6599a69f9ce0b96341f41995dc7d2e4d93dd1f)))))
(br 172
(br 136
(br 194
(pk 7 11 0x1d160c4cc34ec1933784e8aee2be266266f09992a6bb82d4eb186bf90e1da04d0d5164910d504d2d47905e93204d2dc13565244290cd1a45b06921dc106999e19e2ac7591766430cff59c1ba7f83fc75092cc84a82e8eb264d909515f08d124b50cc92a21e57cb539c7902f5a77041ce05931db369c15f6cda763417b71da7695d105d0e08ea6e8ba8b5aca668468f49b20c33accd6cd99244b3)
(pk 7 11 0x7597a1737f446dbb1941a42e63f8a21755cdbd073afe9f8fa2de065264ff375951650d3bfabb8679aa1d61f415615639c7d1735960d37499664634099654bb14476869c345437441d63fdc1654dd1d10668d22ce70451695771770850ab204bd6f56d0678492ec3accd07d2d44c8374cd1a208d3826e932cc8132758b7a7efa83fc6796a1fe1666792ade81a4ab02cdbf6f4950752860e750c39cb36fc1fedf8b31951a5c1264dd36591))
(br 106
(br 74
(pk 6 10 0x17f05956b6f4784c6b425983e8910b9926286738f26781f46f4e1332244234488921676f4a19b2678b58ec9222fe6ca7ec88364e1070d0abc2b28e29b21b20af43ccf03c9f659ad60fb5951b23585)
(br 85
(pk 7 11 0xd904c8a1b7aca84c9bd177595990b3867ae6b5b420f097b5ada16a41652fe9f95e0e099eb5b42c88c887392217539c5ecb91773424c82e5bd6a41c15ada1645657f47d0c898d34c695832ee1913069f86c859ae667b7a19e05ead67396617516f3ecb35cda15b459c59cd317f2ea4b84dc8d91a678364b911a2641651641b2738e12e45d10f234792cd85)
(pk 7 11 0x9f8d085a8488b227e2e6d09b2e08fa048a7e091365a11f56d0af8ba9ce2fe5d446cbfb229f86a418eb5b425985fd950bf9b2c8a7e0c71a95dcb30d94fdfd0f47d0fb14e16b5948f0afafe5d49708d9722ea2ea2bec69723347913221e21e3c91a59847824cb93642ce364a70d92e4970990b91e45fcd92cc3d615b3)))
(br 141
(pk 7 9 0x990a199e19e59af67b8678bf8b6abee18bb87056d57c2d44c90e479d60c2bb24c85d9855d4bd024cb50ecaf666aea3ac1955b43fc6cd75615ab16d15f0d13fc9917b05eb4eb69855d5a12cd7304fdc10bf966c2827e59b0aec9321fe19a6797f5d565)
(pk 7 9 0xbd1ba08f344342558479ce5c83cbb2598558348559ee11e739664c8266b990e332199614b2b82478664990b51ab694791c919752d6d05c90f1e418e43c795bc2141ce429852e599704b35d43445c8b6b4a1a53fc32abdb7a5b86ac2e4eb794644dd7642e4654ff1535b5750e72a60cc9666887396330cff1d93322e6a982dcd93fceb26543))))
(br 108
(br 136
(br 182
(pk 4 5 0x6782acdd0ab19e87850ca73acbd)
(br 72
(pk 7 11 0xec8269d961430a1ce6eb160ca07d34ca7354d281f5992cdc106194e1d65982fc6ea2e30a374ff0b307d2dc2c2e497a758cc8eb1a5332c2bd23982ac0b77644d0956149b6942dc33d0f1bab18214b707d18547c1d49539c2fe615992c287966d3bca33218618525c264dd34c29c09a5b8b67591a07a435614bd0725613ac33c1d4b32544d6940ca6e81baca8ca0ba34bb230a0ab134878eb2f5e9705d1)
(pk 7 10 0xdd0dd0dd69c950b3614ec83a27a5850dd10f76591254614156329ba09b031cb343d8b39c95654690599aa62c01c966738b59fe4ab3214e21e59b8216f60c43d6b1bb3ac3549502cccf2559964438ad3859b8211e2cdc96547d)))
(br 161
(pk 7 11 0x2445596e16a122654244469565bac203c9664a9aa0bd2dc2ac33204689257b223e92a6ab7a02adb12c25e96e195584166a383e96e738619fe1ee16615e559ce1867fb964c9ba28e02cde50ff0c5b6259b7a05d645d92e48504b8fe1223ca60cb9765612dc0dd1145d8fe166e58d285b96616a2cdcb72416e328dd04696e1fe6ebca1fe0d26ec65655d9264eb)
(br 176
(br 91
(pk 7 12 0x37461c235b10b3854234dd1f40d43e81a8758fa599c24c81663e846b0a398385ad07d6860924404b89ae280b347df5135e55dc3ac1263e892d0839c7503c9c22eb0a5c8d284692207589ad287905d04d1a579485124b97640eb17734c4d069d6f7d47d24434c264b31a55dc13f62c9937411f05bd3b1cc2cda562c7d26445c2642ccc188f859b16d28a63e88b89a48b42b6813207313f39c1cceb264b31f435385c9)
(pk 7 8 0x1c8c29c20cf16c2546847d2cdc50e10e12adcd1a504684692acac12ec80ab244950264b36947d38430ee28bd03c9322f5a15b5c906947d0b33849907357769423c17424c752cd852e4081694b97645b438437ed08e11f499724cb))
(br 181
(pk 7 13 0x23cab2e41332acb921430a858dd2641f6b18739a6031d912767dac63d843cab18b21e176167204af64443cb39c24a99e0fa0ab214b91911722ce276e68fa4a819c950c292607230a7092a5c84d8992f46645cda108fb7e0c72548f88fb7e2de156442e411f125bd0dfb42f492ae686849919161d6d1f4e72ccd5)
(pk 6 8 0x734b68174911722542e4205c123e57b0a3322f4392664e751c2e41ce5cb321332e42e4750b9255e9614b30b196e59c166a39f6147244645c908f8ab2e41f49b0c28d39837a4b92ccb739d3f)))))
(br 92
(br 204
(br 117
(pk 7 11 0x34d7501a64b8fa244e70bb8ae9dac21668d8b0850c9b1d41a15846457525c7d32c2fe5b8bf9961835853b0342739321325d966b98498ec96e1472dc196bfa86738bb8b7187306a1a76f2859863ae60fa2cccb0b72e68d831d730b332c5cd1b7d5cd214644322d9b621b16cd430c8b66ba8af89961565)
(br 89
(br 38
(pk 6 10 0xe70fe43c4ed8502c6879ce39b42b08b083225ba3e3ddb108fac22e6684856351b02296e1561fc4cc4508f3845d02ac879616948f043d61614931d45d4288973423e83f89996e16e4cce7214cb)
(pk 7 11 0x6c46a8d4863b423e8b78d502be1ddb13fc5d46d85013263a36354950cb10696eb08d88bf86aae6e088d85b93b585e50ff73432c255cd125f503524a9ce6a91b6f47d05d5730114b77e4f4ac23e88f96118b07f9aab98e1a36215835611f5cd68485))
(pk 5 7 0xfe1e5752c259458431a8f8c5aca8db5227646c1740b647902658244d50990fb355a959585)))
(br 216
(pk 7 12 0xb58d39d6c888d99117769411b5ad7711f645cd5943aeb293f2861aa3aeb293f286197594c5a3624b7a0d583cb1a59b660579ee0ff0f2b29aa59ad617a62c0559225e9f62ee5ac62c2bee9817a4ca7e0a724d5f75d8d6ccb35cc2eedd8b580e1b1af48ba2660d6ccb3106b6e20d1755f3ed6546d85)
(br 72
(pk 6 9 0x8d83acbd0c297aec93205dcb7694bd3b2b088f869aca18d6cd7f1a5584594bfb0a6a868434259a3e0cd3fd6546c47c27e759432f49907faca50cd518d07d9ed5b5a1585f9)
(pk 7 11 0x286d290a28617ab09327581fe8db9a39ac588db4230a2ca30a5ebb24c85ec4990a2ca4a8558635652540ff5956b685e33540fe3e9d9584b30952f66848342dd3f10ab086348782dabdad6d085ac5d04996e2865fce70d08fa2ee4a9febd8c296ab29666a850c2dad0a365985942cab587f8b2ad6d08fa599aa0b6b42598c398d0ff0b6a1e0d139d7b2dc18d2dcb332da1135617e479))))
(br 212
(br 161
(pk 2 2 0x2f4195d9)
(br 141
(pk 7 9 0x1ba0d108f23e65aee0fa23e5b9ba11f5eca983451f5acb33dc1ba3e8348d98639aa18e6e90a598688c28d08fa598092348bd8b598e429666ea3e7f81732ca3e96e0b2a7e10aaf96e3fcb337457c0b357cb718c31c29c599772dd3f2f4eb)
(pk 7 11 0x42ae64a9fe17ac28c38ab1ce6642de24b42332c28598a985981ccb342cc747cdd03668f892595a10d08925e83e81e32ec491f5a13fcd55ac34c0d631a7f97361cb3048bb29f82cc3acd31045b47d3741a11f4b302dc412cc3e9ba6587f8d08fa3b20fad09666a82cc62c598fa6e83758707597634216e6e8fe3e99607f2dc912f561)))
(pk 6 9 0x15639afa8889616847d2cc1f4c28c28e11652c23847d2ccd50e72ca2142148d075a220b732cb285bceb0eb32d117047d0d311f31c34d650d31b30b59ce55acaa1859c3a806a3a966e098e11a0eb5956730d11244dd)))))))
(br 186
(br 94
(br 116
(br 48
(pk 7 11 0x6799643cef0a385c9320ac96b31c9b12cfb1a412ee68dd1b50c70c77354f6f42040b598ede8fa4d8991a5c906e9590c70b73e4b92643821f60ef31df961432c812e446c638858ef2e47f0a9a1617231cfb1a4976cc2e426430c973741266593f3bd87)
(pk 7 10 0x1f4638214b907d07d2e47f24c30a564205611fc57cb0b0e4d86d42490215f6b41ba24864d471a5cd06792618610f6d56325c10f6554f0b5936349b5125bd1f5c90af0931c431c51c4092e3484986e90216725c692c2ca8388c70eb0659661f4b924c2c22363f8fa093194b90879021f2a383e433d0f6f56b1a49b125b1))
(br 124
(br 106
(pk 6 8 0x4cb0a1322fc2b854cb924c2864da2e17e2da5d9eec3853cfb0fb0b3a667bb6a03ed6b26c34c5acbf1641f6164492e56d244ab)
(br 141
(pk 7 11 0xeb34c3341baca8cd784710599ee0b90971a4fb30c0b35b40d6759725b9a64c81758504d1a417e0cf50c7d9ba316c29361652dc28e7b84121c28e5f8cf62cb31c41a6558594ab374374dab920d6abe565d1053d8d23cacb6a34b821a608f0b533cf72cc2dd1f05b9567d851cfb30ec58c387b8d32ac6d5b491)
(pk 6 8 0x738a396f61d6d16139a1765ad6d30c0f71ce245b154cdd16d1a60999a6489560fb2ac1325c8698ab16d2e4916e56f0fcb6219a248668e21ba1a630861ceb2e499584b7)))
(br 172
(br 72
(pk 7 11 0x43c2eee8821c352e51b0696d40ef614ed6942221b530a4d8b93b5ed1a70b90871ab1a4cd46ddd7043928d8d288884984bb428d888b4a59839da51baa181d61aa36e48fe08a13f46c64c9f9aa7d86ea861ee34c11e7da36444b32ac46c615113b56d)
(pk 7 11 0x59b7a0daafe1ee3addf63d6d0d316131e498da81fc342bf956c7ada598fa1856f413624c55b1e19626c75b4aa19021ba0c7b4aa1ada31ad9932034b82de86582364d8d267a8630a5b49916d16d1aa9f821ccb0638d53ed3f1f4222de865c1a4e764c176236d293667a86408c296d265e118432c1961963eb6a0ee99634b82d78b6854c8d8fb5b449265c9))
(pk 6 10 0x1432a6659ce196c28b6866a3630e0fa559aa9f8c20e696d2dc354931da2285d02c9561f44fc1aaa5b42b6c12026b9afa8c191b1aa3dd850a491))))
(br 92
(br 118
(pk 7 9 0x19a23e17324d3f11f0c74fcfb0a199a28661857cb718e07d2dc62cc714f30d6524ceb46c1840d2c28f22b22dc778fa15347c734665911f47782163c91ec28ba07923c50c23c1e4b763c9b032259c196647d0930fa1c163c5d1e4973accb)
(br 102
(br 106
(pk 7 9 0x65b0a0f2244ab4121f63f249834cc387d87d92655b7248a7e065b0acc843cab08c892b690a0e6a1ecc82dc5b1247d024cb732c1265ec615d92dcfb0970932dcff1e4b302fc930ab23e488558558b7194853ec16b24cb71760855ac5b89996523cab3dcf9)
(br 91
(br 36
(pk 6 11 0x2b215f14332d193ac196c28658685732ad6d0d0ac20910f2ec8b1bea31a584b9956e6865b0acc83c8b08b087ba3e3ebaa0c88ba7347d07b5b485464b30ac93659421c53cfb47c64417561214f9)
(pk 7 14 0x2c2065245d90245850e45d1992bc0342d9b62d2ac23fa3e0156b6b4adc8f212e3ac3cb326581f51f0b309b1632ca42922558af83e55f47d190d10f95b5430878fa15f24ceb32e0918d30a46c2445101755906f4cb614b68e688a175b91e40b09f6dc86a1cd7d48507ba328f9652442c247c31df57f40cb58df573432d85664b3048b4a19639a32da51e42c2dc9651911616e4b29229f9d630a0af13415ec29ee308175990f7184853e429))
(pk 5 8 0x5d8eb11f51c1ee05b0a7244b33fc8517b0913b21267cb9ab2843d770248fe2ce08f5657743cb332cab)))
(pk 7 11 0x65977036abbb1ef0b7a074d7763cb309702dcd5124b31e416e12e6a90a48b422864fc1b550d8f0ff0b739c790d09ce48966ef82dc39cc35dc16f2ad7732c5bcc58eb03f8ac8d24b8eb32c1ce0724b9561672d53f355bd0cb01e4b332c246092ada16e4684342739d61773acd31b931c1a65986f4d090a5b8638bb9868fa360b717b47c54c2c2c9af673966049b26738b54fcd54656d)))
(br 90
(br 182
(br 124
(pk 4 5 0x6791f46c29c09a579a63dcd5)
(pk 7 13 0x2c83c99572432c48808f296559ce6a833c510fe10f6f4ab32c790cb13201f59339c177136f59ce559aa13210f6f418e3eb26498478fe382559963c8da59860c6e5bd2ac0ab1e58f0585a563c60c5858f2cd93064db50ab0921563cb4ac7aeee483c84c8dc8f25586e58f07f8e763d9301c564c7d39c792ac58434ac99566585ddb9265c91b43723c9daa186a8354cf0cf2dd8b0779aa57877a3e1323ac3bd1f32d19))
(pk 5 9 0x9288b0a1d11d132c49077843b821a8196618eb0d5436d479564ed))
(br 76
(br 110
(br 172
(pk 7 10 0x1430c70ca5784448710a5986381cea19560af1f4b332d9314303e966638b585b4c6ac2739f65b85bca18d2445c902bdb34442bee284445edb97b4395840853fcb3042c852accb034e7fb9659a222de1660ab2cd732142dc31c214ff2ccc2a22f6b82cc806d31ce701b47048564cc73fcb30738698214f73fcaf34422cc350c91)
(br 182
(pk 6 9 0x2dcc318b0b38b19ce8895e0f746c23e62ce7444b30750eb0fe0e75858b21439cd09b10eb1ce888fa5b85b9671ee3088f82cce70b38ca6182cda734d1124519)
(br 202
(br 62
(pk 6 9 0x31e18688826e889ce061a227395e08107f186889ce5582229f9d60b358458435b167396e24a3222232c34458cb71634441fc1b8488b1865ac244449344397345cc1fcb770599)
(pk 7 12 0x39c2dc73892092d8869073873986c7818e599ce889220ab58c344286599ce48b321fe0d6232d1bb21612dc464c721c39a1ce2c6bd85b8e732dad185b90c59ce88814e2ad1131c1fea18b3a22619221221ac222488618d6578d23281240b71fcc70b73459973465c390af16e0b758ddf0b9ac6559917741a265831dcd0c8863bc2e689273a322320492bc651a42bc5383fc8d9666882cce70599ce8c8598ab46cc724485))
(pk 5 7 0xab34c0c3444650c2abe0a195eb295636b820e730cf9))))
(pk 7 12 0x1c91c94640b32ddc90444b3125196840b364c15e2ec39cb312519684d51110c32866593f0639ce0c9a22239fe19655864cff06907d114cb724b3073873aeea19221112cc32c889568c8122e09192144fc30cf90c361c2bc0b36148b059aee87ab2559196e4d51b56d))
(br 106
(pk 6 8 0x73839c08a739f63e8739111111646d2ad6d0b597e0712bc2ce57956dc82e96d08f8ba5b4710ab0429567d814ca747c65334f9)
(br 102
(br 136
(pk 6 11 0x32e374ab01d455b4ac2843cab16d29c34b8247843c6cd7b61434a069ba2d98d990f665dd6141d6efadae982dae88d2e096604798612611e61a9e17e23cb30af9612cc23c23d7f53cb73ad19)
(pk 7 10 0x1fe0cf2ad1908508523eb79f207db42b687b93f3b227e42831a5dcb33dd1f46561026ced2dc3b433cab07d8e25383ad3f0710fa679668c85b8a994e2cc34c2ac9b153634bf3e4342b68558758c8a7e5ba321560b199e559ba7c90a1661430679667b9ba7caca1662dc186349f60f909315f2d62e9666186147cabe0c326d4f2dc1d9584b73dd1947d1b))
(pk 5 7 0xb68ed0ed4645b43b55905b4b32dc1a12cd6d564850dd47d1b)))))))
(br 198
(br 176
(br 110
(br 76
(br 72
(pk 6 9 0x18e6c9562f4fb16b1a93fcb309f80d6d48e2214e708b08531cff2cd110e718616630d992b20bd39c39c5f1c90eb1ce8ca76e582327397a1c9564d164d43)
(br 172
(pk 7 11 0x39863b5e1ac2cab58b28bd39cfb0e738aa188881fd6b3ec8708cbeae4857dc50bf96b784445c52359905ec28673b063282dd435b41907fa7e0ff11aa183f852689c907d8e1a86e88b6b929d8da27e0730dae8c0a0dae280da59b8a1c8e48e49cec187d8e49029c972d435b47448d6fcd9)
(pk 6 9 0x5b9f60b72bc32c873dc3ec7f811a5b8ff6bc376b43fc88808d0d624b52364b32dd3f05bbf20eb62d1909f90a3eda90428559f6d4850c50c6d724d90656d)))
(pk 7 10 0xb70ff1f6ac88c8156b99f61568d9f26686c82cd194449107f82a85587faca1667bc12ca8ac9d26c92a3f201cd8b654b71c45b4d91f90fb07d8925b8e23648d11916d3644645507249b12429c3a42dcab26cd95648116b05999e8c88c9430b33ad11244bd))
(br 94
(br 140
(br 72
(pk 7 10 0xb71ce6982dc7dad608f86a2b9ceb686989b16b1ce236b696617e26c0c32fc306478e72cdb50d5af33c23e9d8afa361661668f8599ee5ba7e2de63c2d65999e2d66ac3dd8f3ec1a633c4ec276e1a3ee889dbd277a22166166134f7067b163ddd106999e1321740f62b9f6598921a63ec5987d8b304d0b3174b921c34c678b916f27e33dd106ac5d3ecb362de92dd85)
(pk 7 11 0x3343348d0af0d53ec23c354fb06a9f653ada4083356b08d26c334b71b51b54fc16b34cb73e41f2b587cbf20b32dda16c4b90e705ba760fb2bc8f11b26cd30af069ba2564069b4ad0adae4936679021ce1362e4d316d1727c87387399616e0cb5b4e734cb32644904284d9023286a83eda121439c7d86a81ce4ed3f354fb26c815b407b92616ed0966248812e4d9))
(br 85
(pk 7 11 0xfb4fc3ec34ab698518f07db4a104b7684b301ce4ecd53ed3f0c32cc5924436a408d08744350593558509fb4a1aac28354fb0b7795a15b49104fcb734248b525c84440fb1b53f02dcb30d5a15b4911a10c78b19aa7da7e3420fb1b43eda5244b3564d90354fb2346d40d5a52e4f9)
(br 63
(pk 7 10 0x9fafe216b782e4f90afb42acb0a1960b9244244d93ac136244cf1961225b9ee59842cb5ada13210b1665b9225c85b89136439c8d9f28f805bb4a75972d48166488af33c64c1af1858f5eceb366aca860cf18406133c2dd5f364eb03bd852642b261842c758c21b22690206a42b4a5c8d48619de030936678618598c61329f84d8418b369cbb57ceb154e9)
(pk 6 10 0x990c219a2e5b10f70b90d323c3dc739665b8921de0ef5acb93a4214234166698d8ada389f2f484fc3542ccb7244d9724244244eb04c9a69f8599f2d4819a389f205b9a579416e9fada6cb921662447a4f96a411))))
(br 102
(br 92
(pk 7 11 0x2da42848aca32cab0498d4b4a3f87b88c88ca3e4b89a2323ac26c268b6acad088a1f627e13611e499d68c8ba0f72cc5945b5a11146145d2447340eb6c5195b4734f91191748507c9875b41264b824c57c7f25db30b291ec38aa4096e1fe2323dcf907d9f2408464930b73fc7903c9661660f2699568783ed3f244d5)
(pk 7 9 0x558f230a16e3ac1d65b911104445851e51905b8f21aa11e5b8e210f3541c5d5614f902696e30ab282da5381456d2cceb4441116943ed3f2ac1f61a81ab0a5989206ad3f24d6d16b06cd6b24cb347c0c28ba599868880ca5381a9662882e9d5614b746491))
(br 70
(br 90
(pk 7 11 0x3fc75b2a748da832ccf0889666d42cd6d3fc7f12aac8364cb019e6cab28d8619d24a8ac832d59352b282c9b2b68da0b33543a42dcd90e961c3643645904aae674a2e6986793b1b2759f20365875b4d30cf4640bb21de10ff2cd590d90759b2d99d223e0cb33c2f82cd5f11162ceb4647487496515e1b332c3a51157d597a585)
(pk 7 12 0x11e5b82ed3f0bb14329c16eccb0e758ca008f5646d33cff46c14f27e67ab27492a0684b2b52208f23647346cb0a0821943641e43e4d90a5857f42dc3bccf1594fc91077aca0579a67ca1e0af1b26786789da7e778578d90b32d6d086c83c8d91b60b3fd5904c8d9186578678679de5584c8792cce1254d508505bb42489990a182dcb34ec9113f1b50b35b47f12a1115b4595a91b46a5a11e559050d5932c1567da7e1fe2dc1562560933da1364d1))
(pk 7 11 0x3643dc18f2acfb4fc13b3ecab564d51c9018659956ac834593196e49b208caca598724b33646a41e46c956724190aca7e4884646a427e55ab2e8aca27e1f24fc3ecb30d4d97f4d52643fc2322cad48f2498d91190f93658b0ff47c6147584658579423267a3e6583fcc5ba25941c9365d11a9595fd3543521b27f8da9c95659350cb5)))))
(br 172
(br 116
(pk 7 11 0x5a91a09b2043bc374da9363497a12a36a2f6c2846ccb1fc4a96a32e23408325c4d831caf136b5b2efc84fcbb96b6e5852f4610af0b719430c30c42c4dc7f8c9bbe2499e5792a2f6166e38c30af0532dc9937430c32e4bb4a1d62d43485a86a95ed9830c50c21624b226795e4a91ada83ecc70af23419e64c957d42a64c80d4970eb264bd16b0eb46c3ecd5235b3614d9)
(br 136
(br 161
(pk 7 10 0x132cc866922368758996443ac0af1b48d1a92f577048b5226bca17a1362446f48d1a90d96f4bd5ddb51c30d10b7264ff0eb1761fe59aa60995dc57843ce723619a7f96634819e3fc264e72cd932ac046ba23c9d676ada09939c39d530d11223a266415668b7e0b71cb2acd95b4993fcdd)
(br 89
(br 242
(pk 6 10 0x2642fe489d619901050f2d4790ff1a648b0a4686382ac1ab665a90e434e9ba324c9ce01ad6b2ac993fcdd04897a0bd6f4355852ac122368eb4656d)
(pk 7 10 0x7fad613213f39cd964405a9d6468f22ee4ec3fd6b1a70ff5accca660ff5ad5f2442369f875cc70c71b4e71fe4cb0a11a386488a982a636932738124993fc690991853268782656b3fcab15f0911b4045244cd3ad195b40996657f01b4e70ff6649964419169cbfaeeda80cd3ac8d1e43c2bd99926431c9d8bb9fe39c91615af))
(pk 6 8 0xd1132c8869d770995fc0af1b48d6442ac48991135e5046b2208d645770bd11abfb6a2ca376266d289995321c1325d8a993326d375dd85)))
(br 106
(br 161
(pk 6 9 0x5b4ab34c7f82641b4ab5b4e70ab05d8f2d48b699a08d2ac9905e9ce0bb234b7081334af04c97a3fcb35dc1365589504d9561024a892464cf)
(br 125
(br 191
(pk 6 8 0x2ace484ecab2444ec2ca9dada668d09850f930a30ab2a763648d15f04ecf957c12a6cb42468ba0d968424c5ada1244122d091a17218526c991f236a265c9464bd)
(pk 7 10 0x99034c8d18f24cddb42c285c83693216f2ed195b424414e5d89f97e469b2081132248a785c84fd6d245a12acbd0bf0cd58c16326c669761c94eca70bf0cd58cab1b42044a86c8499631b4ab01a6c78b6b296e16d184244122b68da5585d92a539f21651b2c884fd3b03c972d08d39831c76ccbdabec2869d3b0d90f211a0f21726c90ad08369325581761b49912439c794656d2cd6b))
(pk 6 10 0x618c28cb0953648d1192f4132b689d92a1361365587f9651777949906c9721a1794992f4e70e712a12a2ac9d8e18c28ab234cb0953fc2ac5e9cef2afe46cb3)))
(pk 7 11 0x19363c232c7b0a4785b5a10559b2c2bca0d917a368d49f60ab36416b6a5192f5850658f20ff2ac6d17a1b21b23686a5852f4fb5b51b0b69720d964439cd29fe19a5c8344156b697259996a1833c599a203c9666697236a172b69b28d8478b793b79407915f1b56d2cc30a1867d91a6ca361ba0953646e417b3fc59bba6c9bac8807fba259b265dc6d02dcd93fcdd5b543265c5))))
(br 178
(br 136
(pk 6 10 0x61b82489ba0d123415e55831cb33ac1560fe63922739bad486e8c287586ea86b691a09137599364244166b6830839c2eba20b339c23e2e98622e69b52489ba4c831da92d519)
(br 106
(br 182
(pk 7 11 0x1ee362b58598d8a7e3822d6c588f9ee7cbd20b93fcbf859ad6dc82142e4172739225e88d60c14f6ecfb1a95fda105fdc13e450c286f5b76d4b1e0479663e60b0fb17716369c0993e5630a5b906f5df7e4ee8d0b86d4b761720da6c81f236922feb22b59560f957cbf8d09915ac63c34ec2976372036b4e784796a56b8a519)
(pk 6 10 0x921ee0b6559f21a9684792e419e46a322321324640ff2cc796a4e12543648f83ec8c9263fce102ac9b2443dc204fb2e4bd07b9221f6093154791225c99a3063421f2d49f60f8b66d8abebf8679a909b8ab334f95ad85))
(pk 7 14 0x244bd0a5850d907c9b236861cf92321b961cd92f56d46c2cc33d1f0bd07044d244cd04a8e8922598fb3641a92444ab9a0bd3ec0930eb3063eced8355f705852e416e2ccf711f1665e8e20699f25e8375b31ee5991f08d17a13f174b69ba7d9328d830cb58c7a3636830c916641de37666ada5c84886eb221fee685984c9ba0ff5dddf5b4d950db1)))
(br 182
(br 136
(pk 7 9 0xbd0a9a3e6e818e7f839c872a68f9bad8875859b0e0c739c31d1f3749115306146d264244bd2ac5dc21e374ab54c065264dd58c2903167f9a2468af85985d9ba2be75b0e2965597af49b20bb72c738c7966059891374990cd05999ac59d6af8678679de0a7334eb52d19)
(br 106
(br 140
(pk 7 10 0xd09de2c6738a5a3e17b18f4fd6304b87c92661a9627ea79f631e1f247d4b29e0f92ec9fabe8d81cc5997a176176b98c79f20cd24ce682dd7346cb33ec2ac7c84fcfb47d4f00bd7246d26ce70e73ec1365f9f20bd39cb358d6b)
(br 85
(pk 7 10 0x598f763c186c7a9e7d81b2c79f63160b33649352c3067c81f25b9f6c789f973183091132e4b721b92e41227d9f2f6b42b1afe1ce33c58cb707384cac659816a738da67b1ea1833c3ecf963c63c7c83646d2cd5307d8739665c85f9a1091091234cf06449b2cc7b82fcf73ed3f3642cc06b244bf3ecf958d6b)
(pk 6 8 0x2c887ad61962cd9309b3e43e43e4af2445ac1ce6cb264fc1ee2c8a70f70f729d6b3e4990b73346a457d7f0b5abe598a5aee059afe1267f9b29f8af9172d646c47cf73e587)))
(br 141
(pk 7 10 0x6e43686e8368dd21430c5b8c78f71a64787bad65e9222a62be5b8208154bd06194e3686a7c9b21a216e6c8a98598af96e8c9721a23e43e4d906c9f23688c87c8c20b362c3e46d364dd265c508f96a2be2d657d1f1631f65e9222a60b73dd1f057cb361c3ed1916b16362c07f57cb715f62cb3244bd3e43641668f87c9b23685b83fcb31b42dccb0c316e1562dc650f91b4d93742cc8c853c31d5f465a10c30b70b7364f75acbd265b1)
(pk 6 9 0x264c72a68f84c8c78cf39c39c1727398eaf8132c78cf0993dcab54cb305ac66b62de85c81a76f5632ddb136430c375631a91b93756b177059b261021867faeea98dd06d0bb8da375536e5c526543))))
(br 175
(br 136
(pk 6 11 0x16675814e1a6599ba4cb320b53ac2d473ba28c82cc9133466411e19e5a9d64885e9b13a434c1227597a0b58e72ee1ce5dc5d11a29cb3244dd265a9)
(br 141
(pk 7 11 0x19909905b8ba59b621f66a82cc912e47085bceb059bf21220d9bd27c9196c48d2f42dc2cc74bd2306fc9b2c78e285b8d89261727f9660eb966b58598bb2dc1f26c8bd2642541665ba326a9f60cb7e4049b665eb62d49d2b98538b7043b623624184a870932244c33e42deb59190950d8bae8cae61220792344a9aa1a60b75ccd3817ad6eb932d996617616612261b5216e6c8e93fd1f)
(pk 7 9 0x1f221c386c39660a7306c782f5872328f82345e9f67c81765cb6638611f795b361cb36a46b424cd90bd08d1733225db62d49d20c747c2e4c385c9ce598233069c22321fe26b521f646421e3c89a6682cda90b90b3172334fb464bd3540fb265f905c8d230e19e3ec20433d8f43db12f5a93a56b)))
(br 169
(pk 7 10 0x4dc3a4cb02e4cd7342e47c8cd35afc83e49918f6b41f25db9ad8a360ff0769960bb3fd1f7351b1991991bad48375a91d299a22b787c8659114cc3843fc5bc2558f23da92643fc1aa7c86fc9912ad4b1ef2839c2e473956dd877ae60ff6a4244d94458b0e10d382cc91375b36a4384489b21320bb3dcd53e51f04cb7223e0dd63c63c5cd8b6c45d0cf3e5a93a56b)
(pk 6 11 0x858c1a3e0d5364172859d217a0c3354f90d50619aa7c8e97a464cd38ed0489321d29f8f96cda947c0cd46c1f6559aa7c817a679aa0e1b42d88559aa7c85c9d2f483268db6207d9567c9aa0d369ce96a58f5ad4f)))))))
(br 182
(br 216
(br 140
(br 136
(pk 5 7 0x1660b75bc8f17a14f14e2be599d62ce30a7797a488778b38a98a78c67582cd530b331ce737499)
(br 141
(pk 7 10 0x57c9315f2dc57c16a234b73658b054d6f32c5bc0dadc8a9b565eac228e2dea9ba6183584a9a3e7b89f95f05b9f22be9f82dd77036adea394f0b327eafb565e8bd85b82dccd2e430c5c85993210e2d65dcb3244bd5842cd5f47c2e45ad93364fb)
(br 106
(pk 7 11 0x29e1f2b18af8af83e8b939da124c25c07d364bd39c53cfb2dc53d4709f9f61727387391627e58dbf05e9f67c8c297b07c8fa9f89f85c9ced09260b30d92f4e71f65b85983e4fb70c3bc2cce761c17a73859869b7e3e4fb4fd4758423e9d85a99e0499b20e6d0966047d7b684b311f06441bc732147d2cc6d264049214b90bb177177684b3264bd39c26414f2e53f36458c7c85f91f2cd7b3ed6b)
(pk 7 11 0x3220eac28b781f4bd3dc2f4e774c58c2f4f71ec5cc244375910638d92e460c1f4d91225e8e6738c18af926172234d90374994fce73ad8b064cb32e41c41ccb32f40fa5e8cd3dd1f09d9a60f933471066a3e2f447c5eb0a5987cac67d867d530bd1727385a823cbd2640923a8bd2e45bc5ac64c8f14ee6ba6b08a98678f705c8992cda70992f56147ccb))))
(br 124
(br 106
(pk 6 9 0x15e0fb2cc7d04d8fa5a83ed6305b8fa6c86994e4885cc26c5cac68b8a9848b42498468488c18fab2808f3dc7d2e4af2dc59c2d8619a5166bd85980d64897e7dac6b59560b72c21635956b43c594b391f3dd87)
(br 141
(pk 7 9 0xbd1720b92f4eb03c9ee1725dc58d6b3ecab06c9ee3ac594af875b165bb0e30e0b324c51c690b291f24c594b761c9114705b1ee2447f08f8fe28e2cc2fc7f245c90368913dc29ea18c5a8e75b0e5e8e20c336414e6c85b9bae485e86180fab2b0e5b9b27585b85983e96e6c9ee1f60b33643745eb92b782e54708f0e9b4ab296e45d8734c99)
(pk 7 11 0x5c83897a186216c9a3e1a61e41f499073af61b2b7b1655851cd30a3926d5828e499d627e16abf85c95e698fa30a1ce2be5c8154d906c8fa24932b2966c3862cbd18b1a73aec983ac8bb16c3ac20da03f97273ad630e5b851c26c39c8f61cbd0b292206129ec397a5c9a62c20b71f45b0b096e2f461da516b58c9b0a38d22c23e9666c87b8619ce0ab1fc39cd92dcdd26543)))
(br 108
(br 228
(br 76
(pk 7 13 0x349668d8599aa14e27e64cb31611615dc584532dc0b71aa9f89f91f15ec9966b58fa05b87dafe3c8758920b73ac6585fc2ede502f637afe3c88d82e6d6afe5b89239ac2598a63eb420fa0a9b262d93f0e71912fe14731c1cce714c7d2ccd507fb261a718716c51cb35857750c6d0b0ad616616b2ac58cff64d1b0e5ad6a18b18c3afe0e62bd8b10b14358c50c16617b62da1125c5584532dcdd)
(pk 6 9 0x3e8da34a0eb695a10dd0d0b164088f83f9664896e5e82cd870b0b0e2c6585931b43dcd088f89b05329c23c0d41f69fad6b1956369220d325c59816673ad6368ab2f4d5))
(br 244
(pk 6 8 0x9f88883ecd54fc1aa1f6b190a5997a14353cdd064cab0b71533acb950c2de758ab44416b58d8b1666abbe06e96e316dea8616637429c2dd1b3ad1108f98b25c58cb335587)
(br 195
(pk 6 9 0xd311b1b4858354e70b0acabb816e5eac2c29662ca21e3165bac27588885848d10a5b846d63071475059a7e428e293f1f4b75849937428616b58c6526469)
(br 239
(pk 7 11 0x1612cda114305f9ce59aee2362d66aa7e27e27e8583553f18b27e6eac60b73743a811139c352446d2ce0902142646d2cd770739aa46d3f1110b18b31d42c67f90a222489326e85234213f1b4d0afe37a13236b220850fa5b854ceb4444446e92237a5c84fc6d0b1a222eeb09ba4c8521471a119685ade236222de859ccb0b92cda15ec65c65d6b222b1c123f80ff5dd43030cff3746526469)
(pk 5 7 0x5dd4327e42c2dc5fce59320b59f66aa7eb185385ad611d4264236444352446d06f0d210a444912f4b3)))))
(br 92
(pk 7 10 0x23e5dc0b299a59b7e05b8931f4b332d431773545ac2dc598b38b361cd561450c54ceb1634fc50c4fcd56f43544fcc3ac2c2861d7716b2369f8c581f53f3540d52f4ab1da8db42166062d872f56146c1f65e85acd361cd56149116509d8cb1d4ab039c65bfa0d32dde92ada10cd0cd61c61c17f684b32accb21425c1fe499661661852c6d3834e65a1e5996e16b342598115a14fc7d2acd51e5b9)
(pk 7 10 0x6a8d384456f57cbd0b598646c46c46d8727e0eb0eb46d87444bd0ff16b047956073a3eb58ff64c7d2ccd51b45947d859c54d1f5accb1630ff0f75acb301f47f2dc1f41fec38da5990e8d8156639fe2d6b382cce70b361d1f4442cc3ac0852ccc739d11244dd)))))
(br 136
(pk 7 12 0x5997a16f61c910bb91a2ee0353ac91334136a1826d431240c2759322de17e2cc51244bd0cf0132bb91a7f9660ff2cccd1a419a0bd9fe3c8368bd1ce48966c987386584c8912cd7b614ab04d97a344ed5642ccd085ec9b1325e816e228a791e758b089b0cf17b5dcef2f49146410f33ca70cb1777443ac2903fce75dc758c7859b0a55ab24c8a1834a1e1a27f8eb23461c2ac67a1e16646c29d6f0bf23607329cbb61ceb2f4d9)
(br 106
(br 140
(br 94
(pk 7 11 0x1665fc0816d5595ac14e7d86985f87d94e9f90217b26c4fc5ec62c7d03eb421b4fb16b33c9b20406d1f23e9361a739cb32644972458408f164a70d0ac2739661ce6785842d62c849684584e72cc850e709b3ec39c7dac209b34ccf204d9)
(pk 6 11 0xe72cc7909b2ce2761961363ca3e7796a1ce0e75ecb30e718eb2839cbb0e72cc39c63aca3c85acef0931e415677868459926738924cc14e2c2739666c9721973e44fc23e67ad67796a3e827e499de4cccd))
(br 85
(br 124
(pk 6 9 0x5faca0bf244469b21b228658d8f0a72dc12648830c6d364264b305e9225ca1e69824c24d6b59cf705eaf60bf2862f6b197a4882fc9111a0bf244bd364fb)
(pk 7 11 0x1435958f1bd7730a10f1f42141ce598fa3c85eb0a0b54fc4cc2d416e73a663e8f230a2c6342b096b4fc916e4b90bf05f8fb2cce1af630632660db50f71f6e1a7e0bd8f2738bd8bd98627e18e59b267dac20bdaca7da36099a1e33d930b2a9619e3bc1ce4890a1721e5bd5ed7750d591930e750c172a18b6073b262db0a14e2d6326ac8a18a196b6e4291430a734dc92442bc17ed39224699e1ce2641265f81b8378920d31bc412e4bd2ccd9))
(br 195
(pk 6 10 0xa18b7b0a2c20ff1e577079614b30598521852442663c966d4972193584c28cb8615e903223e9325780fa4996a0fa4cb26e49ce599b21b232e2c25dd6b43c2fc11a1b447c795ecbb3dcf9)
(pk 7 11 0x372499663e86cab207913432c39cb3049826c4b161322499ce598fa6cb2613615e26c7d3e43ec2bca582dc7d3640d943cd329cf92441ce43cd90739b2c989d8c1ad69f87b8af14e7c869c60d6b4fc2ccf907d87d8499cec98b7872c7339da12ccd91f499))))
(br 176
(br 91
(br 228
(pk 7 9 0x598b519a0b34fcc383ec910599228c88f9b21664cb265e850c9f8a1b26ac864c6397a8c8a219a36474c31e12439c39c493d6bf9666c9323a609d9227db2613f125190d307b8fa1ee48966166b188f96307d0ab244b35ecd92f5a1)
(br 140
(pk 6 11 0x9f9d61e403ed8f70c352f427e8f8cd64423e3a8598f72f58524409a1eec297a6c85216a27e31c6c85bd650f0aca4c9d65c86389d9d66685f813663a7e07d364b339c31cfb2f449)
(pk 7 9 0x4fcb185bc6fcc7af6b2ba62f618f42cc307cb52c9a3e0b95ec5ed770c7b525659350c18f2cd590365b92cd85034c7d2d4234d93e463c5bd930d30b336464d596845941ce5a8f211a6c9f2ef9562ca2f41f45e9b21b20936acbd08d64449050c610993657706997a1666cb0adc83e5436a587)))
(br 101
(pk 7 12 0x172ac8738615c3564490bb96a0d08493647d265c9061ade23216f03c8fa498924c8b187258f5ac7245bde35646d64c2be24b0a1b22961ce8c8920365cd63c99725a174c0925e8679b217a0931e4465a12ccb947c2d62f5a91935642f464cc3878c1f499725a736464c099745932ad591b543)
(br 141
(pk 7 12 0x51c7f8f21a6a18c78c7a861f21d63e43fcb31e416663932249265a87c9a90ab3346a5e12e41f25a81a95dc7c91e619728f82642ad590c746431eac863932e48920ab0b93ed590cf0a7132c38ab3e4612f4264264c30c296a6785bc63d6b2cc11962cb51192f4cf64c3ac1a64d87d2f418757c3dd8f0a43dc1b4a76e4993e4d9)
(pk 6 7 0x1b2e4ade15934c2f6ac8ff2cd931b9077956b285e8ff0d38dae49a95bd77039d8f21efc811ec796524cc310f07d23c43c356c391e248558b798723db9364f9))))
(pk 7 11 0x31c8f0d49660dab28558c98c39d62be6e4f90a4d946c1872e4b302dcd905bcab1f434e558b71a9335bd2e48506cba21961595dcd10acaee1961565986a6c8da15936417661cd92045c8fa4ca861a22866c8c38364a712e3e8364b32acb907d16f50c2deac9660da2e4eb0564b33263e46d1590f97247d3649946dc5)))))
(br 194
(br 216
(br 118
(pk 5 8 0x17a7dabe8d86685385384d1de5a8bd2451102ca7591e0eb57cfb46cb9)
(br 110
(pk 7 10 0x1bd2cc2ac6182a6ec8afa32349ce8882bc5985787d966618d274846cf911f0eb4449133415409b46c6f56b3a46904da3644420c4cc16e75b0e4d9d2408cb87bad6232b083e4b31c416675919444912f43642325b9111240ca3088c892d68889a908d9116b5d11a42ac29c8f98623e1863645d0b7abe7f96618e07ba3e439665e830cff0bd1ac39c69a3e1fe27634d5f2cd1124499)
(br 102
(br 92
(pk 6 8 0x558afa32e6a3605524c05d3ec912f42ac21e3c966658a78fb0790ea59832c754640ea8cb5a5bac21f626669826c492cc08f24c5850f2cc7909710f11e17a7d956488594408b28792cd6b6f4d5)
(pk 7 10 0x5e91a0b35ec4883c84992255820429c7b8e246b7a6a80eb61cbd2342ac17a2ca59b0ed69228d816665826ebd9aa3082dd111e4075ac24799617b584d50af823cb332ceb46c7123420c47cd6b4e16605d2ccfb2f42cc356b097a0ba1613ecbd7351b04cd533ad1124519))
(br 222
(pk 5 7 0xc353c5505bd4f3a4388136a79d23491a1aa0c7b168d91136418724d4f3a481)
(br 214
(pk 7 11 0x658b33a42651907d90216f54c8d0a79d22645bd470e92051b1a42343567b87d846966b7a320d59f68c8710afb161c43ec6ad8763c9b01a6c39191c49b0468c5b568cac259a3616f7a459c46ba20ef54d19444910364ab6e41f61367587a1831672be1a92e08325c12620c970d5a5184e90fb1b913f464b724429e748328b58859870d4e97e412451c51dd930e30832c7d8584733a4610f5a511b16719519264b9)
(pk 6 8 0x1d65ac9f9d20fe0f746c2f6b5860cc7ac2e88ba8c8922360555840aa5c869764d90438ab46cf90599ee1f61667bade1860b92cd6102cccf584f746c57d1146491))))))
(br 204
(pk 7 11 0x9b8de8e89597a4e7444734594b0bb215f774e7042d6b0af156599962d636659a22ac85588f9860d30c361d1f03916b1d42e9b25982ce538b332e6182ccab0558b339c2cddd6ccc744491264dd0578a73e44447c9021653542dd111e456447cb703dd8716b126559f26a859854c2cda72f675a32889220ea03a96665a321360408fb3e4930ff0f2598b616616665a1e0932ac24cfb165093174d30358ba59497244d52e4cd)
(br 118
(pk 3 4 0x1bd2d423c4fd3724559)
(br 102
(pk 6 11 0x2ac0e24696e0792e41d4914645ec878f903c9721d61ee5e9228cb5a0712b246821e2ac1c4a73e48d08f0f961c266478ea5c8c211f2ccac82cccb2e47916b0558752e5dd244d50790ff2441613ac9146511)
(pk 7 10 0x16f745190f93542bef48744bd9de8ca224882adb9069859ade31ee886a8c87596116f16f585d116718b3bd194443643720e68c86a4881065b92e0cb25c3508592e1f63ac3d364e90d32321d22d6fc8c21a646476459c3e56b7e461063a324886a4c972d68111464815642d626c810a79d25c8888236469d2d9ab23081d25ca9e088956b588884449711b235b35ed59365bd)))))
(br 216
(br 110
(pk 7 11 0x3341c41fc166389225ea360b0b2a3e848846b2a8d87f8619f61432ac618e7444953646641862dd1b1f26642043e5c10b396e19963d6f585ad654039c492cc2c648b326383ea6e8888f82dd3f0fb16616b31c7d1b4490b596648a362d647c23511039c559668883ad111a44fc9b83ed1b58c5bc16e3fa361dd5acc721c7d125cd6a499)
(br 118
(pk 4 5 0x7599623e4fc6a49f9f61a96d46a5cd3ad1b)
(pk 7 11 0xb79f217f1c56103882486a91b1c47d3e411a46da1365b500923eb267c82e5bd68412629c7d038a36354910c70b5ac23f93207d9364282cd6b1f41d68d834d1b1aa559225cb52e6821e57db32860d56a45ed5f46c17ab085ed6146dad3e46845848f8b5b7ad481865986aad60791225596ed482864b8fe0b335417ab08af2dcab1f436626e23ed9b06d481240925cb4ab082f4ab46c2cc2e4ab3547d5ecf9734cd)))
(br 204
(pk 7 13 0x5ecf95842e4286d99f2ee82f60fa1596d47933cd1444ed0334ab50c24433ccd46c08539c47d1b2449908583acb710b1d6ca932469195841733fc3fcab24468850c2ac7d39d190ab0ac9867f8618b18ee92218659d592ac2ac1c8df8408c8ab2eb8564489560725990aee8c99b56f4e7254d915f1d61935ec2142ac7d6cc31c31caf09b8d6558da7382bc911873ac2bc47c47c730e4e76b499444dd)
(pk 7 13 0x1610f90810f961cd91196a5bd0b91591846c8ac8611b21a8ac84fd7718e2b287bc210a0852ad591a11f4d9355b50584584c77846c9721d92e44d119043c7b9227c86857b0cf0fb5bc7a5a1365193542f65c8caa320b9245a95847d7340ab46c1d6498022966bd96e3c88f86ccb35ec917656107d07f9663c89135417a5581726a57b7e4b70bd97217243c43c7b922559aa7cb9a6684a818ed487933c12a4896a0d125559444ed))))))))
(br 108
(br 174
(br 136
(br 177
(br 115
(br 110
(pk 6 11 0xf634874819ccf2cc810ceab233a34956060dbd1a4ab04097610216b2043d98e5980d2c5b7a55b7e2f86f4ab1663a92a0b7734332ac8725b499)
(br 159
(pk 7 10 0x5acbb1832ac2acb70d53160992dc5c81bd60d8b6fc952ec7d0d092a31a2d660d9126c0fa0b9684952ec393a405c9265d8eeb06bf8bfac21af1995fd830d3b061e560cceafeea8ea2ee1956bc376f485f5ad8b6fc13624c7d2dcb3)
(br 103
(pk 7 10 0xacb2230617612a598c8972d38e4ac23e85982864d8339664a97218b2e40cec1b5e558c596d1431a162dcf1b4306d7826c59b3a0f62bc2bc9b254d501c92a5c8fadf8316c185c96d685a70c88692542cc5ecb91f4166488c5972d097765c30c214ab16119cbb8fc8618b31ed836bd0f)
(pk 6 9 0xb91617545b45b47d6fc1224a8d518b30e6ccb957c13325491099983254b90b95b50f023cbfb56b08694b946409ae686747d4643a41021f4b76ac6848cb06b092e34e0d572460d995fc2bc684d391960d612cd77))))
(br 116
(pk 7 11 0x25c374b70dd1615dcaf19e15e15f2c23196e17b684af8afb06167254644b962c2540fad0972b099e898254b905996e16e65aee0c71a45e825c7d0bd0fa3f8952e4cf43c2ec6181910e46fccf2ec6192a3e82542542bccf6447d34aca8578de9ba2de2d65da7eac8b081cf12ec892a5da7e17b25c68430d91254cf2e4ff)
(pk 7 11 0x132578344b784a99eb383448d01acd119c992dcc303598e19e30c9528c26411ab9828d736bcbfa6635e678b69872fedf85b8245a7057b7ed782bc9531c6b62c1a24684886fc39254cf09914b344cb50c32aa180e8ac2dfb5e232d8b2ab782e6488cd765a159cab)))
(br 89
(br 115
(br 91
(pk 6 9 0x4c8f2972c38489562da159664ab1594fcdd0655992646a8d384b9bd1a61a6306cc8afb0ed08c18b0ae69fbda32213ecc86657734c2bec88914fc812e47d)
(br 135
(pk 7 11 0x2860585772645c8fa2b2177734390cf0409aa2e47d2bc5dc61469c7cd4360cbfbba34e172af8c1a86d28ce4ab323322d23e86846cc176b0b06d7a8631b0e0911321aa338bf93323d5f17726618d5dc2eecca6647aa616961c5a57f50cd3)
(br 58
(br 223
(pk 6 9 0x2bcc70af1912d47d13f13f13f1a6d398e34ab081568c92ae8922132b684a84aa662ca254488d304ab22de8fa30a2fe614744676649f839a5b4852444d9a6f486c4851990799616445dd992bc7d464b9)
(pk 7 10 0x119664910d307d072b08d084fd9158415ebfb321a76440fa3384a95ecc8725cbe619931c2d65fcd32c23d22fe2c224972cc89ad282bc724c896a3e8615333d21a104a872578bbb7acc8fa5c9aa0da0953547d014c957449100ced38d56447d2e5d5))
(br 223
(br 36
(pk 7 10 0x9907d0399364a83e972cc8ce9612da2c216d6c4b9464c383e85fcceab21aa3e92a09f136e6972cc8f20e612a12a6a8da0b51192246a9361322325c82e599564391f4af069daf60c33a60cbb34e306e1ad63660fa1c3734366c8bca5cad6c582e5b302eb9a6b56b5853f)
(pk 7 9 0x4fc2e4316a592acc85a8d534c037ad64a8722861aa1bd2bc950e59909134d3304997217627e1749113f2ac15e7998e0ce5c92a8c84f84c8de1a633234da71954fc810d993e19d5acb4959254d50910338f24f8354af02987b2bc931a1165664910e40ccd32e47d))
(pk 6 7 0x28610a09f3547d34c2ee07d47d7f6cc564464f4b0a1323541f4b95fd834fc5dc5fc23ed0b4e1ba1baa1b1ac3831a23e29afe2fe07d47da761db34fd61)))))
(br 117
(br 92
(pk 7 10 0x2d427d616146155f023d8557d6516d19130a7655f5fc2dc2be43c4b96e27ccd0878721221463788992e5b8316c38bba323793e3eb3205d8d9b16c3869c671463f81f48f4649f0bd1651f42f4644c58571f46f2dd3f0c38d997a0a63ca2762fb0e4647d2dcd3)
(pk 7 9 0xc184fa8e1ba32a3eb3228e1736b53b34c2dc27e6ac6927c5a85b47d2648f1af33e3b2bf82442dc7d265990d5a7651cd313b04f93b24dab0cd0b70e5474fc810910b4bca0d5bb20cd27cbb69d856cc30c3564793e0fa4cb321472861460ee269022766ac62d3323c9f34d53))
(br 121
(br 159
(pk 7 10 0x2dc6681f44b83e8970e47a5bf04a97f25dd964425c6fde90419cd25dd9614b915912208525ccd04a922334c701c92a097156c299a2ce6cc30ec8b7e3e972cc84f8e6b322e6c88b5b1a1222e659c950c3acedf85fda704f92230e3ab420fa4c8a60c290266827cb51a114cb9075dd0ec972069c7d665e507d6548117716a0b55ac65573645f90e561)
(br 87
(pk 6 10 0x13b04ab228c852c4f8831a4c399a0de1a11f49f2f461424c790a585944fb82c58c62ca1c8facc86698e1962eed588f9ab23c3349f063585114342cc8fa0fa27cbd2e561)
(br 60
(pk 7 11 0x17f30a13e17f27c28cb72e58b06754b32e4faa62fe1a125d1f18523e12a0b9255a56849f584342c28d39d962c12233a615a7334c70685a73342ce4a823e33b4e66bb2b0818b3359d0cd614810cd31c69c61427d8b6ccc3972e083489103e8955848f04892a63827d850fa5ca32d5818627c27cab0d419ec29726681c85943926473461dc118b0735bf27c144b75dd192e47d13b0c76140e4910678722e47d25599)
(pk 7 9 0x15f2dc13e55b160911724aaa613e08a8fac207d19a4f84c820ccf24466ac20c2aee9d84f99a18b1f4488cd5848f19f09f76c1fc5ac24466b868f8b65584a820411ecf8eac299a04fb8abb8c582d99ede85ce151733fae09cd6847d2e599))))
(pk 5 7 0xb506a92e5c859cac92a0fe2ce4a97219e2dcd344c62c1726ab0e09f2d426cb934d0f))))
(br 210
(br 23
(br 117
(pk 5 6 0x6ccff1b30bf1765eac20b9335990b50b50b51b48f0bf085167224b92f4d3)
(br 121
(pk 7 11 0x2f4e786a19acc8cc8ccac216f5846ad9900d4cd2dc23261c4d0c7254b91e406590247ade584af5dc17ab684799a03c91e66ac219a34cc705e8cd20430c5ab5e0d991a5b9d21a15842359959cb9614970b90b516709557c66972172cc8f210214e5e83fd592542f4b92bc2f42f4b934ccf)
(pk 6 8 0x30e5a56113595087b0a5bc234ff1a6ac86983568992a6797218617607b2ec956640cf50c2d4b72ec790b716a19e5c9a60d526c3fc264792541223221d2c2ab24a95e1853fcb51b4e7)))
(br 34
(pk 7 11 0x1fe2686aab22b2b4815e4a9726783fc25cb90ff0792e4b507f8b96648792a5d84b9a60af22416ac2936369ce0af664584172cc85c8bd5851f16159c0cd5dd990cd58569063abe19a17ab085b9fe8f8ac8ac94e33257c17ad995e5cacec292e05e8af2549119a0bd4646645792a5c99e7984685f97a1ce408539fe1d9584584bfb0a5c82ec5f8a199a7f86148d2e43343359d205990235851872f4b934ceb)
(br 117
(pk 6 8 0xa18479fe2ee5fc764bb83fd67615b35842640bf134993fc18561c8d2e423417246b0a40b3204d2dc4f8564b523c16e428b50245672fcbd58411a4d8bd2e4d3)
(pk 7 10 0x4ccff1595a41725e99e15614327d9903a912332678f21722d42d4cf34c34c159344952bc1aa4d8c59d13321328792a5d8b51b4e70e93320685b3585850cd06899a5b8c2972cc8cc8b092a12a12a2d4b95dc32c2449503d00f4812d48f2e5852bc970669721a22e4b50e90b934cbd33cf3))))
(br 221
(br 34
(br 105
(pk 6 7 0x159704245872645dc2fc9154c3a4d50cf1120cc9e69f91a07d2dc33cf329c2ee7983ad6f50c2fc678615993cd6725cb9)
(pk 7 9 0x67843cb939c30a0cd204614b92dc970b502dc97464465992e4cf3cc20c898b788d32c1322e47d0dd25419917c7b05dc5f2e4d5704e70489777043358505ab2a1223348d584382c282543933cb93ccaf02f92a1192e4eb01ecb70b72e4eb44c2bc20cb70af0dd2dd6102543925c1222d82d92e5b8614644e92343a46447d0e46cc7b2bcb93cd3f))
(br 105
(pk 6 10 0x33c8986aa2e10258417cd11650b50fa2f4af2e41325b847cab2bcdd0dd11e2e4cf3cc27c4c847d3f0ab0ab4fcb534411e4088f8cf2acb939c23c5bcd896e29c2d416d66d8b23c5bc4ecd98be08f33c6b56f72d6127ceb)
(pk 7 12 0x13e1e639d691130b93cc13e5c85c9e6cc99e0d51132e4cf06d05dcb92044a8fa2261baa195673832c9f029ace33cb90950ccb0a1d26784a9ba36859ccf1435adbf5bc68cce866b320b96446cccb17c12227ccf1e5613ccaf0c59ce17223c29c67a26758344b707d0af2fe8f81f5e502991ac2ace5c867804d0fa4c9025b85b84a95e5c8a60cc985745676fd6f1950b70af2e414c2e48d27c1f4764b92d45f0ca96a16a2dc8d1e5613cd3f)))
(br 117
(pk 7 10 0x1724b8104dd2642fc29d5317f2e4bd1b308f6841856cda13fc286d9aa62a62a6a1b164f8668244993fc1871641bc49234b9099046b0a5c902cc83165cae611e2d42d4b93cc2dc5c8234b92d4810c59725ea7e11e0825a85b8b902087381e91e5cb0a5a9021362fc2fcb70bf136408b92f4d3)
(br 121
(br 223
(pk 6 8 0xaf91f0898d124c3442f4b927d6704d8cd2dc05f345992ac13e488d134c44caf3742eeef8b0a3e38203b93e579221a1584b959d3f)
(pk 7 11 0x1026684a95e0812d4cf0cd0cd1a65b84a95e6e82459d09d84c8912dc9747c12a3420685b36c5e96148d2e5674fc336c28cd0699561ce57a860af374645590dd12a0914fc6cd852ad9959c6d19f1a161c2357703791a5785a99e0812e459c950910b70b720c0d24a95e5c91a9f8334af04099a5b9ba2ce16e05baca2d4b959c5f0bd0b9334cf09f0cd2dc12a7f95e07fb962456705791a669566e83e0ab17f2bd430bd0910af234614b5335671b5d9))
(pk 7 9 0x1330cd28cbf02499a6586586b58b28d8713309950c132a19a257851a7e1562fc27cb911f33a19f6142dd9d13f30a5cb825a85c8bb15e232bb82e5832fe9f92a0a188997e0ab50cbb19c9502dd43113286bf96d2ac99374e7)))))))
(br 161
(br 180
(br 89
(br 176
(br 123
(pk 6 9 0x2f460c9f28c1951f4bd2dc18a13ed99e630619cd996e0b731a3e6b998a69595204634d285cd6b38e0cb2bdb366475425412ac1b8f0696d684b90cfad61957658711f60c8f)
(pk 7 11 0x1736bce7016ec698a659e618b39c60c3ccc51b362c9f0204c5634cb09f1ce708ce1ce102172659e65782e6629e61951c57958d2e6738738879bf2dec58798cf84fb2ad9871c32dc56346bc70ae6cc98a1af6cc77465b2ad08ce1951aa738ca8b68b91d427c664d0972339e657b0e0c5adad08c38cb0dfa2e5b947654d3))
(br 206
(pk 7 9 0xf31a60f534c73848818a4fb86339e619a42b3218765c8f87b86293e43d8d08f18d30edb861ccd0cd65d8b2155302147d39c334f307392a21e62b320a39ce3e83e8951e41f42d4669e64095e22e0b5081564bd1731f4e734cd5)
(pk 7 12 0x1e61024482443cc790ea7a8c18fa5c82e58b3420ec9e6668738738738faf28799ea5c83e8679e63cb321a161c3d4ab34c850715872e4e904d9ce10f02e8f2799727a9aa32a23e32aa99ee1951a12e432a55b626990a0e734c0fa10f6ddc9655873556d)))
(br 122
(pk 7 12 0x27c2dc8907d58b27cb90ff09f0f77b5955b409f62cd30449a628ea98ff7b45941562dc895ad996742a6ce8b59a105b8ff5ad9d6643cc2e41565c9fecc8f212a16eec84a99914754d9d34c850f715e0ab6846d0d1912156d280d3245c914da11bd0699222ada50ea87f87d16523ded2441143dc5d2e5a17044cc628678ff05d3cc916749f0b59460cf43cbb254d5)
(br 210
(pk 7 10 0x1b10eb62c306f28bfb3acc85c9d20d3204654204c1a761ce55ada15e0e734dc333262d9d3543dc7f8d1ade5ec1d6b7b16b085c85cb321727482e4e9057b9e6a8fa0594cd62d990af1993dcac9aace8b7874b166645acbd9eeb088a0e92043dc2fece85fd9d1e5993fc2dab7836657b3a386b6afe19a39cd7b166a8bd98b18b5b43ecbdad634262d955842f)
(br 34
(pk 7 10 0x11f60de52e437434c2e5992dc851993547482bc8f9e615909f334f366419ec5aa60b58f71e6f58fb29c1ce3ccaf15925cc53559d05d9ce32a748306738c19d632a79b6219560dd96646ccb5832a4b96e5586ccb73ac334cc99d062ba6ca9e6c3839ceb1991b312e66831587654f33dd61)
(pk 7 11 0x2ad835bc1badeb161ba3163a5e5634366366c59720eb0b73cccd016e32902f2972428d19aacc85bcf70d32143ec73866dc51c96553b3556d1870e762c1e6df98b54c62c51c1a66293ecf873a1e6ab3a30e60c664654f7684366c384ed6f6846cc6ccf71b361d832dc3328f815ece91f6558751c11a1ce3dc7b79439ce15ad61)))))
(br 117
(br 123
(pk 7 10 0x3065fc30667ac254c2d45c8a5afe7f87f82e9723b25b8bf85a8da1fe0f52156f187585a507ab0612e3cc2962d9febfbb24082de2b84093e7982649709760cb72cc8f0b50cf2e433cb09362fe4f85fcb326418abf83157f664b082644daf60856957f17f27cff2dce7)
(pk 7 9 0xb085ba321532ec2dcff0cf93e7a819aa997659ae60b721472c7642665bb4ed29febf810f2cc9939c39c5f0c1a1e0c19ce8797f2e4b70bf93ea3b0e17f69ca38bfb96187665a10b918743cbf9ce1874ec5fd590b79e61a116661d6f4ecb723cd3))
(br 110
(br 127
(pk 7 10 0x5b8ac93208d040b624c96e7b8468950c8b5612211aecb42b08688ac88d134075345cb26c992bc32c3164c820c5fc7317b1fc204a3264f72dc2543625b86843457f6fc6646d0d12d6b69964c95e7a825cc30cb98614b1964c9a21862641971d4cf28c952bc057b2e6792a18a07f234d132c3141672bc6b30c1062047f32c992ac5ac0cd725610c5132339560836bca3097035b5e4c8106d79326584681063f86b6bc992acd12dd63)
(br 85
(pk 7 10 0x7d85b4b095e1af0e0b2aec96305fdaf56427c61922cc8ce1592c6688b72bc9939c39c27cb7b2e37e1a25b8d396f05b0912cc7aad68f8ce9730b3b3a36619a8fae64093ecc809b2648127c1024f85ba3edd85b9ea698418ac96b25427c2556f09f2deb08b6095264f52bcf3)
(pk 7 11 0xbb27c64413e2d65b932cc85387a9a12dcd33cc29c705a11c11ea4c9ee07d07d59c5ac17cf35bc1ee0e758caf655af2dc3dc19917cb705b8fe3dcb33cc1ce598d30b70d32ec2ec1ee668b6dd8798f70f75bcb36849f0bb09119a34c20c335a13dcb316b0669ee39da158ccf205610539e61460369025990a17a2d637e334812cdcb3dd53)))
(br 103
(br 208
(br 122
(pk 5 7 0x316b682dcff67443c334344b73fc2acb97641762cc5307fb822ac911172e414c0e4e4869b7e3e99d254d5)
(br 177
(pk 6 8 0xb9a2e0a3254ff17b07d5ac28cff3dc0c5af64a9720935ec2ac2bcb343c392b69af16d62c07d255975edbf354e7)
(pk 7 11 0x878f704a95e0b9254d33a43160af3fd7b2542e42f66fc7d2542e4659ee057b224a91d069b225c9d222b4a0d343c2540c63e8b92bc2e4b985942e5731f4594b392acc84a8b08d57342e5c16ac793cc0b91f44a9aa34c6acb580726a95ebdb7e17212a2e4d543ce704a97204ab063e82999a07d3348107d07d20c1e4952e5613dcb3)))
(br 222
(br 106
(pk 7 10 0xb31e47b83cd910d3b160f32cd915b4b505c9173d42e4e72ac2d60ab5ad8316b30687b3203e9a65982bcff2d6b1b224a82cc7b8598f23e8ac97a2d616b65d6307a8cb8fab59a61c22f443c2cc793342b62c14e1025986a16326c32c2e6799665a8bd1f4043d9960c7257b6947d163234952bd9d)
(pk 7 11 0x23e5b8e718b54c346b18102e496a334f53fc3dc081172172cc8ce79860c8f1830b68d2254b920cf72cc3343359d195069b165b5e96c41975acb7b161eec1b327a862d990d3ae6645d90b998b69c1962e48112a7f8644cbb161a765d7b5adb158c8502c6579fe163254b9644e9))
(br 177
(pk 5 7 0x5ec2bcc6868ade32a2cabdb7e3222ca634ceaf632a30d7369cff)
(br 123
(pk 6 8 0xbd03e97a5b8bd86596a173306b09663682dc2e65a9fe31a1663f8952e4850950c6af6d28b98c6af62e6ca8a3b0659ac2418bd8b7851b06b084d84d83d47d28c95354af)
(pk 7 10 0x3fc16e798ca82dc5c9e6c1b4a2280ceae64996a7f9ea2a632ab785c82444784a972d290633862d7b39cb30ff16562c2dc146559eab987983ccb358432a7f85b966b98cecc860c7f88a1733fcf50acaf61595ec60c7535432ab786589b17b2de4a9aa0b7b224a9192e4f319519509b254f30ce9aa7a9fed58cd8cd9720f53fd6f664af)))))
(br 123
(pk 7 10 0x20c9304a9ce2dd1f2143d5990e685b47d265c516d12ad8ade1730493447d16b1c760c38ec38fa5c82049f0b58fa314b73340c18c191e3e932b684f82dc7d025c5d16b114b731481335c90c502492a5c80ba27c81314cd76561)
(br 121
(br 87
(pk 6 8 0x5ec6fd6707d27c2f453865932b78d586ad475bc8f059c4093eb09722d635e73859c7d19a3c80fa4097a1021d462cc883cb0e3e972f681c870cb58fa4a81363e92ae696d124d5)
(pk 7 10 0x4f96f0b089527c9305cb8a1327a8d5823eb9b8655b9a07d07d2e4cb025c7d0ab314cd173655a75859909f034ee8ac2bd85c8d55cd1f1c11a51a57342046ab82e4ade09f35411f5cc9f3d43156109f52c69c59d7311f6749561c2e427cd50993d4356b788f94b1aab9b9a0c532c05d1f46299a1d95cd9569d6166479))
(pk 7 12 0x5853b1ea11f2dc2e68b9d26984a96116d0b69123e932063204e08f68be17b52c5ac9b124d506744a8be6a86fcd526c276bdac2d785581a69d8314ab2dd7366434eb98dfb0e30ebd8b68b996d1f403065573014c7d1cd836646996eb082544d8ab5cc2e41565c96e30e0956ad7b6fc793551f16319960c13319d0b926d9769d635ec18c674264955ed8743ce7)))))))
(br 176
(br 91
(br 140
(br 194
(pk 7 10 0x3ac166759220d58f2598eb07593e469721225e8520a35dc356bba6e0e12ec0d33dcbd6941727b85c99a59b6e2260eb3345eb4a039b625e966c59121023563066951f5b413e269c23563b2224f72f42343dc790eb1fe1fe9b8c59664499a19960c3ac0f21d5833dcb3057b3215ec883a88d715ab2e449)
(br 187
(br 206
(pk 6 10 0xce3669fb560890d2986e78448b507962c32caf125ab13f306e487086e85adb320d72434b08b8a1a99accbce1bf34a31631659912f284486948962dd10e1122fa8d79f51d716381e09655b1)
(pk 7 10 0x2e6c586285b4e48a3bb2d5b16d28d582dadb91236f04bce2e6fc85e8dd1ab1fe16704912d8818ad8a3e39e18ad28629fd6c5ab765950c58c5b660b93147347d19a59a3e0ce112708c58244b333c9b8ec8e687995f08972315e7032a3cbb226c4513e38a3b2225dd2cdb16ad99))
(pk 7 9 0x1bf18ab38bf8478c53dd830c1ace045314599ee15e0b36558b18b5cc3dd8333c0e72243e858c8131595089334dd6bc18a31659ae60c558cff0698634c558d7f02058b2deb19fed385fc34ce716c386c596f2cd470b18c697a31a599ee1a65b462c2f4b6b3ac6870cb347ce75ad3f)))
(br 228
(br 112
(pk 6 8 0x99062a7ee7859833a3c9664c8fa09a0bb8ccb064c9663ebea0fa31413462c598fa0fa3fc758b3314915a40c5aee2cd9d33435419a59b1613f27c1771bc732cc991f489)
(br 102
(pk 7 12 0x5585187d2240dd3fdb30dd0c5245990b507d3147906e8fa1e41f4679025783e8519220fa62a7e7984f88903eb4a1774ecc52041029bb0e0c520418a9b8ca2fd3f3ac17a17a308fa19e3c83cc4d02e8fa5a867453075b32ec812e26c23d6314c6509711f26c456842cc2cc9f12e2e98a4081a24b88f58c1e44b8135a5204b3224f7)
(br 182
(br 62
(pk 7 10 0x3221877159d0c3b3a3167d44cb22d3817f3ea4c8a6c5b5a1ad60d6902fed5966c5861c59b8ace8356166698a6c58225a361da55dc47c4fc2651f16f0f747d830d50d17d4714c517b0c645c37413e27ec89ce6895e4cb162989f8bd9322f660e15675a1)
(pk 6 9 0x1a8b18ba33a694204d2ad25a8d899d23e05d22ed098a08162c204651663142051d59d5dcdd2642d24fc69c9fb423ac970ba2d20bb58d3f09b13f2cc28eb48a3aee13e2fed3a7e7382ccd33ac972f491))
(pk 6 12 0x5eaeece80b325c5906bda727e4b8b31e63ac4d684c513f0c88fa17a759a61690599d61471357725c3518b0bb9a63ccd106bd8b16f5ed7783441a7d5772647d6945a41e6bb93f27cc579491))))
(br 180
(br 89
(br 204
(pk 6 9 0xf210218b174d28fa08919c7099a488b38b798362c2dec18d9b8ec28c38c3830eeeb8ec1c2a30623e695b718362de51f4b90f71960723e8d68f288a3c82e6c38fa05d2e46543dde5334792043cc75897244c5)
(pk 7 10 0x32cc50c5764d0835ed9b2a67435e62bb21af6cda119c2deb98b79a162c62d7f0c5afed99a621618b70ce71ad5fc2eece84bb1a30e6743ac4f98ad0b669f85c8408b68cd0cd2041a6d28fa5e8635a52e5b70811a52f435ed996d2e5a11730751e417a5c902027df32059502e677481655b36840cd6c4817645d314f7))
(br 133
(pk 5 7 0x970c516b62ce70bd05e9d23e8c38678973cc916542344b85fc675871f4e75b45ec26c970c532ccd)
(br 210
(pk 6 9 0x1ced18518688d997219d0d4cd3cd9904b8eb3cc2d6ce9467b8bb8ab0533acd3073a260e70e12bc19a798ce48b3233a17a0f2204cd3ccf71145dc70df50f33dc5ac32a62b422ee5fc5fdaf51db30d1a8e1123856b6742f)
(pk 7 10 0x813ac25c7b95616b67461c8fb065183856b02f95ec383dc678e15ac27eb59a16cc530cf1ba559a63061836551f0af13e187655676fcf30665873ac12e738f72ac3a46c4d0b3a898628d686cc8d664b919d0c5664665b13341e44883348112212e3c8ce1475dc59d836c5953cc45))))
(br 236
(br 102
(br 195
(pk 6 9 0x4f8790c52041667b89b8933ac890eb059ad659da11af0469bad0ae634a03fd67614936843cd8b08108f234af6ac49)
(pk 7 10 0x5edab17f51c36eb38d79a765469468c36eb3ae6ccaee1ba1027baf6d08f297f09f0f234a40b0a0b30b34fceb16304d2ccf722411a2f668b42112234830374f3234af12412e7984fc4b98a4083c86145d09f084812342cc2cc9710213f1ba4f91a24826e9f9d604d694f7224536cc0c5205630174b32e49f9e60ca2cc3c879973041b22684d2af618a13f315a158c813dcab))
(pk 7 11 0xb326c6e8135852d430e3dc2258526cd297a0fe0ba2c65590262832811a4fb2a629f50652ac1346a8c297a0f28eb2f44d694892443440970974fda13142347b8c291e47c51c13f6cd85234eb0f48104b98a2ce33c47c6143525c8d1e409a17a07226bca4284b84b93e16719ceb2344908d1a159c075b165eb4a235e507b859b4a5e8d098b23585224b9))
(br 204
(br 112
(pk 6 9 0x2e63ac3ba488264b3135770598fa1663ac58cff3153f04cb3a13f1832cc990678f2306306b98925c8fafa98500eeb56d9aeed28775774dc9f0cd0bf8a3b5e1aa9fb6e1ce28e39d3f13f13f39c3d62c7d2cc89)
(br 102
(pk 7 13 0x51846ac61ba0f204fb8abb93f1d433c33c5b02e8fa18a734792cda1059d3f6ad852e403e966d2807d2cc2919ddd0d49101f49719e19e25d851ba4081a23565c8a64b8249ba4f91a7984f9370bf2cc08ad282b843c4505325cb92cc6743147f18517718ad58b982cc8959da114c8119ceb0f30812cc30a22429966ee83ac0451e5a72cc291851b72c6f2912d2858c1632ada182481314f7)
(br 92
(pk 7 12 0xd09852049702e84d7347d5b11e418b5ddfd0468774b30fe3ebfa18331655b9ad081d64f91ac28523da3fa42a11ac2b66ee9123fa30611a1dd6cc7142cdc761c7d7f5a10e391ac280e4fa8f6822c2ad08fa13f13f3ac9f234497e462c3e80fa599ee8f8205771b32ee2985bda72eed2c2231623469c356e7aeed29120f20c56cc4fc5ad3b3cc8d615e5)
(pk 7 12 0x1a56745de110c53ea7598505d224374374174813143cc114638d793f2ee6885cda123efa82cd736cc3bad08b7835eb1b42eeae6c3932132628fa34616771da130a0c530a4685cdad1a509f2cda11f419c11a4f8b618a27e25c698fa599d6e9858c23eb9bfa61462bba38e2de5ddab795a724595))))
(pk 7 10 0xaf204c50992f43140fed89326e8b983426eae63f86e86eae6c38fa27e6146344fc73c9d91ac2b660eb1b316b7d53f1f427c15e4edb36148d64427cb1817a4b87a12e3c859d851d60f327d3f2342c6738eb1914fc7d6cc0f2598e3846baad9871c972bd87684b9))))))
(br 116
(br 92
(br 252
(pk 7 10 0x13f16b21efab1a18359c60d3b61427e2d6d2bba0cf2140cf5ad3f25430e75828dbf4fc7d7d459c4fd3b61591027c8131427e4f91a3ba7547d08111a2ce4b87a11a0fa2ced993e3ea11a31a5ec93755631fc71c3cc3fc79b66b38758b37141e634a4f91a0f34fc6cceb1f5d561c1feea8b3b0a2ce1feea89f4fc0b23789f88139c13e306738d31bc13e7984b9ce4089a598c58b987fac6ea97b13f27ccf255a1)
(pk 6 6 0x5acc185ad8d09fbbad08678c6b6615e16a4a9a6d2be21aa13e9f8d98c58cb34da505989da7ecf8b782d49534da5795b1))
(pk 7 10 0xb7828e6e8faea8a390b1470c2a16e79a616f3fd636c415e4f8dd0c508537499042baa5e8b18b1b222c65bdbf0cf05dac6b9ace3eb421a52d409f32c813145cc2d4530b5254164408b506a94617769418b27c7342dcf254d3057a8e09731432da142d871f569))
(br 121
(br 102
(br 204
(pk 7 10 0x2ac13e5586789f1d4b319c23e276c29020b36847d0d5b0a1ab614750a31f5a52e41e40cb2cc558f2b487f816c229fe4f92217327e598af0af08308f1a22d9664f8858dd0478f232cb305991e1373fc59dc327c2ce4f865bb62d8ce559026280b6559fe0cf2e423eb79560fa2e425ccb2bc811870d12e655855820d3f2bdb30679721721e49f95e4985c85c9d64dcff27c8d)
(br 228
(pk 7 10 0x57ad60f70a3892c3b4a3681fcb36846350a81a27b89a30e6847d6948101025eb4abb8d38f206ccb362c6704096657b0e05e8fa19e06a598f20fa40b4a16b2d230ada7b96a1a169c0b35dc35659b6633b0e31a64412e1f4b368431c558204970418fadf966b6a7e48815624cb31e42cc7f92213f2cc2ccaf09f95e0b51063e9664f84f86e93f3fcab204c5)
(br 180
(pk 7 9 0xf89023b2b985c86889a5e85dd951957c43424fa1631a04d205950790c52059d062b2aec8774910b9bba408db897635a12cd3f06e8c216b63404d2cc81655c503091a1c314657b8ace818af88a32e6cabb215e3aa774b368587)
(br 195
(pk 6 11 0x3561021ab614796841d6d2827e24c9f315950b30b306193e02d98a4f966d98ca95ed5b0a1a25cc49946348c2822849966d28694b32d41665a9021721941dcdd23449)
(pk 7 9 0xd38cf1732cc5a8298b384f862966d0ae60bd6145cc11e55ad659a3e4086156b0e1afe322b5a8e2e66442ac1eb6cd6738629b0ad0a7e32a5ec2cd7f05e966173645a732a3489f8204b927c69434ac299657816a3cb4a0dd2bc4fc408a64689218e0c72e49f1a508f24469427e4f98a409660dd10b6148d0ca98a614812bc696cdab)))))
(br 157
(br 228
(pk 5 7 0x17a695a11a134a4b8579fe488b581668f932d082ccb9859ad69fb1a2ee0dd42cd362d6d)
(pk 7 12 0xc2ad69f89f82cce18cf8b34fd7305e8b334a0a72f5b1255776542045e86153f2343224689227e0b330a9f8924a972d082e5a1018a34966cab661722f5771a10ff6946cc758d38684bd2bcb32e57b6ac2f40f75acd097202e659a7ee98f7685952544fc4fd6b0b9b2ad0b66b482e6d08bbbbe1861862cc7d1fe040b4259bbe4a816648b0a04f8eb204b35cdb365409f235852e605b2cd6b0971a10c5174b30f40ba5982bcb377c952e599))
(br 179
(br 202
(pk 7 10 0x27e3b227e235856fc5cc0c567d85185062966eca7ed5861d3f08f9732cd83027e1c8fa0de0913149f1a4b36ac816cc62c42c2bc48bb2d587649f93e33d7303c92a0b32bc99059827cb3775b31f42ac27caf0dd42c911bc0912ac254ec8679a6578b61733ac3bad9848bb2d596640b420765732bdab0cf694ff)
(pk 7 10 0x16960c7f827e35a3eb5861d831fe34a30ac18d29fe1bad0bb2e892219e342b485ada50c3b162cda12f4684684644d0966b5a7e02f60d6c5851a10774d0b0ad9a7ecc8df86784968441acc8c38d9b0ad0a7e17f694614c382492ad097aecb561d966411aecb420c5685d15ccb9))
(br 58
(br 234
(pk 5 8 0xb4b5a342166d28135a525c18a9f84a89f98a579fe1876151974491059b0a5a4b9)
(pk 7 11 0x3fd3f016cc5204b30bba7e0c52cd1974407d3553f0bbb561062d65cda11f4b48d2985464b32e428e47cb31a117f0b316b3146d3743542bc5993234262a7ee48bf8a3a3e3fd695b404d956b5840b0e598599c5177685990255b12e46847f9875b5690c29720d8b0a5c96634ae485989f9fe1ba2eed2a32e888f827caf172598374c5031c57932a38c5b4259b92b6b5618b5a4e481ba629fe1668cba209f1220ff77c9918b685c91875a56d675bf))
(br 223
(pk 7 13 0x5c8bfa8e17228e3e93f6bc5b4a386353f0af5b56b16d39227e15e4fdd751d7716b60d9d0bf859aee5c82541f4b38347bad607d5ad3f47c65413f1ec951951f4b305bda56542545bd9516d32a0fa2e5b305aa7e3dc264af07d31c17a5784abb25ca8ef29660af42c27c6bc790132b6ade40824c950fa5c95e59b16d5812a5cb320f20f22bc6842bd6d1f48101f4950e4255d90950fad09725982bc3763e902bb85e81f40e4952ccb95ad3f47c49)
(pk 5 7 0x5bc4984c84a8d223e2ccb91951f4f70654b7a8ebf8685855dc744765955cd3f))))))
(br 101
(br 123
(pk 7 11 0xdd7641d6d28faca86e868aeeb6825cb90b99fe2d85a8b983486eac69d98a0578c54ec972e447cd2816d531a10ff37563314cd20411e6288b85317451c25d1f008240b4a2ee3696a4799a599561951f42bc1261a424cb31fc7d2e4cf05cbb218a0c52e4614cd76433c2bc58c9b3356b204d5)
(pk 7 10 0x31426411a578fa0fe28c28c9931563044cb30b30b322599614054c9f2edab3fc22433d1351d770166f28f22e5990599122e4af10b16662ad2708bf83157f04fb66bbb4a18607d2e49f2cc17359c9f09f173664b90c33158700821f4b32049f34ceb))
(br 112
(br 180
(pk 6 8 0x1126942de2de2d6dd8b60cf1ce4a9663cb8a2d62d6c18fa99d0caa7e1836dc89755476c430e3e83686747d2cc9519d0c507d34da524425462d9d225c9)
(pk 7 10 0x12ae681f5dd2e45dc5ddc50a39dd245f50c50b58ab58c2d6699664a8db048b9851d9d5dc166c587f8dac282cd3f17361c17e9f8b311a1b4951ab04a8da59b0aee9120c68da4a98b0b360c2d6ee851c7d2cc3567f84a8538224e72cc7d51da51470bb0e751c19aa3ba244b3abb8a3839c254632cdc51a702cc957d57773451c7356f1cd5ad9107f96b2558d4fdc9))
(br 115
(pk 7 11 0x18a1663156d05597e4886299111230a12e59b3234210f25cb35a4b9069818b6849533d6324430ab497205fb3ae7ada18518a4887d97234a2d2c6ad69d97a1cd6fc448755a10c5b42d2ad20b32242cc2ccc517769569654316d098706856b5ec674b484d8c18bbad6598cec382d45902cb4a628d385ccb4b165a8d8879264b314dc95b47d)
(br 123
(pk 6 10 0x61c3ec8f0a30a323c33412ab1b4a2d6b6912bb854cab0b928c28da55a458c58d6d0ab2e42c65599a9f83e8669566784b84ecbd5b42d4c389d9636547d1470cf5ac2da1672ada1224678b61a1765632e4d3)
(pk 7 10 0xb309d8fa62862866976488b39690b91a62e64ec31c5cb229f94e0fa0851691f4a712e5c9660910fa4b82ec9f93e5c86684fc9f2e4b314db30c503e98ab685987fac601a8f6d0a7e668bb88d66459ca396d13f3356967427c6385d8ce19a5989b84b9669f82e44887575412e33ace0cd5dd6b58cab))))))))
(br 181
(br 106
(br 89
(br 121
(br 159
(pk 7 10 0x678fa33267c614c88ce9911f5bf80c5bc678c6055926668d38cf5943223e873b4e8f886ed86fc5793612a06f2bc7d0578fa6285599a2181bc950af26c306c2877cf4a3ec885b47d675bf0950c547c67ace2db860628de47c7d0f56fcc384c8631992fe3d6ce8378636447d254a3)
(pk 7 9 0x2ca12a678b283e98a6381bca302497223e2e62e6e6b423e9ce12a678ce1852e4095124b90cca3e11f6fda11f46703ea7653b0e37e5bc62cb784aacee18518d0ade0990dece9a11852e61696f59d1e5c361c0811bc950b38ea13b6cc9912ac2816cc50b78b64c9960f526418c6747d25565664af))
(br 115
(br 62
(pk 7 13 0x57c6651f17f30616a8fa7e0f8b8ace867416c95735995dc3324fc6f495734b68b68c892a27e70c9b47c5dc664391771770e55909917713f5649b5b4264e16740e60c8b0eb68bb8578e4aeedeb3a5a93634234e3859d0e1664991bd1bd47cce87088f80ce37b16f4b7ae692a3a81a11655dd9d5644fce1264332c58de91f6440e43221cb7a0ce03d1bc793859d2545f6fc31c2f49b2dc62c12ac885b4c8a3e4da7e08fb92d281bd25597735995dd3b)
(pk 7 10 0xb51851b34fcb902ed8b6cd1d24c33a408c390a18a8e93623e23e1a60672fe7088f9722eb7e3792a19d384b68e684d8e167470ce5adadf8b684a8b69369fa7602ad3f2e49312a19d02d53f2156d26cbd7a44911d0e699d6657730a05cb4e8f96e0bf15e6385dce115ece91f6fd33))
(pk 6 9 0x4cb3a2fe14e5b9ea11e2ee57c5e96ec58b399d17211219962c59d852541f44ab3a7085c8146c5b9a59c953d4cf0891764fc69866833849abecc8449561a74ec618b798d0bb8c6369c24a97e0c30c35649531cfb)))
(br 159
(br 177
(pk 6 9 0xd89990e4873b42e3b1634203edc762da10fb635c95b416f4ece9069d6f2ac2dee68cd5945bd3b3ed91063591183322cc867a6e7b862dbf04dada248d09c937a316306e4ada3e9ce1761f63161a35658d4dca33fd9d)
(br 122
(pk 6 8 0x2ce0f204a99edf8de3360c72dc66b42b994616e1723144a9a67b833cb90951c30b61bf674b39a60d859cd3167255652bcf3)
(pk 7 10 0x25414e2ac70cc6b3a378738e198d6747734c1f45c8254bf60c23ec888fb46b789d9f61a32fe13b2e58d095156b79ee0c53863b9ce6985a84ed6f2bc2ce47cb92ac0ee0ee8f95e0b795e2fb7e05f2bd3b28cf316c59c7b818b5cce72ec9309509533c6fcf71f651859da10b3ab219ac6b3a0ce936678314a331d653cd37)))
(br 103
(br 74
(pk 7 10 0xd085787a9a6c88708f561428c1367995e8f8d285791ace82f67495e15647cf507491a5c80af0e5cd1e44dc8d1f4490ff0579e68f86993716558d8b0e4ab20d329c694af1f43845591ace8be05bd8b6941f4f534c1c20d67a91f1b4ab02ac6b5941a67a81bcf51ad9d1593a48f95e8787a8e1b4a1372bc3d4ab6f434c0f562cd382d85044da51ea698ab05d9ea34a18b7a4f534caf67567)
(pk 6 12 0x13618b5b4b505182e6b2ad27a839c9b58c7d0b714e1912ce578e48b1b425b9ea15e0af6f4a72d41ee3e8912343dc26e1ee2bc5b26c7d334810af0a32fc1eed396326e4d80d5590f4bd67429cab))
(br 180
(pk 7 9 0xe70d30e762cce9560c6a76c2870b3a22866425412a879a6c5b3a17e1f62f8f716f4ec2b25e87b99aceb0ad287b9ea15f62c31cfb03fcf531dc10bb16e0ff3d4c712ace839c3eda567419d694e7254670ce91e3661c2ce8f53fc44c4786298b694e72bc3341025b98a3d40bf28d99674102628629c21563eccd066b3a306b7b4a3d5853dc7b)
(pk 7 9 0x34e6843d599614b683dc3ec5a9fe5189967429c518698e72d42c67f84d9ce5d82de699ee26c3fca32dc530bf05b9ee1f69b9360d339c2ce2c65b97e2c64d82fd852e4f72acbd01767abbacc81f6469720da7abb22b23845648d67495)))))
(br 116
(br 92
(pk 7 10 0x30a3f87987991a26c39c950ba15e5aa7e087902c882f432c8d2bc7f1671635ec9533c10a254cf0933ec2c6c586145792a9984d862da113f644951241363c96e738628498f230a1833cc9559d7305bcaf3cc4fc136255a162c26c64495124e74ecb3)
(br 172
(pk 6 9 0x67433c234dd64432233ac29021c36456302357b6456f07048968433d914dcaf03492a05bb3ab185b96654cb79026982cdbf03bb22b7839d91085b1acea6e0314a36758d0d09a7645633fd3f)
(pk 7 11 0xd28724af4dc2de57b0a42a18b0af7a415e46bf240b0a7240ff26cbb0c313f39c20ccf1025986e859ccf234af644950cb8c582de288fed0b820af69468419ed2b929bb3a5e828c644b52347240cf7e4bb08d2bd911a40cf2359d0234af33c1a446a7ec88920cf4dcb3828ccf0e717b3926795ec89024a8fa17638ec882bc2dddd1f4810136d3a7e0af3cc4cce72cc8131427e7989f84fc994dce72f51d)))
(br 121
(br 76
(br 159
(pk 7 10 0xc68c8a7610a059b229dade8f8614b70c896e47851833a3e8b516c534dc2de5b9fe7a82bcff5b4102ce810262b0ad08858e19a22cc081705c3675910b79a60b75bc33a5ba6e0fa306b3966e182ad911fe16f2dd377cc530b323e2cab3859a760b34edc51b559)
(br 110
(pk 7 10 0xb36642ccaf1c90af2ceccb3a332b286640720e622b325b8d315ee09ea16615e7fada0858b37051f0b7b321564eda171417f33e7b90239a0ab2cc4dce5c12e0b32ce83e8cc8bfb3a4084085bdbb5dde50ff26e9d83fc2ccaf6741fe47c5f0b319d5dde52dc1fec2a76f98a63926841668f8664b9956b38c2a76e08d0857859b0a1565cd99705c51b559)
(pk 6 11 0x634ce902e48b79ee0b7aca08f1f4579962fe5cc2443eb3b0084293b10ddb08f8ba10215e638fa51b322de2b27b86281677b45d2acf51730ab3d5cd665a10af0249eac382442e98a06d3d44966585)))
(br 66
(br 159
(pk 7 10 0x2542dc599ee1690b3635c12d431a5fd6d3222feb48122c89660b34ec645bf2e5996c45fc16ed09fe1661372cda114c3fcb4859c5b9ea16628ccd665bf67430ed085587bae605996e7a8b3aca05996e7a972e0b3209119a9b8134b299a2d5c16743d44ec3d40e44ede92cc492e409170cb305999a558e6833d1f3d4174af8c1a3a59972cc8479fe1cd59537645d9)
(pk 7 10 0x1d91a10ab3d5c10ab7344a80fa5c8c888fae65bbb6055ae6e6857d8b5a5c319c2be5b8a318b19d66462d6902dcf576457d9d6846761c3626351f11f54cb785c8b996e08f16cab6642e60952ad9947c6456f684f704ab3a16e0b9594b319c12a18e2e565244d31912ce5cc3fc2bb3a7b99e1693b23283168f9561223d4a712a4085b83fccd2ad990a70ab2dcd31531561569b83348111f2acb33dcdd))
(pk 7 11 0xbd1ea4a847cab063aca9b85b9ea5c8314ab1b423e628519721ea2543e92204799a6288f95f15608f6ccc5185464b91e4156b797304a97239c2d44a9568f9ee0299024ec6846456f0910632e46fc7d6645b76c0b939c9519901f5c17a4b92da48b8628d3f2cc18e5185a85e8b52540912dcf53445f11f1ee1c31591f5374fc0cd23c47caf9222be33b3223e7b83e8c534e4dd3f75c5dc62c4a8720952ad1f0c70255a11f5374fdbd2cd9d)))
(br 76
(pk 6 9 0x2c67f823c3eb3a7a88e816d9d1f40af2ad67034cab1b5d907d674f52042ac1eac2a1619906d3d4ab3dcb303423eb3a7f8628628559667bab20af3fc1a655ace1ee2bcb33d4dd)
(pk 7 9 0xf52ac23ebf818ecc98a47d855a42ac3850b16f11f02d4cd1b48f2acf72cc102628f707a851aee689120c742c16a34cab3dcb30f70a33fc2ac8d05b8cf3fc54cf72d44967416943c23cff1671660b32e4d32dc33ab199e7a8e10ceb320ff344dd0b92cc0cd2d41fc47829b425c966558b98ab0ab1b4cf3dc85)))))
(br 191
(br 106
(br 159
(br 163
(pk 7 11 0x18533a36666c2ac6386295e798ce8c539230a1f6ceab2ea8ea1a60ea18a409ee5b86cc30a5c8c52acf304a9e62dca36ec1722265b9a61d10cd654335652bcf33d42dc07d1ec55b860b90971f47519ad99f632a6741cd645e919d754750bd0b925c34c7d2dce70a30d996f3d21cb863923923e85789b7a4183644b49ea30aac85abd2ea8ea2ca2accd3ccb3)
(br 91
(pk 7 9 0x58ca307ab3a47cd31ab2e60d3674816640bd3159d05b08f136b1956c19ee0d32d468cb1ab216623e2ccd31cd0c567433ad5bd2b1b4e1720ab58cf70c52ec17269825c7d2cd1f6cc24c26c6747d2cc0511f4c5025cb48fa62966298598b90b32f4ab60ce7)
(pk 7 12 0x4dc1f42cccd69cf30c196632e23e386c19660b305993ef4b56b385784f966669e605993ed5812e59b5634c06d2cdab335a705c87d2cc6acb2a6e73926d9833ab19f62c67b85c85c8fb19b0c773cc51d418a4f8314af6ac5bcd359c18a1724ba3e07218a3a8ca99959c2ce27ded114af6ec0e462a6e05789770c2ce578c71bd831655dc19a63b4e1566741722e88505c8b655b823149f2ccf30655650b3635b30b32c61bb3cc1f4b370d8339d59)))
(br 180
(br 89
(pk 6 8 0x5dcab69421e7ab3a0e716a28e2b2ce92a25851cf51ce55be62de634ce95f61c3d41e4c398a2b218a3d23398771d850e2959316af8ac8708cd7157767599)
(pk 7 11 0x1653146c56d15930e306b7860d676658506cca58b3b32e3b0a228cd870b3a28e2be12a614e16ccd30e3b325bcf70a5b0a1b36146644ccf7674cd0c519b366c2a3a336316346af87a59766d9d5b49704cdc76cc39c1ce62a8e558c6859db319b5b5c30bf62d9d0e0b3637e1bf68d77675990e3b321e660d6f3dc7b6943cc1a660db32dc18323dc10af11334dc351c19d16e4f9221975dd990519967b86743159b27d873fcf5))
(br 187
(br 68
(pk 7 10 0x15f19a3a2d283fc7b99a2c63dc8d67465434ed59b10f72ad850d317a3d43fc1fe999ee66b3ae085b8d31730f76956d1e30950c34cc5cc2fd333dc1466684a9c2b19feceb92156099ba2fa86ad830709ee99b4ace817630c6d25419a4085d8c327c1763e98b2662984692ace9fecc8b6847ceaba21376ac2e6e7956e0b0a0879ce598bd1d1234392b1b6e0796ac1ced59661761fe39dab58c0bb7448d2555f67559)
(br 89
(pk 7 11 0x23a19d58c4928e0cd674674474e934dc10b18bd2dc674362e0b56a3b9218a5b434cb181c11f4e71e6d5a6e1c2fab3a3a20e74ddab615590e70384957342e655b0a1a61e640824b0aceab21ce08f6accb0738d3674e151d99)
(pk 7 10 0x3d466b3ad59a519d19d2cad282e4ab11d3a4b728e1e66ac7b9a71650f50a73359d77cff6c42da34e19ad5b9ac686adc53ea11a24b3a0d5a6eceb82ac8d5847c5cbc6255cd0cd05f87d3348d674159675cd8259910f0e71ee5b866ca3b2a7a81951d2b212a51d997346ac7a87f9476943d4ab5b426e2c702ab20479027b8e72dc69c1a673a8e0c51743fc7d0e728e0eab56d39fe13c22288314f5079335d9675c9)))
(br 89
(pk 7 11 0x51c51db30e72ac1c2d883d43d53369d9d18305b8f2475a70628cd3cd376cc3d42dc1123c99ace83ed830fb1a6d3859c27ccd3cd376cdd91cd079b4e1e69b857879a6eceb82acb5615f47c3cd47073947225c11b30798f21e61e67a90262bd2c38c184a819a79a962dda7066b3a2555f7143cc47dbb0f36ac3358351c3d27083387b42ce5c8cec1b8e5ccab06992a3359d56599)
(pk 7 10 0x66a8e1a67a83cdb34dc3dc8783dc89334ff0d3a8e26e69db30d39b3225c180415e4a9cd1c30f74ddc10d3183183674739eee8ab233623e11d1b5a511460c60c999ee2d85d9ea0f71f6e38c183cd5f61d1f0d299a3d59d1259908e8d5a66d38d3879a6ed9851ccd1990d8b323ddd116c51cf560c0914746ece6a66d3807d99ad28f551da76ce010cd18359c382ac87b96e3c82dd831330d31673cdab6ccc3b861477059766de9)))))
(br 116
(br 172
(pk 6 10 0xce83ac2dd3f7541a72558513f069c95614b9735dd64434c1a66e8c196709b8bb6ac7542edab1fcb74fd9102e4b36cd850ff13f17709f4fc1f4b76ad37675c1)
(br 142
(pk 6 8 0x7581a6b48699d6e3818ea397a1633fcb97545f0d69026545bd8559c18ac689f89f91ac88468695d969d850b90eb2f41027598a26e4fd910971fe322b7b0ac386293f1721d63cd6f0bb8c570427e1f5b3645371fcb7)
(pk 7 12 0x2dc7d4fd9116f6141a63069fb22ec81b3695c7615691c10d301e6d59631f4b74fd9116f0d5b4a0c51e4b369d85046b4e09321469c27e57b6646895645d90b7b8e0fe28e2cd877056979434a699631fe14717c34ceb1a71633fd7772595)))
(br 76
(br 172
(pk 7 11 0x1eecc9565981669fb221662dd991970598e0a7e5bb56cea6e09f8f72acb301e4b76ac6443225bb56b386acb76753719f19d1c9137675ab1ab09baee1ee3569ba7eceb9e19b0dd19133a3eb569fbda5b8d584ddab67567834530635d161447c5996766427e615c109f9ba1cd1bae0b221832acd9b0a3a8644645ab6cd677b46d)
(br 204
(pk 6 8 0x7d1670d127e39a1d662bb211ac296e8e83e825dd11d1644911a732adfa8e0f73441f424432cf52bcdd03565cc5b204b73acff)
(pk 7 10 0xb32dc6993f0a70812cc16e6982dcd3374ab62c3563dc3228eace0911ead588e8f25bb669b80b727c7a9ba578b9818ad59d68e9ee7f85982bcb36945dc2ccf75b426e3fcf70ff1c14fdd517c5dc6c46c5776fc081705b30d31b34fddd0ff0d9beae0bdac88a38146628af3fcdd674750f516f1a6758e886587f9ba578cd9ee08162cd35dc1ea9b8654e2ade18d7053714d3f2ddc9)))
(br 66
(br 159
(pk 7 9 0xcd1992dc6cc3665c96edb80b7645b32e42dcb54745bc645370b71b30d99725bb6e0b76cc5aa3aec87219a2e42cc0f5204b31690b3b22ec972d995947453063b6215923cb509f1c520456419aecb669b860cd996534e4998e5982b248ace38266464451d99764cd2ac6d)
(pk 7 10 0xd8959066b3aec86ac3d4cd73432c4a966cc87a86758b2cc3d43d466b3accad207fb4a2cda70734b92cd9905bade0668da559662b29b9ba08e91e4dc11e409fe5a8565372f40b316c8f08f4ccb93acf70ec97228e7a823acc8b969451cf55a42dc134ab37429c4643d48123c2d2765a516d1d96942dcf5204b93acd3))
(br 206
(pk 6 9 0x25c4dcf7028cc52dc63a7e16a2dc23c5999a0d5abe59b7e1666643d56962c1d67f8314cd4dcf7095159244ec839e4099a02d96e638a662a7e4f84b83153f31cd3)
(pk 7 11 0x2cc5c91905b966b984659902348f2e40b389b91e62972d9966c2b561723fc2e5850c53ac51c51d6f6ec14e75a6e040b669b8a3ade16e39a4a86657777c062bd2c2a6ed9972599ee01f4bd2e4b71671727a862c8f1bb030a7a91ed99025c9d6698cd9a70628ea18a18ae4859567765376cc18e2e4751f3315471e909108d2e42cc474234ab2e43acc507dd90356d99728e85c8eb314532dd3f))))))
(br 106
(br 102
(pk 6 11 0x2341024692e6582bc9313f0a25e81f4af2049b07d0578970af1447d2040fa5783e87525c15e15e0af19de90e47d2043163387d093187018c6724c3eb82af93e1361024f806724c3511d8b2bc792d4b3)
(br 179
(pk 7 12 0x1eab48679690a595e356af966c5861cc589fb66f4a6e12209f95e7ab320b33d460d3f7a4b4833c9b94e03d98a3787d1ea5785b4af0fa59b42408ec831cf55a43d4cf033dbd1e40f24f95e598c385392219e7aa6e06292212231460c7d3d5b36649307ab2e14e0811f44a95e67811e0a2629ea57a7e7f85a8122558b63d81a6539224b8b303821e9ed205850914dcbd070caf0f25984cdbd057a7e081824b370d831371a50d2b56e29bd665771f559)
(pk 7 13 0x4a89f92212203092aacb4a5e8d08d9bd26f42ccbbab20565a1705737b47d09b8fa468b69830ecb0a1ea62d6907a98b5a49557c1a6c587a9992d2d98c5a8e26e7faeedf82acf509525c25462a7e2b212a7a9660c52448d05a80f49b1bd1ea4a95e6784dcc198e01ed1449f3147a5d55ccf52bc5aa7e3323424c819c9f1592641775b4b5144af0ccae612ade8bbab21322d56d4fcb31f475)))
(br 76
(br 204
(pk 7 10 0x34a7faee1a71660793fd375dcb72ce1ba0b318a3a81369f96e1ba6891a14ba248838ab3b0a1ba15659aee1676143569baee09bb56bb8bb862b0ab3c1a2982cd37695590599563fc0eb315770c5614698628ff4fcb71870e09febb85989b96efa8fa0659fe1770d4724452ddc1374f5)
(br 232
(pk 7 11 0x30626e6c57703153f1740af0d46286291a4883145d3d6092dc1a42f44dc4fcff2343fc69245670ff1a13d43d4b701fec3a6ebbb4a1fe6943fcc198b18b0629fe6e8eadf83fc4fc8f2bcb75b5c909baee1feb38cf977306f98bb8c29773fc4dcbd69559)
(pk 6 9 0x62d4719505eb0aacace09f922ca85b86cc4fcc52dc5d3d40ff14c18a9baced08bb89bace1375dc5dc5de0d14e09705590559fe6943d4654d28be0af2cc3fcdd0598ff4fc5f5b5bf0bbb162b25dd3713f2bcb772481)))
(br 66
(br 204
(pk 6 11 0x6396605d27e7a81753f31cb724410205324c4098e06388a4196e10655b820419a25b8374209020b770c4b956598ce26e081374ab234cd0694d315607931cb359c95)
(pk 7 9 0xf531ccf0b326e7b82eed0b7e2ee9b85a9fe9f89b86ad372b2b38c198b031cb3344750bd06998e49862cbd4dc1a25a9feb385af6833cd316d4fc19e3c85ba7e0eb61c2dc999eed29fe0b56fc1e42ccf7335530af997342b9857ccf15f2ccc3814da14fd774dc2f616e2cda102cc69765770b70952cd871e42dcd2854d692da858758dd3d4d362c81))
(br 46
(br 159
(pk 7 11 0x166166668c1840aee2da60c296d0aeedf82cc1027a8b3345c112a0ab0f2e787d3159931c3441a4c5027c9106b12625dab2dcf53fc029ab2d08d082d4664cd6ccac98ad58315651bd6858759c16a598b28409ea62ae609f2cc13eaf96a16e46811a204cd76427c27c5199a13e6647d6fcc55dd37)
(br 117
(pk 4 6 0xf72ccb509f11e668bb853abe9b8314b70b74dcff)
(br 89
(pk 7 11 0x9baca0afaca488957441f481016c9f3344a82786191e13757c2ac2accd62c8c93e48b320348cd23dd70d08fa1a12d22ca3382049f6ac5a40ab62d6927d99704cd24408f62d470cd0cd0cd0cd2057723dab2d4790628f21a209bace4f98a408409371f4f7)
(pk 7 10 0x669026283d4a70950334813149f2ac671ee19633431c254ff5ec18ed995f1a12be9b82dc18e53926af8e1a3ec5ace053b161a685902196255995a40832dd370b70a9996668a60b761c3d4d362c2dc6589566416e7a8658334812d44a8a616a2542f4a762dd15dc97))))
(pk 6 8 0x1febb827cb50ff2341fe564692556708d03acb559c7d7b42bc2bcbd09f12a0d5ab27f95e15e5eace2b226e3e860d3f0b3654c52dc81))))))))))
(br 198
(br 182
(br 124
(br 106
(br 85
(pk 7 11 0x1cc46c1640d35ac34d131cc489125e86a13626416c34cb311f0399a6598824489a13607bb1eb589f96b1a110f5acd362c3dc79a3e3145b0bf0bf5ac2fcfb18ab18da0592440f75643dd8f13433c5926c3dc15e3085a62833c6b1f63162f67d97e0af184c558c8d)
(br 195
(pk 6 8 0x264c515f15f5fc58d6b2bc63c29c478b32dd130c50af2cd170b712616e518b58499362d6629a67b82cd4b0afb4a0812bcb35acf3)
(br 206
(br 19
(pk 7 11 0x1e657c24c2365995f2242fc3dc9104cad60798ce668732cc892f4350b18564af96a4d91213620430c3cc9b0f32cc893344d0334890f7245a10fb57c0d357c810cd224b30813145d0f709f1ee18a579361e956423634669a26afb4a1ee2bc26c26c13e6995e1698a2d80fb5ada17943d2b5869de9684bf58c8d)
(pk 6 9 0xf322426c3dc8f8799664489a1e62361a69f9220f32cd8b18a2e8b586856b564a987a5596942d69f8578c504795e3156b56433cc7aa62d8678fb0b719e2c8c558c8d))
(pk 6 8 0xcf62c163224b50d426c47c58cb32244d0225a15642d4b318a2e868434c2bcf331eac9635fc26c7d8c52a61f6315635ac6d))))
(br 141
(br 176
(br 218
(pk 5 7 0xba5a8ce97a0d31f6c78628558da2bed28b646871474c5644918f0c574c697448d7e42dd69)
(pk 7 10 0x1832d6b18b58a9976598362b5b0e34216633ed2ad655bf20ceabed28448e897a2d65d966ac867467559334468ce859ad633a565d12d47146c56b0c196b47c5bcfb2ac362b5b0e27e3866955f6760318c226af96b0b5024c6d7e49908fb0e3421eee8b3a17b1e11a2d63acc51d1156368c1857cd31832bec8ba2c5857df10afba2acb4a2d863cfb58dcf))
(br 76
(pk 6 8 0xbb15f06d11a5586e8bd725a10b1bca2c6e4877e095942ac694f32056b062b36176a9b8a2d654c68d8715f069b163723eda516c5ac62cdd17a598c61e618636852cc56941226945b2ac6e58766ded)
(pk 7 11 0xbb1530af94eb58d2166176628e2b160af96658d8b7a58704098a2be58d8b0408269227d976e482047b96a1ee5e857cb199a044c5acd372da557c3ed637a46d42d6f483ec396479a708ba2d2ab246814e27c810eb234c509f1660bd2cc684234c52c6519f65d829cb704896e3424f96658d8b1759d)))
(br 121
(pk 7 11 0x62cb706296e57c812a60f6ce809f8af3ec4fdb16854f5bca99320c52bc6ac47d872d24782dc6956b184062b4a57ad6348b605b9ba314610af06295eb58d28585e87b9660bd0cd0afb565eba2d2ab244836836841124362b58d215f6842be738ab6fc37e7b9660d091ed5857a7e85c124c8af99d062b6a32657857d9d6ac1b50b34c374628315f96fc18ad08af9a1412dfba211a15e6283448d0af315bf42d3f0e2ba20cd13462b625a58720561)
(pk 7 12 0x16322458c58cf777c26446846ad2c382fd630b357c57d6907447957d596745ac1e53f030c7957c7b87590b4fddf09911a5a5870e2822446b42acad61a62ccd8816a34a46ba2ac8f2afb3a47862862ac61d657c44d3f2c6ef86285ec11af2b1eb1831ef2bc631e25d0b4fdd12d206d50b4fd6b1830b51e55f5659d06991e2cc6d56961c810698af2f42b25e8cd0f41026689a0b7892668d3234ab))))
(br 104
(br 136
(pk 7 12 0x6fc2c655b1605395611257b960992bc55ac6a18ac89708d15f17a8dad233c1febb88dafe15636850cdd0dd34dbf0a5a361a6dfb760bd22446d6904797a67b4a2d810aa580fe17ca709f3354b67c12666abe04f90a66afe8d9667985b8b31932e41691b48131458c1b559374e7)
(br 176
(br 180
(pk 7 10 0x31e21663da31a36d40fb2ed8f6743cce9819ace9025a8d1b0604096ae285e8659a3175f563c60c1f6fab1efeb922e638a31ef2b3a31e36e36e306c7bca5ebea04d11a4481f6c9a3658c810f70812f43cc1e6669ee4487b9962ebfa2be63c2f4b191b0fb2ec72c58d8f6947f04488d6942f5f52ac4fc25dd31962fe172658ba2c617f72cf323453845a1)
(br 228
(pk 6 11 0x5d18f2f5f50f305b87b94e598972f5a10bd3ea9f858d3b01ee668c6598dd0bd1a546df56843461f650d8f36a6e863cb32c63685e8d399d01543691e7b8fb63cb36959302dd8f3743ecbb4fe11)
(pk 7 11 0x73464c5ac3ecbb4fe110cb132276698fa8599f51b46ac23468cd59bac781e6ebbbe19efa8da03cdc75bc1f6b7b1e59b4b08b260ff63c6fc6299d2dc326369e69fba20b7bca448a18aa13231e2e87d9ba0fb63d1b0c54fdf516f2860dd264ff0b3059bd6f29120d3375f52ac3146e85ac3cd5f18c64c57d8f3fc55675a1)))
(br 206
(pk 7 12 0xff3dc306bf86e9320f72cc3dd5954c3743744282243dd5919e3caca31e2d2102e4afeb196e1120ba6e9327fa861fe59416e3a2359ba224858489532cdbf0ab166c589f8b70b317ae482f5a5564990478b73fc31cb30daa7e54d0b07b9fed290a7987b8cb04fca31667d9762ee58c1027d86855f3cccd16ec585983ccbd694166d096362c374b702ccf30694f32cc2dc209baf49026690a0f716a1ee3165eb42f487b84097a2d5c91251b)
(pk 7 9 0x1592d61f62cda10ff4fc694655c964cf30b318b724564b746c27e5fcf30f3059a7e1f68c99a8d83dd1b11b11b45c7f54c372a18798dc859a36a181662e9020ba5cbea3fab22363742cc6e91b0ff2368baa628611a23662a7e0f750cdd06e9021ba3482e86d2acb30c589559265c5))))
(br 94
(br 136
(pk 7 10 0x18516b224b4861d8519d5a55f0236f490215f46c896755911914316931450c54cc5745bf02259d57c57ca1ac22be5c85798ad28b60448de13b22430a40af6b095e066a9619aafb1611f5642bc66a9619aafb4a8d9660da2dc5a4a98af867b1631689a36ce8c597f0c795f2ec57de15842e54b61ceb)
(br 106
(br 140
(pk 7 9 0x810b30550da1242fe369124d81349b12e12e2c6399121724296e378408898de0af2cd9301a64499ed288d85a95e59ad6798dc81453f5ac39c498b9177335a108d82cac6d082ca7ef483345fa7e468738b5a7e29e27e73b262c627e615614ec0d0ba2c98be4ecb9204fb)
(br 85
(pk 6 9 0x14e3dc0ae4d828636936449ce09f9125a8a1837936314f30890488cd6748f05b8b2629ee2d88e8c51ce0e763c2356b3ec5fc7943ec9763c27ed088db1ef4ad2b183cc410430499367d8b204b2d426cf3224b3)
(br 195
(pk 6 8 0x2dc2d62ddb734c2dc9717f0b7286c789f8da9772cd6b39c166578afa7679859859bd2296296e4aee0c516b26cd30b72cc2ccf34fc11)
(pk 7 10 0x16e0cf5acbf0428892dc679361430892dc9b17716e356df9661435dc102579663d8bf99317f28616626d9363dcb05995926cf485789b0429365ab6ab59ce1775645dc59ad60af881135a505dd5f2d4b3334f309f9322042044288227e24866c990269ce40b263d22341632cd170b190a25c5dcb310481334fb))))
(br 176
(br 194
(pk 6 7 0x31e7842042d68d88d94e59ab234a6c416b694b704696ee8b1e0fb5ac2d67d99a0b35acf3091081124b77e519)
(br 264
(pk 7 11 0x1b52323351b1b516b4ecf316913f46c47c6284dad237418a9f9d65b97607f5640da7b85b88d89216e58c972ac3cc2dc3348907396e429668cb4223e19f5ac215a116b04bba65bb1e59819f72df55ac1ceb18598759128db1e11258c31e47c8916b2051b685c903ecb312470c53dab0e186ae48b798f784975659300f72ddc358ce4b1e18f58c39c58c972ada15a5a5)
(pk 7 10 0x1ee342ac8685f531622ed28d2836b1e2be1f68cb4266a360910cd46dc906f3564fc9705b1ab057b56409668c83c2c988db42d2ab27984c89115939262c72429cc59669f91215f46c2de55b9227e02e86a13226922e492e0e720447c1ce339a507f174b32251968467478415ed29f57258f0f706f25da15a4b7)))
(br 206
(pk 6 11 0x8b8b59eea98859530c5694296558668dab922bef4ad62be5bb1679852d772d61e95a4e0857892d2845cb304fde97443ec812321e6b5b16040b723daac90ad299a059abe758bb05a55f1b73dc24ceb215a52dd1b)
(pk 7 11 0x32627e4b98704fd872dd1b0615a546c0a73ad430c2abe798af96322442c598478b346ca192213f5fc58c61d8350c857a43ecd28c5a962261eed296f14b62d7f16f1630b32c62e873bd255a863162ec4ca36d08a985998b7a4334d285dccd3ed1b031ca9b7e30a54d8b42c236af9532cc2cc46430e464b922485694f35adb1)))))
(br 194
(br 140
(pk 7 8 0x88b626443558f05d34e39a6856b1870cd46d110910892d42445a8dad89660ff0ff3351b07fb4e11a669aaa585adcd046bba695e10b5bcad88448468af9668887d86a91ac78d38234b944468c3ec8d63c817441223485c85996a408354fb0fb0fb62c3cc6916c8d7e561)
(br 195
(pk 6 9 0x122598af879a1611b18b3cd5f2cc8118f1a752cd507588d6941e6d28c59d62d8204cd17259a2218f3541668d83ccff3554b6e42feaf8d198f58569)
(br 85
(br 250
(pk 7 11 0xba22418f174d524411f54d9f34a2220c7a7eb0b6a0d553c1f6c7ac2d2ba20669aa4886993b265a10d5112b4826473c2451b8a4d511b0a9b2eaca22dc8da16623ec88d09ba11b1bf2d624ab2e283684fc6d16e6283ed3f3741e6628dabc2b4ac223621e368cd16b1b946cdd44481)
(br 261
(pk 7 11 0xd54fc27cf70d53ec2a6888268488ba13f64c5ad3b1b4d5062862b4a15344447d591b49f05b98a23e1611b4c52d4813cc2c22763783557f2c2ac93e7b8b61321593146fd3f5850b11105c889174369aa099064c931b424cb939cd50369aa52c2d6c8ac279a7e0d51e666a360488daac8f4812239ab2b08ba0cb64c993dcb3)
(pk 6 9 0xb08b48174d34448115923634a16627663da5744b4ac25a87d86591216b1342e84fd7f2d6368628668da798a985858f0448668da8fab24f9ee2d84c8890891742b24482491b2646d2ccd5)))
(pk 6 8 0x1e646d592043743cc8d8daf687b85b85ba3611b2046d3140f3204c537438ac78346c798af0ad2b086e854d596ac1e62dcc546d11))))
(br 64
(br 228
(pk 6 8 0x5dc4fc4fde96d42cd951930b73144fe0d674236d081b5a53ba2361ba7fb2ad883fcb5674990dfb4a13f6558705354cd5)
(br 180
(pk 6 9 0x1430b346c3cc39c5d1cc2eccb079956236c396a075a36334b515303fd3f6fc2be69b167985dd8b16e8d8bace86683359f57c5fc2ccf361cd5)
(pk 7 12 0x1aa1fe236374b76744fc6aa9e336236cf81e5df33abbaa633a4448786851b0429e6ce9113354b054cf337437454d932cc46c46d4b09f8d0a362a96e0c5b26758a9b7a5a84f82be8d9d63cc8909f2d4cd67406a5a8d09724286282a629b7a66846ca584f8a705d93e2ab96629ba8886681ce59b26a9987355e9)))
(pk 6 9 0x598d089dad67991b099087932a9b8a2a616b54c5b1532cc4fd87354264265a5087932a9a220513cc31ea98c78b361cd55a4684112b582d60d3cc57c57d6b3ba4cb620f716b77553355c9))))))
(br 172
(br 94
(br 206
(br 210
(pk 7 9 0xe89af067b7ee5ac6236a1831e59b9219e63de9043cd5724f90cfbd2b4ad60b746c31e8d815e44a36eaba21cb2c70883ccd3a361ce1f635ac6e482c613e8db97088b1844d1b69dd5745375dc57c1aadfad608da6ebb818a8dbd2b582369baee18ab59aadc84dc7b90191346d7774585)
(br 106
(br 98
(pk 5 7 0x1021021af39c971cc2fc4f84fa7e1ce4b92209b244244f72dc1cc0b67988d9861f658473254f9)
(pk 7 10 0xde488850739361f65385382449b58d691ec037aeec29220f726c539026787d8e707396e3346316505f614992cc048936e1ac60936ac478738fb26c2c61632ed375dc5f4fc21416a4789b204cf07386a1ce378e89f61ce1ce1a6614b51b959463264b309c0911ad1308f34c09b946bba267484c85588f4dc2bca70518af16a2644d26cf704a9561864c8558c3684124125d50cd0493e45dd3f7455f3ec8d))
(br 93
(pk 7 10 0x236236d08922222fe04492a249f68dba213f5ac14339daf0fb236afb06b08698b188f08f34d1b1613ac68427c4484788509b584f946cfb2340d3174950399322c2488eb2dcc515315350cbf86cd7716111b6cd5f10f54d85033d632229b87da36f48d090f0b5b4214326cb70810c3254e939c2364d84082bc8146cb30e937426e46dbf254fb124684b587489fba2c28c185babe39869aa61d64441cedf87596e43ce94dc27d1b18c55)
(br 2
(pk 6 10 0x5ac3a27baa603ddd160c6856b584b71614441f6398b087d98e4d80fe59a6e31d3f3a416a59833c9b1532cc27ceb1f63184085b9121665381224faee7da7e11a29c2acfb5ac20433c5babe0b70bb8932dc813aca744d1b)
(br 98
(pk 5 7 0x11a0b0922598c193616346cf716113f2ee24d1b3acb7)
(br 42
(pk 6 8 0x3a2a1aa611358c88a6e0733a42647245ada1204b70e88b5b42408920afba2c2b9eb087584989b20426c1a4f721419e4d8b305dc812cceb2dc0d33ec9b09b1d26782541bc9b204b31251b)
(pk 7 11 0xdc85ac9126ef48c1ac22be153265431cd0b757d1b0b091b57dcf7441837456104293e10a6782041cc892cc2149b2dd1b11b08da7e1ce5a8cd744491b90b091b1fd1837fd8557dd173c0afafe0e6b58d7ac68d83acb71d29b902f483a1d210a3a51b1a60a196b26c1366790a8d9ee09f18c1d28da260cf15f29d1b0b73a53f3ac8d)))))))
(br 176
(br 228
(pk 7 10 0x4fd1f0f334a7d81b5d502a9021064896e628b18bda3e0e7314eb0bb19360cdd0c506d0799f6314975ec1b508ad69fbf2062baa7b89d9f60d57547d8ea9eed08b785fce73dc8d9d618a6e8e60fb64ce78d08fb1d68d85acfb07f1a522469481684f706696e13b314eb13b0d52acfb4fca7)
(br 208
(br 85
(pk 6 9 0x2dd6318316b2cd1b01f623d853e51b11f2ddcf03981b48929cf703e4e6ad66a8c78c2ad68d9f61bf58c6a9ce31839c39c7bb4a5b8d29e60b79636948935497)
(pk 7 11 0x9917f0afaf68d85997f3dc2fe6e8d28afba63065fde56161d18c0dd2dc891af18a1636bd7f7543e43dadf85d8d30c53acb72643ac2247c8619aa7d94ec2b9e1173a43465b822e7d91eea976091314d50b1b5e1eec2b4a4b83dd6b073976bf83cc39cbb4fc102615a53dc971fc0c9902186249d289858cb304932618573dbf3a430a0cf5ed6317cd539c2f6d293f3cc95))
(br 232
(br 217
(br 194
(pk 6 9 0x29ec1baee791b0bb4fc17660ce70738fb16cd30449ce7b857cfb46c73052c57cbb3ec75a361a518cf70eb0fb5fcafa7e53889874a7e0af9269f88b8c313f2ad1b3ec15e354fb0eb0af3ec5b34c8d)
(pk 7 9 0x5b91b0f764c1ce5b87b8e73553f0374892dc2ecd50f764c3467381725998a6aa7e4b8315e50eb0fb176354799f2e58368c79cf1e16fdd5073a862861f262baae38628628da0629aaeabc2dab26c1844c5d9d61e61126a9f23861a670dbf07c98a18ada9aac9834c8d13b0da3e4c502cdab39cbb4fd7f))
(br 239
(pk 6 8 0x3dc71da70e73563263569fb4e4b836a1f6c9b4a11b30c46cb1b965db1e15f68c68c16ed2b26dab7eb78d589fbca0da6fc3cd3f7542243cc4698a0af224fb3e57f)
(pk 7 10 0x2357b0c9b06d59d20d55fcd302f6dfa7e185695933a42249f8276698e6c29aa73869da53cc34e5ed3f0c191a1ee235a71a76958506ab1e07396f7e5bf78425c60c60d8f07bb06c2b6acf86a8738b19a60d539cf71cc27e7d91ad38da864db539608d6d58f0e75ecf91bf615a582cab)))
(br 210
(pk 6 9 0x18a33c7580613cad79cebd92e0eb0955edaf0739d22d6dab264485ac57db325416b3cc951241041e64aaf64b831eb5912189f234e34e63c3cc3a479a3616669b8eb58d3834da70b363d6b2ad85)
(pk 7 11 0x8d1f20539f29f867cab615cd0348b73e45ac4fcc28b1b4e16369c830d32bc8d0610c71a4c5805b505786d4e71f26292a1f60f911a3098a559aa0eb23422446c4992a0d2629f211124418a4688d92a1a4f90e91a61d273839c950fb234ab615cd0d31d60f92acfb055b0a3e4c56d4bb)))))
(br 194
(br 217
(br 106
(pk 7 12 0x5c86d06856b3dc2e417e47d6b1cd1b2240b929cf71f64682bc0412d4af18cb30538fb2cc931e907d9265985ed9325da502fb723260732cc550c3315d12641f64b80ee1acaf1ec3d22dd7f25cc524412618a699ee13b1866295f0ab186d09f64687a2d25ac5acd30399937451b057cb93ec8d0fb13f39c3a29fa7611b3ecf931495)
(pk 6 7 0x4dc1d62cc2cdd12dd1b1a50c74fc25424c2ecb32bc2cc745bf17b2d6d2b268d9d215f15e6ac2042bc57cb72251b3cc54c6fd1b11b69446ce93ad11))
(pk 7 10 0x5eda702cd133e51b0fb13b3157f05eda73ec0e62441cc48b767ca362f61e1694730fb2356b8a427e7387386d4af5ac13e31c599f624b7e18e11a6a81ce309aa57b267481ccfb09223447c7d844d770f75ada52245ec2f613ebb9128d8a79775ac0fb3e4613143dc7d91b0585ada5444ab))
(br 218
(pk 7 10 0x1a55a45a44dd7f2ac1f69d818a79a9e18abf85fc629f615e314f32556f02446d50c1b40af784ab3e411a7c98abfaef008b58bb819ec995eb584681dc6125412e254d558d4365c1841a84a89f9d646afe748b582bcf365c3ac3ccc55fd11)
(pk 7 10 0x5ec1cebda862de1bf3a56b075af63554368c0d31b57706797714f2bd6b3a42ee79a22cb858c58c879a1754e90eb44444426e7389b8fb374759d2df888839c5510f0c51fc315d526417c0be9b9ce4a9d25d81633ed3f0c53e48d0f90f9234953557f)))))
(br 70
(br 206
(br 194
(br 74
(pk 6 8 0x5f9a60c34dcfb05d0c31342d9c219e22457c33c6286791e699f20c34dc1861f2c1aee0f92ed5f744fb46c2d427c8599e30ce9)
(br 64
(pk 6 9 0x5b875814c7591e3ed1b2244fc25cab1f20eb244b73146e46fc7cabe3721d6af9121613ac3ddc7314b50ff0d08af28cf70a33ec5ac51b4a16a18a658448e918af58224af8c52ecfb16c05f8af28d6b3dc334fb4dcd5)
(pk 7 10 0x10b664cd1992221128d88a13f71c2be75a222be306d0ac22c25a81acbf0f733c449aa15f3ac65875824ceb2dd1b0af9d68888a4f8cc96b07587b98acc83365baeee882d46358415f2fcfb1d12d44946c5ac3366995303ddcd684f4ad6c783ec3ecd357c1a166df118f7a56b16c11e898fb0cf3dd37354f9)))
(br 124
(br 141
(pk 7 12 0xbf3ec16e228d28fb15347c19e8995377c33c3ed3f6ec5b0af99e3ed635dc57c0922bcafb96d2ad619e44c15626ccf0d996e75aee16a26c57c8f0cf0af63cf71f6b5a6e137824cc857ceb15f3edd10b19f65d8c786dd5f1a523ccf04298f2acfb5ad61051857ac65d8b59ee3ac1bf6cd5f04995e27d8f34d7f)
(pk 6 10 0x1130793acb18478cc9f16d56b0bb08f44c7d814e668d62c6898da8af8daac2899a62c619e0f21ac629569b9ee0bf2acfb5ac57c578578b744c30634c2ad635dc3156b3dc13e5d87098a57cfb5fcd5))
(br 104
(pk 6 9 0x111196558a193f06b58cb71111430668731ad632dc58ccb6fc3fc4782dcff50c2dc6dc2dda133d1b3dc3fc334dd0bb05daee2ad3f46cfb)
(pk 7 11 0x889ba286b484dd77054cff144c50bf9ba286b48a181a655a86bbb2e2221d68da7edf8628a191219a6e9764f85382d26a9ee2ee2c25d9d66285f8b48dd09b3acc56fc09f2ec50cb73746a99a4087496b0b59d26e833cd55a415e13ebb8dd17e7d85f8be16907933cd543d990cf11205d912176a185da36bb9f616a1a1584bb99e30ce975495))))
(br 217
(br 176
(pk 7 10 0xdd074baa3e43a56b11f085a2631eaf93f09fa16b59d2c29a604f9a60ab334314af3e51b05c8c3614e913b069b0a2d617e34d852053f05f99a7c9aa7d83a585074b0a30609f926628d78699d2afb0a5b90213e093314b73e4eb)
(br 194
(pk 7 11 0x32c4a93702fcfb27c3ec2f8daf6a360f934c4dc5fcb5a3e0f92ac27c5c9a6629ee15f2ec34d3f0af9a630c2e45d8b64dd7f0f905c94e2ec5b26eb59f66a911064dbf54c15f3ac9f93e8d8bb8f4857a36b587d8b49a6c786582dd3f34c5b354e9)
(pk 7 10 0x46c25cb93a40355a15fd3f754fb1110fb4fc6e9a20cbad612a15e62afe6a9f20fb5ac1eea185a4bbb324dd6b65c5ad4f11112a0369f60d527e699d24abaa05795634c244fb354f95fdb505b899034d3f46cfb3443dc2c69f9f60d34fc4dceb46c1f6b583ecd52c6bba864459903508f9ee0952ec58cbf3ecd53e591)))
(br 239
(br 176
(pk 6 9 0x37e342c795e74830ce95bccf02ad1b3ecd10950fb0fb58d3f16b1632d6a18fb37450c50c813ad990629d618a18f5acab3ec44c58cfb35447c314eb2dcf9)
(pk 7 11 0xa183e56b0689fe0af19e7fad6a1b460e95ac214de96b012a2495e7f9ba0d51c56fd995dd4365c5dc68c372bb8bbb1ea193e1ba0be7d92a2221f69f816e7fa866e9a22267cafe3322223a458c5acb190f6654365c5ad4f0f92220b193f25458c5f9f26a9f63aa1cb5dcb1b32a18ea9d2bfb6a22211158d7710b11b0dda36bb96b54d1f1931930c3265c50b19f21632ec6192a6a9f60418a6236216c995e30c953a591))
(br 85
(pk 7 10 0x286cc8a1911375970cc9aa1aa1aa7546d4fd7f01b4678369f64a9aa445b5034d3f46c3ec1f6c1afe1f64a9aa445851630ccad6a1842c950d34fce102c6c7b326e93f3ed610225610cf0c32c67d9aa4a85856309fa367d9a21aa27c46c5fcd53dc354fb6141a63ed6102681b4c514cf70bf3ecd53e60b)
(pk 7 10 0xff2860cf3fc1a67ca36b0867811e5f9467f85c8c305c91213e7c9762fcfb35421602495e4fb7e10b27d9334c042c49644972e42863687f8a7a26298236369362c23fc830ff16b34c536fc58428cc98bdad68591317caf33ce9)))))
(br 102
(br 206
(br 64
(pk 7 11 0x1348508889ad2824c2ddb73dc47457c2cdb7694f32d428c27c344b717428cb50490490f43a23dcd5135a5058ca32dc20c598598598d12ddbf0eb2ec9f05ad1b3dc7d8920b33ec4743cc7daeec28bb879a3a299aa2a91208a1360c1b56c293e2a85588d859a7e11b2cda53cd110759261664f85b8798ff0c74fc930a193f5949f71c2ac3acb70659fe16e7b93edf87c875c3e5a324c3fc9f08cbb174c5)
(br 68
(pk 7 11 0x1543482eedc89a2be1f6598aa6a8c18bb9e63421632be3187da7edf8499768d813e2485d04f8920f76dcaf8ba59a362be6a9c22c215f0d4d50db83ec34a36afb2242b4a7c82e84f8b71f60932dcff6fc2362e9760a31762e82ee599ee3cc9f05d9fe0f346c2ec4f9fe2e96e2a83e561694d1)
(pk 7 11 0x1b923c7a4350758a727c1e6dc8798bba7ee89662286a87245ade946c1aa319e629c350931e6584c53e43cc13e799660b746c694f33e4d10b09361e946c3d28d9661a83e4450a26890a22218a1a8315b90c575418aeaa86b481a8bb89a0b73325984d8c504b9e65993e3ba1aad09e96ac1663ac9f05996e6294e22b0a059a362364289a11e0bf355a50d4f916b0f71e620c5d0598b718c5845d1616948534491)))
(br 176
(br 85
(pk 6 8 0x408205856940e12cdc51025a808ac8b0a1e6688c28e10dd2d6614ff20c1aac28195991aa708da4885a82e9991f21e650cb5204c5)
(br 217
(pk 7 10 0x13f0910eeb424098a12218e4f84509f85db064f9026eb3209f2e43dcc50974fc3cc7d891374d10dd0bd87983cdc55fdab204c53e42dc1d65bba22d4166348c516a40847c9f05c9663546303cda16ac3cc6925c912011a56841740ba6acb384427e5fcb305c96653b420f347c47c4088db4aaf840b42c8bba15f4fc4fc7ba3e1863cc6a9f611f3dc354fb29dd122585)
(pk 7 10 0x9104f9123682cc7d9ba314816643141e61e67f96e9f827c27ddd2242cc5b9026e9a22d60f22243148125c71c224973ccf90e68dd059a7e2866eba26884f8449e67c8d208910212e2fe4d83146d244448a6cc83dcc505b9127341664098a9f8dd345c9)))
(pk 7 11 0x812222226e86881fe1ba558da889221aa0b7344b9215cd03ec4b9025c81867d94e48812e9f9e61ee12e2ccf347c06d25cb33ec530cb13615e1a8b9079a3e18e1b4fb244ab0ab0c5244053204c508118a558628bbb56032240a3e59ad68db4a7985a85c857d1b15f2e5b32cceb44585)))
(br 110
(br 98
(pk 7 12 0x1a4276c2a2213f744b081a6e8a22585bf0bb96b1cc1fc39c736fd9926413226d9d07f93e136b08aa1613ccf902a96e2d62c27bb261d227c0e62449909127dbf0e90e92224f86396e5db6609f8cb1a561029c9b4fc69a225580694fdd11744884f8398af87fa7e4f96e2ab3ac29021322c22c22c2409f20f91a46d3cc204744993a495)
(br 74
(pk 7 9 0xc33fc16130cd12642642cd610bf84ddab5dd9d0bf966b09f2061b0a4c8664b35846d3cc33ab08ff0ff0c71a6b081a6b08a66789216615344c1a6298698beb099e2a84f80495accf1a4af7a407f9063499e2640e6699530af05333cc70af7a4b364ce9)
(br 76
(br 238
(br 223
(pk 7 11 0x585430b19567f82cc16eb19fe7b9961fe0b19febda2215e3dcbdac2fe8a18214ff1c917f7d46d44450c2cd116441fe4885acb716317c758917d42cc0d135e5b9fe15659a8642b3a16632c5ad4301b49b2ac32c5988224858cff1662f6d796eb0b320cb1ab805610758e74442be9f85f8b339d617441ce88b321222ac444248ba1661666588a0e3ac259832cb34443a2598af3a46d7d585)
(pk 5 7 0x50cce87f97f584d10d19fe61468c6519d2ee1fe9f985064b70b2ac26146d))
(pk 7 9 0xd16ec664c9b7218f30668ac22c2c2839ac8a2227eb086451107318317b71485584d16fc444b08a1991031cfb2ac204b3584d102ccf30b33a5936146d1990b7b8ab09850c8a860857342dee2902b081fea190668b7e1856e41e62f8798cc892578fe1436e458458429244ab1b439))
(pk 4 5 0x27c15eb095613e7b819e4ecb3584f3))))
(br 194
(pk 7 12 0x3c8f31696743562e80a64b9721365983a749020b5b324c83cc79075846d5f1e95ac731759d03cc5998e9f9d24096e19616e62831418a9f966bf859864cb371d6b39c2f64c8913cc1a65b83144b9a60931025c839932599ce122166c99e61e8e883322faee2a839a211685d50d32dd7705b9ee538aa4881a639922059b8ab485996e4098ace82cc9916b0b32646d0e7073264c52acd5)
(pk 6 10 0x2dce682a8b5859aee075a86dfbba40b3a06ad770eb6fcb4902ce98a27e2e46d404d20479b3a2a8be0c52045fcb488917f16b6443159d204e72dcd56644fc5b8599020812ccc50558b30b33cd9d264d1))))))
(br 176
(br 102
(br 204
(br 70
(br 124
(pk 5 7 0x2ac6748f96e42c2dceb0ab0bf354fb18716e13e5586e8c60892bc62cb725cf3)
(pk 7 12 0xf31532ec18a79a6e1e685842c3cc85a3ec287987fa866e8798613146d06e9fe0b71e42e45da867583cc9114c3088a0c516562cab0cb05ade52bc6518a15632a216c596e6e9e626e0c52ec5942ed8f61d953ac2ac658678ab03145b654b73cc172678658dd02108a628552dceb14c37410b6fd3f3cc3fc5f9aa7d90212e42c1376fcf34fc1025584096e0f36fc1e655b1616e12255a867f8fb374d1))
(br 68
(pk 7 13 0x3fc4f857dbf2dc7f0dd2041f65d85b8cf0cf13e1f6b185b85b8cf2043cc29db3614392af84fc60d5f78565674b3874630409d6186354fb73c1aa3684f9a21f605b23c2fc4727c1baa1946409fe2a8af84ecd50cb1aa4f8da8c8c28354b5b0a5984f85acb30355b12cdb36141f62a65ac633559d3e4e1)
(br 72
(pk 6 9 0xf327c3ac2cd850f75a4b70229e64083dc0bf1661ac1a4f8da0b34441665bb0a22a320c50c529cb70d561427c598d51b4e1)
(pk 7 10 0x7c87c8cb26c08a1d6328a64b8ab0b30da27e798799f24f83acb308210610f0b725c532cc930971ba1963dd692ac4fc7c87c9a21fe1667b8659e62993e2e85584f9370b332cf3444344345cd0629cd065032a3214bca5a42cc16e4f8c51b321e0f72dca72cdb1614451e4314366f28f2bba3067db0a0c293e2a87b45331569204b9))))
(br 228
(br 94
(pk 6 9 0xb58d10d41f6b1919083222d289a09b0f33ec328d1794810fb058d8f6942dc8c8caf28d096b0fb46457c1a2bdb1ed2b3a4480c25b85fa22268685e5205f908c9f60fb465e507dad63543dcb7674a7)
(pk 7 10 0xdd2241fe6293f3cc07998a9f92288810b4fc532dc1ee2989f1341ee3696a1660f714cb70b196e5a4450878da5ab4a40b5a13e1e61c53cc166e28599ee40ad25a86e8618b707996e1a4970d49107d857cff67427c50cb73745d3ca05185196e1fe4f9ba2e84f84d8f30b30b33cc9f205e51542d61635ad69675a5224d1))
(br 180
(br 240
(pk 7 10 0xce83dcb71a250c9119d1851b3674bd224366d686cd8b18b57d9d0740ba448c28c296ae28d9822585834e2b3a2a850cceac633a0eb216cea7eaf80ff5ad3f6758b0408c588a42cf31f25791a2220f71d6d996e06eb5a408d13fc0af6b48132c6143cdc562c0f91e463c3ac7fb3a4096e30a659112ecc5)
(br 248
(pk 7 9 0x7d9120b1b4a5b830902a1868463d6b79411ac786ab42eab3a5e84683c88108d674d50b51d62346742342acc57947904d1ba314812dcf908d085b66ee87d8b5b1e059912b59eed28c38c39a35ac2d4628ce9872358f71585)
(pk 7 10 0x1763e4204c50c5a7e38ec3bfacabba33a61c18a9fc12e281e6674bd1871ba674d12244442342e9a22f4917546ccce86283dcb71e62a9020f34fc6292209111a205ad06944d244bd05993f3cc58cf734621089b76216d987fad61ee3ed6303cca32c6e385cb5e1661bf755635fc75458dc76cd87845e5)))
(br 140
(pk 7 12 0x468ff0629262e6694ff1ec24c374ff32c5cc75a220eaabf06860c3dd6b18f6cc1ee22b5af2b62089032a22224eb1a46b460ceb2342d43164fc1a2224888d115e113b22212206ab1e599125387591a16a2221665b9221d64688ae886a87b96e1ee5a827c692444fc2dceb235f96141266784885991210a2d644b4a5b86186148906a9569fad602fcb3224d505ed5f15f29cb346c933ecbd)
(pk 7 10 0x2340d479029cc53ac314f70eb1ba3182bc8d102798d21561260b35adbf3dc31e559f630e11a4985a9027984d88111b16b3dc8511f234b71241d64f830d9d35431427e79823d533843848510b1e63421aac7ae626e58d832359d24c1aa3448d0468b333c2ccf337458c3ac8f1e6629020bb25c12418c850c5204ab0599ba07b83dc5325c5d204c56cc08d745d508d0857556315f08f9762486280f4810924692ebd85d80923ac8d63dd15cd9d2de09)))))
(br 94
(br 92
(br 180
(pk 7 9 0x1e627673cc56b40f76144ec1ee2fee1bab00b1ed2be2039cd534aeab6611231461cb58d2839dcf7556371cb70f33162c63dda54eda10e9053cafb0a63da57c462c10b6cd3f11b16b4fdd318b1bf844657943cc9f8e78e79b37544fd3b794956860d)
(br 252
(pk 7 11 0x9f85b9ce0914fcfb06a8f70d53ed3f74411b1f64687992a24b4212220424cb58d5a7609239cb762c6ab0a0950b596364da516b18f6d5bf04082c64b90273b2612a36adfa7ee8c2213f25c18b4fde512439c8505bbca07596ebd8d299325dfd20433c378b186f20411a678924ab4209313f25db303add161c31ec382bc9f92ed987a5b84b842d8b4fc3ad8723413f39c6f04fce71ab33c6164c95614e9)
(pk 7 10 0x11ad683ec8d6142dcd2816e9fb5ac591234a16e222c583ca62d6b615a52260d02dd6b0fb4ed3f0276b59e6df85adb32dc4ec53beac28f28f2846d7b1ad5ac894fc63c2d679a761e5244b76160d6c4314448738c79f67d41aa62c2dc6ab1ef29129f8c58d516e2be599111d30f30f33ec8929c16ec589f98f3ec8d615d1)))
(br 202
(br 180
(pk 7 10 0x12a7cba616e738629a50c195f74cbb0629761a49775417662b6a3ca2bec1815f73db360da30e9ac618a18a5d92ed78628315d32edad0e3b6611a1e32edad0b1b667b98adabc20c3b6ef284689518710a1d24a86948910458c50cb18be1632ed83245d573c27eee8224c3081314bb095176d28c78e5bba34a3dc72cd98628bb60e217549125da1)
(pk 7 9 0xb70953542543492e16e16e5d8408fb3541aac783dc354fb63d3f0fb6845b06b4810fb2456f0c9b621aad08d098ab99668c864c326738738bb3758f1a42ec2ed431136840de488bb342eaa3230e0698d5164932542548990a14f6d4693e5f9))
(br 232
(br 228
(br 57
(pk 6 8 0x5fcb1a760d309f2cceb4443dc5fc2f6e391f60db304c91b3ad1164c53c674b718b4ec3ac4ec3dcb725cc50c38f72dc314eb695a1)
(pk 7 9 0x1a531e1a568412667b1ebd8255a10973cc3cd1117c18ac7823c41b4e9f88f91223e67462b425b89f839c4fcb79d66296e1a70fb63d3f1cf06898ae38355eb6d58301b4c54fd7b64df918b1a10b18f7684951b51b57553f3541ee6281eec7b4ada8c79b54fc34ada88ca7e4482cce733a1d61663dc97315a12dc59))
(pk 5 7 0x4ed850b364cf331e1131bc4ed853268886280d4e74fc11a7e46f614b7))
(pk 7 10 0x44846ad212a10b73db30f3234255a568463c6cc135a5685c918f0cf10b73da10b59e673c055ad65f9aa1666d4f35a44fd196cdbf18518560c63db11ad058dcf135a15a418325da10b318331458ddf63dc909b18a2d27385ad850b58b7ac6d0b922c60f758da15a5a5069a3e3425a50b060d6f25c8c9e6c589616b614754684c7a7e3aa18f1653f34dc904fc9f31427dc902cc34ce73444d14f09727cc5685696ccb7))))
(br 70
(br 112
(pk 7 10 0x4533c950cf06792a32dad1b432c33c3267f996196248b613f83425447ccb1aae8b1ec284a8eb0c512a1f66aa7e0ff25433a4c9d636a2542ec7d9aa9f9122a64fcb590b615990b919d18a0c51b4931530cb1143158f3fc9f02c667ad68792ab4858c33c33c2f0fb58d6b2fc27c5f8eb3141644a80aac5a264985acbf089ad647843d6b06790f5ac6362cd302697e05927c164bf314fb354f9)
(br 92
(br 180
(pk 7 9 0x684c78d68d0a3636616e1b582c9547d0b3cc614614811d33421c563df1254e90cf10238a6b4c50810cf255a10c7b4a755f11c709511f345a11a117f6cdd50cc9a261c5adb32dc4fc18b2256b6cd3b3cc20c228df93b1a1114d286284563c813ade5)
(br 204
(pk 6 8 0x689120d16fda10c288a4dd1933c2766a80af6d56b47dbf4fc3541a62f81a69d9026a8204af15679a7e7d82863ed191141dd615b304ddb3615e50c58fb61429c2ed8f79489204eb)
(pk 7 11 0x2547944dc952241e13a24091e1ab23ccf0b70cf888b16f0816e478b6315d1204eb046c4fd3b0d563dd1204fb61402486f44c1bd3f3a468b420d591e6784ec813ac204fb09f0799172dc15e9f89f92e03a0a61a81642992e1e96ed99021860be21669a7e16b64c1e41e5a542ccf254e9615f9)))
(br 72
(pk 7 10 0x3cc15e798da0579e62dc35825ad0eb01a90279b0a09f8dd1d56ccf334418a0972dcd10d142cf3794314314450679a2858eb079b5a3446b468a9ecabc2b483ecbf097169216c58629d65b87585f85b98a5953f02fceb1343fc679a213b10b3cd3f0c53ae09684344dd06286288a1b53450b3cd6965599)
(pk 7 12 0x1aae986ea320c3b426884a80e9255a310b6bdd57843665b8698e9255f173c7fad2061cbf16e269f20f968461dcf04d0b7374ff34428c7c833caf3cc956641a2b48314f33e42241a279ad21d618a799f22d21561693cc7c95e2d963205b30811d214f6d4f963c69))))
(br 202
(br 72
(pk 6 8 0x18f0d6ade7f92a3aa0c79026298b785690798799661ce2ed432540ff3ecab0ff33c799a22f81a67992a1432041e64abaa0f3345e15a53b)
(pk 7 11 0xb71941e67c81a4d80e5bf0d6b5e1635bd3f0429fec596e0628b793f3fdbf664810c53e499033c7bb1e27e7fa361661fe62862840966c59e64a839cb318a1d24642364a8748f9204c563c345111a416e0ff2dc9f6641fe8c874874be21d2d08ea8c7bc20b316333ce2902d08c6b482ccf3061a360b36fcf374d9925455))
(pk 6 7 0x1b4276799020599e62a9a20df8ba09f174553440a19fe2a8ba4abaa079a760e70558520407f99e2fa3618a3fcf325519)))))
(br 178
(br 102
(br 206
(br 106
(pk 6 9 0xbf2ccfb07c8ba4882045d06e57720455614154234811f21fe3e43fd8562c2cc1f64d87d8428408aa49966208234bd1f21e6c2b420b3664bf85e8b33cd5f09c89)
(pk 7 12 0x2240c52444544434413e7987f9a20b33167988248830a664ff19c30adc99946c890758972dc55832cff11b3dc9f3145d1b91696941e67f83ec349f28d9121f21e6cc9ba4281027596e0fb09f3148111a1663ec8946c234449e605e9f68d80813ed1b225991244dc6e51b09f2248508d444550551772044487c8248f91e41ee498cb0cb0bf08533c4fa36599021fe688249120e81449f1a2068bd2e88f20eb32c6143ade90eb3e51b20434511314b5))
(br 136
(pk 6 9 0xccac6163204a30811c130c19119cd123543185036986488704ab204c50dd08d614b4862c9105998a09f244dd0a43759130acc9e62d228646c2dc81374332382c791e04894ef48539992e4b3614eb)
(br 106
(pk 6 9 0x50c6d58c20465cc7ad2e081841848d2f5cd0fb0f33163ed3707d89f9668da961220811544105b91a0b33ec812e43d051863a369b88da965587989b96b23c0931545c8893ccb361d85)
(pk 7 11 0x2de0ab204ff50d993743cc7587a51b19950c06d3fd430a716e8d9126e87c872c27d7746c81315c107cb72e6811a7b99915f6fcf31bd03fded57c7b4f2b0e081315f56642cc1912cc1667d976d9abe0eb2e43e48f0b30f927c8111a62bd28db0a055a86369cd0599e60ff1561fe2ad916654337485))))
(br 110
(pk 6 10 0x39a1c150c17a8d88d863d1b1fec9a86ce9110e0a22ca8d21660811b41f2e08ba3151b191199276e0a862363e43cc3fc8d8599e62e83fc7985ea362eb26e8b3a1e974431c5f44491)
(br 70
(br 206
(pk 6 10 0x2362366ed4305f97a3440eb2045dd6906a98a5e8679a2a196e19e1a27985e9d60f33441e66a97a05f9aa5e8d117d930888d53142ec33cd150cb7744910878626e41642fc95092033d8f27c33c9550d0f664e1)
(pk 7 13 0x12a5c8e133c66475a221c2143204d51434441d688819eb1a86ccbca1e63841241fe0ff58de53ec8916b112709aa4ab221323541ee4fcd5314172889a20f4b42384d5255cd0b72d637a15f1e67d81d68d8f3834204b7315e90c566406f46ce1265b10e135e2327d87d97f0678fb0ff3cd9352c5b0799873143ec33cf30f316edc867abe5ca6e6a862dd144585))
(br 106
(pk 7 10 0xf308512ae68c3840a322a80de899a60b70b75ac8f3dc7385a4551c11a1155d118733a1e97053706d18b61c7a42ab3ae8b0a03e59d1646f2549b073bca0de3cab4a7e2762dc34c16ecea867392e6292202dbca05b87a4b81667396e4098ae084282d6125e9684957341bc26e7992e0f31bc7042dcc525d8704bb825583ec351ab1e62adc117f0490ca39a324484b825ce72cc1665ace761c2367da324087449d98a46495614b9)
(pk 7 10 0x31c614628e639a3827ca36488c28c28c2b4234ab5ade1c15bd431850c53e437a7c9763ca15f166315e9615bf062b0a3e4ca9328db620c7a36a188d85b9a162c46cd888d846c817a462b42df84dcd09e611b1e6c5b263161d62cd1b0d150cb7143265d12459d)))))
(br 180
(br 206
(br 169
(pk 7 9 0x79b1646862c8d9f2de850c1632fcf946c5d18f067a1e4a862862ad67c9aa7080f37a4817047a4c58bd07bb8a6ab0a8e8708f70ff0659ee8e9aa0c33fc7b83ac7bb665acb350c14623e32cb36641965a9fe7984f8bb859b7679820423c8d63ceb444cd)
(br 177
(pk 7 13 0xe4408f907b96e0c55adb50ab1b53d2286ea8b739c50cf7354bd05f91b3e417e314d53dc8d08d6f42360c515e879aa4a87b8629aa7c9c211b0c59ce04d96ebf84888946cf7354bd068de5315994742220f72dcff2047941a27f87d870cc5bca7fad6a1840a22cc8134810551123dcbd0fb0f75fcf9354cd)
(br 175
(pk 7 10 0x1aa9f9996cc6cc2ece1a22cf86654b366bf8205110f33558b04084686a6a83ccd573c1aae1888b169f86a82ccd52245dc2358532d998343c20ff8057f35425434cf946c1f21f2bf9aa669c22ee0c370cbba962d60d53354b0a5a360ebbe2e19aa665b311b19acfb0a02d51b18cb30cc9e666846dd70f3694b762d1d)
(pk 7 10 0x2ee6943163fcf32221022ac46a36df8c28618c79aa4a9c23161e68d89f97a0c7b0a6a81d2599a61aa7b8c58234f31b33ddc332e8d902c9a3a10211a6a82accb079879b66e19aa7b81a27fa2208d70cf34fc3dc214f32221024458f664cd))))
(br 194
(br 136
(pk 4 5 0xd78c619a34dbb02cd87334c51991a55ad5f)
(br 116
(pk 7 11 0x1aa2363f9263264bb662be07364c0b339db343df125412e33d8f1937c46f58705ac9383415f694eb63c326a9a16064d0b62c29e4095f06b72d991a0c546c46c2fec78b9bba40844815e62ad608d8a662b2640819325c3d2043264b91a5cbe22fe11b54c3cd4f64db96cc57c5acb761d1d)
(pk 7 11 0x18b14f2f42accd23a23a13e3fc6bd8f0fb31ea7863cc554db30d9b1e0f9315536ec54c3858f1870a9987204b9475c546c07098a55b1e18632c6cdc353c386c798711d091705b357d7f0b30b331461d8b1e51f6704dc866cab63d4f0474a73cc695c71c163c2558357d6b)))
(br 218
(pk 7 11 0x88902ca84f881244654d280892ada5834b9046dc11c1057b823147320406127df1254b93a432a62cd29228897a286286c582be344b93cd0b0b91b93142e46e4c506e4c50ff1a6c5aa6dd8b658cd51ad20d7c462db93a43c27a4914448d)
(pk 7 10 0x286236bf816aa1b16a98dd011e29c59b169da861a12d6d28b587dafec7a9e0e724454c1ce4b97a1ee31ea784bb0e40a3a629aa11b1e56cc795872041aa40861d4f2d60af204b72f422446c8137434a8d87f825ce713e698a61875fc3cd4f2dcc5474e9))))
(br 175
(br 204
(br 136
(pk 5 8 0x8c8464408464a7244b33340da628eb0739666e811927ceb62cb902ec54c8f27c08a48966758f3335d1)
(br 106
(pk 6 9 0x11d19a119366b98e187fa3227ed9b8e11d4fdc50e113f4743cc8999acea361733fc0cd465836857f04c93b3cc1e64cb3a05ed3b2e4f34643ec3ec810fb0fb46489334b3)
(pk 7 10 0x1b30b3106b82d9859b1619a276306e3b7ebf8c3847c6d10b61c18ac3862bead8a3a4c816e9b91a10218e1965b9328e8cd0b311a1009325ba3a3358b674f308c99a16611f744d9976053b8673d8362d731bf23e1d62dd8b0f34dc20d6cdc30a744cb371c1f2538c196e14e2ddbf0474a73cd3711d03cc9f5dc2324894e669660ff137234cd1259d03fdc76c43158713f3747081765bb6641a1bf6cdc571d1d2651b)))
(br 244
(br 136
(pk 7 10 0xdd059a360c52dcf32f404fa36d2b6604f9d6c583ac9f02bcf313e3790274ba211b4641d653b6608c91a29cf30469d230ec59d6e897a5c817ae884690211b6958b05a902478bf93f008a4f8f253a36599d61c124cd28408c38c56c48d3cccd)
(br 116
(pk 6 8 0xeb61cb71645ecc3a1e16b30e8792a3625fc4fd0b2e630ec791a27e2f42f4490d2b221c52043cc8d3140b2408694f3234bd2dd1d)
(pk 7 11 0x224e1069afe276c59e60bfb66598d987458362d7308c879a6ec18d9879ad60f329c3665996e89b7ee38e59eb040b82d9b1e8d83824884f91a8d8e109f16a09f6c48d0cd09b9c775db1474810c3b1620d0b70f31d653c1609f3345ba7ec58c186c4d9bae14e3e59f5ccbb46dd10ff0579f60e10e13ec8d6c51b1259d)))
(pk 7 11 0x40b8ab588891b02cceb4440b596644a366a99a0774895acd5475c10d51110b33551b0c7a3613f2364498f2f4b9073ad630e79a3ad88674675873cc60c12223424cbd3359d07d97a1fe24ccd3551b08d9e141ad899f0cd645117441c2d88334b312a0fb2347084682cc933eccd464d51d202cd873341724687d8c599e19a598928c9aa29e2544fc8d0b3474e95adf9)))
(br 169
(br 181
(pk 7 13 0x1c22f4669aa11a474e90f70913742043751111d354cd0668669ba1aa0ab334dd11f2cdb331433c3ccdd079a6e2cd8762c1564087b88fb6659a3ad8847d1d645e911b1bd1bb3559d18b1ba1aa7cb0e0de9667b8f61a72cc87818aeb9aa7c83dccb222354cd6cdb908ea3e0dd4759d21e09947c47c354e1234f908d14e0ab65c5b19d2229b823e40946858674cf0d55bc2443cc8947cb333599)
(pk 7 11 0xf302cc9f3ac27cf3079b0e6299a88813e62867a3ec78704c793e1aa4085ddaf31ed885db3a598628bb3e51b0e91ad1b96ec3a43e5b1066b8a0f298a12a74ba2d8bd21f21d361c616e58f46c66430e0ff46ccd374c54456f))
(pk 7 12 0x35408db26f4b4ad3869da31b95fda118b0cd0cd9832ad8f354236234b90d3b1e9f9d21370a317218a9bb7ee387d8a763c0dd2bc9504fcb71b32f4814742dedf867b1e5c9d22361f20639569f9f69b85c833c8d6c43ec11ad8b6a08d6c5e52ad8f355e911b0ab3169b8990c58fb0cd3e53707db22559aa028d3f2f4b93a5b95ad4f))))))))
(br 180
(br 182
(br 136
(pk 7 12 0x1ad1ad30c28cb190208119ad698a05585ba36c78334d6844b4255ac6469a20c534c5783151b016e8d9124688d8628a3a364082dd1b224bd674314674610896f45845fc57956698448d11933151b16da5029c8109131caf0d116e2a6c9a36599e60da0da30ec286e8dc86b5936c46d0d11a6156b1b4a4098a7382cd7f1a50a199d694674b746c29c62c46cb35fd872f4eb)
(br 176
(br 124
(br 90
(pk 7 10 0x17751c63ca3b4a0b1b0e3eb6a1b7166a38c5b4a2deca868c67d9506298b1e5a55bc69467cb9b3aa3b1ee2858d9533a0d2aeeb7b8a03acb7314c5ade17361d8363c236d298511b63cc3846d8f675476e458cce8b78b371461cce8ceb4a0c3a363547d19d19a19d61c7d204b351db1)
(pk 7 9 0xdc85b8fa1aa1aa69838a57a16798da0f35fc3eb4a1e666866866b0e0d296e308fe0c7be28d8d25e83ad1b1b9362c386a86a9a615e057b4255a16798da079a8e1e6f88d21a16d4c51a102ac9f34df1355a505d8cea266a8eb17b05790218425d0b61cf33348d))
(br 194
(pk 6 9 0x31ee28c7b4a02ccc79022e96af08d1853b1e2fe236c7b4adc8ca8ff17f0cd33ec1a8e18b67c62da5066b3e0b76fc2dccd6b5e11cf00c96e16e66b5a316d2b72c79563460e3b62b783cd6f62d951b963d87)
(br 214
(br 91
(pk 7 9 0x60c3dd9503ad8f19d2fc204c56fcb50f2b6231edc863db97d431edc8bf9933ead095610211f5fc45c8fb1e5eb92d281d6408184f747cbd07ba3e5a823d9d0ce9125e8b18235e519d684715c94fc813342107597a23eef8739563265ec45d8f67485)
(pk 7 9 0x1fe429a56857f0558fb6958f0ce8b99f68b817ad2b92c78c79733fd9308508d0d0a36409d616a0891b4ab3dccb0d898a2cc2fe4089f8bfb8adf99a3260c9956bf815e9db429fa1638a64c0a7204c519ad09663681e5326d0bea3461a351deb7257f694f3))
(br 104
(br 208
(br 254
(pk 6 8 0x57af618f58c972f44690209a234166798da16e3cccd2242cc0b728c6fcb33dc7d0f3196368658c183cd7b7954b3345d)
(pk 7 11 0xcd1636dc58c72cab62c33a658224f719d0669124795e5bb1e2ee63c3ec3dc79877463df564d1b1b419311b45dd31637958f6947f0b70cb1930b346cf31b41f6c7b4a5587385982cc93174f70368ea32631e1b4f70854fc5d7d432c799a50f2ac61e69f99a5585b8f3043dbb7948907999a1e53345d245c918f10f1f364c8b90a1bb5dc2bd8f3359d14e11))
(pk 6 10 0x68c214e3b6a28ece831edfa8e3165dc081714b504096e5eb1ed2b9204b95e166db9021661343cccd22430e63dbf6742dc16ec5b2a316c783eda331ea3b4a01f4b360db71b76745d016edfb1ea3811b68d6f63da5895b9))
(br 264
(pk 7 10 0x1c76546940f7674d2b2a66a8e0cd392ce8b18355930832dc0893dca77d5c96958f18f0fb0f704d3ecd5334236428cd08d9c33cc6d0550378da4485b8fa31e39d630e1b1e1e670d9346da51fc3864ec6d0bdafe3cac783dcb74ec39c3dca70c79027db26d289f8f70f7020922204fb25ccd2ada1)
(pk 7 9 0x58c8128e19d1a563c8f46c316d08d28b793b13f335a125cf319d03f8fad08a7863db90b31f49165428e63d9d07b8fad08758f7654cd063d4767451cb181ee53b72c7b2a5a83085c8eb1ce40839c3d0bf23e2683cd1f184890c998f3dc3ac63cf770c58c1f4af39c35694b7))))))
(br 106
(br 85
(br 124
(pk 6 8 0x31e2c834cf50c50c558c612340af3dc9b07b93634a3dcc52347908d05386a66850d59030ca70f72365f86a1760d35fc6f165a11b491)
(pk 7 11 0xa7244684224489a55fc28ebf8a394339c18338ed2ab2798b631e51cf527c133164b50c99ce449660b35640da628629668d82bcb5059859a665a8b21a536266d470c19e611259ab23262b2e1b1e36afec285c89f8b916431eb19220acace0f6244b716c60cc7ac60892dd1b3dc163244fb05b9360d30d323c9b224b50fb0892d54339c1bc628a384486111da509b09b224b33ccbd))
(br 195
(pk 5 8 0xcab86a3b3a0a73e409f2ccf945d1b0cda8e28e16e7cb2aa187159d14706d4e2bdac28314d33e4f566d7f)
(br 206
(pk 7 10 0x46d7731e31ebf9332a616a27edf8b751c0513148d18b0678f216e14e1a922d099a08d3ccc596a7c80fae793f5fc694fb0c506695e51da505a95e599e62fe63cd0947059a8e63c31ecb87b8f351d7f844336c98578ac9e6bb8564b534abfb6a32e2dd1b2f403098a46b4a07bafe1349b2a66682ccf318f57cb53e427)
(pk 6 8 0x18f28e48860d476c431428ebfb1e08db06a3b624086984f8aa0d31f5a50f30b32bc3cd8b2d40ba6982bc6d0c316e3e93619a0f7316bf9431b4a7244f9))))
(br 66
(pk 7 11 0x14b30e362038a59b42b79569f85bd470ff38a6b4216cd851d6f6b48118b28e5eb62c3afe0bd07aa96c58c5aa6698598bd0689ea7fa7ece83ccd30b3039cb32e4d32040b539cab2c6316c3858da10b354d9d2f461c3fd9d345430a9b2631e61caf96e0ab326d082cd1d6b48108e9020a3a3ed28c99663adad2d416a3682cd476941e6d095364c5b9a223a34a68845c3ad472043443acbd6d4b70bd1ad65c2cc2ccb1b1616658cbd685936751b)
(pk 7 11 0x342369562a67b9870e0a161f27a8d09b93dc2de36a7e13b13b66d5f61d7f0b5073879b3e599021a12ac7b9870ab1ee61cb32c65e818ad18e4b42a3862cc9966a99f2a187f8b70b705b9ee7cac6036b42c98c596e2be2fe28edcb426f451c24c812d4f92cd1b0e714754c19616e449a27f83444fcf53fc37e598d354c2a61a10b56d4d13d4d362cf30b705fcf3684d107596e5e8d0862c7d1f25eb7a1472dc2cccbb261e61eecb9473e4b546d9d)))))
(br 142
(br 206
(br 106
(br 94
(pk 6 10 0x5fc51cb1ae616b63c16ea3afeef81364096616e55b1673863ca708f0a398f77c9b14ebf8224bf54c2fc51cb746cf7089015eb38f64898a1125386cd7f3162b2cbb4a0cd2244085794e0af29da12ccf3)
(pk 7 12 0xc50e70bf8bf98a738629e6d28314f33d451c5591b0d298a7993e4882ac29cf32c60ab3ccf50f70a99fe798c795365c1bf5dc2dd8f5fd4727c9116414e334916143cc6942fe3dda51f49105fcb351c7981935fce7135a531431eb982bd990f35fd5f0f30f362d5302bd8f5cc0973fd8f5fda105ccff17339ddf1330c5059b26335f566577016a659eec7aa6cb8ac863c1eec7ab2366cfbdabfa8ee08d28cd61481))
(pk 7 14 0xd30ab3fc8101567b90266b3202ac8d335990b309996e0d609f98a4688a5584fc9f1532350b0c58cbb32bb966668df8bb85dd9727d530d362cb5204f309f14729cea82cc24d9365cb546c54c204ff0ab0ab2342c82699911a18754c1a6538b30ab0d5c12d481187054c9b42c26cd362cbd3cc1d640829cb332e28e7597a8d90a07f9ce31e236269856948115308511b22446c8d7b458c58d530f346c812f4e9))
(br 194
(br 106
(pk 7 11 0x2241e66697217f3d41e6c18b394e3687b99a0bb16b29c6d6949100f32cda51e4b90398f32cc059b86579e653824c29cf32cc34abf92e5c90217631407a9e6bf92e5c87b8f329c910f41646942b2d288a3c846cf30733dc89065ca71b466828ee0afe7a84d8665472cebf8c5ad6d292255825dc70c5b32b7947036a363341fe8db7ac784f86d3d587)
(pk 6 9 0xff0234ab204f73341ba4680b31e453204c508d19a0b58a6669025c9e60f36f42e4c546c46c46c8d08d079a362de46dbd2f4810d891a1460b72bc3d91a0cf63c3aa36de80970f4bd0ea18b25c8d6cda52e4e9))
(pk 5 7 0x558f30f334c28ef2a36064d7f14f65d1b1fce90e18b551c21446c8918a0f31b4f52acd5)))
(br 194
(br 110
(br 102
(pk 7 9 0xff0629567b846811a559ee2a62a6df86656b5bd877b4122cc80912ac5323481674f303cc9f5bc224a70610518ce1548104098a6586286288a0d218a40a167991ab0816cab05993e798910690f309f4fc8105b9020314af32c6d0ab13f2dc813fd8f23511)
(pk 7 11 0xe0ab23d42cc664b703fd613cc3fd1127c053902caa2248814626d95204079b3a8891a4897a2a818ad88c78aa8882bd613e22c24a817a8892262846c3a434ac24682f42ccf358427c53a224881d231ac2444ce92a2ab2a3d5d511115970423674826c5544446c1551129c8111b22246829d8b061b32ce91b11b2b2748738dd8f316c2b21a5dd2cd11255bd))
(br 102
(br 136
(pk 6 8 0x584ff17a16605534a5f887966b082359d26c810b30b096618a2a62a6a39664096a06547c04090657a7e628628af881665a5234f3)
(br 176
(pk 7 9 0x32a79a7e28e59c1e64099630619634a7991b1095e0cb63c314e29ee1661ee1ee65b1e1ee3cd83765b30ff19917f6956b0b30ff3cd8707b8224f72dc6648d6cd830a3057ad6d28d287bb270589f8539663061e6c98c9b4adcb661953cc6cc3cd996e58751ddd0409663265b8664810af95e2d6cc91a7983fcf315f0eb314cb0cb33216b664a76943ec7f83c8811665783cd3f57cd551d9d)
(pk 7 12 0x7b83148167429ec586fc91027cc554c8d05509313327cc505b8ab3148d2041660ab234c514d99674f30810c38b64687b9870c39fe1671b33dda5234e2b8630eccafe37208d3cd9b0f31f628e55b4a0f320453966b587d89f96621e3d48f0f32341fec58a60c7184234234f91e4ab0dd8f523c59b0ede82ec911022ca57c57d3370c346afb320812bc9983fd3354c28c7db463322661acf71f64d83d49131d6b0b315f0cb16c8d0453d4f3674d5)))
(br 94
(br 222
(pk 6 11 0xa9851c81081564d50ce98b6c408f2bcc385791a27e43c952e4e91f110f1ee998748ce89536a4095e05556426c448f72dc3a50f2e4d55ac3e4366c7b168d806ec592dd4720455046da53cc46ceb56511)
(pk 7 10 0xd28c782adb90b751da558446c7d4f28f2b723261022ac2ccc7b665ba8eb097265407b91a6a98a0eb26c878aa18b3543cd616940f3354590799aa43c9107b8e963c584144b329c81046a8e07bb1e468aa2a659c61c75df105535547585d503cc5842c9d64083cc3dd8f3541d6a3ac2468aa5ab2a1ee0c79c357c2bcb534a5ba361221ee998798449ee0d2bcadc91ae183156546cd55659d))
(pk 7 10 0xf71644094e0cf29c33c590c79a5164811540d53ccf51e93320513d43d694c502ecd53d44448d851d9558455015e678f3354f51670f3236cc8aade82ecf505f8be58455694950f31d946c3cc810f33721d2c79aa1e60e96c43ad8f51d611110659023e4205a50811f22d9aaac8b085f9aa70854c9f3d4b5))))
(br 206
(br 106
(pk 7 11 0x316679ea1e61e63167a99ede8316488af9ea4f8489020f51eeeb8a18f71e6de92acc83fc5517e0ff3ec7d0898f710f30c3dcb51f4f933463c798b187b9af5ed430850af334314f901ee53b1ee0ab2bf82d5770382f0aeea1b7a11a11af29221635cc3d2b1afeacb6a1e956417e6796e0591f44880a2428fa2442d3e51b0798f9214de862b2a1f63cccd62cbd)
(br 136
(pk 6 9 0xd16f47581f40cef48d27f9ba0dd2340f227e468409ba7f9a207987927c18a4f9227f8144ff3440fa518315632ac0b71f48d3ac81664cd)
(br 66
(pk 6 11 0x3fcd086686698e34a7f82cccd0cc99aafb167987385e9a60e733d9906588a05ac688ec8f2bb99ad296e1961025b85b9a2b19fea186788d15909118b3acb71591222b2d28ca9591bd704565a56d4f92f51b)
(pk 7 11 0x1991fe1ce0cd43d990cd02acb7374d10374b76f40cb3442ac5b9026e81ee5b9023d577335993fd4304684f99acc8664cd31c18a4f8bd98b08903396e4fc8d0234ab334dd3d4d13fcf302dc812f4204dc863d7318aac96a0bb5cc3e4dfb420ff58d8b6f51b))))
(pk 7 10 0xff0ff1b4dba866688d8799433340eb1fe66a863e81fea199a236d680b350d99335b13748507d1430c59ea0b3664224f550dbd334d51a105ccb746c60c5ace0b16655bd0cba86d890a02547d6ecf91c103eb16d2ad63822aceca866a8d69bd32a32a34228642868442ad64ab7ad886b48518b6f40b2de813f39ddd254852cd11375b5)))))
(br 210
(br 182
(br 124
(br 106
(br 85
(pk 7 9 0x2fc58d6b1041663a96a2d60e607b882398910d4892f41641649b18a3d41ee33d8f024936164b70bf36a15e2fc62bf203097edc86797f15e4dbd2b5ac6468a5862ac61861f63156363c12222679b4217614358ccf63c9301a6c38b6b08578a199e15e6286286f5b73ecbf58d6b04d922226122798629a60f35843cd6b3dc5b5646d)
(br 195
(pk 7 9 0xa1b1e08d2ecb70bb8f4b26b2ad615e2ec2bd4717e09f32e3e9668b86196b0bf51c24429c7d16b234b744c2fc0fa5b93615e15eb58bf28c1b427c1b48f2f45f8bf8bf6dc28e4f84f86f1f4c534cf70af32e2c233ad88584af44c396b2b2ea385fc8f17f29c584396a3961644af5acf3)
(pk 7 9 0x4883d912136b181eea1af61a61a65d86295ea587b8fb18ab18da2361223862d8c504b9e63ecb35ec30c2bcc50bf9322fe5a966a58678af0f71f662845cd31f659ac63e8b087b82bcf32cc7d1613341437a5652c2138c18879972feb5872db90b31f41f6c599ac785ed6b1650d30fb334b363c2758d9d)))
(br 176
(br 220
(br 76
(pk 7 9 0x6740b7286c391a2a8478bdb3a15e68434c39cc350c471f40fe0a1b9ec391e2a83cca1b0e468b5861d6b30c2f6ce9872dc5bc50c5bcf316f72d8723c7d0a40b31f49318751c3eab5857834d6f0a588ec391ea39e62d651cb7851d171ee3edcf46c69)
(pk 7 11 0x699f63ac08f5bcd30468d22042fe23926c39e603c99a0aa5f8c52341f42f661c6747d1cc1a6399564497a5b844c75b0e1a667444c75b0e1787d879b0e1f618b51dad5bc19e0933cc692245acbd2cc630b50b596a4685ac6918f1875ac892f5b546c3cc31e678f32d42d451c5b861cf320416f63ca3bfa1d63ddf119d11f0f362d8718d1b224cd0cf11e3cc14e478bf86991e8da8e2c60f4b72f421))
(br 252
(pk 7 11 0x7d2f42340f2618b71f63562cad8b0e3e9322366441f4bd0234b71e4b184c85f97a8dbbe16617a11a5bac62de5ac0cd6ed6f17b47d7708d17ac7a365587988f85e9660e747cb28739c70afb96b29663eb6207990208f3cc6d2d42fc8d08d08f63cbd745871242f428e5e8d58d8b0e3e9320478d15bcd30c99327b8cf85948f07d315b161cf30b585acbd47cb2b620bd56464c565ab28e3182358f6d5d146c69)
(pk 6 9 0x5aade11233a5ac320f20f35ede505e9127b83dc224f31f51b3ea19a31e11b5ede52f434c8d91a55b4208f8448b518d9104096e3866d48f63d6f05dd1b2ad7b0ce9121e62ccce96a0af0ab3cc24d1b224bd125d1)))
(pk 7 13 0xb1874d5f15f3acbd82c8bd0bf23411a5f98f3ed6346c2dc1ce296594d350c6d0f715f0f6acaa39e6b78248c59871023e8d0827c578aa52c684f31f5c9081594166a38816e42cc1a6408fae28362c3abe2f661c28e60c9f1a15fd4b6e5ed46c99)))
(br 117
(br 94
(pk 6 9 0x17b10228e8d85fc1ce5b972b0863c44cbf5ec63cb28cdadec9a363f8888bb0c296e16e898c5a2203ccb751ce7205610c5a221e6584e72e41652dc88b6219a2fc1776c5652dd1346d87)
(pk 7 10 0x888e4ac22c2c28444b0b0e46417e4c9c905d9323fb820ff23611a88ba2232b0b5a1872641bc30c4c87b96f6b56123c6b4c986188c93e66a36598da1bd236668738d30d8adea18725c346c99013361de92e4cd44446c31eb0a3209358434ebf9cec3b0a18b1fe88857cb31192dc4642342e45999ac3a223c8b785bd876c4235110f30678b75bc7d0b705bb1e5aa32b09a6161232a7851d4f18357d8703f97e4643cc63d6164c61ccd5bd1b6b481))
(br 103
(br 121
(br 189
(pk 7 11 0x6a8c72ee2c2c281665a9aade86a87388cb5ac99a130a161684585856ac444464d56f4810638b94441cebb8c29776ad610409660c9b422884d81a828c351f4b320519354bd0b51b11935848c97233a6a9ee33a33a5b82e45b66d1b)
(pk 7 11 0xe08cfb3ac982325c816ad68b31a249a36c9b160f703eb3a64d1b2cc444d10693621835659d0ceb260fedca22e0aee1611676e5196141932ccaf0b30b346c2b2e28acac215e888d2ef86446b464c6962d6172428e5e911064dad02dd856adc32cd614656f))
(pk 7 11 0xceac611a58cd50579aa0533546d0b190a68a860ab0488da46585013657ad6bd813e598fa8c97a6a9ce0ff3441a27f80d16857b77cb950c0bdb72ef9a252c5ec6685b9a24759d46c1c12ac6d015edeaf64d97a6a8b7863dc958c04497a19636a32c28e498507d34422e5b97ad0ba61b72f59d0ceaf62ee34264d7b34543584f7))
(br 89
(br 194
(pk 7 10 0x5a88d8f72f56114b08d88d8f75bd610f717f46d4b6e42c216b47d1b5ec2366a96152d592ac52c08db62af9e688839d6114b05dccd3cd6111db961c23ea580892bcf32d424424c658b73dccd14716e4441bc46cfb05ba360de2e45a95e7990216b16e7b85bca589d95e1e84ecaf1b4f3224bd58519)
(br 201
(br 94
(pk 7 12 0x4f9a618f1262deaca2e5ad1b1872c62c6565431630585c95ac47c75cc1b1ec3811e3eac28c902187584b196e156ac9aa7385c87b49946c18f2d649a362de1262c655bbe5bac27b83428f9ad5ac0af205a15bc08d902b7b4215eb5b921bf5fccf85ecaf20427c29caf4454b14b1c30ab3ed6f564f3)
(pk 7 11 0xd09117a48103547d46c5bcf30c705335415e6a8fa738798b7a3607b91b2ac9971416f46cab3541aa73a2236ab211b31c8883cc810f371415e79a22a586fde10b79563683ec3ccb50f333481024cf73cc6d725616b42365a82de8dbbe0c79262d6c5a36ce90a29607d97b725c50f37443cc8dbdaac93209931c09f52d1b3cd110c7855adee887382bc5b0fb0b739c5318f19122416e73b421e9321e61121e640b426686acf31b5c9584d1))
(br 208
(br 140
(pk 5 6 0x889a25c83cc58d6b35415ea5a2209dc1ac588d87bade58d8f584bd)
(br 85
(pk 7 10 0x10242846c888ea0673ecb188d90a4099a0f35842867a8f7236e08334f32222c64c9a23685b9b52221e60f75ecb196e444222478799aa369122c646c810888b20fb58e1105c9ee1bc890b087baf708ab214311b5ed650d31eea58738fb58de9214bd)
(pk 7 10 0x16323616f2363eb8a408d503cd7f5ec07b96e4c8fac78316b785bddf63c9908910266bfa19618a0733ec2fef59a217f3cc6d2647d0890893443cc81335ad5843dcd8852d1b4443ec1f64084098abf817258cb73dc46cf334446c2fc2dc973dcbd5847f)))
(br 104
(pk 6 8 0x4096e5c830e408fa2be2365bd591b4990490f331c3345b84946d9d0990af94b46cf34443cc5f857b9211b3cc50d8f5bc1863cc6d5ed61)
(pk 7 11 0x33a354668674888d2ac89d8c5b3a2b26ab92081264d888d8e7444236558b2b0e6a8da11b674372738e48ceab2799aa14b46d1118b1e363c37e0cd3cdcb51cc7b0e36222636af6b0830e5bac22f62d65858735446cfb08fb0e30e11f61ccd72c22216b7256147cb7af67982d679ac23622f6b096e7bc2208da8e52d9d08da96888ce8d572467559704bd)))))
(br 187
(br 68
(br 104
(pk 5 8 0x1e6326092a1852dd110a799fe1e68d817a2e4f352c2f473ab2888799930f30f37258b0e71e561)
(pk 7 13 0x888ac8acb926a8a38d522205b8e71f5b10f3355c914b222222354e75648103fcd552c3343cd8b5845855914b0cd5851906aa96016b2bc6d19af2a3e79ac21aa15679ab22964442bd614648161444c2c25b8b0ab2a1811961c5b34cd50594b746c5ac222b796723c32623ebdac24d84645ed1f584b92bc34c584af04449f34c584af26c5b3cc1a66a88d99d0bf1672acd50f3286b08b6039c75d6b584af08f1612e4b73cc2f3dcbd))
(br 228
(pk 7 9 0x29619a64c3dc5b17b1ee5bac23262763e815e269aa23e2be3eac24d8675592761591f42bc7b86847d0bd6126e113cc50c1259d0658f31b46ac3eca1af6d087d99d0ce96e50d8f845613444ec3cc62d936741fe79959355c1)
(pk 7 11 0x51c6aaca1fe286408d50bd4454b0b799a1fd684d11a12dec2ac20739aa55852dd167458585111046b42b09a2ac85e866a2217ab08a38b3a8603cccd1b4d10a39e6c2ac2dc83fc7441fec9b82a5b3a04c9a2cea8631e1f6b7ac219a39d11564690b096a222688b08fb05847d2bc0c991eb095e179e65e87d8559e634c5858556449)))
(pk 7 11 0x7fbda2b230e1473cc28ea59ee3d432ecdb0ef4860cd3a968cafe6a85ecab07b93b0f32f67d9560f3335876e41a6b783cd6f02f4f36ac7bb4216f64d8f16c2de7987385e9e68f86a9f617a32b082f48f9672bc61c17ab0a3e1872f4464b959c2f0c539d11))))))
(br 194
(br 102
(br 176
(br 183
(pk 5 7 0x8d1c766409f2cc3a9722451911b18b38664caf0bd11b28c51c0891ecf72dcb3465ad)
(br 195
(pk 6 10 0x1e6b587997751cd581ee15e79966b58a594f0ff5ddab08fabe23e3463cc8f226bb83cc53966b5a8e04f8b73ac32c5b9ee08d3acc36cc11e248249025acf30799221d60f33549322513685dd)
(pk 7 14 0xf70f3326a38d58d59fe196a3a320ff0ff3541ee6adb33cda159c1fe7987fa320893cc42c9d8798f727cb36cc2dc102598ab3cc23ed38f32323a606bcab2cc911d91af74c8919c754497759907d9260b92342e48929c2986cc2ccb95acab0d9aee8ca36d0813e5ca221867f829eacb4204969cd0bb20409064f8970798fbafe04fa3e79b86b38c60ff2bc9d97616615eb3a26ee81feb39e629e2cf0996ed6b661fe69c0ff2dda76659d6ad7b)))
(br 136
(pk 6 9 0xc38d985c95e5aabe11f5ed590b933c15e31c8d88d956ac88dabe19157d872cc11ec3846d7b56427c2cd9d2de166675991471476758757c5bc6759904cd5f3cd8759ceb)
(pk 7 11 0x2cc30617a0fb60c892355f1835651b0b30b32acb78c38565ab09f60db359c52c11acc8c18ff2b2bbabe055224166449021127f95959d9d07d97b56424c112306ecaf6ce827cf361d5f46c2ee63c7face1830c1a968db3a0b39b371da161c17b68d471471c7685876655f5fc1dd6643baccb3a1f2c3abe53c3e47b871c2351f46c6f43cc6f51f7b5b35ed595acd5)))
(br 142
(br 106
(br 54
(pk 7 11 0x14eb384db260238e75ecaf23259846cf305f9561564d9ee44853d7b0b35ac17f6e45ad995ed6716714e11e7481593a47339c1596acaf3ccb30f43cca3859ad61ce2ce236599e6ac9562d60f359c57cb3afe4bb0e4c84d830c2ce7b97a44afe5ac91)
(pk 7 11 0x99039ab21592049903993e2664d85f8699664c86ac0e6ac9025997a13b3a08159d190910ce93259b9a16b0af3cd9d0f32f42ec16b39c798acb56ce9664c89a02dce71e4c70e90f324415e798479720773cce9204bd05e9226781bce706f1cc06f39c0debd9e65e90217b39c1b36655f2b279932598136598f206f1e65983cc972e4810f318a3662f66ace72cc991343d))
(pk 7 10 0x2b207bb3259817f52d6705e8c54cd5f7646ac7f899846863b06ccabe16626e5eab2ce9e603ad4757dd946c990b707f95e3682cec9859c59d932058725cb915f0eb5bc5bcaf15f2b22d62d6acb268d97a13357cb38b796764c17630e5b9027584c8ac89920416e3c8990f4b3314e9))
(br 94
(br 172
(pk 6 7 0x31c13ed98af3cc18e3cdbd0d53dd6b046d9d5dd4b06cdab584354265613dc3ac558991d12551b06fd6b46c2d631d1b4442364485ad1b25432669db96ccd56f57b)
(br 92
(pk 7 12 0x11475a222363b2b08971612ac8d01bcf346433c7a46f3a4950a38224b7465b90b392e3ad11075a9e0fb19e19e8d85bceb61d4f3a416eb7888b562de102538bdb565989d9ab76451c12e3dcab023c599020b314e5791279a32b7b72b087ad683a4b796b53dbd)
(pk 7 11 0x16f2d674819d6e43520459cb7a222d6372b39aa33a111465bf1ab0d09ab3cdad59c2cc6e58703cd196b56f2dd611672be1a11c76ccceace1877655f16719d57cd53cc5bc61c33a79bd2afa2211173461da101ee5b911465ad5bd6174491)))
(pk 6 10 0x31e3a46ac7f9e6b385ecf911b60c3d428e7f91b745e90629e60eb4445fcd569c46ce10d9ad615e264f33d59957c0eb61d4707593ecc82d68da8e1aacc9c2b08b583e56b6641d17557752d59))))
(br 178
(br 102
(br 206
(br 124
(pk 7 11 0xfb09b05f9367d85dc3dc9b33c8546c166c78c5ad61668781f49b3dc2fcfb35418a8d8579aa060cb757c44d4746ceb16b15f2c215e6aa8e79b0e33233207a5bd1d59926d1b1370cc9123323ea3642814e63dc778411287b72b082f485046ccf214af912112112799ea0910f41ee4f828e289e65782be899631b715ede84e6793616e24c2dd0f1f62d651cf32cc7d3557b)
(pk 7 11 0xfb46c888ec97b50d771113ac0c5444910c576410a7b86a9f607d912bdaee0fa1561666a9ea67850cbb02cd1b57c9f059abe76c4dc5318361cb73ac816643541026ab721d623642833c81355e90354c35dc35446c610d511b1a4b33cc3cc8d9d6448b08de9aa382ac833c75a360eb46c490f31b933cd57a47d2f4366bf85b848956cc879ac2081088902ec8b0b72348cc8923321f610a7998e584b30f306596e0792dcf33fc895dcd1))
(pk 6 11 0x7cb821c73a6d986bdb3754dcac20322d5ade28632d7b5656101f2c8ab2b08d206917b565611aad9b9a11220418b5ad9166429c02a92629912799f27a84680da559664086b48108d1b427cf91a42e427c91444c5))
(br 94
(br 206
(pk 6 9 0x1373cc6e561062b66112ec8c799e6a80c7a36f48c785799e464d51f57b14311b204316f48bb887af6a19aadcb7a3a21f68d8cb863d43745630f72360cf46d6360d59)
(pk 7 10 0x7e4236e887d265c111b0910eb1a4c50c9a8ecaac236a0449e6073902a1af61f2c3b8211930ee08d08fa2deacb6a6ab7a36217f7b43b24aba24c81665c90a3141473cc50c4ed775ec5ec2dec9b7ad08fa8c8ac85f91b0cab421265c850d97564d31249535418f5643aad0a32b78c798b0910690cf255d97441ab50daf5657b585cd))
(pk 6 11 0x2bcde9aa1d1079b16dc84cab23487f8acac2448ac8f32c2679a20813d42bdbd1bd1ea2482867a82364a9c27d8744ff37a79af61ea5850f22451c15e7b9022b2584d102bcf50af2c6de9aa2363cc55254cf0813ad99)))
(pk 7 13 0x36aee7b4e69320cf5ec65d770e69935ec1122987ccab0b364d975dce705ddb53cd673547345dce383ebda4c87988faee2ee0916d46d2acd51e508daf6409d2c887b96b0ea9d2b1846d6333c758de8f706f47b9ab06b6a236a58b180f71e6139121ce1e69bc226ab720de9ce3ddb5296e097a0f30af224ff344286b18559c916639c18a558599aa16e75a861aa3143923e8629d61962dc89264f34cd995dd9d))))
(br 178
(br 102
(br 206
(br 68
(pk 7 11 0x3cc8d07593e0ea13e46a36248798799ea2be0bf14e7d84f9e62a9666a8564f305d46c5dc2dd5f3542be9f82dc3e8a205996e798ba8d8c5879abe6ab820b758415e2fcfb46c29c29c5f9f66a9c27c81882bc4f9ba2c62c6658a19ea5b8f33fcd106e83ed772bd4308d0fb1551b01fcdd50c3ad1b174234155d70ff1d64fac212e1fe0b31542cd5f2fcfb35481)
(br 72
(pk 7 11 0x7d1f26a8558eb4443e42ac75a22f480f930d1b0c72c218e2896e2e8204a307d05b8fa409d68881f48104d8f71863e9f26abae1fe3cc31e678f319c46c5311b52c46c1d6b99fe16e79b0e1aa44414e136384b31f51b11111111a5b9e6af8228dd0c30750b3114f3444c527c1668d8039166afa360726a96e7c82ac33cf946c2acf337485)
(pk 7 13 0xea4443ac25c888889611831432c24b82e8f924d7b824b775c0cb374ff05305d0672cd1b3dc9f1850c30af46cdd0799ba1111e62898a02898ac280c6658579e67f9ba2293e13e13e5584fc1feb58afa7ef48d65b827c9b067936de84f9ba26e1ee14322275936de82289f1433d4dd2dc0cb5dc3dc9b6f4af1f43ac08a6e956161196444dd27c2dcf5314810511110513cd3f06194e1761fe5b8ab204dd3448d)))
(br 214
(pk 7 11 0x2acdd0dd0559ba469e607d956316c39ba8d87587d16f316316b19ba8886acf33260ca96662831e46b2a6eae611a0ff0c32e61a279ace3ec8d37462c1e12e6ef9030498a5587c89f91a1123424684484491af68384b30f33e5dd08908927e46bca3e83ec2ac850b71e60ceb393e469ba2e64fc0da4886588882996e9f9831c35cc81824c56cd61)
(br 222
(pk 5 9 0x4086a9ea10214e36816ec78ca3626e90a1ea61cd52240b33160449e659a7ed9859b0e6a862c8d44585)
(br 238
(br 195
(pk 7 11 0x2e68d9910c89e613f5ac1372ac599e616e2cd1b375d92146142cd1b0f5166b59aa1464dcb183749f0b92cceb0d126e2ccf34442446144910f12e1d63cc70b0a4482258531643c6bc6e8f2b0abbc521fe0ff29c3fc6d6cc3dcaf0b93153702bcb916727cf342d61)
(br 217
(pk 7 12 0x46c46c850c1966888b5a7e2ce69cb5af60fb1ea6a85c8b34443eca18afb063ce1fe3ca8d9436c57758d910224b346c3ed6b04dcff374166488b93cd116146bc6155f0bb97e1e646d5f032c7995eb39af07d9020d529d8557de75ec2242e65dc810889023698a13e244dd0354fb2040a4910b71e61e6354409f644b0a9f813e7996b6142ac3acb7046c74cecb563593e79aee2be4443fcb75ed3708d026e4face09f59d7b3cd3f42d61)
(pk 7 11 0xff6447057305adb16443822d650dd9375732146442043ccb36151107fa860ff27cf316b32228616679bb24286181b5733cd110654b34fc36ec9aee05998ad78d39bf71d7b585df08881490aa58b987aa86172044475214dd244295ec3741febb9111b1316b5ac6c887c81848d18b0f91594ee09204c50659022441024690a6eac20ff644244244f34443e458d9111102911125cb3374857d4ab)))
(pk 0 0 0x0)))))
(br 110
(br 222
(pk 6 8 0x10ace8ce87d444674428428ce8fa8d85adb133a7982c663a321667986dc50cff2055908d1af2e61e6a1b6a6747d44495)
(br 66
(pk 7 11 0x584264b180e5616b47d0951912642542fc5ed3f2656108d09f8a64c846b6eceab20ff22250d6304084c9569f8bd96b7040e72369f902d9851a32222286b38705115646d2cc3cc0e4f9079ace4684c8f35659d00e59d46c88825425511585956b491)
(pk 7 11 0x1610c2ac219e2c2bd8156c9966c2a224885bc9904a8b7932b08fa1672c288922d6818611a8d932167795112447a805595eb59327a8b088ca221630af2cd1b059a36c38798578bf0d41ac59d3f34c1e69f8a19610a49f2ac992442861a72cd85445d57746d)))
(pk 6 8 0x1020f34dc9902ecff4fcd104fcd111b2fc1fe68ab2384352141aa2867a9762360f53ccd52bc1f68d8f30f34fc678aa2c621ebb83cca70cf27e5bb6e19ec58ab345bd)))
(br 194
(br 102
(br 68
(br 106
(pk 7 9 0x1f62fd1b03cda159c3ed190c18c1976afb3abf86786588c9465f87c8fb2edbb0a70bb54c47c5ad191836755f3d433c8e8a3abe1e6c387d8679e60479e6b0b4213e0f225c565ab6751d14c3d451c29c9309703392e57cbf1d411b2fc931b4fb464b3)
(br 176
(pk 7 11 0x29d67059cf327c2bc59c9f2342dd196ac6ac0972dc579e632d0b05b8c3174408618204f33ec3d13f3422996604f8cb1b4b34642cc21e59b422ce14e59b8e0cb2cd1f61ddd0fb079b7e216c591a18b51c46d7b3e40fb2cc5504f8f30532dc556ac0f357d0b0bb16e16e3cc7db460bb14c9f1548d2059d)
(pk 6 10 0x1b4c33cc20453a362a6de8408ac8af8aca6e09f3dc5b84f87d8aa40966bb82054b0fb2be9b91a8d862c8f18b0f357d1b0184b70598a64fa360970aa62cb33cc811759d)))
(br 72
(br 20
(pk 6 10 0x1f65986d0b31141e659d3723430c2343a946018c392cc6d0cea6e3742f6b3818aceaced5966299e608a0ea15f2e4452cceb44411a7a81149f04f8b63d4ab33cd5)
(br 244
(pk 6 10 0x598ab0af9d62cd1d1590dd2341041f24686a53b3a0b92341ea5988d674f307714e2e45641dc1468e97e104204b96ec5b0b5aa67a9aa0c34dc2ac8106e93e13f674b30c3234f306acb31743565988a0621148d3ad11)
(pk 7 10 0x1ea1ea4082cd1b2227585c82ddc12ccf30aca22166b086283a98728c2cc57d874ec28c598b0956b786217e3560ab3ccf523c444799662eb4e08888a5c8a987758733aaf86a1aa1727981865386a8f91a2220b34fcf33149f16b09f6742dc6cc6c5772ccf305996eb085388d879b762d8f5354f7)))
(br 70
(br 36
(pk 6 8 0x3ac798bf055a163d4cb0ab0eb27c5f89f9112e43505c8a60c226c5ca6e1e67a91e17e077444dd1610cf564584b708306a9567b8c27c88147c232d580ee579bace8172bd95e2acf3097354fb)
(br 20
(pk 6 10 0x1113743cc6a85386a9ea3c87a8c20f30c31e688a6e1ea308538f51e43101967f9ba2883dc24ceb29c791149f0eb1e616e1e5610f3354f9)
(pk 7 11 0x236079ade314eb16f2cedeb0e08103aca71e4350a30f927cc546c0f2558c33cd9d05194e1e42046517233a0f22e51b7440cb57d6b3d4d505382dcc569c62c5c93e3c8d389f18426e7584dceb1ba2986a9f640ac20af9d60ab204dd46c59caf812e5590212e5cb0e7981963ac5b15f4dd1b03c95630cf367419628ca70f230e5c8a99ea6a83ac2bcdd0c30dd3cd370f305c8f2184eb1149f0eb0610ab1e66285537481445e9)))
(br 92
(pk 7 10 0x4fc888758fb0598ce1f68c8f64d87749dad64fc8889f86787d8b6599aa4986a86a96103ecd5222af80f76c5e52cc0f72cc2983561465cd1e41aa7b88e8830d53d462d370f30f327c59da10d5474b314b22230eb098a2986a9f6079966c38598f331416b23cb312e0fb1e65989714c25c0aa79966c39aa0c53cd117a481)
(pk 6 8 0xf30f327c1e64fb3a07745327c1c327ddd675ab5842ac27cf344427c13ee382ec9f5cc5bdab4742ac1ee4f8acb568d8356ac9262b24f9e6ce85585986753f564f3445e9)))))
(br 110
(pk 7 12 0x1764093e07527d3716716f0b357cb3ba236a224881ccb30f304d98e1a6398521370a48d2ac0b30a42cd933cc5ad117d40e42ac46c5f8be0c74dc44414dab2cc750a49105acb332cf526416102cd5f74475029c4646d27cf359d112442c22a830c5d2440f56745d0448aab09e61e50550eaf49228892a04a966ee82cd1b2442ced9a3a11b167444b30cb3d4186b391b4746d265d502b2618ba7982cd59445bd)
(pk 7 11 0x13629c810799124c85d8f926624457c314164d53ccf502c8449324f87983d4bb4fc3cccf25455754266a9844533565bd0ff059abe7384c8910f405f39d5915f61c30c564ab2446d0244b32640ab164913544686185398e13e6285b8c719d2cc9915430c6385582ccd5224991b4f319d08d02ab62176176af8524c98a03a9e66282244c9e6599aa8d8204d56f51d)))
(pk 7 11 0x5510290a1661d6a186a9e6ea932205264669ba0b30f305fcb33cd3f3549901667986384fd7f704dd7b499214de82ee599ee1e61e69f85b8bb3ac6117711b0c19772ccf34fc32c7987fb7a3acc983dc2ce599e6bfa7ee18a66690206691a658598dd39c1fe6e8bb8668244cd2ac156c1b869f8a6798598315771773cdd5264d1)))))))
(br 102
(br 180
(br 121
(br 206
(br 68
(br 64
(pk 7 11 0x57868abe1a232c5e868966a982cd3f16b7f46ccd158423e438af01545b3541966883a59b3205786a966cc8aa0aa09f34423e598aa2e8a98e2fa83fcb09eed2857870d4761c2f41deb095edd817a6ab362c2bbb4ab6822d9904f89334451dad5842f431acc966a9aeaa183dc3f83f9a2598598599a21ee32c51caf2d452d531c42f66153f30e3422981dec3a8e0d14fda10af02bcff6dd47615b905ad1f42c57868966ccac219619725cb33548d)
(pk 7 10 0x5ad8d2cd990ba8c6b328f96d58405d5943dcccac25b8d980742d84f8fe2e8a18f691ac6b3223e22c2d2ccff0ef0af85ba3e698b316b31a30aa3b4a19e15ea385a8c3996389deb08bb8698699ea19eb5b1609f34dc3354bd))
(br 60
(br 90
(br 176
(pk 6 8 0xbb8c597730e30eb9aba059ad6c38b59872ee9fb7e13f76c2cd871872eeba8658c38634fd8551c7847c819e77ad6ae8f2bd20935acd2819e57ad6694677158d)
(pk 7 10 0x51c4458d54c7f8a98558558ff2ccd150c0d454cf91470ff594d13d46343154302223f966688c570c24c126599a21d60eb3fcb33158b0c50d107b2adbb06591152cb354c81024caf3e46582e62bec6b164996604d8a19672cdc13e44d04d823cc732c1360ae5995e1162cccb1155d1c4d5))
(br 70
(br 85
(pk 6 8 0x13e7c8314f95cc1c43dc499f26a813e32cb36342cc5851f4fc4cc6646b6bc21c7c8b382e93e13e2ca21c7f3fcb35ccd1)
(pk 7 11 0x1a24f862b4a18d32c4f91e18a376c686290216525cd13fc1733145b0a39de4784081ec7f2d6ae9fe11e13610247b860350933e45316cd52bc1147b8c38df8a67f83f8ff18d14c810b998d66427c2dc6849f0acc6ac2042b32c68c386589f6356123c0cb8a6ccb3e2e60ba629023721731fded5941a158421424de566435634ff34424c5743d4cf22c0ff57c24caf14c5b354b3))
(pk 7 12 0x19e0cb24cb30d32ac0530371994ec638299fe68926598ab17426c3e423c49820cff1349734407a84d27cd326c1feb2825cd30871756949f47c174175993d4d12ac6fc6647b9023e435a67cff111205430c73d418acc9611614ec2ac2f6ba9653fc1ee3586957527d1f0b2b329da8604fac29f855827d9947c675742ea2e85ac17527d9709f594ff175993d4d12cc91)))
(br 124
(pk 7 11 0x19e5a87b87bb3259854dc500a6eeb424face12623e17350c9334447c2e6a19266296a2f66142cd950d31673142bcb32d48d5840c33bca316623e7b8204612d416612e3891a0b327c634b398a2ea18a5788f9c5634b52056123c2dc54c710d29021ee389360b095e4098a0af16e46854d1f204085565992a6489ba153332488811531c419947c97584d12ac17a488b28e21561652bc713d40ab10a1397a1ee5782ac578e27a936014c8d2bc712ccd5)
(br 64
(pk 7 10 0x13f5742445786e95662857cb309f8f72ccd12342ac2ac5d0af27c17aba8705972bd770b315eaf861cb315e15e638174d1088a3eca956aeb161462ac2ac09f32cab0972f5bb0cf1475d47b966a5851c2cd775d42ccf71ed5308f9a205d344b309f8d28b649814c419a24f827d3f2bc2ba13e688ba5598a2ea2ee2d65ddbf2bc3dc5d42bc8b32d476e561)
(pk 6 9 0x1665e8a98ff0dd0f39fe598598214b33fd8d67cd10366ba88f95623ebb9a22f61661fe6293eae85e851cd15ddb924561)))))
(br 195
(br 122
(pk 7 12 0x7fb5a5ac172cc807f9665cad6d09aaae86f58b2a6ba8bf8d69736645ad8b0793aa6ab522d62444482d48f16f2a6b58a98a9912bab7a022b7ef69530b511f6c41563c8628dd11e3fdb17b406d23c794456f6b45bc0792e4b35ac66511575851111115bc7f84f8a19aa2bec5888823db11fe4449f5bc6107f91218b5d451c1d4ff354b92bc2cc68c68d435bc18ab795d66c62d5f5fd6d)
(br 133
(pk 6 8 0x2249f08947c0b51c4810584f92049f31413f59cb70628ee579722c22c25d57f173276d982cc166c6972b092614f62c2babfade0fe35e18abfae6b096e688558b79611616642e655b664f82de4fae64ec594ab2dcdd)
(br 221
(br 176
(pk 6 8 0x2da0579125986e98aa38122ca85accb13ec6b9632a11ac686348d166c28f28883c82bd470890aeb5257ad6778ba8d4b1a1d5635993451f)
(pk 7 9 0x5957f0b36156b0628d11e45943bc25c87214b918d2ca3720b35ad65614d56642d65982bd6b1332dcb902cc57a22cb85796b47cab62c2ba6153b0594876b5b116d2caa384ed5d2ca15d47da91a913b2cad88598dc8dcaca479aac2ad618a2bc344ab0c515e4080da4791a3ca22b7831488ada08a7146c41aa57aca4444451f2358508d04796e2ca204b325c266478b7966374af57cff))
(br 89
(br 254
(pk 4 5 0xae9fe2766e85c8dc91a30a23edcac2cc8af)
(br 265
(pk 7 11 0x9f89f0b091161599062c9327cb913f1ee276b791e0b0b0a468634c51476142c24458566481111574ff0b2b1a0bd16b2bd5d0134812e42c25caba2be5843ca24caf5ac8d6358505e9125fc51c51c811472be5c95eb69aa15d5843fc62d8d70459c11f3fd750ff23eb08f218d2ea7f8c69755fc2bad487f827d8d445b35846931457d6d3442dc4ec8f902153444352489fe1fe2456104f8aa2ba7b827d611af088abacb8cb8f7634ff6cc811a4dd)
(br 110
(pk 5 7 0x16e2760856651f2042a6888489fe362245610f713e0b9b5e7f8585cb635b320469)
(pk 7 11 0x3665fc5fd6f1ee3f89f062c9327cb916f2a64ec54cd09834445fc445855948f0b282c2498d6c291a17f5bca38b6aee2da16154c51cbf8d2445852348117f1612e55d3fc63428e28e6642d4af204b90595af51cb785956b6348d16b575850d49121736a4af5b4d51a92ca2225858d16715d31a1ee35a276ae87fb1ad9902348ba8332c6a3eb08f2628e195f5b4d1))))
(pk 6 9 0xef5ad6f0ab3fc286b991f58463454d75062cf96c4baada1b968d6118416b6e58518d18547c23ec2b72b0b321ba1de7f84096b07cae63c847dc328ed8ade35e62d750b3ae6316342e58a396b70d1f584af)))))
(br 85
(br 104
(pk 7 10 0xff0d347c23e3496d2341e4b504f854d8d2346902046934d6d44427c4085b8a99ea5c82443fc8f902c58d218a0ff2e43fc453d46643d4b31747918b0b90cb204ff088b16bfadaba84449f23e11f62c62bc2091222c6b3213e31a51c9317f0c516ac6a2232a27c5ad8d47d3f0b90b351c71c42daf1671fe16665b8a1fea1ae60c52042d5c54446dccc83fc813151f5d561)
(br 110
(pk 6 9 0x161614af16f2c25b91a16f1750cbaea8f82cc6d1168893e3488f8b0827cd31ee2987b827d736cd951a48d2042ea10a8f820c874448106b4b08da2ea2ea5fd1f175444812cc6916b027c857045ad5316b62d753e491)
(pk 7 11 0x11f061567584b911f11116503b90eb98f2628da1960bd3d4b904d9222392e30a3142dc3dc5790e26c27c24c3dc7109f59c8731573023d8b24c1c42dea79725b9ea7c815ec28932341ea4d9220655940e24382cd8d23413e59ae602bc6d2d55d0b32356561461423d5d3d4790970c2aca4785993e0720be4983527aaba11a5ea860f908761565053cf90e4f523caf2e4d5)))
(br 217
(br 176
(pk 7 11 0x2eeba864ccc985775470b315e1720c6a7e5a87f8a3a7e1fe689664980931e4ef1674fde72165798ab985ec6fd8b57424c3ceaf8ddafe578b9b32075966cf83fcc55ccbf82bc7f0d324d6b4fc3142bd6b3dd8d4ec27c4883a64fb1a9f8af19916616a6882d4d157431a4784fc8d2cd851e511)
(br 127
(br 194
(pk 6 9 0x4fcba86295e408598166298812bc710b315e7a8658b3354890f71731eaba8204af08d2cc11e578df9972cc53354b9)
(pk 7 11 0x7b4444635ed6b4222c6865d6b5959906aaca332354f5062c933620f262aca06aacadf9333d4b957431abb8388dd1433d5731fc27c2ca7b9661ba578b2b163482ea599221aa1aac58c68b996524ded2d406eb32d883d4b33542ccd159489062cbfb1a9d86a8688cab28665650815d4c50344935946c46fc999aaae9ea5c8ba83d4b30f52d54305dd43594891fc32e32eb2b621753d45d4b30dd2bd8b1a5c1))
(br 197
(pk 7 10 0x1021ea3c95e0672242041c414c2bec296a3c926579660b59aab28595e53d43d469050c5e9aab285957531432eba8d7860db17955d3d5c10b59a62960b32bd6b35424ca7aeac29720bf9ea428b28f50f56157506295e3d42bc7ab0a12e0f515f2cc8f24c578a63c8578de9ea2ea3bd851a4c7)
(pk 7 11 0xc685ac8d61432cac857a860b31331724795eb58a601a8f24781ea1a8f205b24c409125981a22223d4b32447931c0af594d50f55d41eaba8598af3558506295e057c49966579aac28598af50c67cb38f50c6ae63d5855d4532e599))))
(br 228
(br 52
(pk 6 8 0x6346b57558416c2ea2d9a24f831c5756124c8895e2ea2dab08b08b0966688ba85d4b0ada57902448b68b08ba9611b46898a18d5842c28f9ee0f52daa988f88faeeb0aea5992218b5d45d460d612b2b68519473d4bd)
(pk 7 11 0x888c69ee2229f8bd8a3ae6112b6bda222222de888a7eb788882cdb13dc2d6c6857cb98f6b6aeaa98574b307bb1a5a85d5b931434440823ed0aea3423456d5dc895840f2bf8174792cc3e41a2444628f23e57f15d1753e42ea3dd7f15d0f55d4d11e4b32441022da3d57504d354f90b09060d35855d0cf88f869aeed2ac235adc98a3da7a8f25a8b08ba85b47a9666ab8216f1752cc4d05d57f1752cc4d50c810f72da047d7f685615d4d122453))
(pk 7 10 0x1661664b9223c85a89f9221112447908514737a122225996c412e9f8c2abe8891e27e2bc428655bd085665b10af96d345112056f0b69955cc6c4f70c50c6b52326c2966cc851cc694b5b41025eb0abaaa618a2ee5b4c2829ae6598618af06344091257a861971e5753bc5cc5dcb9b321125a8635a90f507918accae65b4b3344ff))))))
(br 106
(br 122
(br 206
(pk 6 11 0x2263bc234d31750ab1631f51305b829cb71f5650a38fa4f85b8a994e879a607134cef24419e3dc9b0cf1ee0f934c27cf723cab089ad613e43cd31de468f218b049b167f933027cff62c9984e5d8698ef2f489)
(br 182
(pk 6 9 0xd33e41fe0f726d43574890b318b5d438259d9b5fc70c392ae85b9f2caa86c3823cd30899a6488a1833c4506a1948f05ccd344433cf92347904f8cb17f34d0f05eace33cf72e4ab)
(pk 7 10 0x3167056b0ff10f2ad430cf2a63e4224bd5d421e6985c889034db353d8b0ff2cd6b0c1827ca3aa6c3912bab0a0bfa264d8698699365580f6e083dcab6bc8f0a39a62ee7f9661de33c306c291e15633c0b6429fe59ad607910a0ff65dd568443da510f30e10f2ada5099b3630ed0baad4a865c8d09a930a15f6157f08b9d5684654685d56a5430c596e0f76944cd853fc306d285db4216e17636b52a187f8b705cdc12cc6d5ac532255d)))
(br 119
(br 206
(br 68
(pk 6 9 0x34c659020b5b164ccbf16b085034d6b6949362cb50a31f618b28c1f4cb2d4810b5830ac2498338d30d3175276339864f834c99a8e26658434d8b5ac4cc6186596b34d8f0c32d62d6c596158c9b2f427)
(pk 7 11 0x13315e4685d4cc8fa2fc910998e4aeaa9848b324086588108f19e5a8f207d0e25e81e4c309310206a489a65a816c810cd8b0926a39a60498f25a986578bf8618b59a62bc710a9aee07123d611475fc2d46783c87130d6b63c2f4d785e9f63422eeb296b1f56326c2bc468498c30930d330c7d24430c5e8e25383162eeba8fb09d6b2fcf9))
(pk 6 9 0x499f26183c89da865a8ba95d09da865a9122d61a6bf94313b3ec0792bc244a730c0532e42865c9264b9961eb6611e0ff2d63e81a630c8f5ad855942caf296d58c14754cb5830d8d5848f63d87))
(br 123
(br 206
(pk 7 10 0x8158c24c1f4c792e6581c42358f2f42342359902bc8d665632049b1432663322d44510208d2bc4084092e658f20fa2341f491161133153244d31c40538e2ba9a61225597e14358c2bc7d11a204594cc92208d2ac1f4bd26607d234af2c2389367c82d66997a23a05fac62e8a389a1f60fa4694370cbd26c2fccb0cb09d97632c8114c89)
(br 85
(pk 7 9 0xb68e25f97a488c28538b696b234710b39260fa047ada3897e5e9227c815eccafe16ab08479963c85847d07d1961229d88a0baada3e83583ed6d1f4912f40fa5799e09d84d9263a8bf96d1f411a49b5e478b096d0755d5673e4b9)
(pk 7 12 0x9d85d8af0bf936b9a8616e7d824c9703e853b0a08b8ee23c9720459412647b0a7c9725d82bd8507d18508f6348108d2f4b932c2c22fe17f5ddc11a1584b95746943ecb083ece3ac29db1a1c15fc2fe5da86b2bca13b34c54cb0ace2767db0a29b6619604b9965b8a1a76698634b2bca17ab6ac60c6aa65ac31ab0b5e4796763d87)))
(pk 7 12 0xae82443fcaf5759d048b3232c59859859b3ab5b0a0ff2bc0fab2857b0a0578e2ceaba1131b48d2cc790cb0a608f2ca538b096561d8505d9fe0fa6586948b0cb1333fc9f0459fe27617e499f65984ece8c69851852fc1332fcff27c0b0b32c68a18d48fab28b08b5aca04fb0e7f91ac2966298da4482bca70ab0b1b165849344c2cc30a2dca714ca1802791eceb1a38810a3eaca4882bd9d165244bf43c2d62156544cd30c299d1854eca73ecf9))))
(br 136
(br 117
(pk 7 10 0x716753f05998e0b31fc9f1145e8b68266a9b66c282eeba859a7e7f861469a66a9b3a4085985849f0bf032aca538d293e05858b4fc9f1155d01a6d297e2cc9f204911a408d7958d0a1aca09f1fec691ace8638b30a71a527c09f584a72dc8f09f04fb3a63832d8d29cb50b0899b3a4f91ac285a83f8cf050da50932359d2dc9b023d9d2d45b45b44511a09f5844d2dcb320479)
(pk 7 10 0x15d33c13e67b321530d1824166ed8f255a1e0fe067966352594469564092209f03692255a261960ce08319ccb2ac14e4cd87019c7f2ad6330c13f27cb30b328618a23e2991a5590214e0bdac2368214cf204b30d6ade17b5846d08d204ab244ff1a4dd))
(br 101
(br 176
(br 112
(pk 7 10 0x42db90b9a8e6359d018a55b9e3626e58761461cf4818ac6ae6fcaba0793fc3e82ad0b18d3fcdd3446923423ec794714e33205995ec3b0a15f15e8f8ce9666882e6598fe1852ccaf574ff14715d31a31a1863fbca28e16f30d876146d19d0cc8eab52063cc3085d579465634d123c89)
(br 117
(br 94
(pk 5 7 0xa318f07d1664091203f926598b6814351d751fda51f4b9)
(pk 7 11 0x19d57d8d2dc31a46b321ee15f63493063479615870c68d24f97218768433261da12dc199685a505ddb130ed08a18b32dc1d2255d1a107f96626d7308d1a115f15f4ed9d3158d026b3225c24d8717515f6340fea38afb1a4bb665c8458cc8af82995f08b0a69db42166a3b664b8478458f76b422c21ed6966299264485bc8f28608f0d98ce5db0e1a55d4691f41e42dc891432e48b27c81))
(pk 7 10 0x1630d10a391a3dcab2043fc1730811a2ceada7f8fa4485e8af05c98a0bd6954327c11f63d8d0b94ec50c50c50c2116f6348103768fb1ec6aa64f92e05eb4a1872346518f18f28ed9b0ad7861d6b08117a23a46b1e05aaea5ea8e1861863fb42ce8a98a99ee2a6498a1870d8f54c9f0578a58a1b0e3891e15e54cff30d1f224ef)))
(br 186
(pk 7 11 0xdd76d430eb13eb987587582cd4727d735b450c57c4f9d6375c1204374d1027ceb1e420413e409d65cbda05998e758890459d634431a75852cef27db31561d616616b635b9205852e59900896748f51cf709f0c3224dd07913310e4083e850d4714b2048903e9025d97a7585a84b847c930c691e47c6722447c6142259d51c1264b9ee3f97a18711f63d8d0a5b1e33ac3a8e05d8ba449a605b51f1fcb91e49f3bd53)
(br 161
(br 206
(pk 6 9 0xe143c18d156cc8cc8759664098aa98314a70c52cc7582d43bc70b86578598ef0af22599574374166d081d419c9f124af224d101eda52bc27ceb044b42314dd204ff)
(br 66
(pk 7 10 0x65cd28558f386eb7abbb323321ba368708dd2bdb11970ef2cacc83acb97142bc4cd7f6c55d0759723758d0758e11336c55d0579873bc5740ef195776643bc3ade36c5657941565c87fb2a1feec9ead48bb8c38ef51ca9837e578fe2acff1872ee1dea3855aa60dd2bcff7156d)
(pk 7 10 0x75b323326281564086d665c10bd8b5a661461d652d73315a95744cc32a7aaba342112ca9532f56d05fd6b5745dc34abf8d6acab5b822ee1d6a3ada32a2da62aa6089704b683756520413b1976f4af1eebd868caf5fd5d3fc3d4558408d21d62ad5303c8695ec0811a4c55fc1e42ac695b4ff71471)))
(br 206
(pk 7 10 0x6f5975ccaf0e4ac62acd101c259b0eae8559a2e18224d17b408d2acdd2043fc3fd1d0813142341567b82248f3bd330ef2058554c07f8fa6e9021de1de62815eb99c2598f223a23e15e77847ca72dc23c59821c124752bcd1384ff22599)
(pk 7 10 0x1c10ef07a877acaccb8223e33223ee281a65cacaf2b52bfaba1de31c112708dd2cc3bc384b3081374c50708dd61d1f6141de1bab7b0a2ba070adec3b0a8f830a30a7f8614ef23c891942ac54cef205c10234dd1a13a6b9aba16ae0854c1e5872340c52acdd20585714710ab0ff37434424cef0ff3751f0499120ca0931948f38466433269b627a8dd70485)))))
(br 161
(br 91
(pk 7 12 0x2e4156b785fd3b47d0f08f8c6b3ab08214cf0f93ecab0134b29223c831a1655cd1f67479041b3a093266ce9f6449a207b9662486659d2145bd61574ff3840fe7f87d88f9027c88f8408b19860d1214344af3ecff224dd06643f96642836659ae60b7b32598c54ed610bb9ea18a0aeb32d085bd99315614ec8f1992c212e5cd77040b329d8bb887b32585b31473064ec6b4ae9753d5872e42ee19e0815d47f215650b78f76840f2b08f73153b3fceb)
(br 206
(pk 7 10 0x2f4cf3ac1767c8bb98705aa3e679127782cceb02256b63417addaea77aa611f34c7588f833ecca3edd8f53bc15e7d8eb17718731ab582bcccaee376c3a8e77ac24780e13e50f34c374fb2ac0b32258b0c5912cc8678b50f51a5584892bc0cf2ccdd08905b2bcef204ff)
(pk 7 12 0x1530813fd95054d755b58d1652ea17527cb905790ad4b322de0dbae6b28856643fcb2aea7580b55d5533e432a3d5750eb16b1633fd8d584891752a608faeaa99f210208115ee7aba1ea5b5750af0ff18d38475a7631a5b51f5848914c276204b184ec409a6b083fcf55d4911752c21ad2e6b0ada1fe7a91234b920930a99265c9ea45c2dab096316b28e28edda3e18b2a6499ea77821d473ad8716b03fcb28e20ff1a561314e10ff374ab)))
(br 117
(pk 7 10 0x408b31fc4fc0fad09830c751cb318d18d2e431ad99f210e2fe9f8c696d2e4628635b318d6648d2058f24c1661fc891b317530e0af91ac28d2b1ad9b1e5c97a2ce5bc5bc3dc5cdb31fd665a11fc5e85987b8519f613f684b79662985183425bc4d664b31fc810b306292616f31a47966cc8cc89f85cd3f306d9813ec6b66675992cc811e4332598bf95d68460c2cc5fda5635b32e53b)
(pk 7 11 0x4695e10e1f66887b87f9f64091218d0cf18d2cd1f2443dc3dc2cccea3e48b0a19d0f731459ae607f8fb22c7b1669daba2e623e18a28b1a276634b3344069824ca72ac793dcb53e40fb1c53b13b0b35cc5cd6f3fc3329d87db1a2e60eab92328b188367424cfb04d2cd8d3fcd1224e1)))))))
(br 204
(br 68
(br 106
(br 140
(pk 7 10 0xf2831677b3a7cb1a1721f432e51b3a1a63bc24c6d3d5750a70439865187f87f96617554ca33d41de7a829cfb1de2761e94ecafad6c68b617554c2ea8fac2519f20b0a7611f51c7f93e5f8b083fc9f09f5ddb92cc18b5853b3bc24c5acff16b2ccf51b585)
(br 41
(br 206
(br 124
(pk 6 9 0x4fc3cc47d6161421e698fb0fb0d333c879660f234c7d96eb282cc7ab0611b63c5baca1a63cd8d57c1342cc174f56cc1ea518ac8b610f29d670b304d43c7902d85b9ea2e8750bb0b4917042cc3cc8569575)
(pk 7 10 0x1753bc13e24dab1de2d657c0972cd5f5ecf51543d42d67a9660f22d60f360d7b3d55f2340a35dcef04fabe3dc3dcb584f9fe7a9760f23dc5dcf52dc16613e23e599fe11f43c4b96e7a83e9de18aba0f525c234bb1660bb8cf5d49b033d6b08d0970ff08f25d851558d3ccb316c23e7f8ef28c81))
(br 217
(br 89
(pk 6 10 0x1f67c83b87f93e36825c3224b93ebd823e5945525c23c2be4b9fe023dab1546727c5b047831abe3fc9705848f16c4ec021204316449727c6d614f30ff0f35d4c2816c9f0b5aca7faf60b717727c09f47d5f34d7543cf5)
(pk 7 10 0x4890f5d4f50a19ea0fb24c6987a96e7c85d85da1e409721ea0d35d41fe8f8f532cbb03e4469ee5d8799965c93e04fd3b02d93e8f97632cf706723e778b084988e1de0b61a6b0a764781fe4f8b68fb0a2be59433e6997757417616e6991e0b72ed1f069aee0bacf90f575753d4a7))
(br 195
(pk 7 10 0x2cda10f34fd1f7958d0362afb225ac384328c5bbab0bca2d67aaca067cb0b430a8fa0d308fbbacfad65dc0d362c67d735ada13d55d03cd3b5ac31a59879ade7f87987b8f359c16b3dcbb47d1d0478da11a7a80b743cf55acd304b8f52ccf362c5740f28da46966b28234b332c0a33bc871a52ec234b347c0ff2ed1f1c3574f568585)
(pk 6 9 0xb095f071da15843bd5d0d0ac2051ad677aba1f61de6451f15f159755c15d4657f40598da1a631e5adc347d3f635e5163062d6b5dc47c67d8b16b2ea9fb221a128c19eb58b9859a86d0b3e18b6845fd7743dc1574f5))))
(br 206
(br 124
(pk 7 10 0x3ec9b2dc19e519662ca2cc4116b15318d0bb47d6161423c24d6b0879a63ecbb07a9a63ecb70dfb1a31ebd90f2cd6562c1f6136699760f534cb7013ed99e605d3cd8d16c87966af833cb30518269265f9de17e0b316cfb0778ba61a3e16e166cb83cc3bcd37045d3d575)
(pk 7 11 0x594f516517530cef28c3dc778798f522c3bc2b277aea6193e14609716c5511d07f92e22c556ac3fc3cc2d6518ea459ea59831a5b9162761fe7a96607f9764f87f9661a60ff27cbb0bba1e599ea37e4ecef62c2cc5acf557c16b3bca302fc917059f09f11f2dc59865ca33bd0f5d55d025cf52dc5d4bb1660a9aee0ba09f47d775d4bb15f0b0a3a13eba822c55634f32cc5b05acbaaca77862cff0f318b3fd970ff2dcf528c81))
(pk 7 10 0x4fc3e4c347de56341b131ac885dd915ac1c22683e47d775617945acf55941de166cf8c8aca3e85acd3176342598bba1e7aaba2ce1a5166b0b420f75ac32e598c33cd3b03dcd32fc0876849f16661a3e0bf46c47dbb08f8f346c30c30c9f08d28dbb21c116518ff0c6b2279966b28b786855f0ff5757f18b17b22d6b3d585))))
(br 176
(br 121
(br 70
(pk 7 11 0x77b0a016c21d8d2bcef05acaf1b4c3615b301858d2bc2bc05dcfb3fcaf3bc2cc47cb73443128d9d06eb1a16630a7fa3e11f615b908587f9d6ee86e85998b6158d59432c4f87596e0ff3acb30b309316c24c2d68f8dd3fc6d2bdb317723a1fe57824c810478ff1e4b33ad9d14c0ee0f26596e2ca13e11e688f25983ecff0ce8c2408dd2bc7f)
(pk 7 11 0xb71fc17521d6509b96e2cd9d1f430adc99d20431a8f96509d946ce8ce845a3e07d1a24f96609721cb71fc5d015e7782cc3fcb747cd16745107d187614634614c6823e43b1a688fe288145850d11876145ecc68794d11fc517756512419d1dcc304f8ee24c689660fe0a623e518ee05c92e759265b8ba2a86e57b0bd9d56cd6511f08f95ebd8eb30ec288f815ddd5942bc0579de18aee518ea23e28e0eb23dab61435675a5))
(br 91
(br 110
(pk 6 10 0x75835844c618ceb38fe4f8ce94626e13f6743b811ab59f69b9f20fb6343fd9d0ea1fe0ae33a28946709a25787f875b1e0d11fc758e11f4cb07daca18b5945959d28c1a2658289f61a25d8fe0eb4dc3dcf946485)
(br 117
(pk 7 11 0xff6cc0d35dd9d5d457423422c408cafe863d8d674204102d9972b29260234b36855d0146b789a0ce4996640a7615f15f6748103c9fe12e409666581f45101e5851545d05f8aa6cc81044ca71e5154f921426e2684f89711a2de7d83a0bf67428c1465f892269029d84788708d2cc2cc4b902658fe13e34e60c2cc8517732d5d0c5b3a31a60c933e519)
(pk 6 9 0x9d9461462ee4f8bbb3a0483fc8eb3a19d3ec0b3675655ec2bc1259d19d5750f5dc3dc634ff4fcd10fb0af23c0d324ca743c6146158d062d8f3ed9d1190bf674a30b30a33ed37021d6543c8f124f9)))
(br 101
(pk 7 10 0xfa17e10f74c0ff61c8d5bcb33ac21e51858c8d15e479de15e1f454c176ce85182ed9d63c50da547d773bc0c363d6703fcbb0f2438fa10219c3c96615f6ac63d4307f8ce8bac29668c9d64f84f8af0af6744741d07d28618622caf11f1474741868f95e4f87f87f9d62be5747d07f8a623aeab0a598da33a4742f6f291d03e89aae88784f9feceaee09f1f4dd344e1)
(br 141
(pk 7 12 0x18b33a22caf0fb0ff2bcc30675650ff47cbf0cf1fe2fc2fcceaca5187d8ff19d31a1fe1f20ff6cd85634ceaca4984882322bed9b0ac68da8f9660fb3e43e48f093093214754eea3236834a1a2ce92642af62ba46424c7fb3a5195e7087d8ae8fa2cc24c3ba3e93e0b324c532141867f824cb30c329db3057cff2cd9d594eb)
(pk 6 9 0x7fae6594215753ac2327d8599fe15d34a8f83e51f61cef0618618fe4653b3ade508c96b2bcdd16b03ecd11245dc7c9de2ca7591e13b3ac27c5d4cf3bc598af2059d)))))
(br 186
(br 141
(pk 7 11 0x1020b71668f9a213f2ca1776cd911f4c28a605b2bc13e5985b81e42d8fa2a62eeaf92e59a3e68b3a1e633c2ccc30af96e2a609f6355f24c31e498368635852cd5f0af96f2dd5d32d193ac0da5788f8b195e61868c97146068b3a1c87a464b711f0a307d32c28d1f2dc5d01c9f207db061f2b29462c68c96e429ba2e629cee840b2219e1f65b82d9b932c21c21cb747d85047cd15dc3ad5d0479d6538b5827ceb57431e8f93f344b7674ed)
(br 121
(pk 7 11 0x6943d4c6b821dac283d4eb36218532c7a9662bc81027d8507ab82e4823e13ecf9a23c8d8902ce966a9833aac8ceaca598688768fe093204eb1ab2caac96e9b81ea689221a20a39f2578b316c3bc0be5b9a2489260eb07a9f2d5abe2ce1a23e8093344910813ad5f3d5c11ab1ea1ea40b0a298b99dd08734ac885b82e9027a9853b4b9)
(br 101
(pk 7 13 0x368ef16e05dd5d3acb74640c31b4eb3b40eb2163f93e3b40fe4b89f0ed61449204026b3a0b36cc7685db0a1de1d65db3a2e90208faeec8876b0a8c83ac8f1661ba1da4790a0ef3443bc3dac29d64786987782cdb344c0fcbb06481175c127c28c1f4c785988723ceb30d5305dcb310275850ca9aee0fa464eb27c5dc3bc8fb220bb93ee08204eb23cf509f08123d853b4b9)
(pk 6 9 0x1c11533745dc758dd16b03acbb3d553705c916b4646c460cf50eb0931d65d902ce86e8c68b5abae081d6ae83ad5d704f52e4b7))))
(br 206
(br 141
(br 36
(pk 7 10 0xaf0af5fc76b1a09708f9f65196e3b43b4eb18d0b70af0af5ec2bcc7946709f63acf95945645ecdb8bd8a5926c5aca0eb27c598758db8768659d6afc2a408ac838469b1a47d5f3e48d09f1660fb0a33751f15915f5ecaf3e411f3ecb71d63b4815dd850bb1661bad885b8b33ec1f47685b9ba1663b46e8768618c196e6eb867d9460b73442dc8106593e0cb28cb30b72ee689c20d12dced6342dc2fc2fd8b27c5dc5dd7315f594b33ad5d)
(pk 7 10 0x51aee0833fdb70f357c0eb57d7732c3ad1d1530f347c176d585999616631651a3e40b0a0a332c30ced0b330604f96623d5f32ceb5743fc146659da0dd2dc599e616e024cb329d5f14ceb5941da0bb2dd7705d9c215e299f2c68518709f61372dc599e61ba19e5995f0d32bc535944fc708dd0b30b73ec910bb9c20d12dcdd63426e5b8b98b72cceb57485))
(br 121
(pk 6 8 0x3923cb363415915cb70289667faca23a1ba15f5948f08b09356481025cdd564689fe5b857cac96523c14c12e29b0a408196bbb1a087634ff09f0fe27e0e491594d12cc5d)
(pk 7 11 0x1c28e86155f0b323a51847c6e9863842dc852bcff065b7a11d32d770eb0eb2cc1bf33dbd5ad5d0dd0cb5dc1bab5877aee5782e8658eb2dc1966e9a28e8374b7011a339ba5b8af12405b13e2495e17b5dc06189257af66e96e68aca15e14728d8b09f0af28c6346bca32dc13e51828daf2dc853743162cd733ad5d3fd43)))
(br 66
(pk 7 9 0xf28fa3742cc6d3cc2cc0b72e4f91fd430b704f86e96e3f862cb705acb73fcdd465435741c2bb87585b8759fed9a861d63b43acf946c3cc0b76cd433e438476850ce127c2ec3ad873e51b1942861e62dcd13fc2dd1b3742dc3ac678758f509f051ac65b9ba7fa860b7374166b28dd3ad1b575d9)
(pk 7 11 0xed34207f9ba0fe7596ea18518ed0ed3ad1b1431e60ff50c0ff30d4332c799ba3683bc2dceb2e43d49b8698704f561cb93cc3ac47cdd46cf902ccf557c2a65958d1672d6d9857c7a96e1a62dc598a62be2cab5986c388f8b916e769e616b2cc57c57cb332c54c7555f47c14e6e8599d623e166758dd61c1b42dd1f3b56546d850e10815dc13b1b3595e50b73d4eb50c146658ed1a12be386b99d6060d5f61432d1f3b56546d5d))))))
(br 92
(br 174
(br 117
(br 136
(br 36
(pk 6 9 0x59c76825c530b28a64683a83f91a0ce4fc7d2dcb31ab06ac418ea3764691e1135dc1063a89f91a79acec288c84683cc8d67cb31f49f)
(br 72
(pk 7 11 0x30a228b3097041a7e6389f9664987686ecc5bca148234b30519e6dd85b82ce5b83a85b91a7f966d9b620b72cde9615650b71671fc3e82688d08d59c479da0ca3d417ec2b4a048342b091a3b42a6c58ec8c6b0aaf8e68598ce28a320ce0ce4685d5853b426c2fe1661f5776ac671e523c2cc2cc6705b23d85464291149f)
(pk 6 8 0x27ca1827d872043cae08fa0f288a4984f85b89f2cc7d0931c15941368c88c8d28a23393e3a8695e502e9ea6944fc3eb82fa8d29131651bb2264fb160452dc16c532cd8520429)))
(pk 7 11 0x2dc2dc3fcc1b66b283ccb73d5430b713e16e27ce1ae6126031c81614c53b56546c464694d687d075124cb1911dd3156504fc9304198e769e60ed3cc0d59e6d996e196768ba409eaba86782d9832dc0924b89f102658bb84f84898ad9a76b0808f3d57524c0f524dd961c678316b2bca2fe7a81c8bf8612047f1731433d5192dc85))
(br 103
(pk 6 9 0x43d1109f09f244d53d4798799de18e04f8f2244f53cc09a18b1342a91e1850aa63870445244f359412259c1364891e898c28c29022ce62cc70c288a194913cc9f444ed)
(br 159
(pk 7 11 0x2ca689cd06992219f61c5d3d4f31831da1dab2813eb99650488793d4ed3cde7055ae63061971e4ed3d59f5d43cd610ed0ab0b72441f41f42045761c08312ec89ea639a20b393ec281e41cb0a2ca2ea4face639da79a221de18b23cf50ef08f04b9a6ee869b867ab0e2ac5940fab29e61661941fe2992e7a8ab28cd5)
(br 89
(pk 6 7 0x54d0f44443c43c912dc16c698698299020d31547943cd53d4614594a302159f1f42221d59f3d42c27347d1c13d5a1344f3)
(pk 7 12 0x2263287d0ef0ed0cb3bd0f07a9da638f22ea1ea4082e88f8722048508880d5c13d575079a223d5a7020459c768baba9ea4f86286c45d3d565246091650ed10a3542151b0a3a3eb0bb2d482dc7d07d0e41e64f9aa1ea44446da93b43b45fcd51871da799de24888832ced1f640854cef0659de8783ccb280d6d29e6889da638f20d55945d46a9ea1e60ed1142045d23d1124585)))))
(br 194
(br 64
(br 136
(pk 7 11 0x21e166c38879a6196122299e62ca15327c51d6562c166c6abe0b723c2341e44d2cc7f15318d57c2ec2b211aaf92618d5d4584234dfb1aaf96e59b6616e18d2de5babec38a6758af80ceaf99e16533c5f8a303c8f62349f3ad8b0eb0c6aca67875833c3d09a0af9d64d852e087981480524fabe229d6468f247879820c3cc8f57ccf314ed)
(br 106
(pk 6 9 0x16711e43cf90bb1653ec9710f2cc2ec4882ec5b23c1614ecfb25c0ff3d4f321e598a605ad970afb1a9d86445b1eab29f21651ea4892e4783fd6b197153634518cb8a33d4f32cd87)
(pk 7 10 0xa98a59da09f12eaf9ea798758a9b7215f3accb0530eb07f9d6629dab2a361ea0f33ac1d6599963d43da7a879875996629da2e87683b4eb32c54c2b23cc937743147d4ee96665b720b332c3ac659da7a852ba875834257cb76cd3b17b326046a7e4984fd7b6acf30b332db90658244b30b3634b70ff09f16e4dddd61ceb59561)))
(br 124
(pk 7 12 0x2bc7d879a7608b9666a9ea2ca0b0926ee8558758a6249e616b22c4987d8c20f52345d49302cc5323416b2cc15679ace299265789206784988f34d6b3d50f0f31a61653bc34cb361c16b3bcf5464a3354750d99e609f156798f55d405d3d5751752bec6824c6b0ba9a63b8ba849877634a70f42763d48f61c16710eb996524c19e5ac753d4ab35491)
(br 72
(pk 7 10 0x2cd5f24c08d2cc9361c2cc1664fa329d818d57d190c53b575024d875856546c0ae7a8499663062b2d582ac296e46cc18e2e9da7aaea0b30af966b29260eec3ac27987d84b8f34ec13e798a9860d5f7748f3d4d50f305b83c91a5984f85383c91a59b0e2a660c27eb095f2cc30659808f27c792cd5f635193ac11305d3cdc15940ba758464bb04dabe33d1302b96e798f24f889827ccf3ccc53b511)
(br 60
(pk 7 11 0x8787a87b88c93e356196c68f52cc5b21e6a8b08b096e2c211e2f65998357d110b992611b1e6d98ba96513b0f2b66b2ac25bb622ca14e4f827d190b296e3164fb7647829c9f96e11ac389d805b6cdf727d5f464b34458d3ac3cc3164f85948f46ceb15f0f63cc314f69ea0921b923c57cb393e75996ba83cc2be4fbfa2ca2be2ce4693ec58d61d60a99d64d98e15f33c57c54c7991a16f57c5bd677f4eb27c8f444ed)
(pk 6 11 0x2ca758b32c21e63ac09fbfa79ace76a22030e579e65981e6b384fc530b59e67a9664989215f22259a1e6a8638f319619e889da13e4fc124cb08b0afb4a248af88f05988b57d19735113ac75)))))
(br 186
(br 124
(pk 7 10 0x798799d6051892eaa3e2c26286a82ad1f18aac86a83ccc5185b908c9aa26b9a1ea0b39e662b825843667a83ccb298a2be1e606143cd56ccf57060920446c23e7b87b855af6249aa1f60f72ad1f1943cc3ac2acf35ec0f357c3cd916cc1d65ba320ef465cd174f52140acb82eabba0acbaae0a3e0564d52ad1f09ae6854dc10651a615f705b33cc29c0f359dab14c3cc16e479a6e08798852acd53d491)
(br 64
(br 260
(pk 6 10 0x774fe8fa2ee2eed98768eeaca2ee8fabe7a81deee9fd1f45643da768cb5943b5113141741da3063adb3023db36ad9157c5ec6adb303ccb307996629b663b573685dd3d5c1)
(pk 7 10 0x769113140659daaf9ea19605dc536ccf5775657642ac7683e95e1da7a83cc0cb2dc533ac196f684b8cb3d4ed57c5d68450c29832ddd04d7641d6ee83ad65764533141a53aded04fcf73addd1f5610eb0659d6fe87743adfd7d59109bbba3ba24c8898a0c53ccb303c9262223147f0c53b4eb70429))
(br 104
(pk 7 10 0xf30f32dc32c871cd1444289103c88f8fafe8f507a87a8f2215d9088aa6fab9a248244ab0d7ac264403aac2d0af6fe820c4287924cf50f50ba1d4342248fa07d5dc23e3425b8fa49819c1c8ba7a922559e659864424bba0b08fa048b66b0a3e0a31f5113cdfd15f07903cd111247d1442c28f8790b7215d97343fc10a498734793b4f33d53f)
(pk 7 12 0x7a96e3b23d4d507a96524419675b4202e67f865abed096e75ac22983c8f3058cf5764d52ac1730cb315a17b4111684793d427c27d3f09f19eb9b9a7682acf30ab1e63b49f0c539a6387996613e1966282ec65b560752cd6577462c5b84f9dae69d607d01e5fd464b73ac0c531ced0c51dd3fa4f8899a52dceb705a10a43cc2228c9d61263ba8c9911f43b40ff2beee90a1e4b33d40eb63c3b5730eb2143b5111f411f3b458cb33d5d973449))))
(br 178
(br 122
(pk 7 10 0x244775d90611227c9e604192205b98ad4902ec8d99f20a6685bd50c62ca1824cf30c8b0e518519021b350c913e4d501e448bb2798eb048879765ad0f32f611a4b82ac750f2599a20b39d6ee8bd862c8f3ac1da678ff0cf3adad0c73161a636675b521a60c714ceb245dd76450c33c75b16824166898ff6a5bd20511)
(br 98
(pk 7 12 0xb9a360f91f43ac810eb0ed1433ac811f2c6b5207b04bb1a122ec90201949f33c913cced44424c0f21262ceb9a7eec96e16ec3824c1734fdd90bb835ab98a6bdbb23f96661ceb2041e677816e24ceb1447d0cf0932dc813e561)
(br 242
(br 62
(pk 6 9 0x3ac3b5a114316628675870451b7a6a837aa59d688961204322799613447041d6af9437740cf20d4321470461ca3057db1644a1bba6a82dc24cf36cc57c79b0e1b33ad37584f9)
(pk 7 11 0x1433ac46cf96c48887c9aa06c51b3e4eb645dd11116e1aa0b7584354354931432dddd214f9042d617643b479204551110eb06aa367cb1a10a4445ed43775c1063a22286046b164fa2230eb09d60a633c684910679aa146b085d8cf50cef1113b42c28d86ed8b444584fb17709f6cd433ac810f32222f6b0812679ac218e88a7e688a186cd433ac3168d8678d99dea1820d436c48503adb32056105b18728c0ef50d63774d53e465))
(pk 6 9 0x1111116446443e43e5b30d7af63e4eb585ad0d8b520afb66215a90bdb666a85657b016eaf9d63557b6cd613e5dd))))
(pk 6 12 0x1aa22231420488b221f23543451173411af29cd0298eb09af290215f2e618a1fec7b0e1731cd4ec445e51e5193ac08d444f316668833c19662860d3b794eb134816840b71aaf29020ab0b7465cd214f95858d)))))
(br 124
(br 72
(br 186
(pk 7 10 0x1653ac46423e6186e877a3ec8aa61ba5594606ea3e3d4b30f50f50f52cc7f23c19e59aa616e26c5644082ccf70e4dd11f0393d45ace689268956798345591533ac05999e6e9561ba8c90a14777410ac6b821ba09ae0b3ab282d8ce9660c33ec2ac17433c51c970e4b33ccdd47d1b010a2aca73d60909b03d48f69d0f6942befe85b8799567a854d8f17f5647a8b59592adcd194d5)
(br 178
(pk 7 10 0x69824c8f8758532cc2d68f8fa1466e9c28d88f84d1ba2860eb24d1b70413f1f5c10759268db3a2e8558478675372dc0598fa1c9ba559e616619438451ddd37415f14c4d0390e09d65b80e5b72ac7d6751b2140bac28799a5674236c387a8bf14329db31942865b834cb72ac0679a65b9ea0f72dc0e45acbd882559361a61ee34cb70208c662cab29d9d1f4d5)
(pk 7 10 0xf31b32d62d62363cd5f5fd1f67430c2dc651531531e68fa3611f2cc2dc24cb34dc54c2b21f6bb8921f61a80972ccf3174dd47d1b67416e7a8b591f1565f857d7f16b372c68ac8a9b160d359d5f674a7057d7f09d8afa3ec390eee8ca02ec2dc7729c8d16c2be33ab5a3ed285b8b59560755cca73d44135585)))
(br 70
(br 194
(pk 7 11 0x15e6e8920a716c329aa11f03d55f2cc2be7ab0e07aabe5b814d1f08f3acb3674f31740bb5ecc3b720bb3159d58443c5f83ccf52cc16c598478799667ab0e0a32cc2cc2cc15e59b1a2d882ce9aa4080ba5981a8923ad1b0af87ab0e598dcac218a2a61eaaf96609769c18d8d5859d3cc3cc5ac77a1e07459d16c4126c2d6578fb02bd6b63433c7d8b58498299e6ceb1a208b643cb335479)
(pk 6 8 0xeb6746a80ab1e435314345d500b72acfb5ccdd2141e66882dc23c2cc633cc790d414e2d9cf0b30d4d567561))
(pk 6 9 0x46c2cc27cab1b917b0fece95e15326c4f9ea7983bd1f0f32bc3bc3ccaf6a43ac7746ad9d2ea7981ab087581fc9f3cc46c5d416114d1f6342bec68acb363f9e61653d42b27996124ceb2dc5d)))
(br 140
(br 72
(br 136
(br 117
(br 174
(pk 7 10 0x11e599860b723c614478c32cda707f8ceaeec588dabe19d5dc66c1b36753f5dd8b06cd9d2e68dabe148b395f08f0cd9a65fb16b785cd1b05dabe08b6158b6c423c23cbb08f2cc6d17f17f0b35dc672ea136166c282d8c72141668d85f9fe33854d8b30a19b29c57cb31b48f0a41663e985124456ac9f)
(pk 7 9 0x14e1762cc9f1b4166d3839ae099d57c316d5aa64f859cf50679ea15362c9f2ec15f23dab2cc6d5d414e4383c96614e10e618ba1b427c44c8f09f2cc45059986166d38d3847ade4faa614e2cc54c2cc2cc8d6349f027c8f2ec598da1665bc44c27cb36344557d85))
(pk 6 11 0x679661562ba3a8ae9a60852cc62c9f1971730c327cab05fb160c73d51f04693e629460f630c4fc9f2cd85010a598725585181f4a307b2cd7b33c6d3fcdd055a7e05d91eaf84d8b397723d5d33ced))
(br 141
(pk 7 11 0x1ab2cd856744fc634b358457c18e2eaba2be5757519e7686ad75029cc1b3ac6834e2296ebaabe0c75d431c60d8d6755d1530b36ccc180daaf98f4fd8d584eb075aba2ea27e14e1ab6ccb33ad5d67417518e7f9566e90a0da19e0585ab11a16e22b3a1a966c283158519e0ab4fcfb3b40b30c40c7574ab214ff3751f)
(pk 6 9 0xfb2d61d623e3d4dd0f51c2276758da7f81fe75aba0b31f61667a51f6141663ec13f0d4b347d851141667f86298311408723c104b317414e31a4fcb3614454eceb584b7)))
(pk 7 14 0x11b6746a8ce89210a1d60eb27d1b027d1b3accb6755d051b3a38a889a233a1111b58d05accb5dc888584b3222cf83ca31477b3a1a8888dac6aba057ceb32d1b013e4796e9dac21de6a86a9ea1a713e4783ad6132c31a17b24c57c35124b31da18d57c57ccb3ad1b0598b66ab3a15318d13eaf9661861af1a127d610cb18d27d5f2cc8f445851e48d))
(br 60
(br 72
(br 136
(pk 5 7 0x8f1b4cf03399e539da1c10ed1b45f0e084567452c3fda509f17c4d2cc27c23cb709f2cc2dc6526ceb)
(pk 7 11 0xd411f0fa7248443eb9a709668d87f8eb0ed1ee3ac3845ccf747d1b0614b30b35941661aa3e2eee4b82798ba0eb0c51d65b8758ab0e699d344b319d594f324c614614b71de18a0d13fd7b0d10e09a29f9560d389f674352ccf347d750930ab06346d0496151f06d1ecb338418a0c56756524c2cd3b0ce8674b311585384b70392bbaea6159d0674ff2ccc53cd610c78228734ab1b47d26cd5))
(pk 7 11 0x1433ac19675817346c5324cb31567983ac1e61d6658badcb0a0598ba798598b28af9965b9d6ceaea0c793b3acb2b1a0ba8ba298c6bd216b71585675610d50c698ab08888c57343bcb08afa222be768635b3315850ef046ceb204c5088a7e6884fd8d01dec1c2ae8843c6295f5ddc5574350879aa31a475430eb445bd0599ee38446d1d0599c208d93e53870cc191e31a8d96675abe09f9d68d83bc32ceb7a561315856748d))
(br 72
(pk 7 11 0xab0f34dd113740c327cab2fc4442221c89a2ea1ba889561c2047d77134e146c11aee8eb4459d2cc5d43746958544417e1865d49f0d41aa778889ba3eb3a1cd5d42ac17e4f8758ab2cd854442bf0a8c2b4a11b166af8ba977695c90fb1d61aa778889bae6b3a18aba1e63ac0ee1a64793e0d5384652fc3ac2dc47846d853859d0e11f4b31144440b76cc0bf4fd11675851de0cf444dd134574575fd0f31a9444dd0ef1113759d1f481)
(pk 6 9 0x2fcd519d1f464463428616e7dbbab2ac207f14d110b2ac230a09f3ad9d57c15f215616542903fd9d37433a7785857b375651f481)))))))
(br 174
(br 140
(br 136
(br 117
(br 72
(br 54
(pk 5 6 0x8f27c58413623c9f4fcbb00a48f29c11e634ff584b3)
(pk 7 11 0x14e328c189f926b0830c351ba0a72dc65034d8b14e43ac24f87f86541446eb3ae487f86ea36d88922a602ebd2c291e27e0c65b8b9b1a7fac2598a981ecb505a91323cc733c2c209723cc72d4b71770499fe089aee4799ec582e4b357c17359d751430d323c23cbf62d6f05cc7b7642a6f48820ca12423c62d777257513f17618d33a9fb1618b194cebb2afb562a616f57ca9aea34d3327c45))
(pk 5 9 0x2ee59b0a30ab081483a82964f9663e815f62c9f09f2cdab1775bd1b125b1))
(pk 6 11 0x19e5985b8cf2e4051cab44ccf0b18392ac2cc11659af66785acb30459562ea116bd8c687b584b333c0d3b2eba8a6618627f9226e809151d3f46c0ba8f64f97214e2e457c614c5aee4782e4912f51b33ced))
(br 141
(br 117
(pk 7 9 0x89827d130b34fc910cf19157c54d610b515344c66c6755f4fcc7063abe0a731c7160c0ce94e27d5f44c1d12459d2c29fb1a498bf973089b620897459d57c6c459ade0af91e498369a51a550c9f15f15f224225c915f15f2dc2d4ff6c4b36accb)
(br 110
(pk 6 10 0x658b98ab08d2dc47c32d475ecf70b085ac8928c310891242242cc855cc0af0c2b62249663448d1126581b128c712240625182cc7130c0d118ed38e25bc31c852ac9147cff)
(br 112
(pk 7 9 0x37eb5b6218d5646bd4709f11a58cff5dcb30b08710b08e25a96667815f125850ceb0a4496665833c31431ae8b0a59b620afb1a0d16ac16a7fb2ebb9660b51d10c69fe249265999ece8598d587f9836757705ad8d3153f58573)
(pk 7 10 0x8967465851c5bb060a98c3245b33fd1f05cb620429a248b3a32c2f67da3e1fe05398630a674b73ecbd225771730ceba27f8b98d30122438ba5198e7da7e0c72e431c4904894329c710c591e674bd0c28e23145c8346c28e22e48b47ccf))))
(br 101
(pk 7 12 0x22ed382e4ed54cb080893fd61384b319d030d873bd1f0b7b6233a7096616e1fe7683fd9d0c36ac27c5bc615532251f3bd7506c4674892ccff0971476742a651c61d6b2251f3bd615dc0b7829d6b1a56105acaf2cc49029d436c4611a27f91a04f96b2bcff05b89f3fd1f224dd0bb83b5b16ac34c5b9775bc8f0a98598b75bc3d4628644b72cdab6c4b9059ae62dc5bc2cc30e59859ae6a9b567fac22e65bc1eeb785cc9f6acff50ceb)
(pk 7 9 0xce9467f95e08937433c374599fe0c55ad3f1831b1655775cce10b32ee166c18d59a7306499d60f502cd9d2bce13fc2bc2ea8f8af22c47cc337427c7f8ba85d58333cf53ac47c2c22bce16bc173634116449467f9ba1fe0976c45bcb93d4eb2dd43))))
(br 172
(br 60
(br 159
(pk 7 11 0xc297f0ab09b1565a81b58d0d347d7f3dc34c2d51f17515ece9de30a30a1837459d0d347ced46c0b369d850c299f5d42d426c2d4b32acd547c05cb0a5985fdcd0b5172c29566a8bfaeab2831c5d1370c198d695d10d502cc933146aba2f496a027cb37045d0ab35434e8fb9248b3a7982cc166ce82cd1b614b51a502d5a570459818e76b822cda7614b93cd11)
(br 103
(pk 7 10 0x8f9da7f8ce8d788f8b9093314c73b51b07690a1727345eca982d51b6151f01a59570423e76b0ab9aea02f86a15e3896a2059d3cc16a1e6599261de8f8b68598ef5d40f32cc2d68f91308b0a1a115f6142257565447c0fa778af2d5c914d9d04d96b3dcab3542e42e4172c196331c0d389f23d852e4f33b511)
(br 89
(pk 6 12 0x5d597694222e6b1a09f724ec8cb22221463409f5fdc92d45d46351b245d167410a4ece6b8a04098ab9aea0ff2ea46c91675a1015c6582b95ee4b3a0af24c1ac716142acb9354f3032dc96740af674ff354e1)
(pk 7 11 0x2f60dabf85b82ce88a66354b93cc33a6a84ecb93ccef05fd1b7440d2a8ee8a362362e4cb5d408704788ad297279a2276814c6d2fe0c28b298eba8595d10ff19663b3a8d9113b415e6a9de1753440e2689112dc3b45fcbaa3e1aa2febaaca0d209f614ed444b93cc6742de54cef5d40b18c36359d0b73eced46c1de8f832cb514cd522577))))
(br 72
(br 136
(br 117
(pk 7 9 0x785850a98ff134bb014d9d19517f392ce966e1a3617f392ce870cb30ff6943b5e16153f054c6393e5f8bf88d8c7674b304fcb393e5f8b38bb0c723c23c6529c4fc34c23ca727cb317c69016cf36ec34ed99660d3b0a50dd163417527d6d0124b369d85694b9)
(pk 6 9 0x7458505d4ab7259d19d08b2cc19d58ccf0e6b1a17527d9d2ac5f1a416331c614b933ced07056d022da50297048f614b904fcab2e4d3030a65d750bbb2e9f9fe5983fd3f0ba9661751a49f65cab374f3))
(br 106
(pk 6 10 0x678f305ac9f8fa4d86356b26621e1a68f82e834c5d30cbd5d4893bc1de8f82e4f35942259d0798ef030cef2259d5943bc34c8947d7705c9e616b4ec639de9f8a60b93ccab)
(br 186
(pk 7 12 0xeb0b2afee887583bdc96bccaaa617b5b447c9fb3a1122e424b0a33a1d147d853fc0e221d9d2e62fe0bfb56e0b3ab29d68d8c284fd1f30ae083fcb30bd27da10bd0bd5b6090b988dafece83149f0bac2839a6753f1ba558c28c2ae6085704e4b3a04bb3a268614cea3e33a7f86ae89662f85999d1855cc74465da527e15334ee0b0a8fada348cb84dc8fb4ac28d08e4b4a30a296d0ae636e27e685c947d6d124f3)
(pk 7 12 0x11b055972069344653cc1fe23e34cab3ccdd075817ae884d3ad5f46c27e51820cab3446ac25c4d0ff344b33cc3fc17768427e5e9d6e8a36448698f30599ba4090a1ba1ba598708c197316d2e6af8638b6936e19d68d8920bd3cce885b4f30b31d68d804ba7e599021c4f37645d0ff0bf9fe05b8bd6847101669f8e25e9d68dba2448b981662fcb697a758e146c497259d))))
(br 228
(br 68
(br 206
(pk 7 10 0x77aea1755dccb26e1da2e61365e8bb840b6e2ee0a64dabe2e9d68d87793f0519de1de13e3e996bb811f2d4ef5d49f87787b8ef27d7709cd505fcff50c3ac1962981d6268a32dcdd1c48104996a4cc658998b514c2ee5a8bb93313307d28c14630d772d57509cef354311750579467f83bc75aea16b634bf9fea185dc99816ad3b2eba9de0bbaea5a9333dc16a7782ec552045335411f5d4b51c216a38432ceb14c3aced46c49)
(pk 6 8 0x4dcdd2041baca8ca32a077aee8fb2e54c2e675a36b68e08babaa077a3e694311771770c5c11f45d45dcef5b4d5))
(pk 5 9 0x2ac5d16d0d29e6ce97a40801367da36ec89ace9d607d11b11e38b3a1d61d6ce85d8b31f4812d449))
(pk 7 11 0x1950890d2aee0bdb425c9563e9aa1aa0ba8fa6a8355d931abf972e685d4eb1ba0eb4443cc5d4ef1f4166798bf9d642972046dbd11b694ed5d4895b422410e3848d111204ab046c895d4ed6141f43ac8103698a222758d216760c3541f4408895d5970c51d62ea2eafe912ca80f32e4cf65c2158d7341e60d5224ef1113addf046c895d4ed5b411a7088d9113b58578461))))
(br 216
(br 194
(pk 6 8 0x1661ee0fb25cd31da5acf305e8a7062afe31637eb2abe899d61d62f46ac356899d6b9857e0d0ff2be7d83c98ab29da8d86589996b3d44b8a58b28bfb567996619e0af594f30b305d24451c2cd6b1e4f52acd5)
(pk 7 10 0xb29a75ec1fc7691217b3cc2d6b98459ea6ab7a06a9df2cd970578efb9acbaca03eb2e6a8ed46c32c6ac7cdb31aa1aa1aa59ad646d65764196778b59ea0f5354354ef6cc1968d9da44aee0d2336658a19ea2fe46c13e8daee0b08469e6599430f51651ea48902c8bb2d9827c23c5e94e4dc893b4eb))
(br 72
(pk 6 9 0x1ea17f6943cc655941736ccf307aa866981c8b29d68dbf20635651472ad7f0b2ad63d4895dc679aa1875dc1fe3cc3fc12655849b0e79966d0ae61a12cc34a268166eab66d09561a61fcef47d61)
(pk 7 10 0x1a216e32aca0f507f92e27d655dc47cb581ad8525c2241ea4287d3ccb361c13e5983e8c2afe33cf71ea559aa0f2b0ebb81e6bb93f3bd1f5847345ec32aca31a1ea102b2aee3422fe17f2cd0f3d5870a38b599eb285fd6d3d4ab35417b3cc366bbb0e0f34fd8d47d61059b42342ec8594970d0966c38104b50f519ea1830a5a8f52cd6b7c4d51a10f30c69e6348a2061cb3715a15cd617e479)))))
(br 186
(br 124
(br 106
(br 122
(br 119
(pk 5 9 0x14626c34c8907988cad6112093464a308708110ec39224781849350cd32e406b187184812e4af)
(pk 7 11 0x176488a323c59816c8c8ab166cfaa61632ac518a9b3e31ebdb1616658c28c0f244966ce82d62dc852e4ab43c19e266af813eaf922ce91e26659867867a9619f23c99a8ec582ac5982664990e47aa633a50c2deaf821c9354c8f68c10213e44966104b625b855aa647aee12605b912ce8c215329cab05c90214f2ad6b14c8543cd30911562bc05d34c911562bc8f013e4b8a6449660af057a66d9814dcd11224b6215e0812bd8718433c912e4f3))
(br 119
(br 206
(pk 7 9 0x30c584af07989f2bc15eacb564d8f21861a60b64897a38824cd30499a60ee126698ba51828e7d9265f866c18c4988f09d6502d92616514e3394630d1f2d40d318423c4d24c0ce6193e16b033b92d39f60920d3174c32449b2f489)
(pk 7 11 0xb91613ec043946449868f819cc32f428c29c930fb2e42151973416a5783ec4792611e579721261c423c9129c3ec15e61a3e298d78448912f45851f61c11e268d89720b59262b221cc347c89465850b5061aa6dc8c785ea861e629661a3ec38448b5b6209318416b30d1f225b94656d))
(br 121
(pk 7 11 0xbd15eaf83cac208f96a4490e11f2d408eb699d2f5a50b291e30a5785948f0dc88147caf61c59457848ab209f96534c8724cab2e414c16d2d4af16b124750b68b60825a9022da04b96a8f84d6742da2a84b96a298269a508f92eb6b920af93ec3814dc95b4492241b961d1f05313ece84f8c395e0a3b0ed5a3e11235622567674b51e4b3)
(pk 7 10 0x9982ed1f22447c47cab1532ca6984285ad430ab54d1f2ec9111f049922126449760b51acd304f8a99265d82448f34d8711f1265597e1021b16744088f8429430b747c532244916b0174d32f48f0999568f8b585dd592c631850d630a1ac63192e8d9224d811e48b0a09f2ec698a60bd0915b48f23ec384cc9323e23e23e26647926d8805bb62308b60c224a3e4284985e91e1c17342f56d47c912acb9))))
(br 121
(br 72
(br 141
(pk 7 9 0x166b2827d8b2f418b704ce9a28f82259d0b31a4850b2985774366439651b147dcd0c5ae61668fada2485b8ec8564b747c5b0fb2ca3748766c0b64797706991e16c316bf88f2cdab0b905311edd8ce8dd2cd650ab0632cc16c1c157d7f2ccd147c97)
(br 169
(pk 6 9 0xb905cb72172d8ada0f534c33a32260cef23def0b544ccf008a08ace91e7797a0c323c30cd147d590b9b8217a1a6518ab0b984cda747dc10b5cd039ac6b7223e635c95b447c858674cf3d5c11856b)
(pk 7 11 0x3ec25cb30598be5b84ccf51f62be598a62ca13334cf523e0ce2be6bc972cd870970a79265b87a9a65585b812e499de6981948b0479de69b0e14f34c1a65baca0d353d6b2ad8b05fd1f15f3d4b30acb9a39a2cc09226b62b6832aca39a3bd1f0a39a619e5a8b59472cc1a62f861cd36c4b73d48f1c11475b4595f92e416ea78a7ad634a5b411efcb825dd592ad6f)))
(br 60
(pk 7 8 0x17f1662ac3d4bd95e10e04f21c8f08f82d6746345847a9d64796630a31ab091b2bc890a9ba2724156b58813d4b08b788db56236498205b9147102d5a3e2a6092559eac28dc828847d1b175d109b1593a25848f2242e616e18a57abe8d86791f54dc9674b5)
(br 48
(pk 7 10 0x51c73423edcada4985b45ac5b2bc28e57850c935b4d36c41a46cc558d9847956d8b9a42816116d1f19e286047b0ed8849869704f534cb90b715616f27cf5023cd3084af314810b91435cc2bd9d05b851db15b4a991e30e16b61c26657b66e09727a82bc810acada19ea9847d8733ab08b60c347c6e56d05aac215e40b3a4384096d0bd54c23eb69d90af6ccb93d4ef0584a32dc66caf37489)
(br 216
(br 64
(pk 7 11 0x2a6cead62c216665c26d6b47c5bcf514c2bc5bc54d9d66c65c2dc57ad6999161a72146446b58516b5b5b90ab085075b5a7a8a7049721b3704b68ce8a9b362a62a6cdb926296a0f52dc578578b386d14c2bc54c52cb7adacd8a98558af6153322cc519d15366c2bc54d9d7242bc7a9125a86223e3d43d4b31c92d449)
(pk 6 10 0x5b60916d16528e16b5cc33c5791f1a41de7daca49bf224834eee89234e0cf3d469156e690a0c311b2dc6509716eb08b087aada30a35ab582f46ebbab086e8b2b7a8dbb215377457ca388f8c597a8d9535b5c912489))
(pk 6 8 0xf52043d4614b2ac244816e2f6b68ca4482bc314dd47c153674c5174810499022a66943d43d97b18b0bd47d8d5b489125c9)))))
(br 141
(pk 7 12 0x16e8f92e051a3e092579f60af0d125cfb08f9f65196e0d205344c34c51b3a5791f33c890598b1956678558f70598d21025599eb282cc85053c9730cfb47c91021d9d1e454c930c30b09020b72047931431e1f6bb912057c5d25cc50af91e44b6209a09310ad29120b7204c51e415f18f2be4b89ae0922ceaca0e21661169f89f897124891cd1a3136ce84dada0b762c2be62d9d26c57cb318c3ec3ecb966c764b6844a261ad1244d25c912f4eb)
(pk 7 12 0x6796f5aca98dd16f165061b1e16518d476c561025db12ed533ac31e1a124d470b518307151c314594716c48f6756111f30e7256f07551f0813d5c90bd18a3d5870d10932ec5dc17ad8a8e0ba3d58323d9d54cef0879a62ca75839afd9773ac204dd5bc10a408166ceaca0299125c833c93034c42aee7759d594816c43142143145d0c5205651e4eb584b7))))
(br 140
(br 104
(pk 4 8 0x444659720c710aaf91f2229f9da0ab46cdd)
(br 194
(br 72
(pk 7 12 0x92678322c6abe3ce35ed5aa6758b58b58558da7f819e36bda76a3e8d805395630c5316162cff0584ab19e7f8da6e8679da38209f29c650194a71a4dcac209f23c13e479762cc6d0b0b562a6b7860c34ef0913584cf03896a5b857cd5a261c1362d5aa616f57c1a6d3aa69993e4782c2c68e09b16ac9f2cc453ad11)
(br 68
(pk 7 11 0x47996354126342599aa7a80499d63b5530eb5848f27c3ac24c9f1da8d82a64996a2da57cf5355b103d4d57041de16f0e47791e6585987594e8d86185a861a3e65854c9329c7a9aaf086e87785b8a99de479961de2dd6105bd6b3bcd56c431)
(pk 7 10 0x19d2c20d53bc3ad1116f1deb0bc21da3bc3d4b7831e4999644424d616aceb6c4490d519635a44459818a13ed5996d69d6d8831aaf9d63543bc70454dab18a0b327c693accb15f2de54c2bed88a99de6a9ea1cd3d45bc3fad39760b30b9b56c593ea985985b89f63de13ad111e4b9)))
(pk 7 9 0x1d6445c90445c93ad6108f075850ceb54c9f32c890ec9ea15f09f584eb46c1d6b682a614e67b9275ac2889220eb0f54446ab9215327c8d88d8ca0fa0bb966678ef3d4d52245ac328314eb0c72143142a6559ba8fa3618a1592acdd0eb19511245c1)))
(br 172
(br 194
(br 72
(br 136
(pk 7 11 0x33a2da7590f03b4cbb4a1da878925e81d65dcd29661da628d2368166d99d61d65e83ac4d1e5b902cdb33ac3acbd013e409d6268f21ba08f73469ddd0629dac18599dd65c6d0d5bea05989f3ac4d67418e758a99baee90234b821d65dc5dd470758879dad3b0601a8c51a5d30eb1142da8faeec6854c12e59b667581c8c53b41cd6cceb0b93b4796e62909f09f2a6758799560b71c431c27ceb2e41e65c97a09a8f8c53b5e1)
(br 94
(pk 7 9 0x1662eece83564db3a33a9f836808f2dc873ecb93b51b01149b05d2259d05caee5585c80f61e9360921862e912ce9de6a84d84d8b302e82cc5d26c896757711b0d31b9382e582e98e0b3584585777648f0b92664dd976acf3)
(pk 7 11 0x2483ac3183b4636851b11b5aca711b26e1aa5db5608909234618a679fe8d8ce8bf0d333a448448a709b14e2259d3bcd506796e1ba5584b8dd21c1123b4cf08da8e5b8124ff2cdab05f0629a57656106e9562d5d10ed186156368558b52048706996e2ac16e2ac9b25c450492cd773cd1f)))
(br 60
(pk 7 12 0x35ebb9e6598c698ae88268920a99e63f8ed06351b30c3bcd509f1d13ac4dcf31fc46ced6e4890ef3820921a86f4fa9aa1c11341d42bc6a9de13b3a3827691218833cc511f33a6a847c579e60b914ccb3bc1c16cd1105b82c24996e29b665987982fe2e4b08a65b996628ce96a7590211f63431a2696afc86bccb11f3bc2d4f30970b9354ab0890a70dc91e372705113ac314705112e4453b5e1)
(pk 5 6 0x6e9564081f65e88da3e769121de054ccb224ed78461)))
(br 104
(br 60
(pk 7 11 0x54cb91748927c23632c89111054c9f32c892e42ac88a7e7682e4b71611724f85ec3519d2c213723c0e465224b7050c870c73828884cc8747e112e49701fe1fe63c222fec6b3ad58b98c5085050d7f21d8d675a11ab0b9734172172c6b9abf8695cd58432c52da713605abcee0888936e888f813f08ba2cfac2ceaee598558448852dcbb85aa2215610e2c2bd96e09f46c5ed615dd1f4fcf3)
(br 72
(pk 7 10 0x33a77877aa62dc0973ed1f0ab1fe9fa3632619b47d7703501ab830492e1a11f43fc1cd1f51f5dcab2cc25c18e0d32f4975dca311f11f11f5dd3f0fb374ab0e581c8856ac07f2ad1f17cff05851f0d4972cc6905dd1f7f45845e823cb346d9d09f1722ee61824cd32dc12627c5b2cc5d0b921416619d5842ddc11751f1a50b35b419d5dc5718d23d612f5c9224f3)
(pk 5 7 0x6b3cc32c30c14cb73cc6e8798a9a86b6832cef0c6b3a2eefe8ce9a5084f358489)))
(br 94
(br 72
(br 182
(pk 7 12 0x1b747c1a75dd1f0d569463c5ad3f21e0ef3cc3ad1b0d31e630c3e9aabbb3ae49120ef3cc23ebb88f9e65587786a88d83e9aa3db921aa236177174d51ec89675a10b916f1da0bae4912e087d876a3634a0f369459b920ef0ef63c9b166d08fa1d6027584ef0d43b469079ac21d63b43b49346c2ee698e88c78ba4d8f309f8ba779aa448758354f32ac6941dd6844913416e3bc87174ed2e611)
(pk 7 11 0x2e42cc8dbba172feb821e62361656bc2ca75ac2d28923821656bcb0bb25c83cd370f32e47d7341aa0353ad6107786ae89d98441de2ee7bb921de1a70ef585774fdd507b84d9d68dbb23882361e62f9d6598d216126e0999de9bb4a7987684d8873ad1b0249ee186779aa2c210e8d89b83ac1aba28d833cef355c10f333e065c675dc0cebb91e79a6e0c33bcd5696112259d))
(br 228
(br 68
(pk 7 11 0x37a14eb9b821aa1943bc759a509fa3ec6ac2fe86a86a9e60f31fc46ced0bd8b33cc3ccef7f51f1770ed0c5c15b463475823cb09961d68d8e20712660b616a16d2d57f25d770c343c4d35416c5385396a43c9f88d8879333543bca70f30799de4cc810ed46c9b5dc610fb0eb0eb1daa999613f3ad1b05a9361335dc3eada0d35b430d373bcd51259d)
(pk 5 8 0x3ac47c196778eb6741a547c77ada0d53bd9d1f447c3bc75832cef1d6bbb3a06851f5b4f31773bc7d7f449))
(pk 7 11 0x1950fafe832f088fae68c782251f3bc348684409e655858434c76b423e82ac778fa408b0847d1b3b4898456d16d0d22da0b69e64287d828c5147cdc879846d1f5b5bd1f4b90691da67859465dbd70408fa7ec6ac2fe832cef02d9e646ced5b48978461)))
(br 64
(pk 7 10 0xaf3ccef47c46c3acb71c41de3cd3305ecb33cc33cef14cd5224266ce8e4899b3a33a6785b4cea3e9f85c9aa7981aad98b6835577266ceb92449de30847c42b42085684290328c53ac1fe8f80ff2cd9747cab0bb15613e6ac1fe1667989a29b3a889ba3492206798ace8798de85a933675c93bc133444e4ada1372dc3cc889661261fe7987f86ad5f2dccb3159d3ac79)
(pk 6 7 0x16d1653ccd2ba22363542dae88d23b41945ccb69aae4912075ada1aa1d68889f8696e5cd24404f8fe658a98d53bd6d22479)))))
(br 72
(br 94
(pk 7 12 0x134ecb9a01a96e354610eb07f2244d6141670bf87983eceb51db36ad6177405589a1a9e61da1e626a22d6b0ad281da79b161773cd670799d603e8127699ea784447d1dd0d5224f50f305d05d23cd50f31d688b0aa9b8222207d4fc30a2ccd33d416f3d5851a54fc08fa8e4b9a62c25baee799561de0d34fc890eb13f51d7f079a8ea5b0e0734f55dd8b05bb168d83167999e3ad113b56d)
(br 104
(pk 6 8 0x2da2251b03e8b63d40e60908f8f52dc8916d13721408a42aca39a8f824c27ced31c2cea796e7aa7e13f5b45b48507d5947351f0b387209a1148507b56d59c764ff174f52ccf3)
(pk 7 10 0x354a70b68ba1dd0ab7356b354f509f07a1e66cd8714f3b5111671ea44409f1674fdb324c889d609f1612dceb2cc291113b218a22231e778889d6b68594f57645b45b51b0f516d3541ea79ade12e8da9ed0b820bb2cc3ba2e9ea0721941d62983cc75bea208ba1da3ac25db30930f32d4b30f51108f06382686527c09a4f91e889d60ee89f3ad112cc2961481)))
(br 60
(br 104
(pk 6 8 0x65ada11e4083b4cb0cb18e798d20658f32dc3cc1deb69964f8ba44847d1b0ed4443d43d43d459c930d24b98e79a7e10f1746587a8ec81a49331dcd3ccb3)
(br 64
(pk 7 12 0xef0eb1116f56d0c68ba3421e6d69ea1113ac1d61488da96d0adae087a8444eb61c1d61d63d5bd1543bc75ada2e87790f0658cf25ceb0f43d432c970798b724c1de6592e2e98a0cf44443cd505531a79803d32d612dc4f9d65981da7998e1da2dc1da4793e75834cd51e61612dc4f9d6598521d61d63b4cb13309f8b093ed99d63b4f31a585)
(pk 6 10 0x1d6c7827ceb1da888b683cc659de0f533c759164782d4cf1d61e67798a10f8345acf309f2fe6cceb2cdb10e69aa1267984fcf30d9ac22fea796e27ceb0a43ac3ac2ce4f9da658174d6a8e36635a7a92616727ced3cc69)))
(pk 7 12 0x1f50e4b30521da2da764eb16d16d16d126b3912113174176499d6628888b707f84b89f15ec39e66a8584b716d174eb2cd852042d6b688f876b5a0aac29021961673b446caf0ed1d61d679b5ab69125e86956d0699ea1aa3b43d45b4cb6c48f61411f61c3eced26c44c9f1851535b5b12f41a6798c287a9853545e9120b6c225e86b56d11b0f523d85205f94fc079b16de87998f584225c10692f5df016cf32f4ed33c61))))))
(br 172
(br 72
(br 136
(pk 7 11 0xb30768a25cb4a7989f9d65e818a518bb9669f8ed08faa61a733d1b1b908f9cd6e4315e169c2cc21c3498a23e366ceb4ae8a7e18a34a2cc18a76972dc860cbba7ed481065c8c53b5e16acf3029d5f46c7443ee2f5d157d3f099899936d586e519102ce91e0af94e8d899b562ec2f6f48b90e8aeefa8bf85baeedb8d3860dd16755f4fcb33ad85)
(br 106
(br 206
(pk 7 10 0x9f9ee4d85ac11ab59365e8f30f30dc9e94fd6b3bd850f70228229564d9e61cd266d4ad62ee3d212e2e95f5fcb6b927c8b587915f0bb92e8f88a0fb4fcbd1330bd28c57cbf15f0f747ca73e43502d1d5057c5d5b5d1029c356942eb927c8bb8ea857d6d744236bbb927c8b581c44916b1749b01c4c3174f30b59a60b518438a3a2c65ad333bcbd09c89)
(pk 6 9 0x2da7c8e681a617634cf729d1f0474fb2e43dc2e4fb29c3d615b305c84d87d9727bada07b8724711b51f5b4f90f709f05392e0f2276389f27ba3e1721ee3e51f0f74ecfb614ab))
(br 176
(pk 7 13 0x5989a16622bd20b915f67457c2be9f88a8ca76758ce8232eaa3ec88eb46c6bc6ac2cc62b665ac9300b3695d36453f059a7e5fdab33a9d8bf819e5aa7e77a3e79b0a0ff4ec6ac5fd3b0b68bad09e616e0629669d82288f81a9663492e79a7e0b33ccdd3440598af82cd5f695b32e4b70b31f61663ec63024cb357d3f46ceb0c289b86782b89238a7e77877cafa7e0b31a436669892318698d10479123665c815cfb1253f25da53ccbd)
(pk 7 9 0x2d60ef2f5770448b3344ff0689fe1777448707211f0f93bd535b42043447c90e1f20f93448169485054dab3e42a66885e8a99a2348bb8bba6e7cba22a62ee7c8d284dda55dcbd724713cc3b4384490798c19d69f853ad6498734d09a91346a4713e41741c49f88a3446142acb585ad5f3ecf938434c1c4ab17f2cc439e68f85b82cc9f09baee9f9d604d0499669f9d6438bb2f51b))))
(br 60
(br 194
(br 240
(pk 6 10 0x6588f81cd0c4b74ec77a32b088f879a6607c9ee3891a2da5c85845fcb59832660af2d4c3134ef464d5067a3e04d8e27685997279857c7696a0bbb4a229721cd464b33ad11)
(pk 7 12 0x3bcd50ef5842326755f0cf1961e659833cef0d5b92d411d07791aceb726a961224013e4796675a221de6a86a075a2213462ba25a85951b04b9663a28c9aa448da18a02e424cb54fd613ccef04398a0b73151b1c5034a76595d10235d11c57a4c56756107f057cb96ccb333a889d61660fb2e49733a6a9020393cc2d623657bd21ee372077b728f8e2b591a6a846c16b23cef3548d0778f3744b5585f9))
(br 124
(pk 7 10 0x18a675e906296a5586299d3ac092ce8e29a958427e6287a53f674eb46c0b71c52d4c5584214584c504098a695c9674f302bcef5b404395ef496a3d25982beb6ba22681662eb420afada15f0d5a547dd12242bc5985dc1668dad65789a225c9674d5)
(pk 6 10 0x16d0816743cd1108d8fa997089121961c9675610356499feb085cb9a2fe1ee4388db4a11b5dc1a4428bb98a438bbb4b08b3a7996615607fac270a3602cc5b98a9d87349747d6111b2c2ce9e61cd1a5674f34453f)))
(br 48
(pk 7 12 0xbd4fc77ac246803e51f1968d91ac29aa7083ec34ada1aac28315613e48101e67d9127341da67834a79ac29f83bc7699e17275a861da7dada5e84689d9022c215642b9a7c83548d06a81c4d53848d1128c8ed615e104fc3cd6d5843cc6a87987985853f3ad1b03cd7727cd569427e9b85384946c2bebf847c2ee4f97a1ab4a6a9f2ce9121615b42ee44b3a0d5046c9f315c5674f9205c9)
(br 228
(pk 7 11 0x33a33a3e4b508d90216b0a6b687f4350b584faee1389a14e7c82be4b9195fc232bf97aeab3a6a87789fada1e627e7787794efe827eb5b3a688464bd03cd7b4fd1f0d1675d55848903bc6a99d2f48108f8bd5b41e65eac20d53bc43c8d9f213f1ee2682bd7746c45caf83b51b5dcbd7559d22449)
(pk 6 11 0x892c21f6215cd0ed0ef5842348c9aab697a04495e7d83ecb911ae69f21aa0e11de12e464b30599aa0d53dc3dd193e51f1c43b45981565e9aa7d972468374ab2045ac2f56122585)))))
(br 124
(br 176
(br 216
(br 91
(br 140
(pk 5 8 0x17a2bc33a23c59ad669811e249127d844818a5a8f2224e13dc214eb)
(br 244
(pk 7 10 0x4086eb5a16516363daf79418a7083ecaf3747f08fad60790eb204c55941662a8c579418a38639eaf9f6c781127b9c28f83c87105c8aa2259106aa9ed5acac2b6630a63c60d651730afb0ad986455f0b5bcad0aca5987587995e1d6b298ac38c586281e4eb57cbb16308d173306f385e85791ac2abe89859838abe089384495ad9d)
(pk 7 10 0x2d621c4d2045e81c2b5830a53abe75b662cac3b9e1c21766e8920f725c1ba40844d8f0b29bad68e25583c2b29ba0eb1c41267590262b662f63063cac7ac602046cd6560d8f79c594124891d108d18af2902d0abecec121b360c34ab2ad614f6ccc792e0b1976c7b5e36e3ca0189021e4bb25d8f79da9)))
(br 106
(br 64
(pk 5 6 0x18f3d218b0f32bde96142caf4879ada16623454c2bcf37a58561c15e5982cc4d0bf184890932d59d)
(br 73
(pk 7 11 0x5797205794e17e1855aca70a421e1f62cc21ef495eebad61e689862468e20bb6742c63cad9b16f4829c62de95ad19047d8b04d685e918b16b6859d18b19d08d7a5a114c14e05528c62cb57a56b464312242bc3ccb306a0b5b3a698b309b0d323208f2bc9b0f32cde9134b50316b59de5a87d8685ab3ccb322479)
(pk 6 8 0x1e967429d194ec2e4af93e08c89a5a80ee478793bc8930c1ec3187d81e44498633cef46467430d6504498618de903c88930d191756b)))
(pk 7 9 0x22419e4495e0ab0469f65785d5ac3143ec8d0fb0cf0f71f6249664492670827cbd14f0478b298ac799e1872e689aa6499d623e1a630e4595e16a2cc8f818a4f9de57b6614f5b433d1306288d071135e96b4930c2b0e13b3ec8f842c6e95ec58ef7a4165785cb069872d1f61cef7e415e858b37a4635acf3)))
(br 60
(br 252
(pk 7 10 0xcf1560599ee5a8698cf234930b3067ae6499d605a95e4682485788a07a18ac388f9560b318a1a8d24692630a314813cc26c0c42144106a43cb30d30e29268c82cab692611923c4d26c09a799665a9aa0d2aca2ca4781346a9ee3cd1f18f3d26296a18a47c75885234b7)
(br 240
(pk 7 9 0xb71aa0c7b5e46847c8d61463cd9b3a13b24c2d4d506aa3e5b8234f31a41c569d85675d17a435e6a83558f18f396c1846ad6ce84096b04b89a2f6ce96e3bc16a1c44d15f1875ad9d3551f1cd1b32d61c59d0c316e3ccc5595a9)
(pk 7 11 0x1758f01de46b3ac79aa18302e88d7958f674b706896a31463c214870c514eb29d617618a408d59cd10ab28ce811e2eb3a11e6296a0b567485384b708139a05984785e1ab3a46824c8d0b308f9a25b8ba629e634261c2fee89c27340c347cef5b419e598c387985986a5791a1de8781261349b16b2ccaf2d59d355e9)))
(br 48
(pk 7 10 0x5bbaabd91a09a1ba2490239a185089862a7e5bbaa468e210a1aa1a5d1205e90fb15e15324c11e314cf63ceb0fb17213f24c58c53867946b5b1605fc8f24d3b0cebd2b595e6a86e846826902fc85fc930469261ba40bf2318558ce9260af42c24ad6f49e61121121f64283ec8d02a88d3ec892bcdd0b90afb3a7d8628891871e967485594eb2dde1)
(pk 6 9 0xaf03be234893ecaf2dc0af6cc469ba02b96e30a4982d6c29265c91a16a40bf22d673439a5ed3b18547dd17a4f3))))
(br 106
(br 182
(pk 6 9 0x22e5ac9b68429d5318f33a2a6b591e0ab54c2a6b58b585faa68d9268f8d08e68b1b86c786755305198b0812bd9d1f6b1ad6778a585981567d9229f81c346cb36748168423c4ecb90c895ed281251b0b52bcb35acf3)
(pk 7 12 0x6857f6c45ac205917e42ccb583c86441e6afafebbb66d8b5209316c0b642956e681e60c316e4d8a71c4910f32245d08107126c1362d9f611259879879b62af89ace808d2bd5f674322d99262a60fb23ec7863d1f079a3e48a9eb282ccb719d23e79abe8d83ed6508cb1eaf86cc7daca39e15e4088cb1eafb62bf853824d8b15e9b84883c85e9229b8cdb1e55808f234389a622cbd23e0e26e48fa66a983ed19067467439234af3cd5f5ad85))
(br 141
(br 178
(pk 6 9 0xd99bb0c39026e82da5982dc81315e9044966d99d618a024966698c29227087d89108f96e0ab0da4b98a409ba3881a648814e6992238838609124b70910b33ac8108518f124362c787b8cf204dd58d9d)
(pk 7 11 0x29d1f5ad4f0b59060ab204c554c2bc29c3ad195cc2451f57c54c0e2c5831eafa267597a0f32442be4496e12216e24cf73851f175b105d9265ac176b998a1d61d60eb7843ac16a6995ed891af48d98810eb29da957d9d057cb70d090e2be2de57da1079bd2b5b16b985b83dde75ad1f0b5afe2be3acbd0b747c5d6c423431e43aa609134a79844ca73ad5f6756d))
(pk 7 11 0x3c91a11ab68a989babe16e16e698a99deb58598b78a9ad6c3853d6f2be38a1028fad6fa8e215f2041668faa61a62be5ad872e42beb7840aa638ada1662da48857da90ab7348503c8710924784297205bb7655ad6b781e4b70f75ad37595b116516d54d9d))))
(br 140
(br 194
(br 176
(br 252
(pk 6 9 0x5a9aa778349c208d0e28f8eb0ef1d66583c81b447ccf5acef354930b91227f862848a7613f4edd507911a27e27e228f49c2488622f4b7)
(br 276
(pk 7 11 0xd55acef2341de468921889da0d3ca09db170681de46c1af281de5791af48620b59aa7797ad89120c782bc315acd53bc1ad7840ba47bd218829d5f32c734e886b48d0afb1618357cb3115e1444eb1e43ac4fc2e82cd3f114b7059857d9f31618853834eaf96622ba22de73444c36669d5f2cc457a4eb44491)
(pk 7 12 0x778eb234075abeceb8a5a8384b7031ece82e88d2cd5f3ad1117a4881967582dceb16b3bd9d22402cc353ad111a405c966889d6228bd24419615f0ba5aa227582d4d53bc196778658af85399e888598af93b60cb73ac451e5e10759262440659d6af85bb561d6468f20eb2dc9167432c6903bc7d91a32d8f1ab1129d88f8cb1a431e1d6afa262be2beeb88d9d771c24444bca1c72bc8d5ad9d0c416b354ef2f5b1)))
(pk 7 12 0x3fc3fd1f3b5b11aa8d81c25984fe0d3556b00a7245a94dced062cb927c3625c9661223fc17e23c9f0d992259b4e9f9d688803691e3ca220a71c42448f2f4ed05992212e0492459d3b409222411ace922599c27f89f875412648b3a599c27d8c185ba2614e2cc71089ae604f8f2e8b3a059baece8e26581265986c427c44ca7745e92d460c23c27cb36c4b91e42fc5386d029c9f44c8f0468675b329c9f2cc91444eb46d5f))
(pk 7 11 0xcea363627d9da1b108d5ac63c58d6b224d53bc2cc1baaf8a5817ae8a969f8489bacea361ba889a21a11a13fdb11113263ca2360b31a475a22e892211b3fc11246cff3742d702b26d8c521220889226ebaae484fcef2f561))
(br 212
(br 216
(br 194
(pk 7 12 0xb30cb15f25c2beb98afaca2a602cd6529c930912f55f44ceb46c16b54c3168dabeb98af8c511b2cc2447797ab29e616b24c5acef0b316b1eeb282bcb361c8107d8912ac25c59b0e5e9aa0c53b42cc44d8b3ac33c6cc24c7d46457f61cb3014e59a36d9859827c8f166d9b0e489d608f3ac0eb23c45023c972448146ced57d11)
(pk 6 7 0x3547596d057a862ee1835bc3c6ddaeeb2adade870489089194e68f2ac216e1a45ad870a1c0a768768a5aee1433bc5acd5595bd5b4bd))
(pk 7 11 0xed111024c97354fb0d52244297a00b724d5f6acf34fc0694fc2cd6d3cc853445ac2d6499e62da1660b595e59b0ec290206844d16505a8ae8fa7e799a2b08f22da0ab5b4bd07d9261e616b3dc7991e1567d97ac280a62292e33c61434a5e965033c9faeeafb0a799da2867d42f56d1a731602edb3234b30c190230e46cb35fd5f614eb4443140897542da59aca1662ad1f3ccd107581d65b912d289a34a1a13bc875b4bd58491))
(pk 7 11 0x489b11a2e68355a113f1560f34fc1e69f9560bba96798eb4449117711114f5ada10d09aab2b625e8889a2b682a675a360520aa4485989dada488b287591a126366469661652ccc514f2a6408f2798489af08107717a48ad61567d87d89f9875acef0a996604fb0e599122d60a9966c39023c84b82048f61c55922799aa05d8b34cc61c6ccb362ceb44585)))))))))
(br 90
(br 180
(br 99
(br 142
(pk 7 11 0xbab4a0ef2365eb3a11f0d51a55dd9d2f48111b0bd1750927a9e60b58f32c62f9de05f98362d3f0ab58ce73542da6a86b5635842c273a3e1961e6584e70b313f13f2cce73541e6c5875a361ce858354659ceb197ace9022c846c3d4f36743848d8738315ed3d4f36b40fa2da599aa47c7aaba3c85840d339db33d4f30e732cb9)
(br 94
(br 116
(pk 7 9 0x3ac1d64b89b5dd596741b51e62f8da92eac92a1de05bb6a738fe1ce2c2675a55747d0f31d61e628e758738999d64d8d61772b20f6b19362b83d8eb034ad7ab24d8d61e815cf30f30f315c7b2543cc30c634ce9e63d87d1fc71)
(pk 7 10 0x1561d6ce82fc6b2da1363ac6d46a9dece8e207b674778fa1113bc7392a0559967385f9d61aa32c675a93bc8106a9de14e23624c4fca7674eb11b07f073a7e0831ac10611e35b3a679a64a9e6069833a9f8aeb19367382ac5f3bcd524459))
(br 174
(br 54
(pk 7 10 0x354254f3047ace1d23983ccd51d21c21aa738739d2b5a663d8354888f26987ac1aa3a58b6a454c37ec5b2ec2ad6de8738598ab384b6833c739ea8883d459088ab21b37b4f51e4f316b2c20e721ddf070ac24a84f86a57f39c88b6674a7e15e1652da599aa31a444d107906a8f2b29c22e6159615f511f1e64a84a824da932e59876471445b33a51b)
(br 62
(pk 7 12 0x13f07f972d28738366d499d124b30e773c69839d6d0aca8e62d9d4fcd513f0b762c1a6bf8b99d2d6834d7f1733541a6438738f674b520599cec582cc74b52578578498ef1a51732cce71d2c5b7a3169fb3ab5851ce79ce3161ce59873b9e698758e71aa31674a7eb0810ad48498b36759706a8b96c4166d8b520354932cc7967565049843b2e5cc62cb999d0c325d1f3fce90595a567432dc93ad1b)
(br 159
(pk 7 10 0x599e6688e906359d5b467cd18b5871d6b70c36288a36d98d183a59b46c39cb2b86ceb0aaf873839d610930e75859d3cc2545659d3a432e43879aca47d1b3146a417274bea1aa444ab1730598e9615111ead98b587f91b65c2eeb68738e96a58d6758b)
(pk 7 12 0x99af62e6a985984a8b324c3bc599ce3d58b0b998b675110708ab3fc1eac59ce0f562c33e14e32e739fec5b3a11f0711027fb3ac2966b582e4f516f16f32c38473ad60cb39c6a837956bf832d9d07097e5bd6b6f4b334c12e748f30eb1c223e316889d21851267481fe25d113a4f379c87025c3c8bb6746186747924cff1c2061b86c69d61973fcb28564e9444f32cd1b))))
(br 182
(br 54
(pk 6 7 0x46c930499e61962fe739aae48174cb0dc8ea798658bf9ce6a9562c87785dd9339c8d8b985d5c117f2ace735479)
(pk 7 11 0xe70e72dd610cb0e71c59d0e702c62996e738e20b339cd520404bb3abf9aa0b332c32c5580b24999ed2865867956126439630b1b2659ae66a9ce6881d659d9f5d446c39c3cd0b1659d05984fce71659d3543ccba82cd730738f21666ab721e67a956c288d8b98f57d43cc2dc799ce1776d4f56743cc2dc799ce3d45f00ff1e57564c26d7f023926659ce2ea674ac82e4cea7e46d7f3ccb33445d))
(pk 0 0 0x0)))))
(br 105
(br 85
(br 35
(br 68
(pk 7 11 0x889ea11b354444f50d507a9e61de136739aaa384ec7045d4a1aa6739aaacada3687383bce735439c444f505ad8b3bcd55747d06954302fa86388b78b7b160be3891e7791b03786d23c28e479ce2860b591e31a1cef3a86da8ae16b1f42d6478b5a862bb165d4ef3541ac204490c5862c493d4ef1bc26c2ee2b86f24462cb39ea4783d54b11159caf3ccbd)
(pk 6 12 0x1c216f17c0ae739665e87987388e82c2ce97a39c5651f694f317c1aa738f52cc0ef3549133c590f311b1e64088d82bd8f3547d08d9611f411e2da2484a90a79837811e63c571649b354912f4f9))
(br 185
(br 124
(pk 6 8 0x584c51593cc6a88d9610b0b1e057afec7b2e6a8fa11b18f584564565973556d18b079b3ece85b8f35842c6c58b33558d2341e62485d5b50b311ace90a07bb3a1f58f3541263e81bc7d0be5b824aea0fa12561344bd)
(br 68
(pk 7 10 0x65831e47d8b1f4b708707d2ea658ce8468fa889de14321c2e48d3cc336326ac8bab1eb685987b8ef235852ba6a87981deb5a864455d04441c43c9e6c5b3a469ea02fa3e136579e616e16e3cc6f3dc16e8f83595e1961ee5b83e7386a8a1ada1e68f82dea19aa2861c4f309332c5f0d502f8e21266aa8632d3b3bcbd)
(pk 6 10 0x16b3bc35447cb739c01659d244d1172f39e618f5b43548d8f31e46d0ae9ea1c23d4a708d8f262863cd52e4cf0e11ee15d1e46585c85fd6d17f6144cd5d1e4d539cb3)))
(br 245
(br 121
(pk 7 11 0xb22364747911123e2f861d430d523eac82e4d11113d48d02a68f8927782f96e08f8e2b095e04d244066778921110cc6d0570af1b45b08116e2f86ec911ea3791e5e9120f523426c05b1ea378ae4781b48f16124cd12f4f9)
(pk 7 11 0xa73e46782d85d56d63c0dabf97559409b2f48905e9227cb3a47816ccb1222ea574b959c42c31e7baa67a8678f92860f914e7b9aa46ce11532b210e33d6b0674d11e4574234d103e8ee0be38815c912ea16f15c0822d90e5791e5e912888ae9612ea6587c8ae97507cb86bf8b183eb860933e4af0448f92f57523ace91e2fe0bd5ad8d1f215d1f46d15e31a0f92f59d5d543354ef))
(br 115
(pk 7 9 0x31a035077aee438b3224bd0c9aea32e23ebba8628619650d175b55317f31e1120bd2258f02ea3e9aa44966a38628bd16b4758d5842da4483bc892f40d491259ad6ae81eab597a17a7c9e608f97a4483e83897a6896e4458b)
(br 225
(pk 7 9 0x32cef5856d06b59f57463d6d0f30e147432c2247c90a3ccd56757f079aba2c2c78ae86ccb5afe63d9d5944444455d0a79e6584f96558b0448916740cb5858f16f0b923ab1ad6778366acb2e7989d82bcf96742e4953858d)
(pk 7 12 0x3aa1665e8654f30910d533cef1c5068b16ba9ea2c87986a99e1c23d4b32e418f1f56703896d2340be0911245723c578c5a165e9e62da18d50c354ae96d62c8d031aa1835b16da8e213b31a6a8cb21cbd3bc352c588d1111110ef05723cf362cbd3d48913b13b1eab683d459aea354584d12f4f9))))))
(br 74
(br 141
(pk 6 9 0x2bac599e19d215650b30c79262ccb9059b1a7ca2e05fd9d51caf093063c9363457d5d2bd173a428e4691d02dc6b224122689f25e84985e8ac95e23a43bceb98d882f5b5675650bd0b76ec18b234b9185565a547cf3)
(br 176
(pk 7 10 0x574b918d32a2e4ef048b1a09a33c7c8e723cb71471c21731de4991f634224225950fa1667089d8e10e72cc8f0e70e72ccb9574e90ce8112d68e2ca97a32a0c515e2d8872e43e4bd63428ebb8b7ace12217a408b933d5d0b7474f3)
(pk 7 9 0x474853cc166ae9d20ef5741ea3c86785f204474853cc65cd6877aba0896f48e85caba79b620b963c6151f0798b32e55d3a56f070b3a1021ee3bcb90816755d15d0f510a3e5c515d0ae8ef5cd6b6c428e7783bcbd2241c43c8469f247833c3e50b244474872059d3cc23ec6844857ce72e55d3a553)))
(br 41
(br 206
(br 141
(pk 5 6 0xa383e54727ce903e4a733ceb11123e34433c7493e03a5472bc8d3e4f3)
(br 106
(pk 6 8 0x911642cd1d0659de03a9664f9ce3e8998c5ae6c283c85958b1f465cbb84489f9d2c58cb9337adbb0b5a665845fcc58fad2aba31e15e3e857d3b1470bfa8e27cef0913ccaf234f9)
(pk 7 10 0xc50539e627e474e75ac3167983ccd14451f0870e927c326d285b8ef06db30e75ac1d6ae85791a79a8e0d15dc3458f0d16d4694385b302dce123af4ad60a738a5b8b69b37a58f63416d1c24685b8fad28ae8778f32bc8751c8f027dcb3cc3cc790f30fa17c1e43e9660fa449a21ce2764687d3e481)))
(br 217
(pk 7 10 0x18b0778f92ed610888cb584c50888dc9f2539bd04fa362e4c511b22218ab08b093e0eb6a0af3a430c79829cb9584c50384a7584832e6c28266d2b0a1e615e122738634e7444d562c3cc3ccaf0a39d24fa360b31a561439c32cb33156b0b3195445475855d1c10d562c3cd1b06a9ce0e72ccc55851d)
(br 195
(pk 7 11 0x4ec5fcc2ad65944758f08895e5b5b514f09da86b691d088b462fed4abab787989f46c2dc23a7795e1a95acaea22b086d5630d4ad6b082bdd72ee11f5858f1430f335418f3e5cb585475b42c275a3a1aa584888d68cbb52b5abab985848d88d868ccdb1e6aa8eb686a85ada95845ac3a51b2c2628798354e15ad8b57446c6a8eb47447)
(pk 7 11 0x11b0599a2b085fce7077a767c9aa1a20739a2598b20813cc8d8c79aa7c8ba1b13cc345610c9ab21ee5d58f0c7a767c9aa36ada2223a45b45ac88b165fded1b12224088f91146c2e60e72257f6a44ec5985657f0ef0d29cb5fce71f5f15b4d508896b62c1223847918ac6ac2ae82dc598738eb2045902dd8f5840e75b4d518d5855d1e51d))))
(br 195
(br 8
(br 124
(pk 6 9 0xd56a415ea39c23d43145843859d2bc5ac1666a824d8508f184e9385b905ad632c2ce93b0b5aa63bab0ae6d4b1a0b095ece8f5023cd563c3d45d11c059ac2a3aee2363721e96359d5858f5cd6d)
(pk 7 12 0x2de79b520748f51e55d0748f51e45927c5848d87983d4f323c8d8f21e65c9a21ce11f23c2c8b93cc810f51763bc3545b9ce2f87987a823d6f3cc8d84d9aa3c83cda909d9bb6a55d3a46d11105b8c58ba4784443cc5923c791c2147574e927c11e799027581472bc8d3a426ce711b0889ea3c846c8d3a49f0b90b957457430aae972708ae8c7ada1430ac5fcbb27ce7354b3))
(br 35
(pk 7 10 0x46c59cd50d551c3540cb35561236c78ba0b35843541c2598f2c584098a16f0f362d6b0e146c15e4784f966b089a2d6584354891b55d1532362d6ae85bcf31aa13e758b28e8428478d50eb46c910478ae1de3ac932040873168d8479aa489f206191e778779aa46c3d4f3224bd)
(br 185
(pk 7 11 0x658658888cb2ccb1ac22220e744479aa636638aae82dc8d0a3b3a5eb2a18a8e82fc77a8e18f24cb71e6b6ac240810b3e56b2ba7485ad5d23a799720bb9deb18c68c9ada05e9ce599671deceb1e6a85c84f98a22e27cb309f63d1b)
(br 95
(pk 6 8 0x444196b09113ac1115bceb23c2d62d6ae9d25c88b82deb59de2ce7bb762c231a1de11a7cb3ab5ac66a83a4cb0e15943843848714727cb309f6ed1b)
(pk 7 11 0xb5abac296d16b28e1f2b1b3a3762d6b1b6a15d5ac575115bc24c1113a45f05c9d2499de2664f85acef13ed9877a2ea9853cb711f0a390e7593e8d8ca8755a91636558d11d15e15e0af4fc8f19f2cd476745b419677b3a1a95b56f03e4ef314315d31853a44746dc65ad654d9d6358f0f347d61)))))
(br 141
(pk 6 9 0x479f223e03c8f918c8d2bcb30cb09f09f1345f06149f51c1473e4af45c8d3a447c65cd28cb8be33d5d0579028e87c87c88926cbd3cc0b74fdbf0f918a678b9819ec597eafaca15d1533665993e33664cbf51ceb)
(br 106
(br 94
(pk 6 9 0x16609b1760f72fc3cc9b17c2d62d67b97e679222c83587b97e13611e316b59de04726cf3164f90f71732ea62cef1611751e6a38ca9c35649b03162cad67785acef16b39c1ce168d61de28e63ce723c9b24489)
(pk 7 10 0x91164244f919717e1173a457ce72cd5d0bf1668e81171e4b31133a42fcf7133081122c59dec28748f71330d4ad62fd8b3bc1de578779121e92ca4cd8b2fda51170b58f270966ae85785fa2e01a96670ac22761de578678f7062c59244ef6356b3e48d))
(br 169
(pk 6 9 0x499de08d3a47993e1b7584225cf039cf93cc0e927cb35745d23a07c9c23ac564ef3a413e75a224691e07591a8887c91d3cc81)
(pk 7 11 0x2dc798bb85e9e6578468bd04397a6580b2d297a79a8e0f367cd491d0f30cf2fd5f16b0b7196f08b691d11af486595f23ae2b1ec6864d7702f58b57c2225e8b35ddc90738bb0bd22267b3e17623a385c50eb2fd5f0d117a15f5b48e8b223ae287c8eb16d23a7791ac7b1a0bd39c2ee5e9e615d3a47990e2ee346c79dea391e05e9ce6a53f0bb57c2dc5dcf30444712f4891668f8bb973079b465ad8519f0f347d9351c73))))))))
(br 117
(br 195
(pk 7 10 0x358475b363d6117f08123ad79e60b324c748236c691a7c85951b13b3a55d38406724cff07d07d30a093174815b4790c6ac2077b72b686cda95745d2e40b96148d16f1660fa0b3234b93155d3a42dc39d533d42363e83bdb315f23ab091b2240a388eb66b091b6ec17d8f164812f4cb)
(br 206
(br 30
(pk 6 9 0x23616e3e43e4e13143d451cf30c53fc0fa42838849a7e5e8c546ccf04109328e1de1de31e3bc8154c8d97a44846d5d3a4cb)
(br 19
(pk 7 9 0x33cf30cf3dc32c3e865a3aba811e6797557c3143dccb0b6aea47b1e1ce32c1e66787b99640a8eb087984b9021e63c8e10cb3a4ff0c504697e3156505e8b228e749960f251c51da518f062b1ea9866d132a6af85f8c551c610c59a516462c62c492356533d1b)
(pk 6 10 0xf950c07924cff46c1f25cd6108f13f36ab09e67398a0e754c8d8ef0930b691a08724c469023c8a39d27f9960408f2628b09f20658933147d06598aa980811e4cb314ff0409968da8e18a0c51f414e3c8812351b594cf)))
(pk 7 9 0xba408679f2b68b088147450c18aa1862ac27b8bf96f2228daba074a762e646c930c697358436ab09e67398a23a46c7788e80ee5cb1a1752043c98a499fe6588d874874aba0f95842445c9e67398a2a650c4744743bd532f5750bd1fe17ab09ee0b723c24cff46ccb0f5b3)))
(br 123
(br 106
(br 206
(br 142
(pk 6 8 0x498fa658f61960a31a332c590d1996bb8fa44826c2fd535dc17e035ac63d936488b205b9363180fa67a36498658f316126d7702d82d9360fa5391e13b58c54c933bcab224bd)
(br 153
(pk 6 9 0x1770cb50c0bf2f5630cb0658faac82fcbd244590579963c8f62c63fc1f4e704091a04d90e2a6499de3e9960a396b1f4cb0cb70c0d6479565e9122c6079b864695e0fa0592ac912f4f9)
(br 186
(pk 7 12 0x1ce1f518f164913e4051996bb91208f0a5926679962c8fa12228638824c28c24ccf3447d05f8f60bf24ccf046ccf0f649977156b69222c85dc58d1b0b193655ada7c8738c794724c16e4d8f35dc29c2dc49879aee0fa5391e3bcab224bd)
(pk 6 11 0x11e0b18be5d83c88728cd1058c591ec1f42343e8b2063c492f4590fa2fe58db5244f90b70930f304523cbd2ac8926c07d2f49b1960812341f4063126298fa6899e3c823c0a31e48f0d48d1610915947d3e4af))))
(br 85
(pk 7 9 0x2ea594126b6b1e0c791236ab5b7a0fa2bcc7ade2385c96f18d15d61470d7f5942eab6b1ef584696f2c231ada82442b2bf91ac683069dac2aeb0a1735d417f694bd47446cb0aba3eb5e05b224708499222762eac797216e0da16cbd32d67)
(pk 7 10 0xe70655a90e76955d0d10794ec64ccf9635cd6d50c15e358a702047c972579e627611e4985751d2e417a31eb98c65397603cc672040ee40b1a5c99636a0cb996578b28b0acec2aba19732c5d5c1474536cc2ca2d85197e2c250c276518fa2ba0a395e79acac2b5e23a13b6a4dab1a306b6ac616d5d431ac282f4baa3a3eb5e1955856763d87)))
(br 112
(pk 7 9 0x2ac9515d3440459466295e678f90aeac203459d1e58d0ff05c92ad881c4cf2a6ce838ac6b3a2e561574a350c33a2485991a3144741f2b096e5949307c98a0598f93159d6351f02691a16b1ecbf0b334417eae8688674c56d4791c460c6286cd8d2cc2eea3b3a0750f26299d475612bd1b)
(br 115
(pk 7 10 0xfa7cae62998ab088f812a8f966628248ae90e2e4cf010248947254bd16d08b574172b6aea688b691d0b90e2da98ab09e61435b40972e4c56c43cc0fa4098ace83265e8c79ea2e63e9122da5caea1360b923cb318d18aa1820449972ba9fe0fa03e96e5eada2da5c808a8f87108f10eb6851d6d1f489474204b982e48104d8b917479634c5584cb)
(pk 7 11 0x4985e9021531c4b58cdaea18a2e56132c33c3d42f47a99ea9857857972b085d4891611615d4cf32c1e41e55316d3fc24407fafe59ae6b6aea35a1664ec5d4cb6e41728f8254b97555d16d12a0b234aba9225eac21221770b24887c90e4785986591f21d530ba96611a47c5e9228d8166bf8126598ba3caba2da0912cc388f22248d3fd9d3ccd1))))
(br 121
(br 104
(pk 7 9 0x8d4441fcbd017ad4ac22a86751f15d2f49125444424c1ac916741113147f09311a10a2f447c5e8e248b3af381123897a15d47cb9254cf1531970912359d0ff5b427c7f867ad649856479136888b099d19d57457c2e46fc6a5c367462ababfa3e15927c16427dbf0cf62c912f4b3)
(pk 6 10 0x6cc6a4da827c5c85c95eae84497ac29660af2f42ad851b32de0b59265cb1a32e32ebbada15e2f4b6b6a59ae60af26c5cc498bd0591aca70ba91d5cc21c33d6b09f11a2256524c33c4d97a0e211a474792bcb3674d5))
(pk 7 11 0xc68c6b3ac58ce84ab16b28314f90598d11e4314f96742d6c59735749318d0b0b4aae82c854c5961465c5848b574b305cb1a35222261d851a30e20fad28635592cd9d574d5074b0a1b5049842a3e678f2688748b96158d0635c333c65c1b332ad4b1a33a19d65c752bcb35cc3cace837e24b3a0fa6a8c51e4354b95955d384ff))))))
(br 174
(br 172
(br 72
(br 117
(pk 7 9 0x72d753fc5d4b9aa617531427ece85c8c55d4cf0a717a1da629a679854d9d0a9b3a172047ba2baaa6c29da888444a1888972314ed0448428b2538c56742de2148885997add84c89f92644413e5997ae89a6062a265959d3851b)
(br 159
(pk 7 10 0x7784987d39c0f0b4ec29de33a614e744410a2f42e5113b4688578d13540c521c17cb369c6cc6758d177024b66bfb569b9ce798b78c29da3a210e5c8baade798c8844b0a16f64459c6951f5b447cb3b0a5587787790e1123cdc3674d534c18a2be3159d44c165222bbba2698e117518a17216f66dd134c3228f9a21d567433a615d547cd53cd1b)
(br 187
(br 141
(pk 5 7 0x2222224a8bd44ccf0e4b3a70847cd10c6b3a598ce98516e1aa675a933cf3)
(pk 7 11 0x22423eba8af2ac5ac19d5d51f021eba91e5597a449a67781752ad1f5b434c19734dc117547cab6140cb97a6991213734a5ebb235634c2242eaeae88699d91631a609b34cbd225c9674e708f02a68791e449a617561405eaea449a6ce9aa30a044b923eb3a7382e46196f33c18554c8934ced44419d6a4e7041b3a30aea8795d42de6795e1725bc23ef0aa62ded284784448f3b5d134cf3))
(pk 7 9 0x1670850e2b9b560c192acea2218a11172418a79bb2ceaea05d59d355430ed4450f060d7367447c4445ea26768c88d58ceb06ec8d53cd1b1110e7029d1f46cf3354222738ce9c2598ba8768124ed5d51b05d4af97ace9aa0ef2f42e47047055f46ced031cef2f42545c82e5c146ced7851133d85))))
(br 60
(br 159
(pk 7 12 0xb68b2876a364441de468469566ab0a1da05d3141fe62bd27986883158d30676a361755b43dc8d3559d0b589baee60c38679860daf0d31e6e196ebfb3a09a46c47c88837e59dd121d9d3b45d43dc8d3558576423669839d113441ceba9aae08c682ccd56140ab2ccd5764444c686ab0af4bf21a609b1a64c97531430a31433d1f3b470a360b91a617263b0a8880e76956d0ef1ee1115d45d614ab355e1)
(br 103
(br 194
(pk 6 7 0x1da8d8ce9aa11b17276a2222243c2685c9daba82cc1b56b3543b5757e43543851b1751c226846d1f045a362e5113b5e1)
(pk 7 10 0xd2b0611160c3bd957645d446cb3b06655c101aab2af6a1b5223632aba8e18798d52cd8306a8f32cdd117510f2e6c1b92ce850caf0cdaca0ed5b5a51c16557b16d143654ceb060ed5b43541de2dc879aae48c19daceaeade87056711b17547d6d1650e29961566ab2ed4835247d1b5b58d0d39a50ba892cbbb21ce1e657846d37635d105d4a30af0e75d4ab3540a223668ba22685d5d13b5c967577))
(pk 7 12 0x5d430aa9a22698ba854c5ba22739a22ea2da266ce9ee19d05d4871f421d9d28c5311f05b5c95d59d2acef3541116742fe32d9d6a41671f59d354f30ab16d0de892ce81259d5fcd50124d567511016d7247d3559d43c18a5587856d07d6743c2b683eb3abf9aa0d62a67b9e6d49ce1a96740359cee4b3a6a9c208f84ec8f2accb39c47c24cc704995e18e558da33a2ea13334c572ac136558da739aa0d4afe738578f746ce1614b3)))
(br 228
(br 117
(pk 6 7 0xbd675112242cc810634993142764cada2a617f4dcf70810b217a44a36ce8c20bd5b42361e8659da2fe46ce167449)
(br 187
(pk 7 11 0x1c25d45905e8ed444890e72045b45d59d16d070b7ace91e18d0e783423612e5ea3e55ada1835d426665816e4b88a1f4bd3dd9d224d50cb865d750779126aa3eb6846d6d63439c354990810ba9aa3845933c1a6658e711104dd7539dd13b425c3dc779561a616e0be5e9ee04dd9743d753bc7d354896746118d3521aa1da197714c6837a7b97a559aa8fada15339c46c659da12e06a4c8890893bc2042c677823e4d8c65e9127b9aa16646ce167449)
(pk 6 9 0x32e352c68ba88d81da8d86aba21e6354b37557360d9d16d33a2dabd85b5831736540ed5d583674b706a95e1a2ba83447690f5d59d0c45d4d485d4bd5b460c65c3b4b703e9aa3b50f5d59d125bd)))
(br 48
(pk 7 12 0x322614d51750cb1246280b27bb0a6a9021910d55b45b4c54fc7584a8e105f8ef614d5124990d2860c956444919104ec6d34c43c8d92ec29aa748c69111a732e655d90b3b062eacb8ba93f3ca315957043ac1975dc60d3f69575010e3bc896951f3556d1370e146c1c28db4a0ba9de6a81a6ba9121ce112779aa8f85d4cb315a71111d24a870a3208da3e44834c8da3e8885e86391b694448b93a4ed615e1)
(pk 7 11 0xe1654c6bca0990ed3a489074b2a3e8654cf0e73a4956a446432e738d28d2b2ebb846da54fcd50c1a3e76ada1d20710893bc09990e44a3e7b9aa0599aab29c255870a3208d9961de234679728888d8cb47c32c5ac1dda508f1114fc7131ce93b585)))))
(br 140
(br 117
(br 112
(pk 5 7 0xb71436743141f433c244c731459a364987f88503082cc492459d46d65)
(br 101
(pk 6 8 0x392184810d2b0a184a19720f308133cb9177088aee1de33dc96ad530204f333c11e439da0409e650c8f2dd6f3d41846a4438b08c240846cb7264c5)
(pk 7 12 0x444444316b79ea5b88d96f1ea16f6140c26cc9f3d51154c23623c5392211e62827c59dab23c1ab0934cc8f31d7f023c9f10276853832ad8b1611637a5bb9247a22b79ea79818a44dab5d41251b081122b0812575594112c2860c27c7500c61188a1022d91e48b0a5ca221021025b823cc710204084891ed5b3a08117248aea769e608b6c4408df823d6762c910408910da4782dc8f69cc70bb81b1615d11149123c244b919108f724815bd113d4cf)))
(br 103
(br 105
(pk 7 10 0x768af05cb627a83d4244b92deb38b70d45ac7091f0892f41e4488810af3842243cc912f4355842c25b876a361772364884797a1776dc2eea986f5c962c8f1d118ed89ea798e204792277818b7458523c7443a244b0a539da047aee2eeb5ace2de19b2cac591677851cbb848ace1c424416e30b92b791e2e4f33d511)
(br 123
(pk 6 8 0x17ae4b3a07d2ca24840996ba866c933bc2bc1ea0b32bc674f53fca350c17b50c2ccb084396e16b2cc715ccaf46ce1)
(br 141
(pk 7 10 0x1c432d6d09318a48823d112e412434e57c2e5a55d428cc28e28f8ce881172659fe1162d63fcb30b35cc166c2abe35eb085c8a319d1615bc712bce116d04aa22488c50c28d78afa3edfa225c86f5750912f40fa244712ea8f85c8c884085d4496f5c91f511344f3)
(pk 7 11 0x12630c8f05c8c323ced4444446c468ace2c201ec5529ced3d416e0c29ead8ace76a2207d6ac0d8b56498f5125675d4790b318323c5e85985c8d63449302cc590b91ac935d46c417a47922012cf5674ed1e43367aaeac283b47900e20d4f53b4796743443d48101f5c9306498409ea3caeade9162bcf3))))
(pk 7 13 0x7991b16b16b4446740995ccff24c51c2fcff0b5b623695e70966236047d1b244196ce8ce88fa3631cb772446c2222361d59d6fdc9042b8a11a2364883cb7aceb52599e668833aa38688628ea7f95e7082de55ad64447081de888b73d446c2ea55847a22779da449a6bb83dc1325981976c5d52ccc746ce102fea39ea1721bf62d6f0610b791644a8e77a2204458d29c445473b51b34d3f)))
(br 116
(br 117
(pk 7 10 0x34afc9721476749d861c448fa30a5c996d48a38b92c211b6442765cac207d6442e6caac2c3bf23085c849ae60c74445d823d5f1533bc936ac17b644c2a22a38888a39961c21d9184b92643d18b13b11b184e10bd093099445ab7641c446c264d358446c31c236af912d5892d4b3ad88628168268bd132225ed6744ec2f4c76a43141a6b0a767081a687b8213b674e10bd0c5385610b99261376745e98e16e23617a4490e11b2f47132c491f5c9)
(br 159
(br 105
(pk 7 10 0xce8709aa1ce5c961016e889aac88738b5b227089d85f2e5f90e119d0e7384d507d028d87444872e431a6b4cebd2b08c289dade0b92c22c2239ce1da8fb1a172585f96a47908d13e322674d50674c709946ded0254b7225610368f216e448fad489d84c8b092a739c21ce0e72545f2e5b1)
(pk 7 10 0x7d2e5110b93cc25425431a4a90a1e60b3674571c5a907d0e13543ccb3972584644708798ed2e5f918433a1f5e90e119d185384d504d90e1da4f972e088f8c685c87d3cc7a4b339cfcb523c8c88136b5b16ce82f4f31320e71dace8f20f30da3c8fad4812a599fe18a2640f24a966739c204f83f93288b0a41a222c2851c249ced492a0799ce4389f1f4111614953b4b96c4c7))
(br 187
(br 89
(pk 7 11 0x17a09931ce70639e60494cce75ac4ec2e6c38bf844b3a1ce32e2259d3fde16a40f2b0844854c8951c11b356469feecb3ad885e81e4c739c2341325d84d39cff1559513b04c98e7f84c84a99d1e44ccd339ce11a50956a418a2e62693210a1ce34c4d0850e71a6269324a84687392a24b620c5c1ac28615112346940b9b8a28b1ae09d91d96a44d1e4b9)
(pk 7 10 0x46846b5213211b2359d6c407111a6ab621aa0952f4b772435447c716a4551970675976a44919d028ac219d355c9654611f46946f4c2b520850baa3efcb8230860d852ce32e47c6151143c2bc47d1b04a9ce0fa8f892d4b625c80ba877b16139ab06b3a1aa2221aae49a6ca82c21616748d58c7d11b1951f432c2663e94646d9d0a66a84681890e0a3b3a3c851d956c42dd6358461cce87d354d36a489))
(br 89
(br 216
(pk 7 10 0xc70713845c839ce11112e41ce70869972fa92a17346c2be8d9ab3541c4468468fe17f51c2e68dbb22ab2a0d51e41fe46c5ac3fd1b6a46d7c44ec4cbaa7088d88d9320c71e41a6afbd2888b9879a2246972d9846c5fd476cc2fe1e68db1ab587f85ed7f51c2e6c58de83fd676aded765950991aa1aa468468578e71e5e93859d)
(pk 6 8 0x12a5c84ed87100b4e35618ea3b2aceb5204ec739c2e2bd2069ace5c861cb97a42d6b98dae0861cb7ad61aa0d3afe5ad9d175e16a479))
(pk 6 9 0xe22e8196ce95e3aa8d91a0c708d0afbcece9aad886382488d846d5f1ab6559d355b16a45508d07692a738255b1444b9)))))
(br 92
(br 216
(br 118
(pk 3 4 0x46c46d3f0204cb46ceb)
(pk 7 12 0x18508d99e106315650f3236bb9fe0d522446c6a9662363d86453f0b38628810d39ee59be6cbaee1661c28d8b38b3355855956b11b07d07bad6738214cf34cf32542d66585ac7d3546945fc1aab1aee645651915add9057aca0156f9ad657acabb98b322debbe09932c594d50eb9e50c5755650799a69f8b29d6ec83dc9b89a3562e6628ba16559cd50b30132739a6599963866aad604fceb315650eb106b1a594e11351b615b3))
(pk 7 11 0x1e6099595d90f30ba095635d510ab0818747d775b411ab2987614d50f31d933c5b4c28a383ead6679aa10ab084a834abb865912e88855845b45dc6f58b05d61565355e11e45846a88d8d561427ef28a1a6627ecb850c11b614599a6b5932355657642541ea46d8504d2862362cab59a6ec932044b1aeaac21652dabb8b2987614d578491))
(br 117
(pk 7 11 0x28e7a83bcb287f87fa36c298a12607fa364998a1eb6613f1fe09f8ff3cdab7642698a2a65eb3a1871ee46c50c7b9ea6585f8b2b0a708921161b35842fc46db372cd30d330e18a18a09a479a6ce862862aca2f41665eb0e8db0a0ff3140bd126d59336ccd376491)
(br 159
(pk 5 8 0x9131418a639e6049bae3151b38416108731cc50b791e2de629220f56c46d3cc594314f346cd3)
(pk 7 11 0x23c2fc7385f85f9762485f9226a83d434db139c16b1b4d30d31ab1335ac7939cd50c518e354f301546d3cc3dc176639fe09216b092d88dab29c28d96606391e79811ea399605d9fe7b97e6a85786987a8f21ee2483c97317ab08628c73cce702c218e24b663695e7080ab6c46d61430e5e86986a7381b5ab06d036892b6a36799aa5985988d8f534c12e156b68da6a85b56119d3d45b47785e855b6216b47d6d0bd674f73544922577)))))))
(br 94
(br 116
(pk 6 11 0x3621b12cc710418c21d6388aa044b0a7681aa0c721c38ba2c68ed614112c2bc230ab20d536ade8448eb0b1b92de95967446c0e764d5916e1b519d564614fcc71fc7d)
(br 124
(br 72
(br 106
(pk 7 10 0x15f2b22b2ce80b2d293616b34c724e896326c17e359a27b8b5834c450f3b922cab27780bb5ddc91646c452c52dc9114890bb01a6bb8b2e4936063dc91649b1dc1161c2d6e488f07b96b2b22c9360ef22423c3923dc6f06f24c0f723c6f2249b34c452ad6d)
(pk 6 11 0x11e6981327ab820d361c55adab78b6aa61a534426c26cef07aa8e0f561d5323c3bc2dc2d62b2a1892779121433d4ac93616e0b5b96a1809244ad67a8de47956699e602b259b82ce9a2166c5863c5993e0d65f8cf3ad1b))
(pk 7 11 0x59961024b6214746dc961d6d07258723cf502082cc5adfd6c41662485983211e2cb92c3ada6a93215663411e0e68f9aac2834d1b1aa0249a68d8694ab3559d72434c6a9b911b08f34c6aa8e08f024936699e62d6362a387bb3a2c62c6b587b88f0f711f3bc49564ab355c95b41aa16b35585564411c10559a6d880ecad65586c56d7244934cf33d489))
(br 36
(br 194
(pk 6 10 0xde8659de3b40e21127784ddab46d9d0ef09f9361e6224599a655834c8f1e67683bcd506997e5b8758ed1aa87b3ae89220a99128f8388634dea3e449aa31e32c46c112698f32451f3b5e1)
(pk 7 13 0x1c41ce558739da7241d6d446c24438873864c5857732c1d023d6313471225c967419747c35469a7e1e612265ce72cc10e11b21dbd34a449dab6846c3508d86a4f872d611bb396b69a61de1aa739563b41d68d8ed34aec85b5770584d3224679de2262cc2ee65ac2738204cb3ac112354e702a6f58cb9aa449de1aa19640813321deb34ccb91273aee55834c8d87591b32c893b5c967611))
(br 68
(br 72
(br 264
(pk 7 11 0xb080b4ed61421c21ee88445d119b3a22ee3e8779566aa6e1935dcd583adcb0eb2eec7b92b0b4a0f34dc3ad1b1112366987791b222e883bd0f07d0ef0b459355c167446c46c7f11b0b72acd30b7161694850679e62d6f683bc2d8b27b4ab3556d)
(pk 7 9 0x1c106a8fada82eeda9da1da678d55b423e2ccd307b43bd1f34d113b5850c6b6a236634d590f6746d42fe5bb3abb81d68d8e2ea88d8bb91e11646c10f4dd9d444cf16d1de0eb1141aa360eb2ee0ef4dccf675116d42eece8bb8ab5b4d5705c9))
(br 228
(pk 7 10 0x3541e60cb3bd0f5b51f047cab3dc7687b8798cbada1de3e92e11f3dc389566a80fa659562c246c5593669b3a19647c1aacb83e9ab21e498a7674cf1112c207588da96c983bca7a1e3adbd705b50d50d547c1b55dc758758e2658326d2aee6ab82b68354f302accb1e66888787782dc7d3dcab3557707d07d6948780fa6ab561a2bb9ee678eb67431)
(pk 6 8 0x33cb09b509f89f9e61da87ada0cb39c54cef11b3b58547c5841762f88db82b68c78354559cec9876baada8778ed33d43)))
(pk 7 10 0x33c3547787d8440ef06ae0b3a0d56743bd8f166b680d164cf31decebb248833c6a9de0da19e6a9e619e4081a61aada0598ba698344f31de1ab3a382075a6e46c35675d9245c903f9962da6753f0ee859ba2c28798710eb0e72cc3ac6ac1a81ab92b084e69826d853559d24499)))))
(br 118
(br 194
(br 116
(pk 5 8 0x638638f218e1964b86191b22439c32c39c6598e4b88d8754c711b32dbd1d427c1366392e225e118559)
(pk 7 11 0x19e0a5ada62b4e23608153d110a791e6591207fb167a832df906588fa3644b72b688896d0b79d62de31cf33d4102c78c52da16e7a996af84880489e667855855891444d33d4897045b431e126d58c532cb96c5534641226281116f4790759111e5e132c1d66589167433c6589147c491111de34c6742445c99e0c79d6a98c6a36658879de3c8444124cb1147548791b47de122559))
(br 214
(pk 7 12 0x44832d8f18f6d5c90eb043a3e32d9311f2cedc902b681224f881024cc51e44898e091071102e493ea98a981a764db524cc70a7847aa6c9902659d63922442a6758ef224362458724491c96d4791b44dc3ad5309103c86a12288b82b3854ca59e60a70d32a6479e6638c19532ca1e654d4b3ad93204cf3d47483a5b903083098a0790d4f533c6d446c3accb06591b33c610628cf14c790d5b9204b9)
(pk 7 12 0x1e46f5c96d434c2247242ce75acaf68f27a832c36a65b1a21e4486a0f50f533c351e44880f28883c9960c2629722a61223923c99e18311e7583c84583c89159c8f3cc19324c7932cc716f0d99d6a981e6b5a9e17733c1e4eb54d9309116f1c554cf359cd33d519205c1)))
(br 142
(pk 7 11 0xcf24454c1961e614b63ceb115ad33c075922a9b820c799ea783cccf0cb1e675aa6d69a68c8694062755b522436a1777259d5644fc23e675773cd19205c13542243544fc47c7a9fe7992211f3546580b32459d33c2451f1967989f833ac980faceb266a8b71e4c739d5911f0cf32c34cf3464d1)
(br 182
(br 54
(br 124
(br 122
(pk 6 7 0xb5875902e499e07954cd316f0ab6c472454c21d6f23c81264049204cf1b90e772414e1ab61c8f5bdb134cf3)
(pk 7 10 0xf3724392a18af354156a99ce362051d8b744f30b59435cc2b2bb877b1e8f9aae48ac9c115317315311969d1f355c911b2c2d686a91911f5dc35446c23e4d9aa4c832d8c522688f83ccd318a5789911b1aa236354891e4236e885f829cd30ab3148182414334d47225b115323e2643442643142bc739a640832798a186895e0618f763d5347cd5725b9))
(pk 7 12 0x8791f18a5583c87385dc310ef1e58f039d9372409991f2cd0f7ac778f2559aae080c99e6599961ee156156156739aabb91219e0ab5dc33c2e655966c9864cb321e21e559aa738f2e49a200d5c9204cf0813266586c4cb0891de6ab0a0659e662dc934519))
(br 46
(br 124
(pk 7 11 0x354248355d10f5049aa6ce86e4f70ef164d58243566ed9d19d70414762c3567aaa6698674d59a647d1b0c38b947cd56e62924404bb3a4083ccb0b3a4cc12122314c389fa320f31b95859d39c147264409e604ca32799727a9a60b32e42325ca3e6ab620993cc5dc79813277a8e1ce79aa631e8d9a623610273834c790e79a6408f33d4d1050c1bc59244f7068a867783c8779221351f355c9)
(pk 7 10 0x34cf31d6b3848839d771d6355c95641441aa738910a59e68c833a6a8f20879aa3cb7203e99679849824d9321c126de9aa73b92ac966688738eb0a59660f265a1e356b3863ce88854eeb4edc8492ad590699961023bcd546585))
(pk 7 11 0x2ce7986a92233a0bb8624481de39c897259d355597048100559ce1c9aa449223923544287795e07986a99ee49261de57b7a8c88782cc449aa1aae09ce05dc393540ab11cd5704892440aa6a8354659e604d354584156268b99666a8f273b261de1aa1564b8890f2658ce997161027c4d43cd51e4e75ddc9564d1)))
(pk 0 0 0x0)))))))
(br 105
(br 92
(br 122
(br 136
(pk 6 9 0x15609b09b595851857a475025cd57a45d08117517f2cecc8ba33211ec282ce23d85664810998c294ecc8ba3a8448bf8779121b30479e6d3bd215e3bc896c5852f519)
(br 106
(pk 7 9 0x23e2d211f6445fd694fc7305596b1146149719e18b6845add30950951842ac50d6d11489022d8b685655a4bd0951471fd09518b6c5dd5ada907791e1de17a47ad602ac6f2f5ed50d691cd0b723ed4877b0a5a49717516b254e68b287060d5ad694fc5d)
(pk 7 11 0x5bbb231630e4c82ccc390accb4218b2f44a80ea114b72240956c5e9174855a45fc8f8758e62fe1915fc9708f0cc847b52bf902758ba0c511e7585dc30a8c97a4b85e88f3add926417f204204954fc5fc758e617a1022f4eb264254356a38b48408ae5b88c85f47ca192e102464eb175b105d0764eb215195d4f3)))
(br 117
(pk 6 9 0x79849850d3b1a139c9975423618e79932b2813f2dd1b6a45840b9b168d8bfbb24c8bf82fc5b0b72cdb3585a961cbd)
(br 121
(br 103
(pk 3 5 0x2d6352d28d511146565)
(br 75
(pk 6 8 0x1324446a4bb9695946141f42d2308932f4733540951746144abaaac85b5691192222660e662d6f2dc572f5bb08504d2764684ec5f1020ba1ac9535487)
(pk 7 10 0x1651aa33eba96104ed6f7542eab3aca438cb847d652bc32eb2991165165314871a915e22b0e0b2ad26a92add859cc38e60c89675acd52225d5656942547356534e0b5ade3e89d91f1ccd51650d52545941f51f2adbb0b095619b754d51bf0ab5bc8f8e607d2ac8f82556f06ab6257aceb28b62223ec2dd670ab0b759d6521c5f)))
(br 115
(pk 7 11 0x30e23e0d096562c855a427ec88950b48faea8bb87d0970be2cd8712a4283082cd1f69c166a3859a3e4497ab096e4441f447d651655a42d61f5bf23e2f8342b696e2869d85a5a90c888a5bbbe4b850c95062c5f5ac1644a956b299e30a2d22acc288a12e58c95016965dbb2ac450ee3e8c596d1a90acaee18b685695b411ec5b0a55850da5254bd224d5)
(pk 7 11 0x112b484fcab185033912dfa328882f85958b4ec1f462d3b69423c2d69d8c612a4282b84ec4ed6d23cab2f416d5d42142764797ab59563eaee30a5a450da91431854453b25c2145e88f88f911224059684b48fab2956678ba96b1110b29116fd991d419e126b5aca0fa889160bb8b7b0a47a2204a9f644862aca18b2ad6f5ad3b4fcd5)))))
(br 140
(br 94
(br 159
(pk 4 6 0xb9a3e08f3d4b08ef4442ee2eee88b73b51b)
(br 187
(pk 6 10 0x33a153675592d616b3cc33ab29da8d85bc674713b44084f87699edf889859902888be2c216b6c419e4798e1116ad613cd670f319e02058b23c5719e1e6888d8a36e8839db1584b7)
(pk 7 12 0x678bf8a99da4f9e616b22e888b797f3a23d413e558e2798be0b0ad645d1104f87158413e3895679ace08fb62136ce8d3859d8b6744c9ea0a987a8b2ba2c591ece85ac691a76ad6133c5ac27c204f52643b427cab1c4dd3cc0e27688f86791e2de565d13cc3ccb746c266e09b11b12dc26611eb78b9ab2e893e2363d419c479de448b991b0cead6b087a8b784d99e3166e9e633a744b0912f085bdd16c5e944585)))
(pk 6 10 0x3a22362861eaa382ac9f18e88ba20c7445611b4044d9d1d4a193e598bf20413e798738ce8e23740e13758d46d770cb96b5cc8fa7e6888d831d6708b28cf311b09f0af21cf35843ac8d84782049f374f3264c5))
(br 180
(br 106
(br 122
(br 68
(pk 7 11 0x11108893e14e254674b694327c5d09517f0e5b165956b29c342a193e36a1e17f14c5acd0a8613e3e82556b09f50c5d39c1ce50c9f14325427c7d2dc342a1826cd2ad6c5862dc159461c6cd110b7bd6558a18f4b4a4aa1e0955ac9d84797f0e750c9f16b16b286d085bd3b62cab3bcbd)
(pk 7 11 0x314176478ba1953da3dab599e16b62cbf855b4ae0862c8f16508799ec5ad612612a5dafe19ef6b3a3e85d823cab2864f82d6e0bc630a4a9c22fe62ce08b585ad8b685ed16b31616b665ed615651b41b36946cd855fc382695855ac39c3924a96e12616e0be739762e865d8b2f59d0a3a861568883e8950bb8445e13d27b58b1f59d594cf09f16b2fe2ed1337459))
(br 210
(pk 7 9 0x954ec2da77a2218a0af3bc14c579ce3eb3a0bb1f4798bf8369e662aca14e5fcb284ecc51650bfb86ce97a79862c9b0bd17f27cc539c3cc888c59ce33ab299e2c8704ceafe08562cb08b79f69d8316b59112ca3682ee4fb1617f2864f92a2863862b8b6b422d62d69db165597a7783681d97cd6b62cbd39c89)
(pk 7 10 0xf306653b5bc4443366656f4edd31cc584888629ce32e336c6888b2aea89993b07739c2b27983155939c7551165d9d27c13e2f8e7027cdd2f439c8b65d6506785d67433cb292a0af1ceb298a3c85bd3b17f1a962c75430ab79f69d9c20da684276368ee2761f628d6b2fc27647850c7125423c21e47b2e5597a778ac8ab39c89)))
(br 94
(pk 7 9 0x2a62ce54cf32361662ac2ccce86e956e9a2208daca30a3a6b68bace85bdad0f369411b674eb74d11204684674635ad342398a38cf8636745bc3ec7118b6942cec584f91f61d0b3cdd35842765591b0eb0d0adaf4ac244862d9d16533a33aac8a3a167988d84a9e623609742cf367412a798654dd7641b374cf315f3c28db3a429022d61473ac5ac59c59c716945ad0b3cdd358469)
(pk 7 11 0x2cabf98e50c3cd1b072ccdacab5872c89664a98a98cc96e2be639e61c21973843cd1f6ed1b67451c5b8d9839dd51a96758768427c16e9d80da3c92a8f9e6e98878b9a361660ab2541564a89a0e72cc7d224b7385610f50f31ea1e6468f21e62363cc3cc46d471a49f584c5)))
(br 172
(br 106
(br 110
(pk 6 9 0x1c3594085254a70bb13b17f255bb27c13e5d88f8bb1432f495224fb03597a15eb58e8816d1f3153f0c5016c2993e3b8a76ed971c309f2f40cf674bd4fc0ee33a5e8cf05313b17a9f98a4f85bd3b29dbb164f3)
(br 159
(pk 7 10 0x5fd6516b17f16b6ed9f06756b22c9db1a11f2ac2feb6b92b789d821d9b030b3a2224599e5188f85ad9d2765e956d39de09b2bc26c4ec6746792a2764d8b25e847c590bd67459c9d8d9aca3698a798cc8c896326c2dc2dcddafe8f85ad3b314e7)
(pk 7 11 0x2a62be15f6ed7f39c29c136618f27985582bc8f3ccb3859439c26c3e9e6ceb523c81b56509f08f2f4e70368ee23e8781dcc32fc2ac31a55ad602decbaea479568797a77912bb81e4f31650594f370d675ac392b9a861ce0c2aea8f9433bcab16b16b1c31f4e70b397a798d398d0b18faccaee17e3bc3bc3cc592f585674cf)))
(br 141
(pk 6 8 0x2bc3cd1f5dc1e68fa7e33a3aa0e2ce8ea6285dc57d7f674062afed99d64c82fceb08895f2eeb683ad5f615d12dcbd)
(pk 7 13 0x6841d6e5aa60af2ac39c3881f4e703a8e22fe47c674c711f5bc5f2dd3f01c4ab47cdd34454c19d54c8b5d43ac2a64f9ba4c98a2ee2eab78d999d1c45d461415c27ccf185115a754dbb19d19d0e2c296f694bd3cc54c2ccc70ab3cc11ece8614ed0ef47c58c1851558d0ef1773b48f7459d1646546956d5bc16d744758e8aeec682cda708f1bf31ad3ba208f74489615532f511)))
(br 204
(br 76
(br 110
(pk 7 13 0x11b0c2a3647d47079a7e2fc7aad62862cc15e15e558ce10215e55c120f547c598da0629024449f0ab2bc537cc47c3d4810f55acd5057a8e1e61b146d8559418ee0a222ca70809a8893e156579eadf879859a3623e236b2a8e23615e79ad6d48ea22227c18e8897e4587982acb09e630ea1b4221615e79ad60f327c3ccab0c70f32ae0944567)
(pk 6 8 0x1611f42ea739ea2360d63d4f30e723659aee03e9667391b07a96e79a7e1ce187684eb2360a73acf331459cd09470e711b6cd8513b0629e607d2ec5acc539c511851671f45d4b59b13d46d4fcd5))
(pk 7 11 0xdd05dc558ba31a5dce1584b70b30dd0856758d46c39c2dcf50850853bc27c5b9ce09508f43cb73d5770c691f39c3bcbf0c292a0e70953d5856c439d8d2dd3f0b2ad613b5ac738384385bb5ad656140ab23ca1b4206f26ca18bb8a743d6b3d46d07a93e2dc0f527cbb16ebb8738cf9ea1de3853f10f0ef58c2dcf55dcab1f41eae082fd651eab5947374d5))
(br 106
(pk 6 8 0xa73cc5f83d4ce90259da10e751c3bc73873a8e46c2f415e6446d29cf36141ea5381eacb9e60bd3cc816841ea89a8e17e2bc2bcf35acdd)
(pk 7 11 0xf50f56145bd3f1363160c72dc23c4f902ce8ce96f4fcd116f0e711e7598a28e17a409ba1ce1ce6841ce4097a75a860e16143425e9d606e84547dbb0c51b30b32dcbd3ac810eb0b7059b661665b9d65e83624baca47c6c475375d146c1f439c28cd39e61ce59aee0599ce5b81f4b73cd3f0f30f369c2cc3cd3f27cc5077963166bb82cce704fba61c43150b3cd3f0bf0b30fad389f82dd3f74c7313e7597a2e608127c5785e96b6c4f337561)))))))
(br 99
(br 106
(br 172
(br 110
(pk 6 9 0x2d60d6b18628628678c517f1ad9d58ca33fc2bc675631cd23e26e2feb1b3a24855862ac626e18ab1ad6d48ba8a9862ac6d389b8249372c6cead6459ce11f2d6b383881c85ada92ece70552144fc58d6b13f5d4bd124fb)
(br 103
(pk 6 10 0x5ad651f416b1f49b39c47cef05e9e60a33bd110e717a1733cd670e747d6b2541ce4a8314ef0f339c590f30f31a70d1b4e77ac617a1915ace717511659c3c9e69bb42236695691f59d)
(pk 7 10 0x6144457f0e712aceb321e68d8e196b0579e68d8e218570cb58ceb32d283c855855ac6bf83c88885597abbaea11e2361e5653cc176298f305da1e21985021b4eb18b190f0b1afe1de879561855d4b196e3c9ce4b828c23e5583ecab58d6f05e946d19de35e2d65584d8bf8bfb3a6285adbf0ba8fad3b064983158d0bf9f6c88c886847d2159d58ce716f1652ea30a3065945f5fc3143e85e8b2cebaa057b56bf817a2bdc360c31493675673cd3f)))
(br 180
(br 60
(pk 7 10 0x88873b3a478b298a0ab0c559493222018ae09c2b28da578e21ce38428d6511117f3d2ceb322ee444b2a7ed286742ee7fafe075d9d43ca35acbb0e10b5b0a27c9509f26cab19d05adbf39c316b59fe5da7e073b0abf81ed704ceacab58fa16573cb684d88f0a34fd7f1ed30a30a045b9eecacac5823ce11d7595c15ac6d2bcf5)
(pk 7 9 0x584ce88899d6943163cdb306cdd733eec8b2b82b59ea10e18a1c4f346c3bc2ac518e659417ece87398a4f83cc3bc79b3aca8e2222594594f30eaafe31668c930ab3cce7694614382d29855fc392b9879abe2ce65d8b0f35b59d3d53f))
(pk 6 9 0x7985d9ce61416739ab18fa366b299d4fc15e0eae8b3a1162ace73743cc3bcbd08139c46d85051a3e19d5acaf08b1472ace7375a9)))
(br 136
(pk 7 12 0x30ad888f8b318b1d60f20e4b36fc2cd0f6646149f85b88f3ac1e64f84f8115652dc650595997640b423c362479e622823cc319913f362438cc9ea79892c292a679da23615f25421e76858c5f3bc5956423c77a322c611b1ed1913e5c97a027e4f8e259d593ac46c27d3f059b4e1461b40ea42966e08b582bd6b07510a59b7e19d332b5aceac858c6517b46c5edad09f0b369d3f464ff0af2c619934e458752cce7264dd)
(br 141
(pk 7 12 0x5941c5130628b944cbd03c86531417ac29727684989f05ec7124ccf09f17b33d1f053829c470a727c7133c0ba3e96613e4dc2642dc932cc853ccd105aca32142c62cd733fc05846d09932e3a820dab2dcff1d649ae62d226565314e10fb11f2ca7f81fe388855948701bf3fd6b0f6348d6214b30eb0384af10a689fe8c89f8214e10409660852ccd10214b36a56b47cff264dd)
(br 121
(br 104
(pk 7 10 0x7388c96133c3d423c7a85659d684b307d1ea584cf1e411e738f516133c0ba5985a59d59407d2cd9d39c7a8f2cc89b8e71ea0fa3d4086479ce1672c2cc8b28cebaaacb4259816434ab207d2cc3b5651ce8c99eba859859b2227c4dc598438b31d92e59113e4287045fd595d41746647d67416433a3e9322cc24c4a97242aca31a2cc33abf862a6ee785992e137564595990b958456459b3a3e9ce17f17457d9d0b30ed5d4b93d53f)
(pk 7 11 0x3b42321f457ac22b23898a1614fc67431575077b3a38ab215e8c8232d5ac25d4b92f42bc4657509fb62232ba8ba0cea327a857834aceab29f92a0d617f1b13ed3f2548c9725e88c85e85996e1163eac20199675831ccb71f41449b86a47d2325c9d605caca1d47d2cc99314e7))
(pk 6 10 0xb92f458c13f1f56325c13f24c428499723e9662c61996746a4ccb423e98a0975ec464730eb44cbd39c39c5981f5995a42d239c7d314e1)))))
(br 117
(br 98
(br 141
(pk 6 7 0x1322c29f8b096e0a72dc29c8b33c3742dc51c1e6a3a7e6e932b2810e26902186b48b2822d755643b4b933cbd)
(pk 7 10 0x14e49803f87f8b626b324ca76708bd9190b30b32f4b90b333a2f46a57b0cca7670932738738711870ce46439c2ccbd2e561070b0e1835ec675655d4a303753b38417a87860cb2aea2a80452e4772dc30687966339ce4ca861751654fcb314e14e2dc7a8ba9b10a724c8b0ba8815645c97a6784782dd1958408b4646649f823c810b28ee9fb423e96e2be2e45648f2cc9939cf3))
(pk 7 11 0x8882da3207b1021ab3cc9f14309f376306a1b7e0d606727d9962c65444ed051a3611b2fc2ca9b8388bb9734dd1b11b50c9b56446cc69f5069da5444ed2e4bd1c20ff27c2cc4ec1fe59a224f8c61433fce70cc82cc9f39cff07f07f072cc859dc10671d5192043fc30c444ff2cd1b2fc2cc4f859a361614442c2dd9021115853f0c346d6902deb999d5d5530b34dd592f4dd))
(br 93
(br 141
(pk 6 10 0x16e2228c8429a22225c84dcd138434419eb186296618a10a2dc112d4aee68818ac692659ae604f98a6aaca709fe27e18a0b73443153f166b99c215621c23e6a8de062d5f6841256b21d69374fb)
(pk 7 11 0x33c629c206fd6b30e688629ceb48ba8384d12dccf50c1da5ca22057b3a15ed2ad2068ad61a2ceaca6785c86745ca6604aad6cc912bb833e3e844916ce8998d15fc15e45ad6b48558b580e56b2546d0cead61111b45792ab48b933cf504f8da1a52256902993262828647c9f154352bb9690950af755a51f4b939cd5))
(pk 6 9 0x4a832aa1b522cace8fa2e4035956a18286b28d633aac9aa679c201acab5acd10bf0b59565c8c292e6a9de1630b48fa449a2216628b08c30ff1872049950c8885c8cf0bb97206b3445a4bb8faac82dcb92f4ab354e7))))))))))))))))))))
(vacT 160))))))))
(vacT 130)))
end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst F
  exact useF (by decide) cube hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
