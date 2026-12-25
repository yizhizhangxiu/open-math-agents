import OMAStatements.S_mo_492055

/-!
Source: https://mathoverflow.net/questions/492055
Credit: @Kay0k1

Structural and closure properties of the class of Pi^0_2 singleton sets of natural
numbers, defined via computable predicates R : (N x N) x N -> Bool evaluated on
finite characteristic-function bitmask prefixes sum_{i < m+n+1} [X i] * 2^i:
(1) Every computable set is a Pi^0_2 singleton;
(2) Every computably enumerable (1-REA) set (given by a computable stage predicate
    g : N x N -> Bool with k in A <-> exists s, g (k, s) = true) is a Pi^0_2 singleton;
(3) Closure under complement (so every co-c.e. / Pi^0_1 set is also a Pi^0_2 singleton);
(4) Uniqueness of the represented set (each predicate defines at most one set).
Establishes core structural properties of Pi^0_2 singletons containing 1-REA sets;
does not classify intermediate classes between alpha-REA sets and Pi^0_2 singletons.
-/

open OMA.S_mo_492055

private lemma prefixBits_lt (X : ℕ → Bool) : ∀ n, prefixBits X n < 2 ^ n
  | 0 => by simp [prefixBits]
  | n + 1 => by
    simp only [prefixBits]
    have ih := prefixBits_lt X n
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    cases X n <;> simp <;> omega

private lemma testBit_two_pow_add_of_lt (a n k : ℕ) (hk : k < n) :
    (2 ^ n + a).testBit k = a.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : 2 ^ n = 2 ^ k * (2 * 2 ^ (n - k - 1)) := by
    have hn : n = k + (1 + (n - k - 1)) := by omega
    conv_lhs => rw [hn]
    rw [pow_add, pow_add, pow_one]
  have hpos : 0 < 2 ^ k := by positivity
  rw [hdiv, Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.add_comm,
    Nat.mul_add_mod]

private lemma testBit_prefixBits_of_lt (X : ℕ → Bool) :
    ∀ n k, k < n → (prefixBits X n).testBit k = X k
  | 0, _, hk => by omega
  | n + 1, k, hk => by
    have hlt := prefixBits_lt X n
    simp only [prefixBits]
    by_cases heq : k = n
    · subst heq
      cases hXn : X k
      · simp [Nat.testBit_lt_two_pow hlt]
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_eq_decide_div_mod_eq,
          show 2 ^ k + prefixBits X k = prefixBits X k + 2 ^ k * 1 by ring,
          Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ k),
          Nat.div_eq_of_lt hlt]
        simp
    · have hklt : k < n := by omega
      cases hXn : X n
      · simp [testBit_prefixBits_of_lt X n k hklt]
      · simp only [↓reduceIte]
        rw [Nat.add_comm, testBit_two_pow_add_of_lt _ n k hklt]
        exact testBit_prefixBits_of_lt X n k hklt

private lemma prefixBits_not (X : ℕ → Bool) :
    ∀ n, prefixBits (fun k => !X k) n = 2 ^ n - 1 - prefixBits X n
  | 0 => by simp [prefixBits]
  | n + 1 => by
    simp only [prefixBits, prefixBits_not X n]
    have hlt := prefixBits_lt X n
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hpos : 0 < 2 ^ n := by positivity
    by_cases hXn : X n = true <;> simp [hXn] <;> omega

private lemma prim_pow2 : Primrec (fun n : ℕ => 2 ^ n) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => p.2 * 2) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2)
  have h : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ ih => ih * 2) n) :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1) hstep
  exact h.of_eq fun n => by
    induction n with
    | zero => simp
    | succ k ih => simp [pow_succ, ih]

private lemma prim_testBit : Primrec (fun p : ℕ × ℕ => p.1.testBit p.2) := by
  have hdiv : Primrec (fun p : ℕ × ℕ => p.1 / 2 ^ p.2) :=
    Primrec.nat_div.comp Primrec.fst (prim_pow2.comp Primrec.snd)
  have hmod : Primrec (fun p : ℕ × ℕ => (p.1 / 2 ^ p.2) % 2) :=
    Primrec.nat_mod.comp hdiv (Primrec.const 2)
  have hbeq : Primrec (fun x : ℕ => if x = 1 then true else false) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
      (Primrec.const true) (Primrec.const false)
  exact (hbeq.comp hmod).of_eq fun p => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : p.1 / 2 ^ p.2 % 2 = 1 <;> simp [h]

private lemma prim_beq_bool : Primrec (fun q : Bool × Bool => q.1 == q.2) := by
  have h : Primrec (fun q : Bool × Bool => if q.1 then q.2 else !q.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
      Primrec.snd (Primrec.not.comp Primrec.snd)
  exact h.of_eq fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl

private lemma comp_imp : Computable (fun q : Bool × Bool => !q.1 || q.2) := by
  have h : Primrec (fun q : Bool × Bool => if q.1 then q.2 else true) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
      Primrec.snd (Primrec.const true)
  exact h.to_comp.of_eq fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl

private lemma comp_not_or (a b : (ℕ × ℕ) × ℕ → Bool) (ha : Computable a) (hb : Computable b) :
    Computable (fun p => !(a p) || b p) :=
  comp_imp.comp (ha.pair hb)

theorem OMA.solution : type_of% @OMA.S_mo_492055.main := by
  intro IsPi02 hdef
  have hm : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.1) :=
    (Primrec.fst.comp Primrec.fst).to_comp
  have hn : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.2) :=
    (Primrec.snd.comp Primrec.fst).to_comp
  have hc : Computable (fun p : (ℕ × ℕ) × ℕ => p.2) :=
    Primrec.snd.to_comp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A f hf hA
    rw [hdef]
    let R : (ℕ × ℕ) × ℕ → Bool := fun p => p.2.testBit p.1.1 == f p.1.1
    refine ⟨R, ?_, ?_⟩
    · exact prim_beq_bool.to_comp.comp ((prim_testBit.to_comp.comp (hc.pair hm)).pair (hf.comp hm))
    · intro X
      constructor
      · intro h k
        obtain ⟨n, hn⟩ := h k
        have hval := testBit_prefixBits_of_lt X (k + n + 1) k (by omega)
        dsimp only [R] at hn
        rw [hval] at hn
        rw [beq_iff_eq.mp hn]
        exact hA k
      · intro hX m
        refine ⟨0, ?_⟩
        have hval := testBit_prefixBits_of_lt X (m + 0 + 1) m (by omega)
        dsimp only [R]
        rw [hval]
        have heq : X m = f m := by
          cases hx : X m <;> cases hfm : f m
          · rfl
          · exact absurd ((hX m).mpr ((hA m).mp hfm)) (by simp [hx])
          · exact absurd ((hA m).mpr ((hX m).mp hx)) (by simp [hfm])
          · rfl
        rw [heq]; exact beq_self_eq_true _
  · intro A g hg hre
    rw [hdef]
    let R : (ℕ × ℕ) × ℕ → Bool := fun p =>
      if p.1.1 % 2 = 0 then
        !(g (Nat.unpair (p.1.1 / 2))) || p.2.testBit (Nat.unpair (p.1.1 / 2)).1
      else
        !(p.2.testBit (p.1.1 / 2)) || g (p.1.1 / 2, p.1.2)
    refine ⟨R, ?_, ?_⟩
    · have hmod : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1 % 2) :=
        Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2)
      have hcond : Computable (fun p : (ℕ × ℕ) × ℕ => decide (p.1.1 % 2 = 0)) := by
        have h0 : Primrec (fun x : ℕ => if x = 0 then true else false) :=
          Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
            (Primrec.const true) (Primrec.const false)
        exact (h0.comp hmod).to_comp.of_eq fun p => by by_cases h : p.1.1 % 2 = 0 <;> simp [h]
      have hhalf : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1 / 2) :=
        Primrec.nat_div.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2)
      have hks : Primrec (fun p : (ℕ × ℕ) × ℕ => Nat.unpair (p.1.1 / 2)) :=
        Primrec.unpair.comp hhalf
      have hbit1 : Computable (fun p : (ℕ × ℕ) × ℕ => p.2.testBit (Nat.unpair (p.1.1 / 2)).1) :=
        (prim_testBit.comp (Primrec.snd.pair (Primrec.fst.comp hks))).to_comp
      have hbit2 : Computable (fun p : (ℕ × ℕ) × ℕ => p.2.testBit (p.1.1 / 2)) :=
        (prim_testBit.comp (Primrec.snd.pair hhalf)).to_comp
      have hgk : Computable (fun p : (ℕ × ℕ) × ℕ => g (Nat.unpair (p.1.1 / 2))) :=
        hg.comp hks.to_comp
      have hgn : Computable (fun p : (ℕ × ℕ) × ℕ => g (p.1.1 / 2, p.1.2)) :=
        hg.comp (hhalf.pair (Primrec.snd.comp Primrec.fst)).to_comp
      have htrue : Computable (fun p : (ℕ × ℕ) × ℕ =>
          !(g (Nat.unpair (p.1.1 / 2))) || p.2.testBit (Nat.unpair (p.1.1 / 2)).1) :=
        comp_not_or _ _ hgk hbit1
      have hfalse : Computable (fun p : (ℕ × ℕ) × ℕ =>
          !(p.2.testBit (p.1.1 / 2)) || g (p.1.1 / 2, p.1.2)) :=
        comp_not_or _ _ hbit2 hgn
      exact (Computable.cond hcond htrue hfalse).of_eq fun p => by
        dsimp only [R]; by_cases h : p.1.1 % 2 = 0 <;> simp [h]
    · intro X
      constructor
      · intro h k
        constructor
        · intro hXk
          obtain ⟨n, hn⟩ := h (2 * k + 1)
          have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * k + 1) / 2 = k := by omega
          have hval := testBit_prefixBits_of_lt X ((2 * k + 1) + n + 1) k (by omega)
          dsimp only [R] at hn
          rw [if_neg hmod, hdiv, hval, hXk, Bool.not_true, Bool.false_or] at hn
          exact (hre k).mpr ⟨n, hn⟩
        · intro hkA
          obtain ⟨s, hs⟩ := (hre k).mp hkA
          let m := 2 * Nat.pair k s
          obtain ⟨n, hn⟩ := h m
          have hmod : m % 2 = 0 := by dsimp only [m]; omega
          have hdiv : m / 2 = Nat.pair k s := by dsimp only [m]; omega
          have hkle : k ≤ Nat.pair k s := Nat.left_le_pair k s
          have hval := testBit_prefixBits_of_lt X (m + n + 1) k (by dsimp only [m]; omega)
          dsimp only [R] at hn
          rw [if_pos hmod, hdiv, Nat.unpair_pair, hs, Bool.not_true, Bool.false_or, hval] at hn
          exact hn
      · intro hX m
        by_cases hmod : m % 2 = 0
        · refine ⟨0, ?_⟩
          let ks := Nat.unpair (m / 2)
          have hkle : ks.1 ≤ m / 2 := Nat.unpair_left_le (m / 2)
          have hval := testBit_prefixBits_of_lt X (m + 0 + 1) ks.1 (by omega)
          dsimp only [R]
          rw [if_pos hmod]
          change (!(g ks) || (prefixBits X (m + 0 + 1)).testBit ks.1) = true
          rw [hval]
          cases hgval : g ks
          · rfl
          · have hmem : ks.1 ∈ A := (hre ks.1).mpr ⟨ks.2, by simpa [Prod.eta] using hgval⟩
            rw [(hX ks.1).mpr hmem]; rfl
        · let k := m / 2
          by_cases hkA : k ∈ A
          · obtain ⟨n, hn⟩ := (hre k).mp hkA
            refine ⟨n, ?_⟩
            have hval := testBit_prefixBits_of_lt X (m + n + 1) k (by omega)
            dsimp only [R]
            rw [if_neg hmod]
            change (!((prefixBits X (m + n + 1)).testBit k) || g (k, n)) = true
            rw [hval, hn, Bool.or_true]
          · refine ⟨0, ?_⟩
            have hval := testBit_prefixBits_of_lt X (m + 0 + 1) k (by omega)
            have hXf : X k = false := by
              cases hb : X k
              · rfl
              · exact absurd ((hX k).mp hb) hkA
            dsimp only [R]
            rw [if_neg hmod]
            change (!((prefixBits X (m + 0 + 1)).testBit k) || g (k, 0)) = true
            rw [hval, hXf, Bool.not_false, Bool.true_or]
  · intro A hA
    rw [hdef] at hA ⊢
    obtain ⟨R, hR, hspec⟩ := hA
    let R' : (ℕ × ℕ) × ℕ → Bool := fun p => R (p.1, 2 ^ (p.1.1 + p.1.2 + 1) - 1 - p.2)
    refine ⟨R', ?_, ?_⟩
    · have hlen : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.1 + p.1.2 + 1) :=
        ((Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp Primrec.fst)) (Primrec.const 1))).to_comp
      have hmask : Computable (fun p : (ℕ × ℕ) × ℕ => 2 ^ (p.1.1 + p.1.2 + 1) - 1) :=
        (Primrec.nat_sub.comp prim_pow2 (Primrec.const 1)).to_comp.comp hlen
      have hflip : Computable (fun p : (ℕ × ℕ) × ℕ => 2 ^ (p.1.1 + p.1.2 + 1) - 1 - p.2) :=
        Primrec.nat_sub.to_comp.comp hmask hc
      exact hR.comp ((Primrec.fst.to_comp).pair hflip)
    · intro X
      have hsp := hspec (fun k => !X k)
      have heq : ∀ m n, R' ((m, n), prefixBits X (m + n + 1)) =
          R ((m, n), prefixBits (fun k => !X k) (m + n + 1)) := by
        intro m n; dsimp only [R']; rw [prefixBits_not]
      have h1 : (∀ m : ℕ, ∃ n : ℕ, R' ((m, n), prefixBits X (m + n + 1)) = true) ↔
          (∀ k : ℕ, (!X k) = true ↔ k ∈ A) := by
        constructor
        · intro h; exact hsp.mp fun m => let ⟨n, hn⟩ := h m; ⟨n, (heq m n).symm.trans hn⟩
        · intro h; exact fun m => let ⟨n, hn⟩ := hsp.mpr h m; ⟨n, (heq m n).trans hn⟩
      rw [h1]
      constructor
      · intro h k
        simp only [Set.mem_compl_iff]
        rw [← h k]
        cases X k <;> simp
      · intro h k
        have := h k
        simp only [Set.mem_compl_iff] at this
        cases hx : X k <;> simp [hx] at this ⊢ <;> exact this
  · intro A B R hA hB
    classical
    let XA : ℕ → Bool := fun i => decide (i ∈ A)
    have hXA : ∀ k : ℕ, XA k = true ↔ k ∈ A := fun k => by simp [XA]
    have hXB := (hB XA).mp ((hA XA).mpr hXA)
    ext k
    exact (hXA k).symm.trans (hXB k)
