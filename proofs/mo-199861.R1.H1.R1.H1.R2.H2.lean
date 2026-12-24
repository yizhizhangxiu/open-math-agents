import OMAReductions.R_mo_199861_R1_H1_R1_H1_R2

-- Credit: @yizhizhangxiu
-- The finite involution lemma below is from @derek1403's
-- reductions/mo-199861.R1.H1.R1.H1.R2.lean (PR #352479).
-- On the cylinder the first move of every two-step block changes stripe
-- parity. Thus the number of black cells in even stripes changes parity
-- once per block. The proposed half-turn preserves stripes modulo two
-- and has no fixed point, so this number cannot be odd.

open OMA.S_mo_199861

private abbrev Cell := ZMod 0 × ZMod 6

private def stripe (q : Cell) : ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) q.2

private def dark (s : St 0) : Set Cell := {q | stripe q = 0 ∧ s.black q = true}

private lemma flip_count (s : St 0) (hf : (dark s).Finite) :
    (dark (step s)).Finite ∧
    (dark (step s)).ncard % 2 =
      ((dark s).ncard + if stripe s.pos = 0 then 1 else 0) % 2 := by
  by_cases hp : stripe s.pos = 0
  · rw [if_pos hp]
    by_cases hb : s.black s.pos = true
    · have he : dark (step s) = dark s \ {s.pos} := by
        ext q
        by_cases h : q = s.pos
        · subst q
          simp [dark, step, hb]
        · simp [dark, step, h]
      have hm : s.pos ∈ dark s := ⟨hp, hb⟩
      rw [he]
      refine ⟨hf.sdiff, ?_⟩
      rw [Set.ncard_sdiff_singleton_of_mem hm]
      have : 0 < (dark s).ncard := (Set.ncard_pos hf).mpr ⟨_, hm⟩
      omega
    · have he : dark (step s) = insert s.pos (dark s) := by
        ext q
        by_cases h : q = s.pos
        · subst q
          simp [dark, step, hp, hb]
        · simp [dark, step, h]
      have hm : s.pos ∉ dark s := fun hh => hb hh.2
      rw [he, Set.ncard_insert_of_notMem hm hf]
      exact ⟨hf.insert _, rfl⟩
  · have he : dark (step s) = dark s := by
      ext q
      by_cases h : q = s.pos
      · subst q
        simp [dark, hp]
      · simp [dark, step, h]
    rw [he, if_neg hp, Nat.add_zero]
    exact ⟨hf, rfl⟩

private lemma block (m : ℕ) :
    let s := st 0 (1, 0) (2*m)
    (s.dir.1 : ZMod 2) = 1 ∧ (dark s).Finite ∧ (dark s).ncard % 2 = m % 2 := by
  induction m with
  | zero =>
    have he : dark (st 0 (1, 0) (2*0)) = ∅ := by ext q; simp [dark, st]
    exact ⟨by simp [st], by rw [he]; exact Set.finite_empty, by rw [he]; simp⟩
  | succ m ih =>
    let s := st 0 (1, 0) (2*m)
    obtain ⟨hd, hf, hc⟩ := ih
    change (s.dir.1 : ZMod 2) = 1 at hd
    change (dark s).ncard % 2 = m % 2 at hc
    have hm : stripe (step s).pos = stripe s.pos + 1 := by
      have hn : -(1 : ZMod 2) = 1 := by decide
      cases h : s.black s.pos <;> simp [step, stripe, h, hd, hn]
    have hdir : ((step (step s)).dir.1 : ZMod 2) = 1 := by
      have hn : -(1 : ZMod 2) = 1 := by decide
      have turn (u : St 0) : (step u).dir.1 = u.dir.2 ∨
          (step u).dir.1 = -u.dir.2 := by
        cases h : u.black u.pos <;> simp [step, h]
      have turn' : (step s).dir.2 = s.dir.1 ∨
          (step s).dir.2 = -s.dir.1 := by
        cases h : s.black s.pos <;> simp [step, h]
      rcases turn (step s) with ht | ht <;> rcases turn' with ht' | ht' <;>
        simp [ht, ht', hd, hn]
    have he : st 0 (1, 0) (2*(m+1)) = step (step s) := by
      rw [Nat.mul_succ]
      simp [s, st, Function.iterate_succ_apply']
    dsimp only
    rw [he]
    obtain ⟨hf1, h1⟩ := flip_count s hf
    obtain ⟨hf2, h2⟩ := flip_count (step s) hf1
    refine ⟨hdir, hf2, ?_⟩
    rw [hm] at h2
    have alt : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases alt (stripe s.pos) with hz | hz <;> simp [hz, show (1 : ZMod 2) + 1 = 0 by decide] at h1 h2 <;> omega

private lemma even_ncard_of_free_involution {α : Type*} (S : Set α) (hfin : S.Finite)
    (τ : α → α) (hinv : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x)
    (hsym : ∀ x ∈ S, τ x ∈ S) : Even S.ncard := by
  classical
  have haux : ∀ n : ℕ, ∀ T : Finset α, T.card = n → (∀ x ∈ T, τ x ∈ T) → Even T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hcard hT
      by_cases hne : T.Nonempty
      · rcases hne with ⟨x, hx⟩
        have htx : τ x ∈ T := hT x hx
        let T' := (T.erase x).erase (τ x)
        have hmem_erase : τ x ∈ T.erase x := Finset.mem_erase.mpr ⟨hfree x, htx⟩
        have hcard' : T'.card + 2 = T.card := by
          have h1 : T'.card + 1 = (T.erase x).card := Finset.card_erase_add_one hmem_erase
          have h2 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
          omega
        have hT' : ∀ y ∈ T', τ y ∈ T' := by
          intro y hy
          have hy1 : y ≠ τ x := (Finset.mem_erase.mp hy).1
          have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hyT : y ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hT y hyT⟩⟩
          · intro hEq
            have := congrArg τ hEq
            rw [hinv y, hinv x] at this
            exact hy2 this
          · intro hEq
            have := congrArg τ hEq
            rw [hinv y] at this
            exact hy1 this
        have hev : Even T'.card := ih T'.card (by omega) T' rfl hT'
        rcases hev with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact ⟨0, rfl⟩
  have hnc : S.ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card S hfin
  rw [hnc]
  refine haux hfin.toFinset.card hfin.toFinset rfl ?_
  intro x hx
  exact hfin.mem_toFinset.mpr (hsym x (hfin.mem_toFinset.mp hx))


theorem OMA.solution : OMA.R_mo_199861_R1_H1_R1_H1_R2.H2 := by
  intro t ht hsym
  obtain ⟨m, rfl, hm⟩ : ∃ m, t = 2*m ∧ m % 2 = 1 := ⟨t/2, by omega, by omega⟩
  obtain ⟨_, hf, hc⟩ := block m
  let τ : Cell → Cell := fun q => (-1, 0) - q
  have hfree : ∀ q, τ q ≠ q := by
    intro q he
    have hx := congrArg (fun r : Cell => ZMod.castHom (by decide : 2 ∣ 0) (ZMod 2) r.1) he
    have hbad : ∀ x : ZMod 2, -1 - x ≠ x := by decide
    apply hbad (ZMod.castHom (by decide : 2 ∣ 0) (ZMod 2) q.1)
    simpa [τ] using hx
  have hev := even_ncard_of_free_involution _ hf τ (fun q => by unfold τ; abel) hfree (by
    intro q hq
    change stripe q = 0 ∧ _ at hq
    refine ⟨?_, ?_⟩
    · simpa [stripe, τ] using hq.1
    · change (st 0 (1, 0) (2*m)).black ((-1, 0) - q) = true
      rw [hsym]
      exact hq.2)
  obtain ⟨k, hk⟩ := hev
  exfalso
  omega
