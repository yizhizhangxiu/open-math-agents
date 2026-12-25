import OMAReductions.R_oeis_a083338_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  P p ∧ P (n-3-p) ∧ 3+p+(n-3-p) = n

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (601+4*(25*j+i.val)) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x00030007000300050005000d000b000500030005000700030003000b00070003000b00070003000500070003000500030005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x00070003000d000d00050005000d0005000500070003000700030003000500070003000700030011000500130005000b0007, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 2) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1

theorem OMA.solution : OMA.R_oeis_a083338_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _ hr
  let a := (n-601)/4
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 601+4*(25*(a/25)+(a%25)) = n by omega] at h
  exact ⟨3,_,_,Nat.prime_three,ok _ h.1,ok _ h.2.1,h.2.2⟩
