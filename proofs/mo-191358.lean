import OMAStatements.S_mo_191358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191358.main := by
  have hcard : ∀ n g : ℕ, 1 ≤ n → Nat.card (Fin (2 * g) → ZMod n) = n ^ (2 * g) := by
    intro n g hn
    have : NeZero n := ⟨by omega⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨hcard, ?_, ?_⟩
  · intro n g T _ _ hn ι hinj
    have hdvd : Nat.card ι.range ∣ Nat.card T := AddSubgroup.card_addSubgroup_dvd_card ι.range
    have heq : Nat.card ι.range = Nat.card (Fin (2 * g) → ZMod n) :=
      (Nat.card_congr (Equiv.ofInjective ι hinj)).symm
    rw [heq, hcard n g hn] at hdvd
    exact ⟨hdvd, Nat.le_of_dvd Nat.card_pos hdvd⟩
  · intro n g B hn hg hle
    have hn_le : n ≤ n ^ (2 * g) :=
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (2 * g) := Nat.pow_le_pow_right hn (by omega)
    refine ⟨hn_le.trans hle, ?_⟩
    rintro n' hn' ⟨T, _, _, hTB, ι, hinj⟩
    have hn'1 : 1 ≤ n' := by
      by_contra h0
      have : n' = 0 := by omega
      subst this
      rw [zero_pow (by omega)] at hn'
      omega
    have hdvd : Nat.card ι.range ∣ Nat.card T := AddSubgroup.card_addSubgroup_dvd_card ι.range
    have heq : Nat.card ι.range = Nat.card (Fin (2 * g) → ZMod n') :=
      (Nat.card_congr (Equiv.ofInjective ι hinj)).symm
    rw [heq, hcard n' g hn'1] at hdvd
    have hle' := Nat.le_of_dvd Nat.card_pos hdvd
    omega
