import OMAStatements.S_mo_451120
import Mathlib

open OMA.S_mo_451120

theorem OMA.solution : type_of% @OMA.S_mo_451120.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro rF dF rQ dQ hrF hrQ
    have hsum : 0 < rF + rQ := by linarith
    unfold OMA.S_mo_451120.slope
    constructor
    · rw [div_lt_div_iff₀ hrF hsum, div_lt_div_iff₀ hsum hrQ]
      constructor <;> intro h <;> nlinarith
    · rw [div_eq_div_iff hrF.ne' hsum.ne', div_eq_div_iff hsum.ne' hrQ.ne']
      constructor <;> intro h <;> nlinarith
  · intro r d l hr
    unfold OMA.S_mo_451120.slope
    constructor
    · field_simp [hr]
    · ring
  · intro n d hn hd
    dsimp only
    unfold OMA.S_mo_451120.slope
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
    have hn1_pos : (0 : ℚ) < (n : ℚ) + 1 := by linarith
    have hd_ge2 : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have h1 : d < n + 2 ↔ (((d : ℤ) - (n : ℤ) - 2 : ℤ) * (d : ℤ) : ℚ) / (n : ℚ) < 0 := by
      rw [div_lt_iff₀ hn_pos, zero_mul]
      push_cast
      constructor
      · intro h
        have : (d : ℚ) < (n : ℚ) + 2 := by exact_mod_cast h
        nlinarith
      · intro h
        have : (d : ℚ) < (n : ℚ) + 2 := by nlinarith
        exact_mod_cast this
    have h2 : d = n + 2 ↔ (((d : ℤ) - (n : ℤ) - 2 : ℤ) * (d : ℤ) : ℚ) / (n : ℚ) = 0 := by
      rw [div_eq_zero_iff]
      push_cast
      constructor
      · intro h
        left
        have : (d : ℚ) = (n : ℚ) + 2 := by exact_mod_cast h
        nlinarith
      · rintro (h | h)
        · have : (d : ℚ) = (n : ℚ) + 2 := by nlinarith
          exact_mod_cast this
        · linarith
    have h3 : n + 2 < d ↔ 0 < (((d : ℤ) - (n : ℤ) - 2 : ℤ) * (d : ℤ) : ℚ) / (n : ℚ) := by
      rw [lt_div_iff₀ hn_pos, zero_mul]
      push_cast
      constructor
      · intro h
        have : (n : ℚ) + 2 < (d : ℚ) := by exact_mod_cast h
        nlinarith
      · intro h
        have : (n : ℚ) + 2 < (d : ℚ) := by nlinarith
        exact_mod_cast this
    have hn_ge1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hcp : -(d : ℚ) ^ 2 / 1 < -((n : ℚ) + 2) * (d : ℚ) / ((n : ℚ) + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) hn1_pos]
      have hfac : (d : ℚ) ^ 2 * ((n : ℚ) + 1) - ((n : ℚ) + 2) * (d : ℚ) =
          (d : ℚ) * ((n : ℚ) * ((d : ℚ) - 1) + ((d : ℚ) - 2)) := by ring
      have hpos : 0 < (d : ℚ) * ((n : ℚ) * ((d : ℚ) - 1) + ((d : ℚ) - 2)) :=
        mul_pos hd_pos (by nlinarith)
      linarith
    have hpk : -((n : ℚ) + 2) * (d : ℚ) / ((n : ℚ) + 1) <
        (((d : ℤ) - (n : ℤ) - 2 : ℤ) * (d : ℤ) : ℚ) / (n : ℚ) := by
      rw [div_lt_div_iff₀ hn1_pos hn_pos]
      push_cast
      have hfac : ((d : ℚ) - (n : ℚ) - 2) * (d : ℚ) * ((n : ℚ) + 1) +
          ((n : ℚ) + 2) * (d : ℚ) * (n : ℚ) =
          (d : ℚ) * ((n : ℚ) * ((d : ℚ) - 1) + ((d : ℚ) - 2)) := by ring
      have hpos : 0 < (d : ℚ) * ((n : ℚ) * ((d : ℚ) - 1) + ((d : ℚ) - 2)) :=
        mul_pos hd_pos (by nlinarith)
      linarith
    refine ⟨h1, h2, h3, by ring, ?_, hcp, hpk⟩
    push_cast
    ring
