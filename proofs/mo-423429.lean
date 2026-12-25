import OMAStatements.S_mo_423429
import Mathlib

namespace OMA.P_mo_423429

open OMA.S_mo_423429

lemma term_ge_half {m : ℕ} (hm : 2 ≤ m) : (1 / 2 : ℚ) ≤ 1 - 1 / (m : ℚ) := by
  have hm_pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : 1 / (m : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  linarith

lemma term_lt_one {m : ℕ} (hm : 1 ≤ m) : 1 - 1 / (m : ℚ) < 1 := by
  have hm_pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have : 0 < 1 / (m : ℚ) := by positivity
  linarith

lemma term_nonneg {m : ℕ} (hm : 1 ≤ m) : (0 : ℚ) ≤ 1 - 1 / (m : ℚ) := by
  have hm_pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : 1 / (m : ℚ) ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast hm
  linarith

lemma defectSum_ge_half_len (ms : List ℕ) (h : ∀ m ∈ ms, 2 ≤ m) :
    (ms.length : ℚ) / 2 ≤ defectSum ms := by
  induction ms with
  | nil => simp [defectSum]
  | cons a t ih =>
    have ha := term_ge_half (h a (by simp))
    have ht := ih (fun m hm => h m (by simp [hm]))
    simp only [defectSum, List.map_cons, List.sum_cons, List.length_cons] at ht ⊢
    push_cast; linarith

lemma defectSum_lt_len (ms : List ℕ) (hne : ms ≠ []) (h : ∀ m ∈ ms, 1 ≤ m) :
    defectSum ms < (ms.length : ℚ) := by
  induction ms with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    have ha := term_lt_one (h a (by simp))
    cases t with
    | nil =>
      simp only [defectSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_singleton, Nat.cast_one]
      exact ha
    | cons b s =>
      have ht := ih (by simp) (fun m hm => h m (by simp [hm]))
      simp only [defectSum, List.map_cons, List.sum_cons, List.length_cons] at ht ⊢
      push_cast at ht ⊢; linarith

lemma defectSum_nonneg (ms : List ℕ) (h : ∀ m ∈ ms, 1 ≤ m) : 0 ≤ defectSum ms := by
  induction ms with
  | nil => simp [defectSum]
  | cons a t ih =>
    have ha := term_nonneg (h a (by simp))
    have ht := ih (fun m hm => h m (by simp [hm]))
    simp only [defectSum, List.map_cons, List.sum_cons] at ht ⊢; linarith

lemma two_eq_of_ge {a : ℕ} (ha : 2 ≤ a) (h : (1 : ℚ) - 1 / (a : ℚ) = 1 / 2) : a = 2 := by
  have hpos : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
  have he : (a : ℚ) = 2 := by field_simp [ne_of_gt hpos] at h; linarith
  exact_mod_cast he

end OMA.P_mo_423429

open OMA.P_mo_423429 OMA.S_mo_423429 in
theorem OMA.solution : type_of% @OMA.S_mo_423429.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro χ ms hF hpos
    rw [mul_eq_zero]
    constructor
    · rintro (h | h)
      · unfold kodairaDeg at h; linarith
      · linarith
    · intro h; left; unfold kodairaDeg; linarith
  · intro ms h
    constructor
    · intro h0
      have hge := defectSum_ge_half_len ms h
      simp only [kodairaDeg, Int.cast_ofNat, sub_self, zero_add] at h0
      have hl : ms.length = 0 := by
        have : (ms.length : ℚ) ≤ 0 := by linarith
        exact_mod_cast (le_antisymm this (Nat.cast_nonneg _))
      exact List.eq_nil_of_length_eq_zero hl
    · rintro rfl; simp [kodairaDeg, defectSum]
  · intro n ms hFs hms hF
    rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h i
      have hi := h i (Finset.mem_univ i)
      have h0 : ms i - 1 = 0 := (mul_eq_zero.mp hi).resolve_right (ne_of_gt (hF i))
      have := hms i; omega
    · intro h i _; simp [h i]
  · intro ms h
    constructor
    · intro h0
      simp only [kodairaDeg, Int.cast_one] at h0
      have hd : defectSum ms = 1 := by linarith
      have hge := defectSum_ge_half_len ms h
      have hle2 : ms.length ≤ 2 := by
        have : (ms.length : ℚ) ≤ 2 := by linarith
        exact_mod_cast this
      cases ms with
      | nil => simp [defectSum] at hd
      | cons a t =>
        cases t with
        | nil =>
          have hlt := defectSum_lt_len [a] (by simp) (fun m hm => le_trans (by omega) (h m hm))
          simp at hlt; linarith
        | cons b s =>
          cases s with
          | nil =>
            have ha := term_ge_half (h a (by simp))
            have hb := term_ge_half (h b (by simp))
            simp only [defectSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hd
            have ha2 : a = 2 := two_eq_of_ge (h a (by simp)) (by linarith)
            have hb2 : b = 2 := two_eq_of_ge (h b (by simp)) (by linarith)
            subst ha2; subst hb2; rfl
          | cons c u => simp at hle2
    · rintro rfl; norm_num [kodairaDeg, defectSum]
  · intro ms hs h
    constructor
    · intro h0
      simp only [kodairaDeg, Int.cast_zero, zero_sub] at h0
      have hd : defectSum ms = 2 := by linarith
      have hge := defectSum_ge_half_len ms h
      have hle4 : ms.length ≤ 4 := by
        have : (ms.length : ℚ) ≤ 4 := by linarith
        exact_mod_cast this
      have hne : ms ≠ [] := by intro he; subst he; simp [defectSum] at hd
      have hgt2 : 2 < ms.length := by
        have hlt := defectSum_lt_len ms hne (fun m hm => le_trans (by omega) (h m hm))
        have : (2 : ℚ) < ms.length := by linarith
        exact_mod_cast this
      rcases ms with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
      · simp at hgt2
      · simp at hgt2
      · simp at hgt2
      · -- length 3: 1/a + 1/b + 1/c = 1 with 2 ≤ a ≤ b ≤ c
        obtain ⟨hab, hbc, _⟩ := hs
        have ha := h a (by simp); have hb := h b (by simp); have hc := h c (by simp)
        have ha_p : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
        have hb_p : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
        have hc_p : (0 : ℚ) < c := by exact_mod_cast (by omega : 0 < c)
        simp only [defectSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hd
        have hrec : 1 / (a : ℚ) + 1 / (b : ℚ) + 1 / (c : ℚ) = 1 := by linarith
        have ha_le3 : a ≤ 3 := by
          by_contra h4; push Not at h4
          have h1 : 1 / (a : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h4)
          have h2 : 1 / (b : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans h4 hab))
          have h3 : 1 / (c : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans (le_trans h4 hab) hbc))
          linarith
        interval_cases a
        · -- a = 2 => (b - 2)(c - 2) = 4
          have heq : (b : ℚ) * c = 2 * b + 2 * c := by
            norm_num at hrec
            have hbc_ne : (b : ℚ) ≠ 0 := ne_of_gt hb_p
            have hcc_ne : (c : ℚ) ≠ 0 := ne_of_gt hc_p
            field_simp [hbc_ne, hcc_ne] at hrec; linarith
          have hnat : b * c = 2 * b + 2 * c := by exact_mod_cast heq
          have hb_ge3 : 3 ≤ b := by nlinarith
          have hb_le4 : b ≤ 4 := by nlinarith
          interval_cases b
          · left; have hc6 : c = 6 := by omega
            subst hc6; rfl
          · right; left; have hc4 : c = 4 := by omega
            subst hc4; rfl
        · -- a = 3 => b = c = 3
          have heq : 2 * ((b : ℚ) * c) = 3 * b + 3 * c := by
            norm_num at hrec
            have hbc_ne : (b : ℚ) ≠ 0 := ne_of_gt hb_p
            have hcc_ne : (c : ℚ) ≠ 0 := ne_of_gt hc_p
            field_simp [hbc_ne, hcc_ne] at hrec; linarith
          have hnat : 2 * (b * c) = 3 * b + 3 * c := by exact_mod_cast heq
          have hb3 : b = 3 := by nlinarith
          have hc3 : c = 3 := by nlinarith
          right; right; left; subst hb3; subst hc3; rfl
      · -- length 4: all 2
        have ha := term_ge_half (h a (by simp))
        have hb := term_ge_half (h b (by simp))
        have hc := term_ge_half (h c (by simp))
        have hd' := term_ge_half (h d (by simp))
        simp only [defectSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hd
        have ha2 : a = 2 := two_eq_of_ge (h a (by simp)) (by linarith)
        have hb2 : b = 2 := two_eq_of_ge (h b (by simp)) (by linarith)
        have hc2 : c = 2 := two_eq_of_ge (h c (by simp)) (by linarith)
        have hd2 : d = 2 := two_eq_of_ge (h d (by simp)) (by linarith)
        right; right; right; subst ha2; subst hb2; subst hc2; subst hd2; rfl
      · simp [List.length] at hle4; omega
    · rintro (rfl | rfl | rfl | rfl) <;> norm_num [kodairaDeg, defectSum]
  · intro χ ms hχ h
    have hnn := defectSum_nonneg ms h
    unfold kodairaDeg
    have hq : (3 : ℚ) ≤ χ := by exact_mod_cast hχ
    linarith
