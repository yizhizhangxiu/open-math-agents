import OMAReductions.R_oeis_a025142_R1_H2_R1

-- Credit: @longvvy

namespace OMA.P_oeis_a025142_R1_H2_R1_H1

open OMA.S_oeis_a025142

private def Z (xs : List ℕ) : ℝ × ℝ :=
  xs.foldr (fun x (r : ℝ × ℝ) => if x = 1 then (1 - r.2, -r.1) else (r.2, r.1)) (0, 0)

private def D (xs : List ℕ) : ℝ :=
  (xs.map (fun x => if x = 2 then (1 : ℝ) else -1)).sum

lemma expand_discrepancy_all (xs : List ℕ) (hxs : ∀ x ∈ xs, x = 1 ∨ x = 2) :
    ((Z xs).1 + (Z xs).2 = 0 ∨ (Z xs).1 + (Z xs).2 = 1) ∧
    D (expand 1 (expand 2 xs)) = -2 * (Z xs).1 - (Z xs).2 ∧
    D (expand 2 (expand 2 xs)) = 2 * (Z xs).1 + (Z xs).2 ∧
    D (expand 1 (expand 1 xs)) = -(Z xs).1 - 2 * (Z xs).2 ∧
    D (expand 2 (expand 1 xs)) = (Z xs).1 + 2 * (Z xs).2 := by
  induction xs with
  | nil =>
    simp [Z, D, expand]
  | cons x xs ih =>
    obtain ⟨hsum, h12, h22, h11, h21⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    rcases hxs x List.mem_cons_self with rfl | rfl <;>
      norm_num [Z, D, expand, List.replicate_succ] at hsum h12 h22 h11 h21 ⊢ <;>
      rcases hsum with hsum | hsum <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      first | left; linarith | right; linarith | linarith

end OMA.P_oeis_a025142_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a025142_R1_H2_R1.H1 := by
  intro xs hxs
  have h := OMA.P_oeis_a025142_R1_H2_R1_H1.expand_discrepancy_all xs hxs
  exact ⟨h.1, h.2.1⟩
