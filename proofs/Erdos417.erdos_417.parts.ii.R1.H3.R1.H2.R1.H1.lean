import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H3_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1_H2_R1.H1 := by
  intro s t A ht hsub
  obtain ⟨n, hnt, hmax⟩ := exists_max_image t (fun x => (s.filter (fun k => x ∈ A k)).card) ht
  refine ⟨n, hnt, ?_⟩
  have h1 : ∑ k ∈ s, (A k).card = ∑ k ∈ s, ∑ x ∈ t, if x ∈ A k then 1 else 0 := by
    refine sum_congr rfl fun k hk => ?_
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨fun hx => ⟨hsub k hk hx, hx⟩, fun h => h.2⟩
  have h2 : ∑ k ∈ s, ∑ x ∈ t, (if x ∈ A k then 1 else 0) =
      ∑ x ∈ t, (s.filter (fun k => x ∈ A k)).card := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_boole, Nat.cast_id]
  rw [h1, h2]
  calc
    ∑ x ∈ t, (s.filter (fun k => x ∈ A k)).card
        ≤ ∑ _x ∈ t, (s.filter (fun k => n ∈ A k)).card := sum_le_sum fun x hx => hmax x hx
    _ = t.card * (s.filter (fun k => n ∈ A k)).card := by rw [sum_const, smul_eq_mul]
