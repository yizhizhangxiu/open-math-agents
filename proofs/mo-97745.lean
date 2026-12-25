import OMAStatements.S_mo_97745
import Mathlib

open OMA.S_mo_97745

theorem OMA.solution : type_of% @OMA.S_mo_97745.main := by
  have hcount : ∀ k p : ℕ, p ≤ k → gr2Hodge k p = p / 2 + 1 := fun k p hp => by
    unfold gr2Hodge
    have hbij : (Finset.filter (fun q : Fin (k + 1) × Fin (k + 1) =>
        q.2.1 ≤ q.1.1 ∧ q.1.1 + q.2.1 = p) Finset.univ).card = (Finset.range (p / 2 + 1)).card := by
      refine Finset.card_bij (fun q _ => q.2.1) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter] at hq
        rw [Finset.mem_range]
        omega
      · intro q1 hq1 q2 hq2 hb
        rw [Finset.mem_filter] at hq1 hq2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext hb)
      · intro b hb
        rw [Finset.mem_range] at hb
        refine ⟨(⟨p - b, by omega⟩, ⟨b, by omega⟩), ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    rw [hbij, Finset.card_range]
  refine ⟨hcount, ?_, ?_, ?_, fun j => by omega⟩
  · -- (2) Equality-and-strict-increase pattern
    intro k j hjk
    rw [hcount k (2 * j) (by omega), hcount k (2 * j + 1) (by omega), hcount k (2 * j + 2) (by omega)]
    omega
  · -- (3) Poincare duality h^{2k - p, 2k - p} = h^{p, p}
    intro k p hp
    unfold gr2Hodge
    refine Finset.card_bij (fun q _ => (⟨k - q.2.1, by omega⟩, ⟨k - q.1.1, by omega⟩)) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · intro q1 hq1 q2 hq2 heq
      rw [Finset.mem_filter] at hq1 hq2
      have h1 := congr_arg (fun r : Fin (k + 1) × Fin (k + 1) => r.2.1) heq
      have h2 := congr_arg (fun r : Fin (k + 1) × Fin (k + 1) => r.1.1) heq
      dsimp at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨(⟨k - q.2.1, by omega⟩, ⟨k - q.1.1, by omega⟩), ?_, ?_⟩
      · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      · exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · -- (4) Total Euler characteristic = C(k + 2, 2)
    intro k
    have hsum_eq : ∑ p ∈ Finset.range (2 * k + 1), gr2Hodge k p =
        (Finset.filter (fun q : Fin (k + 1) × Fin (k + 1) => q.2.1 ≤ q.1.1) Finset.univ).card := by
      unfold gr2Hodge
      rw [← Finset.card_biUnion]
      · congr 1; ext q
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, _, hle, _⟩; exact hle
        · intro hle; exact ⟨q.1.1 + q.2.1, by omega, hle, rfl⟩
      · intro p1 _ p2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        rw [Finset.mem_filter] at hq1 hq2
        exact hne (hq1.2.2.symm.trans hq2.2.2)
    rw [hsum_eq]
    have htri : (Finset.filter (fun q : Fin (k + 1) × Fin (k + 1) => q.2.1 ≤ q.1.1) Finset.univ).card =
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin (k + 2)))).card := by
      refine Finset.card_bij (fun q _ => {⟨q.2.1, by omega⟩, ⟨q.1.1 + 1, by omega⟩}) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter] at hq
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, Finset.card_pair ?_⟩
        intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
      · intro q1 hq1 q2 hq2 heq
        rw [Finset.mem_filter] at hq1 hq2
        have hm1 : (⟨q1.2.1, by omega⟩ : Fin (k + 2)) ∈
            ({⟨q2.2.1, by omega⟩, ⟨q2.1.1 + 1, by omega⟩} : Finset (Fin (k + 2))) := by
          rw [← heq]; simp
        have hm2 : (⟨q1.1.1 + 1, by omega⟩ : Fin (k + 2)) ∈
            ({⟨q2.2.1, by omega⟩, ⟨q2.1.1 + 1, by omega⟩} : Finset (Fin (k + 2))) := by
          rw [← heq]; simp
        have hn1 : (⟨q2.2.1, by omega⟩ : Fin (k + 2)) ∈
            ({⟨q1.2.1, by omega⟩, ⟨q1.1.1 + 1, by omega⟩} : Finset (Fin (k + 2))) := by
          rw [heq]; simp
        have hn2 : (⟨q2.1.1 + 1, by omega⟩ : Fin (k + 2)) ∈
            ({⟨q1.2.1, by omega⟩, ⟨q1.1.1 + 1, by omega⟩} : Finset (Fin (k + 2))) := by
          rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm1 hm2 hn1 hn2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
        by_cases hlt : x.1 < y.1
        · refine ⟨(⟨y.1 - 1, by omega⟩, ⟨x.1, by omega⟩), ?_, ?_⟩
          · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
          · ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        · have hgt : y.1 < x.1 := by
            have : x.1 ≠ y.1 := fun h => hxy (Fin.ext h); omega
          refine ⟨(⟨x.1 - 1, by omega⟩, ⟨y.1, by omega⟩), ?_, ?_⟩
          · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
          · ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [htri, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
