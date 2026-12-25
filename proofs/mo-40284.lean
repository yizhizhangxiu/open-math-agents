import OMAStatements.S_mo_40284

open OMA.S_mo_40284

namespace OMA.P_mo_40284

private lemma finite_of_isZariskiClosed1_ne_univ {k : Type} [Field k] {S : Set k}
    (hS : IsZariskiClosed1 S) (hU : S ≠ Set.univ) : S.Finite := by
  rcases hS with ⟨I, rfl⟩
  have hne : ∃ p ∈ I, p ≠ 0 := by
    by_contra h
    push_neg at h
    apply hU
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    intro p hp
    simp [h p hp]
  rcases hne with ⟨p, hpI, hp0⟩
  classical
  apply (p.roots.toFinset.finite_toSet).subset
  intro x hx
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0]
  exact hx p hpI

end OMA.P_mo_40284

theorem OMA.solution : type_of% @OMA.S_mo_40284.main := by
  intro k _ _
  refine ⟨?_, ?_⟩
  · refine ⟨{MvPolynomial.X 0 - MvPolynomial.X 1}, ?_⟩
    ext q
    simp [sub_eq_zero]
  · intro h
    have h01 : ((0 : k), (1 : k)) ∉ {q : k × k | q.1 = q.2} := by
      simp
    rcases h (0, 1) h01 with ⟨U, V, hU, hV, ⟨h0U, h1V⟩, hdisj⟩
    have hUf : Uᶜ.Finite :=
      OMA.P_mo_40284.finite_of_isZariskiClosed1_ne_univ hU fun heq => by
        have : (0 : k) ∈ Uᶜ := heq ▸ Set.mem_univ 0
        exact this h0U
    have hVf : Vᶜ.Finite :=
      OMA.P_mo_40284.finite_of_isZariskiClosed1_ne_univ hV fun heq => by
        have : (1 : k) ∈ Vᶜ := heq ▸ Set.mem_univ 1
        exact this h1V
    have huniv : (Set.univ : Set k) ⊆ Uᶜ ∪ Vᶜ := by
      intro x _
      by_contra hx
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hx
      exact Set.disjoint_left.mp hdisj (show (x, x) ∈ U ×ˢ V from hx) rfl
    exact Set.infinite_univ ((hUf.union hVf).subset huniv)
