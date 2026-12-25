import OMAStatements.S_mo_142116
import Mathlib

open OMA.S_mo_142116

namespace OMA142116

lemma he2_emb_props (n m : ℕ) (hn : 1 < n) (hnm : n < m) :
    (∀ f : He2 n (n - 1) →ₗ[ℚ] He2 m (n - 1), f = 0) ∧
    (embHe2 n m 0 (genMu n) = genMu m) ∧
    (embHe2 n m (n - 1) (genBeta n) = 0) ∧
    (¬ Function.Injective (embHe2 n m (n - 1))) ∧
    LinearMap.range (embHe2 n m 0) = ⊤ ∧
    LinearMap.ker (embHe2 n m (n - 1)) = ⊤ ∧
    (∀ (k : ℕ) (x : He2 n k), embHe2 n m k (swapAct n k x) = swapAct m k (embHe2 n m k x)) := by
  have hne0 : n - 1 ≠ 0 := by omega
  have hnem : n - 1 ≠ m - 1 := by omega
  have hno : ¬(n - 1 = 0 ∨ n - 1 = m - 1) := by push Not; exact ⟨hne0, hnem⟩
  have hker : LinearMap.ker (embHe2 n m (n - 1)) = ⊤ := by
    ext x; simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    funext ⟨h⟩; exact absurd h hno
  have hbeta_ne : genBeta n ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨Or.inr rfl⟩
    exact one_ne_zero this
  refine ⟨?_, ?_, ?_, ?_, ?_, hker, ?_⟩
  · intro f; apply LinearMap.ext; intro x; funext ⟨h⟩; exact absurd h hno
  · funext _; simp [embHe2, genMu]
  · funext ⟨h⟩; exact absurd h hno
  · intro hinj
    have h0 : embHe2 n m (n - 1) (genBeta n) = embHe2 n m (n - 1) 0 := by
      funext ⟨h⟩; exact absurd h hno
    exact hbeta_ne (hinj h0)
  · ext y; simp only [LinearMap.mem_range, Submodule.mem_top, iff_true]
    exact ⟨fun _ => y ⟨Or.inl rfl⟩, by funext _; simp [embHe2]⟩
  · intro k x; funext _
    by_cases hk : k = 0
    · subst hk; simp [embHe2, swapAct]
    · simp [embHe2, swapAct, hk]

lemma gen_swap_props (n : ℕ) (hn : 2 ≤ n) :
    swapAct n 0 (genMu n) = genMu n ∧
    swapAct n (n - 1) (genBeta n) = ((-1 : ℚ) ^ n) • genBeta n := by
  constructor
  · unfold swapAct; simp
  · unfold swapAct; rw [if_neg (by omega)]

lemma forget_props (n m : ℕ) (_hn : 1 < n) (_hnm : n < m) (K : Type*) [CommRing K]
    (G : ZGradedCommAlg.{u} K) (_P : GerstenhaberStr m G) :
    ∃ Q : GerstenhaberStr n G,
      (∀ {p q : ℤ} (a : G.A p) (b : G.A q), Q.br a b = (G.instACG (p + q + ((n : ℤ) - 1))).zero) ∧
      (∀ (G' : ZGradedCommAlg.{u} K) (f : ∀ d : ℤ, G.A d → G'.A d),
        (∀ d, f d (G.instACG d).zero = (G'.instACG d).zero) →
        ∀ {p q : ℤ} (a : G.A p) (b : G.A q),
          f (p + q + ((n : ℤ) - 1)) (Q.br a b) = (zeroBracket n G').br (f p a) (f q b)) :=
  ⟨zeroBracket n G, fun _ _ => rfl, fun _ f hf _ _ _ _ => hf _⟩

end OMA142116

theorem OMA.solution : type_of% @OMA.S_mo_142116.main :=
  ⟨OMA142116.he2_emb_props, OMA142116.gen_swap_props, OMA142116.forget_props⟩
