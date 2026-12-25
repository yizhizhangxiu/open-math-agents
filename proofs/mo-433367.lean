import OMAStatements.S_mo_433367
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433367.main := by
  constructor
  · intro ℓ A _
    dsimp only
    refine ⟨⟨fun _ ↦ by simp, fun _ ↦ by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
      exact ⟨fun n ↦ by simp [smul_add, hx1 n, hy1 n], fun n ↦ by simp [smul_add, hx2 n, hy2 n]⟩
    · intro x ⟨hx1, hx2⟩
      exact ⟨fun n ↦ by simp [smul_neg, hx1 n], fun n ↦ by simp [smul_neg, hx2 n]⟩
    · intro x ⟨hx1, _⟩; simpa using hx1 0
    · intro x ⟨_, hx2⟩ n k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, mul_smul, show n + (m + 1) = (n + m) + 1 by omega, hx2 (n + m), ih]
    · intro x ⟨_, hx2⟩ hℓ0
      funext n
      have h := congrFun hℓ0 (n + 1)
      change ℓ • x (n + 1) = 0 at h
      rw [hx2 n] at h
      exact h
  · intro K Ω T _ _ _ _ _ _ _ P hL hR
    have hinj : Function.Injective P := by
      rw [injective_iff_map_eq_zero]
      intro ω h0
      exact hL ω fun t ↦ congrArg (fun f : Module.Dual K T ↦ f t) h0
    have hle1 : Module.finrank K Ω ≤ Module.finrank K T := by
      calc Module.finrank K Ω ≤ Module.finrank K (Module.Dual K T) :=
            LinearMap.finrank_le_finrank_of_injective hinj
        _ = Module.finrank K T := Subspace.dual_finrank_eq
    have hinjR : Function.Injective P.flip := by
      rw [injective_iff_map_eq_zero]
      intro t h0
      exact hR t fun ω ↦ congrArg (fun f : Module.Dual K Ω ↦ f ω) h0
    have hle2 : Module.finrank K T ≤ Module.finrank K Ω := by
      calc Module.finrank K T ≤ Module.finrank K (Module.Dual K Ω) :=
            LinearMap.finrank_le_finrank_of_injective hinjR
        _ = Module.finrank K Ω := Subspace.dual_finrank_eq
    have heq : Module.finrank K Ω = Module.finrank K T := le_antisymm hle1 hle2
    have hdim : Module.finrank K Ω = Module.finrank K (Module.Dual K T) := by
      rw [Subspace.dual_finrank_eq, heq]
    have hsurj : Function.Surjective P :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    exact ⟨⟨LinearEquiv.ofBijective P ⟨hinj, hsurj⟩⟩, heq⟩
