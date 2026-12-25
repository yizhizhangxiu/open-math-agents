import OMAStatements.S_mo_439285

/-!
Source: https://mathoverflow.net/questions/439285
Credit: @Kay0k1
-/

theorem OMA.solution : type_of% @OMA.S_mo_439285.main := by
  intro V0 V1 V2 _ _ _ _ _ _ _ _ _ d0 d1 hcomp
  dsimp only
  set Δ := OMA.S_mo_439285.hodgeLaplacian d0 d1
  have hinner_lap : ∀ x : V1,
      inner ℝ (Δ x) x = ‖LinearMap.adjoint d0 x‖ ^ 2 + ‖d1 x‖ ^ 2 := by
    intro x
    change inner ℝ (d0 (LinearMap.adjoint d0 x) + LinearMap.adjoint d1 (d1 x)) x = _
    rw [inner_add_left]
    rw [← LinearMap.adjoint_inner_right d0 (LinearMap.adjoint d0 x) x]
    rw [real_inner_comm x (LinearMap.adjoint d1 (d1 x))]
    rw [LinearMap.adjoint_inner_right d1 x (d1 x)]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hker : LinearMap.ker Δ = LinearMap.ker d1 ⊓ LinearMap.ker (LinearMap.adjoint d0) := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_inf]
    constructor
    · intro hx
      have h0 : inner ℝ (Δ x) x = 0 := by rw [hx, inner_zero_left]
      rw [hinner_lap] at h0
      have ha : ‖LinearMap.adjoint d0 x‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖LinearMap.adjoint d0 x‖, sq_nonneg ‖d1 x‖]
      have hb : ‖d1 x‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖LinearMap.adjoint d0 x‖, sq_nonneg ‖d1 x‖]
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hb), norm_eq_zero.mp (sq_eq_zero_iff.mp ha)⟩
    · rintro ⟨h1, h0⟩
      change d0 (LinearMap.adjoint d0 x) + LinearMap.adjoint d1 (d1 x) = 0
      simp [h0, h1]
  have horth_hd0 : ∀ u ∈ LinearMap.ker Δ, ∀ v ∈ LinearMap.range d0, inner ℝ u v = 0 := by
    intro u hu v hv
    rw [hker] at hu
    rcases hv with ⟨a, rfl⟩
    rw [real_inner_comm]
    rw [← LinearMap.adjoint_inner_right d0 a u]
    have h0 : LinearMap.adjoint d0 u = 0 := hu.2
    simp [h0]
  have horth_hd1 : ∀ u ∈ LinearMap.ker Δ, ∀ w ∈ LinearMap.range (LinearMap.adjoint d1),
      inner ℝ u w = 0 := by
    intro u hu w hw
    rw [hker] at hu
    rcases hw with ⟨c, rfl⟩
    rw [LinearMap.adjoint_inner_right d1 u c]
    have h1 : d1 u = 0 := hu.1
    simp [h1]
  have horth_01 : ∀ v ∈ LinearMap.range d0, ∀ w ∈ LinearMap.range (LinearMap.adjoint d1),
      inner ℝ v w = 0 := by
    intro v hv w hw
    rcases hv with ⟨a, rfl⟩
    rcases hw with ⟨c, rfl⟩
    rw [LinearMap.adjoint_inner_right d1 (d0 a) c]
    have h0 : d1 (d0 a) = 0 := by
      have := congrArg (fun f : V0 →ₗ[ℝ] V2 => f a) hcomp
      simpa using this
    simp [h0]
  have hsup : LinearMap.ker Δ ⊔ LinearMap.range d0 ⊔ LinearMap.range (LinearMap.adjoint d1) = ⊤ := by
    set S := LinearMap.ker Δ ⊔ LinearMap.range d0 ⊔ LinearMap.range (LinearMap.adjoint d1)
    have hSorth : Sᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hΔx : x ∈ LinearMap.ker Δ := by
        rw [LinearMap.mem_ker]
        have hx1 : x ∈ (LinearMap.range d0)ᗮ := by
          intro v hv
          exact hx v (Submodule.mem_sup_left (Submodule.mem_sup_right hv))
        have hx2 : x ∈ (LinearMap.range (LinearMap.adjoint d1))ᗮ := by
          intro w hw
          exact hx w (Submodule.mem_sup_right hw)
        have h0 : LinearMap.adjoint d0 x = 0 := by
          apply ext_inner_left ℝ
          intro a
          rw [LinearMap.adjoint_inner_right d0 a x, inner_zero_right]
          exact hx1 (d0 a) ⟨a, rfl⟩
        have h1 : d1 x = 0 := by
          apply ext_inner_right ℝ
          intro c
          rw [← LinearMap.adjoint_inner_right d1 x c, inner_zero_left]
          rw [real_inner_comm]
          exact hx2 (LinearMap.adjoint d1 c) ⟨c, rfl⟩
        change d0 (LinearMap.adjoint d0 x) + LinearMap.adjoint d1 (d1 x) = 0
        simp [h0, h1]
      have hx_in_S : x ∈ S := Submodule.mem_sup_left (Submodule.mem_sup_left hΔx)
      have hxx : inner ℝ x x = 0 := hx x hx_in_S
      exact inner_self_eq_zero.mp hxx
    have := Submodule.orthogonal_orthogonal S
    rw [hSorth, Submodule.bot_orthogonal_eq_top] at this
    exact this.symm
  have hell : LinearMap.ker d1 = LinearMap.range d0 ↔ Function.Injective Δ := by
    rw [← LinearMap.ker_eq_bot, hker]
    constructor
    · intro hex
      rw [hex]
      rw [Submodule.eq_bot_iff]
      intro x ⟨hx_rng, hx_adj⟩
      rcases hx_rng with ⟨a, rfl⟩
      have hxx : inner ℝ (d0 a) (d0 a) = 0 := by
        rw [← LinearMap.adjoint_inner_right d0 a (d0 a)]
        simp [LinearMap.mem_ker.mp hx_adj]
      exact inner_self_eq_zero.mp hxx
    · intro hbot
      apply le_antisymm
      · intro x hx1
        have hx_in : x ∈ LinearMap.ker Δ ⊔ LinearMap.range d0 ⊔ LinearMap.range (LinearMap.adjoint d1) := by
          rw [hsup]; trivial
        have hkerΔ : LinearMap.ker Δ = ⊥ := by rw [hker]; exact hbot
        rw [hkerΔ, bot_sup_eq] at hx_in
        rcases Submodule.mem_sup.mp hx_in with ⟨v, hv, w, hw, hvw⟩
        have hw0 : w = 0 := by
          have hv1 : d1 v = 0 := by
            rcases hv with ⟨a, rfl⟩
            have := congrArg (fun f : V0 →ₗ[ℝ] V2 => f a) hcomp
            simpa using this
          have hw1 : d1 w = 0 := by
            have := congrArg d1 hvw
            simp [map_add, hv1, LinearMap.mem_ker.mp hx1] at this
            exact this
          rcases hw with ⟨c, rfl⟩
          have hww : inner ℝ (LinearMap.adjoint d1 c) (LinearMap.adjoint d1 c) = 0 := by
            rw [LinearMap.adjoint_inner_right d1 (LinearMap.adjoint d1 c) c]
            simp [hw1]
          exact inner_self_eq_zero.mp hww
        rw [← hvw, hw0, add_zero]
        exact hv
      · rintro _ ⟨a, rfl⟩
        rw [LinearMap.mem_ker]
        have := congrArg (fun f : V0 →ₗ[ℝ] V2 => f a) hcomp
        simpa using this
  exact ⟨hker, horth_hd0, horth_hd1, horth_01, hsup, hell⟩
