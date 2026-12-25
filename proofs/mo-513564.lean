import OMAStatements.S_mo_513564
import Mathlib

open OMA.S_mo_513564

theorem OMA.solution : type_of% @OMA.S_mo_513564.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K A B1 C1 B2 C2 _ _ _ _ _ _ _ _ _ _ _ i1 p1 i2 p2 fB fC hi1 hp1 hex1 hi2 hp2 hex2 hsq1 hsq2
    have hinj_iff : Function.Injective fB ↔ Function.Injective fC := by
      constructor
      · intro hB c1 c2 hc
        obtain ⟨b1, rfl⟩ := hp1 c1
        obtain ⟨b2, rfl⟩ := hp1 c2
        have hker : fB (b1 - b2) ∈ LinearMap.ker p2 := by
          change p2 (fB (b1 - b2)) = 0
          rw [hsq2, map_sub, map_sub, hc, sub_self]
        rw [← hex2] at hker
        obtain ⟨a, ha⟩ := hker
        have hbeq : b1 - b2 = i1 a := hB (by rw [hsq1, ha])
        have h0 : p1 (b1 - b2) = 0 := by
          rw [hbeq]
          change i1 a ∈ LinearMap.ker p1
          rw [← hex1]
          exact LinearMap.mem_range_self i1 a
        rw [map_sub] at h0
        exact sub_eq_zero.mp h0
      · intro hC b1 b2 hb
        have hc0 : p1 (b1 - b2) = 0 := hC (by
          rw [← hsq2, map_sub, hb, sub_self, map_zero, map_zero])
        have hmem : b1 - b2 ∈ LinearMap.range i1 := by rwa [hex1]
        obtain ⟨a, ha⟩ := hmem
        have ha0 : a = 0 := hi2 (by rw [← hsq1, ha, map_sub, hb, sub_self, map_zero])
        rw [ha0, map_zero] at ha
        exact sub_eq_zero.mp ha.symm
    have hsurj_iff : Function.Surjective fB ↔ Function.Surjective fC := by
      constructor
      · intro hB c2
        obtain ⟨b2, rfl⟩ := hp2 c2
        obtain ⟨b1, rfl⟩ := hB b2
        exact ⟨p1 b1, (hsq2 b1).symm⟩
      · intro hC b2
        obtain ⟨c1, hc1⟩ := hC (p2 b2)
        obtain ⟨b1, rfl⟩ := hp1 c1
        have hker : b2 - fB b1 ∈ LinearMap.ker p2 := by
          change p2 (b2 - fB b1) = 0
          rw [map_sub, hsq2, hc1, sub_self]
        rw [← hex2] at hker
        obtain ⟨a, ha⟩ := hker
        refine ⟨b1 + i1 a, ?_⟩
        rw [map_add, hsq1, ha]; abel
    have hker_eq : Nonempty (LinearMap.ker fB ≃ₗ[K] LinearMap.ker fC) := by
      let φ : LinearMap.ker fB →ₗ[K] LinearMap.ker fC :=
        { toFun := fun b => ⟨p1 b.1, by
            change fC (p1 b.1) = 0
            rw [← hsq2, show fB b.1 = 0 from b.2, map_zero]⟩
          map_add' := fun x y => Subtype.ext (map_add p1 x.1 y.1)
          map_smul' := fun r x => Subtype.ext (map_smul p1 r x.1) }
      have hφinj : Function.Injective φ := by
        intro x y hxy
        have h0 : p1 (x.1 - y.1) = 0 := by
          have := congrArg Subtype.val hxy
          change p1 x.1 = p1 y.1 at this
          rw [map_sub, this, sub_self]
        have hmem : x.1 - y.1 ∈ LinearMap.range i1 := by rwa [hex1]
        obtain ⟨a, ha⟩ := hmem
        have ha0 : a = 0 := hi2 (by
          rw [← hsq1, ha, map_sub, show fB x.1 = 0 from x.2, show fB y.1 = 0 from y.2,
            sub_self, map_zero])
        rw [ha0, map_zero] at ha
        exact Subtype.ext (sub_eq_zero.mp ha.symm)
      have hφsurj : Function.Surjective φ := by
        intro ⟨c1, hc1⟩
        obtain ⟨b1, rfl⟩ := hp1 c1
        have hker : fB b1 ∈ LinearMap.ker p2 := by
          change p2 (fB b1) = 0
          rw [hsq2, show fC (p1 b1) = 0 from hc1]
        rw [← hex2] at hker
        obtain ⟨a, ha⟩ := hker
        refine ⟨⟨b1 - i1 a, by
          change fB (b1 - i1 a) = 0
          rw [map_sub, hsq1, ha, sub_self]⟩, Subtype.ext ?_⟩
        change p1 (b1 - i1 a) = p1 b1
        have hpi : p1 (i1 a) = 0 := by
          change i1 a ∈ LinearMap.ker p1
          rw [← hex1]
          exact LinearMap.mem_range_self i1 a
        rw [map_sub, hpi, sub_zero]
      exact ⟨LinearEquiv.ofBijective φ ⟨hφinj, hφsurj⟩⟩
    exact ⟨hinj_iff, hsurj_iff, ⟨fun h => ⟨hinj_iff.mp h.1, hsurj_iff.mp h.2⟩,
      fun h => ⟨hinj_iff.mpr h.1, hsurj_iff.mpr h.2⟩⟩, hker_eq⟩
  · intro K A B1 C1 B2 C2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i1 p1 i2 p2 hi1 hp1 hex1 hi2 hp2 hex2
    constructor
    · have hr := LinearMap.finrank_range_add_finrank_ker p1
      rw [LinearMap.range_eq_top.mpr hp1, finrank_top, ← hex1,
        LinearMap.finrank_range_of_inj hi1] at hr
      omega
    · have hr := LinearMap.finrank_range_add_finrank_ker p2
      rw [LinearMap.range_eq_top.mpr hp2, finrank_top, ← hex2,
        LinearMap.finrank_range_of_inj hi2] at hr
      omega
  · intro K T O _ _ _ _ _ obs W
    rfl
