import Arche.Lessons.First.G1Affine.Meet

set_option autoImplicit false

namespace Arche.Developments.WhenFlatsMeet.Claim6

/-!
Certificate for the claim `m6` of `dev.geo.affine.meet.when-flats-meet`, stated in the section "How
much room do two flats need?" and its part "Where does the extra one come from?".

The space `V` is put at the height 1 in `V × K`: a point `p` becomes `(p, 1)` and a shift `v`
becomes `(v, 0)`. The second entry of a vector is its height. `flat P W` is the flat `P + W`,
defined in the certificate of `geo.affine.meet`, for the vector space `V` as a space of points.
-/

open Module Arche.Lessons.First.G1Affine.Meet

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The subspace `F^` of `V × K`: the span of the vectors `(p, 1)` with `p ∈ F`. -/
def hat (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (F : Set V) :
    Submodule K (V × K) :=
  Submodule.span K {x | ∃ p ∈ F, x = (p, 1)}

/-- `J` is the smallest flat that contains `F` and `G`. -/
def IsJoin (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (F G J : Set V) : Prop :=
  IsLeast {H : Set V | IsFlat K H ∧ F ⊆ H ∧ G ⊆ H} J

theorem hat_mono {F G : Set V} (h : F ⊆ G) : hat K F ≤ hat K G :=
  Submodule.span_mono fun _ ⟨p, hp, hx⟩ => ⟨p, h hp, hx⟩

theorem mem_hat_of_mem {F : Set V} {p : V} (hp : p ∈ F) : ((p, 1) : V × K) ∈ hat K F :=
  Submodule.subset_span ⟨p, hp, rfl⟩

/-- The span of `P + U` at the height 1 consists of the vectors `(h P + u, h)` with `u ∈ U`. -/
theorem mem_hat {P : V} {U : Submodule K V} {x : V × K} :
    x ∈ hat K (flat P U) ↔ x.1 - x.2 • P ∈ U := by
  constructor
  · let f : V × K →ₗ[K] V := LinearMap.fst K V K - (LinearMap.snd K V K).smulRight P
    have h : hat K (flat P U) ≤ U.comap f := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      have : p - P ∈ U := mem_flat.1 hp
      simpa [f] using this
    exact fun hx => h hx
  · intro hx
    have h1 : ((x.1 - x.2 • P + P, 1) : V × K) ∈ hat K (flat P U) :=
      mem_hat_of_mem ⟨_, hx, rfl⟩
    have h2 : ((P, 1) : V × K) ∈ hat K (flat P U) := mem_hat_of_mem (self_mem_flat P U)
    have h3 := add_mem (sub_mem h1 h2) (Submodule.smul_mem _ x.2 h2)
    convert h3 using 1
    ext <;> simp

/-- The vectors of the height 0 are the shifts of the flat. -/
theorem height_zero {P : V} {U : Submodule K V} {x : V × K} :
    x ∈ hat K (flat P U) ∧ x.2 = 0 ↔ ∃ u ∈ U, x = (u, 0) := by
  constructor
  · rintro ⟨hx, h0⟩
    rw [mem_hat, h0, zero_smul, sub_zero] at hx
    exact ⟨x.1, hx, Prod.ext rfl h0⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mem_hat.2 (by simpa using hu), rfl⟩

/-- `F^` consists of the shifts and one more dimension, spanned by the point `P`. -/
theorem hat_eq (P : V) (U : Submodule K V) :
    hat K (flat P U) = U.map (LinearMap.inl K V K) ⊔ K ∙ ((P, 1) : V × K) := by
  refine le_antisymm (fun x hx => ?_) (sup_le ?_ ?_)
  · have e : x = (x.1 - x.2 • P, 0) + x.2 • ((P, 1) : V × K) := by ext <;> simp
    rw [e]
    exact add_mem (Submodule.mem_sup_left ⟨_, mem_hat.1 hx, rfl⟩)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  · rintro _ ⟨u, hu, rfl⟩
    exact (height_zero.2 ⟨u, hu, rfl⟩).1
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hat_of_mem (self_mem_flat P U))

theorem finrank_shifts (U : Submodule K V) :
    finrank K (U.map (LinearMap.inl K V K)) = finrank K U :=
  (Submodule.equivMapOfInjective _ LinearMap.inl_injective U).finrank_eq.symm

theorem finite_hat (P : V) (U : Submodule K V) [FiniteDimensional K U] :
    FiniteDimensional K (hat K (flat P U)) := by
  rw [hat_eq]; infer_instance

theorem finrank_hat (P : V) (U : Submodule K V) [FiniteDimensional K U] :
    finrank K (hat K (flat P U)) = finrank K U + 1 := by
  rw [hat_eq, finrank_add_line, finrank_shifts]
  rintro ⟨u, -, hu⟩
  exact zero_ne_one (congrArg Prod.snd hu)

/-- The join of `F` and `G` spans `F^ + G^`: the points of `F^ + G^` at the height 1 form a flat that
contains `F` and `G`. -/
theorem hat_join {P Q : V} {U W : Submodule K V} {J : Set V}
    (hJ : IsJoin K (flat P U) (flat Q W) J) :
    hat K (flat P U) ⊔ hat K (flat Q W) = hat K J := by
  refine le_antisymm (sup_le (hat_mono hJ.1.2.1) (hat_mono hJ.1.2.2)) ?_
  let S := hat K (flat P U) ⊔ hat K (flat Q W)
  have hP : ((P, 1) : V × K) ∈ S := Submodule.mem_sup_left (mem_hat_of_mem (self_mem_flat P U))
  -- the points at the height 1 are `P + D`, where `D` consists of the shifts in `S`
  have e : ∀ R : V, R ∈ flat P (S.comap (LinearMap.inl K V K)) ↔ ((R, 1) : V × K) ∈ S := by
    intro R
    have h : ((R, 1) : V × K) = (R - P, 0) + (P, 1) := by ext <;> simp
    rw [mem_flat, h, S.add_mem_iff_left hP]
    rfl
  have hle : J ⊆ flat P (S.comap (LinearMap.inl K V K)) := hJ.2 ⟨⟨P, _, rfl⟩,
    fun R hR => (e R).2 (Submodule.mem_sup_left (mem_hat_of_mem hR)),
    fun R hR => (e R).2 (Submodule.mem_sup_right (mem_hat_of_mem hR))⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨R, hR, rfl⟩
  exact (e R).1 (hle hR)

/-- Divide a vector by its height, and it is a point. -/
theorem div_height {P : V} {U : Submodule K V} {x : V × K} (hx : x ∈ hat K (flat P U))
    (h : x.2 ≠ 0) : x.2⁻¹ • x.1 ∈ flat P U := by
  rw [mem_flat]
  have := U.smul_mem x.2⁻¹ (mem_hat.1 hx)
  rwa [smul_sub, inv_smul_smul₀ h] at this

theorem common_point {P Q : V} {U W : Submodule K V} {x : V × K}
    (hx : x ∈ hat K (flat P U) ⊓ hat K (flat Q W)) (h : x.2 ≠ 0) :
    ∃ R ∈ flat P U ∩ flat Q W, x.2⁻¹ • x = (R, 1) :=
  ⟨x.2⁻¹ • x.1, ⟨div_height hx.1 h, div_height hx.2 h⟩, Prod.ext rfl (inv_mul_cancel₀ h)⟩

theorem inf_of_meet {P Q : V} {U W : Submodule K V} (h : (flat P U ∩ flat Q W).Nonempty) :
    hat K (flat P U) ⊓ hat K (flat Q W) = hat K (flat P U ∩ flat Q W) := by
  obtain ⟨R, hR⟩ := h
  rw [inter_eq hR.1 hR.2, flat_eq_of_mem hR.1, flat_eq_of_mem hR.2]
  ext x
  simp only [Submodule.mem_inf, mem_hat]

theorem inf_of_not_meet {P Q : V} {U W : Submodule K V}
    (h : ¬ (flat P U ∩ flat Q W).Nonempty) :
    hat K (flat P U) ⊓ hat K (flat Q W) = (U ⊓ W).map (LinearMap.inl K V K) := by
  ext x
  constructor
  · intro hx
    have h0 : x.2 = 0 := by
      by_contra h0
      obtain ⟨R, hR, -⟩ := common_point hx h0
      exact h ⟨R, hR⟩
    obtain ⟨u, hu, rfl⟩ := height_zero.1 ⟨hx.1, h0⟩
    obtain ⟨w, hw, e⟩ := height_zero.1 ⟨hx.2, h0⟩
    obtain rfl : u = w := congrArg Prod.fst e
    exact ⟨u, ⟨hu, hw⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(height_zero.2 ⟨u, hu.1, rfl⟩).1, (height_zero.2 ⟨u, hu.2, rfl⟩).1⟩

theorem finrank_inf_of_meet {P Q : V} {U W : Submodule K V} [FiniteDimensional K U]
    (h : (flat P U ∩ flat Q W).Nonempty) :
    finrank K ↥(hat K (flat P U) ⊓ hat K (flat Q W)) = finrank K ↥(U ⊓ W) + 1 := by
  rw [inf_of_meet h]
  obtain ⟨R, hR⟩ := h
  have : FiniteDimensional K ↥(U ⊓ W) := Submodule.finiteDimensional_inf_left U W
  rw [inter_eq hR.1 hR.2, finrank_hat]

/-- The one formula for the subspaces of `V × K`, read for the flats. `D` is the direction of the
join. -/
theorem finrank_join {P Q R : V} {U W D : Submodule K V} [FiniteDimensional K U]
    [FiniteDimensional K W] (hJ : IsJoin K (flat P U) (flat Q W) (flat R D)) :
    FiniteDimensional K D ∧
      finrank K D + finrank K ↥(hat K (flat P U) ⊓ hat K (flat Q W)) =
        finrank K U + finrank K W + 1 := by
  have := finite_hat P U
  have := finite_hat Q W
  have h1 := finrank_sum (hat K (flat P U)) (hat K (flat Q W))
  have hfin : FiniteDimensional K ↥(hat K (flat P U) ⊔ hat K (flat Q W)) := inferInstance
  rw [hat_join hJ] at h1 hfin
  have hD : FiniteDimensional K D := by
    have h2 : D.map (LinearMap.inl K V K) ≤ hat K (flat R D) := hat_eq R D ▸ le_sup_left
    have := Submodule.finiteDimensional_of_le h2
    exact Module.Finite.equiv
      (Submodule.equivMapOfInjective (LinearMap.inl K V K) LinearMap.inl_injective D).symm
  rw [finrank_hat, finrank_hat, finrank_hat] at h1
  exact ⟨hD, by omega⟩

end

/-- The claim `m6`. -/
theorem certificate (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (P Q : V)
    (U W : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K W] :
    -- `dim F^ = dim U + 1`, and the vectors of `F^` with the height 0 are the `(u, 0)`
    (FiniteDimensional K (hat K (flat P U)) ∧ finrank K (hat K (flat P U)) = finrank K U + 1 ∧
      ∀ x : V × K, x ∈ hat K (flat P U) ∧ x.2 = 0 ↔ ∃ u ∈ U, x = (u, 0)) ∧
    -- there is a smallest flat `J` that contains `F` and `G`, and it spans `F^ + G^`
    ((∃ J, IsJoin K (flat P U) (flat Q W) J) ∧
      ∀ J, IsJoin K (flat P U) (flat Q W) J →
        hat K (flat P U) ⊔ hat K (flat Q W) = hat K J) ∧
    -- a vector of `F^ ∩ G^` with a height other than 0, divided by it, is a common point
    (∀ x ∈ hat K (flat P U) ⊓ hat K (flat Q W), x.2 ≠ 0 →
      ∃ R ∈ flat P U ∩ flat Q W, x.2⁻¹ • x = (R, 1)) ∧
    -- if `F` and `G` meet
    ((flat P U ∩ flat Q W).Nonempty →
      hat K (flat P U) ⊓ hat K (flat Q W) = hat K (flat P U ∩ flat Q W) ∧
      finrank K ↥(hat K (flat P U) ⊓ hat K (flat Q W)) = finrank K ↥(U ⊓ W) + 1 ∧
      ∀ (R : V) (D : Submodule K V), IsJoin K (flat P U) (flat Q W) (flat R D) →
        FiniteDimensional K D ∧
        finrank K D + finrank K ↥(U ⊓ W) = finrank K U + finrank K W) ∧
    -- if they do not meet
    (flat P U ∩ flat Q W = ∅ →
      (∀ x : V × K, x ∈ hat K (flat P U) ⊓ hat K (flat Q W) ↔ ∃ v ∈ U ⊓ W, x = (v, 0)) ∧
      ∀ (R : V) (D : Submodule K V), IsJoin K (flat P U) (flat Q W) (flat R D) →
        FiniteDimensional K D ∧
        finrank K D + finrank K ↥(U ⊓ W) = finrank K U + finrank K W + 1) := by
  refine ⟨⟨finite_hat P U, finrank_hat P U, fun x => height_zero⟩,
    ⟨⟨_, join_isLeast P Q U W⟩, fun J hJ => hat_join hJ⟩, fun x hx h => common_point hx h,
    fun h => ⟨inf_of_meet h, finrank_inf_of_meet h, fun R D hJ => ?_⟩, fun h => ?_⟩
  · obtain ⟨hD, h1⟩ := finrank_join hJ
    rw [finrank_inf_of_meet h] at h1
    exact ⟨hD, by omega⟩
  · have h0 := inf_of_not_meet (Set.not_nonempty_iff_eq_empty.2 h)
    refine ⟨fun x => ?_, fun R D hJ => ?_⟩
    · rw [h0]
      exact ⟨fun ⟨v, hv, e⟩ => ⟨v, hv, e.symm⟩, fun ⟨v, hv, e⟩ => ⟨v, hv, e.symm⟩⟩
    · obtain ⟨hD, h1⟩ := finrank_join hJ
      rw [h0, finrank_shifts] at h1
      exact ⟨hD, h1⟩

end Arche.Developments.WhenFlatsMeet.Claim6
