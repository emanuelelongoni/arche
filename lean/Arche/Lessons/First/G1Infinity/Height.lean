import Arche.Lessons.First.G1Affine.Meet
import Arche.Lessons.First.G1Infinity.Dimension

set_option autoImplicit false

/-!
An affine space with its points at infinity (`geo.infinity.height.proof`).

An affine space `X` with the direction `V` over a field `K` is Mathlib's `AddTorsor V X`;
`v +ᵥ P` is the point `P + v` and `Q -ᵥ P` is the vector `Q - P`. The flat `P + U` of `X` is
`flat P U` of the file `G1Affine/Meet`, and the flat `ℙ(U)` of a projective space is `projFlat U` of
the file `Dimension`. The vector space `W` is `K × V`; the height of `(t, v)` is `t`.
-/

namespace Arche.Lessons.First.G1Infinity.Height

open Module LinearAlgebra.Projectivization Dimension
open G1Affine.Meet (flat IsFlat Parallel mem_flat self_mem_flat direction_unique)

section Definitions
variable (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- `ι(P) = (1, P - O)`. -/
def lift (O P : X) : K × V := (1, P -ᵥ O)

variable {K} in
omit [Module K V] in
/-- A vector whose height is not 0 is not 0. -/
theorem ne_zero_of_height {w : K × V} (h : w.1 ≠ 0) : w ≠ 0 := fun h0 => h (by rw [h0]; rfl)

omit [Module K V] in
theorem lift_ne_zero (O P : X) : lift K O P ≠ 0 := ne_zero_of_height one_ne_zero

/-- The point `P̂ = K ι(P)` of `ℙ(W)`. -/
def hat (O P : X) : ℙ K (K × V) := Projectivization.mk K (lift K O P) (lift_ne_zero K O P)

variable {K} in
omit [Module K V] in
theorem inf_ne_zero {v : V} (hv : v ≠ 0) : ((0, v) : K × V) ≠ 0 :=
  fun h => hv (congrArg Prod.snd h)

/-- The point `K(0, v)`, for `v ≠ 0`. -/
def atInfinity (v : V) (hv : v ≠ 0) : ℙ K (K × V) := Projectivization.mk K (0, v) (inf_ne_zero hv)

variable {K} in
/-- The subspace `{0} × U` of `K × V`. -/
def level (U : Submodule K V) : Submodule K (K × V) := (⊥ : Submodule K K).prod U

variable (V) in
/-- `H_∞ = ℙ({0} × V)`. -/
def hInf : Set (ℙ K (K × V)) := projFlat (level (⊤ : Submodule K V))

variable {K} in
/-- The subspace `K ι(P) + ({0} × U)` of `K × V`. -/
def cone (O P : X) (U : Submodule K V) : Submodule K (K × V) := K ∙ lift K O P ⊔ level U

/-- The flat `F̂`, written so that it depends only on the set `F`: the flat of the subspace that is
spanned by the vectors `ι(Q)` with `Q ∈ F`. By `hatFlat_eq` it is `ℙ(K ι(P) + ({0} × U))` for
`F = P + U`, as in the prose, for every choice of `P` in `F`. -/
def hatFlat (O : X) (F : Set X) : Set (ℙ K (K × V)) :=
  projFlat (Submodule.span K (lift K O '' F))

end Definitions

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

theorem mem_level {U : Submodule K V} {w : K × V} : w ∈ level U ↔ w.1 = 0 ∧ w.2 ∈ U := by
  rw [level, Submodule.mem_prod, Submodule.mem_bot]

theorem mk_mem_hInf {w : K × V} (hw : w ≠ 0) :
    Projectivization.mk K w hw ∈ hInf K V ↔ w.1 = 0 := by
  rw [hInf, mk_mem, mem_level]
  exact and_iff_left Submodule.mem_top

/-! ### Step 1: points -/

/-- If the height `t` of `w = (t, v)` is not 0, then `Kw = P̂` for `P = O + t⁻¹v`. -/
theorem mk_eq_hat (O : X) {w : K × V} (hw : w ≠ 0) (ht : w.1 ≠ 0) :
    Projectivization.mk K w hw = hat K O ((w.1⁻¹ • w.2) +ᵥ O) := by
  refine (Projectivization.mk_eq_mk_iff' K _ _ hw _).2 ⟨w.1, ?_⟩
  ext
  · simp [lift]
  · simp [lift, smul_smul, ht]

/-- `P̂` contains only one vector of height 1, so `P̂` determines `P`. -/
theorem hat_injective (O : X) : Function.Injective (hat K O : X → ℙ K (K × V)) := by
  intro P Q h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
  have h1 : a = 1 := by simpa [lift] using congrArg Prod.fst ha
  have h2 : a • (Q -ᵥ O) = P -ᵥ O := congrArg Prod.snd ha
  rw [h1, one_smul] at h2
  exact (vsub_left_cancel h2).symm

theorem hat_not_mem_hInf (O P : X) : hat K O P ∉ hInf K V := by
  rw [hat, mk_mem_hInf]
  exact one_ne_zero

theorem hat_bijOn (O : X) : Set.BijOn (hat K O) Set.univ (hInf K V)ᶜ := by
  refine ⟨fun P _ => hat_not_mem_hInf O P, (hat_injective O).injOn, ?_⟩
  intro p hp
  induction p using Projectivization.ind with
  | h w hw =>
    exact ⟨_, trivial, (mk_eq_hat O hw (fun h => hp ((mk_mem_hInf hw).2 h))).symm⟩

/-- If the height of `w` is 0, then `Kw = K(0, v)`. -/
theorem hInf_eq : hInf K V = {p | ∃ (v : V) (hv : v ≠ 0), p = atInfinity K v hv} := by
  ext p
  constructor
  · rintro ⟨⟨t, v⟩, hw, h, rfl⟩
    obtain rfl : t = 0 := (mem_level.1 h).1
    exact ⟨v, fun h => hw (by rw [h]; rfl), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (mk_mem_hInf _).2 rfl

/-- The point `K(0, v)` corresponds to the direction `Kv`. -/
theorem atInfinity_eq_iff {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    atInfinity K v hv = atInfinity K w hw ↔ K ∙ v = K ∙ w := by
  rw [atInfinity, atInfinity, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have h : a • w = v := congrArg Prod.snd ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hv (by rw [← h, zero_smul])
    rw [← h]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha0) w
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_span_singleton_self v)
    exact ⟨a, by ext <;> simp [ha]⟩

/-- `H_∞` is a hyperplane: it belongs to the kernel of the height. -/
theorem hInf_isHyperplane : IsHyperplane (hInf K V) := by
  refine ⟨LinearMap.fst K K V, fun h => ?_, ?_⟩
  · simpa using LinearMap.congr_fun h (1, 0)
  · refine congrArg projFlat (Submodule.ext fun w => ?_)
    rw [mem_level, LinearMap.mem_ker, LinearMap.fst_apply]
    exact and_iff_left Submodule.mem_top

/-! ### Step 2: flats of the affine space -/

/-- The vectors of `K ι(P) + ({0} × U)` have the form `(t, t(P - O) + u)` with `u ∈ U`. -/
theorem mem_cone {O P : X} {U : Submodule K V} {w : K × V} :
    w ∈ cone O P U ↔ ∃ u ∈ U, w = (w.1, w.1 • (P -ᵥ O) + u) := by
  rw [cone, Submodule.mem_sup]
  constructor
  · rintro ⟨_, hy, ⟨s, u⟩, hz, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨rfl, hu⟩ := mem_level.1 hz
    exact ⟨u, hu, by simp [lift]⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨w.1 • lift K O P, Submodule.mem_span_singleton.2 ⟨_, rfl⟩, (0, u),
      mem_level.2 ⟨rfl, hu⟩, ?_⟩
    rw [h]
    simp [lift]

/-- For the height 1 these are the vectors `ι(P + u)`. -/
theorem lift_mem_cone {O P Q : X} {U : Submodule K V} :
    lift K O Q ∈ cone O P U ↔ Q ∈ flat P U := by
  rw [mem_cone, mem_flat]
  constructor
  · rintro ⟨u, hu, h⟩
    have h2 : Q -ᵥ O = (1 : K) • (P -ᵥ O) + u := congrArg Prod.snd h
    rw [one_smul] at h2
    rwa [← vsub_sub_vsub_cancel_right Q P O, h2, add_sub_cancel_left]
  · intro h
    refine ⟨_, h, ?_⟩
    ext
    · rfl
    · change Q -ᵥ O = (1 : K) • (P -ᵥ O) + (Q -ᵥ P)
      rw [one_smul, add_comm, vsub_add_vsub_cancel]

/-- For the height 0 these are the vectors `(0, u)`. -/
theorem inf_mem_cone {O P : X} {U : Submodule K V} {v : V} :
    ((0, v) : K × V) ∈ cone O P U ↔ v ∈ U := by
  rw [mem_cone]
  constructor
  · rintro ⟨u, hu, h⟩
    have h2 : v = (0 : K) • (P -ᵥ O) + u := congrArg Prod.snd h
    rwa [h2, zero_smul, zero_add]
  · exact fun h => ⟨v, h, by simp⟩

/-- `F̂ = ℙ(K ι(P) + ({0} × U))` for `F = P + U`, for every choice of `P` in `F`. -/
theorem hatFlat_eq (O P : X) (U : Submodule K V) :
    hatFlat K O (flat P U) = projFlat (cone O P U) := by
  refine congrArg projFlat (le_antisymm (Submodule.span_le.2 ?_) (sup_le ?_ ?_))
  · rintro _ ⟨Q, hQ, rfl⟩
    exact lift_mem_cone.2 hQ
  · exact Submodule.span_mono
      (Set.singleton_subset_iff.2 ⟨P, self_mem_flat P U, rfl⟩)
  · -- `(0, u) = ι(P + u) - ι(P)`
    rintro ⟨t, u⟩ h
    obtain ⟨rfl, hu⟩ := mem_level.1 h
    have e : ((0, u) : K × V) = lift K O (u +ᵥ P) - lift K O P := by
      ext <;> simp [lift]
    rw [e]
    exact sub_mem (Submodule.subset_span ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
      (Submodule.subset_span ⟨P, self_mem_flat P U, rfl⟩)

theorem hat_mem_hatFlat {O P Q : X} {U : Submodule K V} :
    hat K O Q ∈ hatFlat K O (flat P U) ↔ Q ∈ flat P U := by
  rw [hatFlat_eq, hat, mk_mem, lift_mem_cone]

theorem atInfinity_mem_hatFlat {O P : X} {U : Submodule K V} {v : V} (hv : v ≠ 0) :
    atInfinity K v hv ∈ hatFlat K O (flat P U) ↔ v ∈ U := by
  rw [hatFlat_eq, atInfinity, mk_mem, inf_mem_cone]

/-- The points of `F̂` outside `H_∞` are the points `Q̂` with `Q ∈ F`. -/
theorem hatFlat_diff (O P : X) (U : Submodule K V) :
    hatFlat K O (flat P U) \ hInf K V = hat K O '' flat P U := by
  ext p
  constructor
  · rintro ⟨hp, hp'⟩
    obtain ⟨Q, -, rfl⟩ := (hat_bijOn O).surjOn hp'
    exact ⟨Q, hat_mem_hatFlat.1 hp, rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨hat_mem_hatFlat.2 hQ, hat_not_mem_hInf O Q⟩

/-- The points of `F̂` at infinity are the points `K(0, u)` with `u ∈ U`, `u ≠ 0`. -/
theorem hatFlat_inter (O P : X) (U : Submodule K V) :
    hatFlat K O (flat P U) ∩ hInf K V =
      {p | ∃ (u : V) (hu : u ≠ 0), u ∈ U ∧ p = atInfinity K u hu} := by
  ext p
  constructor
  · rintro ⟨hp, hp'⟩
    rw [hInf_eq] at hp'
    obtain ⟨u, hu, rfl⟩ := hp'
    exact ⟨u, hu, (atInfinity_mem_hatFlat hu).1 hp, rfl⟩
  · rintro ⟨u, hu, hU, rfl⟩
    exact ⟨(atInfinity_mem_hatFlat hu).2 hU, (mk_mem_hInf _).2 rfl⟩

/-! ### Step 3: every other flat comes from the affine space -/

/-- `F̂` determines `F`. -/
theorem hatFlat_injOn (O : X) : Set.InjOn (hatFlat K O) {F : Set X | IsFlat K F} := by
  rintro _ ⟨P, U, rfl⟩ _ ⟨Q, U', rfl⟩ h
  refine (hat_injective (K := K) O).image_injective ?_
  rw [← hatFlat_diff, ← hatFlat_diff, h]

/-- A subspace `T` with a vector `ι(P)` is `K ι(P) + ({0} × U)`, where `U = {v : (0, v) ∈ T}`. -/
theorem eq_cone {O P : X} {T : Submodule K (K × V)} (hP : lift K O P ∈ T) :
    T = cone O P (T.comap (LinearMap.inr K K V)) := by
  refine le_antisymm (fun w hw => ?_) (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hP) ?_)
  · -- `(t, v) - t ι(P)` is in `T` and has the height 0
    have h := T.sub_mem hw (T.smul_mem w.1 hP)
    have e : w - w.1 • lift K O P = (0, w.2 - w.1 • (P -ᵥ O)) := by ext <;> simp [lift]
    rw [e] at h
    refine mem_cone.2 ⟨w.2 - w.1 • (P -ᵥ O), h, ?_⟩
    rw [add_sub_cancel]
  · rintro ⟨t, v⟩ h
    obtain ⟨rfl, hv⟩ := mem_level.1 h
    exact hv

theorem hatFlat_bijOn (O : X) : Set.BijOn (hatFlat K O) {F : Set X | IsFlat K F}
    {G : Set (ℙ K (K × V)) | IsProjFlat G ∧ ¬ G ⊆ hInf K V} := by
  refine ⟨?_, hatFlat_injOn O, ?_⟩
  · rintro _ ⟨P, U, rfl⟩
    exact ⟨⟨_, rfl⟩, fun h => hat_not_mem_hInf O P (h (hat_mem_hatFlat.2 (self_mem_flat P U)))⟩
  · rintro _ ⟨⟨T, rfl⟩, hT⟩
    obtain ⟨p, hp, hp'⟩ := Set.not_subset.1 hT
    -- a point outside `H_∞` is some `P̂`, so `T` contains `ι(P)`
    obtain ⟨P, -, rfl⟩ := (hat_bijOn O).surjOn hp'
    refine ⟨flat P (T.comap (LinearMap.inr K K V)), ⟨P, _, rfl⟩, ?_⟩
    rw [hatFlat_eq, ← eq_cone ((mk_mem _).1 hp)]

/-! ### Step 4: parallel flats -/

/-- `Ĝ` contains all points at infinity of `F̂` exactly if `U ⊆ U'`. -/
theorem infinity_subset_iff (O P Q : X) (U U' : Submodule K V) :
    hatFlat K O (flat P U) ∩ hInf K V ⊆ hatFlat K O (flat Q U') ↔ U ≤ U' := by
  rw [hatFlat_inter]
  constructor
  · intro h u hu
    by_cases h0 : u = 0
    · exact h0 ▸ U'.zero_mem
    · exact (atInfinity_mem_hatFlat h0).1 (h ⟨u, h0, hu, rfl⟩)
  · rintro h _ ⟨u, h0, hu, rfl⟩
    exact (atInfinity_mem_hatFlat h0).2 (h hu)

/-- The line `P + Kv` has exactly one point at infinity, and this is `K(0, v)`. -/
theorem line_infinity (O P : X) {v : V} (hv : v ≠ 0) :
    hatFlat K O (flat P (K ∙ v)) ∩ hInf K V = {atInfinity K v hv} := by
  rw [hatFlat_inter]
  ext p
  constructor
  · rintro ⟨u, hu, hU, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hU
    have ha : a ≠ 0 := fun h => hu (by rw [h, zero_smul])
    exact (atInfinity_eq_iff _ _).2 (Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha) v)
  · rintro rfl
    exact ⟨v, hv, Submodule.mem_span_singleton_self v, rfl⟩

/-- Two lines are parallel exactly if they have the same point at infinity. -/
theorem lines_parallel_iff (O P Q : X) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    Parallel (K ∙ v) (K ∙ w) ↔ atInfinity K v hv = atInfinity K w hw := by
  -- by the first part, applied to the two lines and their only points at infinity
  rw [Parallel, ← infinity_subset_iff O P Q, ← infinity_subset_iff O Q P, line_infinity O P hv,
    line_infinity O Q hw, Set.singleton_subset_iff, Set.singleton_subset_iff]
  have key : ∀ (R : X) {a b : V} (ha : a ≠ 0) (hb : b ≠ 0),
      atInfinity K a ha ∈ hatFlat K O (flat R (K ∙ b)) ↔ atInfinity K a ha = atInfinity K b hb := by
    intro R a b ha hb
    rw [← Set.mem_singleton_iff, ← line_infinity O R hb]
    exact (and_iff_left ((mk_mem_hInf _).2 rfl)).symm
  rw [key Q hv hw, key P hw hv, eq_comm (a := atInfinity K w hw), or_self]

/-! ### Step 5: another origin -/

variable (K) in
/-- `T(t, v) = (t, v + t(O - O'))`, with the inverse `(t, v) ↦ (t, v - t(O - O'))`. -/
def changeOrigin (O O' : X) : (K × V) ≃ₗ[K] (K × V) where
  toFun w := (w.1, w.2 + w.1 • (O -ᵥ O'))
  invFun w := (w.1, w.2 - w.1 • (O -ᵥ O'))
  map_add' x y := by
    ext
    · rfl
    · simp only [Prod.fst_add, Prod.snd_add]; module
  map_smul' a x := by
    ext
    · rfl
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; module
  left_inv w := by simp
  right_inv w := by simp

theorem changeOrigin_lift (O O' P : X) : changeOrigin K O O' (lift K O P) = lift K O' P := by
  change ((1 : K), (P -ᵥ O) + (1 : K) • (O -ᵥ O')) = (1, P -ᵥ O')
  rw [one_smul, vsub_add_vsub_cancel]

theorem changeOrigin_inf (O O' : X) (v : V) : changeOrigin K O O' (0, v) = (0, v) := by
  change ((0 : K), v + (0 : K) • (O -ᵥ O')) = (0, v)
  rw [zero_smul, add_zero]

end

/-- **geo.infinity.height.proof**. `X` is an affine space over `K` with the direction `V`, `O` is a
point of `X`, `ι(P) = (1, P - O)` is `lift K O P`, `P̂ = K ι(P)` is `hat K O P`.

(a) `P ↦ P̂` is a bijection from `X` to the points outside `H_∞`. The points of `H_∞` are the points
`K(0, v)` with `v ≠ 0`; they correspond to the subspaces `Kv`, the directions of the lines of `X`.
`H_∞` is a hyperplane.
(b) For `F = P + U` the flat `F̂` is `ℙ(K ι(P) + ({0} × U))`. Its points outside `H_∞` are the points
`Q̂` with `Q ∈ F`, and its points at infinity are the `K(0, u)` with `u ∈ U`, `u ≠ 0`. The map
`F ↦ F̂` is a bijection from the flats of `X` to the flats that are not contained in `H_∞`.
(c) `P + U` and `Q + U'` are parallel exactly if one of the two flats contains all points at
infinity of the other. A line, whose direction has dimension 1, has one point at infinity, and two
lines are parallel exactly if they have the same one.
(d) `T(t, v) = (t, v + t(O - O'))` is a linear bijection with `ι' = T ∘ ι`. It fixes every point of
`H_∞`, and it sends the point `P̂` for the origin `O` to the point `P̂` for the origin `O'`. -/
theorem height (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (O : X) :
    (Set.BijOn (hat K O) Set.univ (hInf K V)ᶜ ∧
      hInf K V = {p | ∃ (v : V) (hv : v ≠ 0), p = atInfinity K v hv} ∧
      (∀ (v w : V) (hv : v ≠ 0) (hw : w ≠ 0),
        atInfinity K v hv = atInfinity K w hw ↔ K ∙ v = K ∙ w) ∧
      IsHyperplane (hInf K V)) ∧
    ((∀ (P : X) (U : Submodule K V),
        hatFlat K O (flat P U) = projFlat (K ∙ lift K O P ⊔ (⊥ : Submodule K K).prod U) ∧
        hatFlat K O (flat P U) \ hInf K V = hat K O '' flat P U ∧
        hatFlat K O (flat P U) ∩ hInf K V =
          {p | ∃ (u : V) (hu : u ≠ 0), u ∈ U ∧ p = atInfinity K u hu}) ∧
      Set.BijOn (hatFlat K O) {F : Set X | IsFlat K F}
        {G : Set (ℙ K (K × V)) | IsProjFlat G ∧ ¬ G ⊆ hInf K V}) ∧
    ((∀ (P Q : X) (U U' : Submodule K V), Parallel U U' ↔
        hatFlat K O (flat P U) ∩ hInf K V ⊆ hatFlat K O (flat Q U') ∨
        hatFlat K O (flat Q U') ∩ hInf K V ⊆ hatFlat K O (flat P U)) ∧
      (∀ (P Q : X) (U U' : Submodule K V), finrank K U = 1 → finrank K U' = 1 →
        ∃ p q, hatFlat K O (flat P U) ∩ hInf K V = {p} ∧
          hatFlat K O (flat Q U') ∩ hInf K V = {q} ∧ (Parallel U U' ↔ p = q))) ∧
    (∀ O' : X, ∃ T : (K × V) ≃ₗ[K] (K × V),
      (∀ (t : K) (v : V), T (t, v) = (t, v + t • (O -ᵥ O'))) ∧
      (∀ P : X, lift K O' P = T (lift K O P)) ∧
      (∀ p ∈ hInf K V, Projectivization.map T.toLinearMap T.injective p = p) ∧
      (∀ P : X, Projectivization.map T.toLinearMap T.injective (hat K O P) = hat K O' P)) := by
  refine ⟨⟨hat_bijOn O, hInf_eq, fun v w hv hw => atInfinity_eq_iff hv hw, hInf_isHyperplane⟩,
    ⟨fun P U => ⟨hatFlat_eq O P U, hatFlat_diff O P U, hatFlat_inter O P U⟩, hatFlat_bijOn O⟩,
    ⟨fun P Q U U' => ?_, fun P Q U U' hU hU' => ?_⟩, fun O' => ?_⟩
  · rw [infinity_subset_iff, infinity_subset_iff, Parallel]
  · have gen : ∀ S : Submodule K V, finrank K S = 1 → ∃ v : V, v ≠ 0 ∧ S = K ∙ v := by
      intro S hS
      obtain ⟨v, hv, h⟩ := finrank_eq_one_iff'.1 hS
      refine ⟨v, fun h0 => hv (Subtype.ext h0), le_antisymm (fun x hx => ?_)
        ((Submodule.span_singleton_le_iff_mem _ _).2 v.2)⟩
      obtain ⟨c, hc⟩ := h ⟨x, hx⟩
      exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
    obtain ⟨v, hv, rfl⟩ := gen U hU
    obtain ⟨w, hw, rfl⟩ := gen U' hU'
    exact ⟨_, _, line_infinity O P hv, line_infinity O Q hw, lines_parallel_iff O P Q hv hw⟩
  · refine ⟨changeOrigin K O O', fun t v => rfl, fun P => (changeOrigin_lift O O' P).symm, ?_, ?_⟩
    · intro p hp
      rw [hInf_eq] at hp
      obtain ⟨v, hv, rfl⟩ := hp
      rw [atInfinity, Projectivization.map_mk]
      congr 1
      exact changeOrigin_inf O O' v
    · intro P
      rw [hat, hat, Projectivization.map_mk]
      congr 1
      exact changeOrigin_lift O O' P

end Arche.Lessons.First.G1Infinity.Height
