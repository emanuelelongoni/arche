import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

/-!
Flats of a projective space, their intersection and their join (`geo.infinity.dimension.proof`).

The projective space `ℙ(W)` is Mathlib's `ℙ K W`: the vectors different from 0 up to a factor.
The point `Kw` is `Projectivization.mk K w hw`, where `hw : w ≠ 0`. Dimensions are integers, because
the empty flat has the dimension `-1`.
-/

namespace Arche.Lessons.First.G1Infinity.Dimension

open Module LinearAlgebra.Projectivization

section Definitions
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The flat `ℙ(U)`: the set of the points `Kw` with `w ∈ U`, `w ≠ 0`. -/
def projFlat (U : Submodule K W) : Set (ℙ K W) :=
  {p | ∃ (w : W) (hw : w ≠ 0), w ∈ U ∧ p = Projectivization.mk K w hw}

/-- `F` is a flat: `F = ℙ(U)` for a subspace `U`. The empty set is a flat, with `U = {0}`. -/
def IsProjFlat (F : Set (ℙ K W)) : Prop := ∃ U : Submodule K W, F = projFlat U

/-- `F` is a flat of the finite dimension `d`: `F = ℙ(U)` with `dim U = d + 1`. By
`projFlat_injective` the subspace, and so the number `d`, is determined by the set `F`. -/
def HasDim (F : Set (ℙ K W)) (d : ℤ) : Prop :=
  ∃ U : Submodule K W, F = projFlat U ∧ FiniteDimensional K U ∧ (finrank K U : ℤ) = d + 1

/-- `F` is a hyperplane: `F = ℙ(ker f)` for a linear map `f : W → K` that is not 0. -/
def IsHyperplane (F : Set (ℙ K W)) : Prop :=
  ∃ f : W →ₗ[K] K, f ≠ 0 ∧ F = projFlat (LinearMap.ker f)

/-- `J` is the join of `F` and `G`: the smallest flat that contains both. -/
def IsJoin (F G J : Set (ℙ K W)) : Prop := IsLeast {H | IsProjFlat H ∧ F ⊆ H ∧ G ⊆ H} J

end Definitions

section
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The point `Kw` lies in `ℙ(U)` exactly if `w ∈ U`. -/
theorem mk_mem {U : Submodule K W} {w : W} (hw : w ≠ 0) :
    Projectivization.mk K w hw ∈ projFlat U ↔ w ∈ U := by
  constructor
  · rintro ⟨v, hv, hvU, h⟩
    obtain ⟨a, rfl⟩ := (Projectivization.mk_eq_mk_iff' K w v hw hv).1 h
    exact U.smul_mem a hvU
  · exact fun h => ⟨w, hw, h, rfl⟩

/-- `ℙ(U) ⊆ ℙ(T)` exactly if `U ⊆ T`. -/
theorem projFlat_subset {U T : Submodule K W} : projFlat U ⊆ projFlat T ↔ U ≤ T := by
  constructor
  · intro h w hw
    by_cases h0 : w = 0
    · exact h0 ▸ T.zero_mem
    · exact (mk_mem h0).1 (h ((mk_mem h0).2 hw))
  · rintro h _ ⟨w, hw, hU, rfl⟩
    exact ⟨w, hw, h hU, rfl⟩

/-- The flat `ℙ(U)` determines `U`. -/
theorem projFlat_injective {U T : Submodule K W} (h : projFlat U = projFlat T) : U = T :=
  le_antisymm (projFlat_subset.1 h.subset) (projFlat_subset.1 h.superset)

/-- For a subspace of finite dimension, `ℙ(U)` has the dimension `d` exactly if
`dim U = d + 1`. -/
theorem hasDim_projFlat {U : Submodule K W} {d : ℤ} :
    HasDim (projFlat U) d ↔ FiniteDimensional K U ∧ (finrank K U : ℤ) = d + 1 := by
  constructor
  · rintro ⟨T, h, hT⟩
    rwa [projFlat_injective h]
  · exact fun h => ⟨U, rfl, h⟩

/-- Step 1, intersection: `Kw` lies in both flats exactly if `w ∈ U` and `w ∈ U'`. -/
theorem inter_eq (U U' : Submodule K W) :
    projFlat U ∩ projFlat U' = projFlat (U ⊓ U') := by
  ext p
  induction p using Projectivization.ind with
  | h w hw => rw [Set.mem_inter_iff, mk_mem, mk_mem, mk_mem, Submodule.mem_inf]

/-- Step 1, join: `ℙ(T)` contains both flats exactly if `U + U' ⊆ T`. -/
theorem join_eq (U U' : Submodule K W) :
    IsJoin (projFlat U) (projFlat U') (projFlat (U ⊔ U')) := by
  have contains : ∀ T : Submodule K W,
      projFlat U ⊆ projFlat T ∧ projFlat U' ⊆ projFlat T ↔ U ⊔ U' ≤ T := by
    intro T
    rw [projFlat_subset, projFlat_subset, sup_le_iff]
  refine ⟨⟨⟨_, rfl⟩, (contains _).2 le_rfl⟩, ?_⟩
  rintro _ ⟨⟨T, rfl⟩, h⟩
  exact projFlat_subset.2 ((contains T).1 h)

/-- Step 2: `s + j = d + d'`, from the formula for the dimension of a sum of two subspaces
(`lin.dimension.grassmann`) and `(s+1) + (j+1) = (d+1) + (d'+1)`. The intersection and the join have
finite dimensions. -/
theorem dimension_formula {F G J : Set (ℙ K W)} {d d' : ℤ} (hF : HasDim F d) (hG : HasDim G d')
    (hJ : IsJoin F G J) :
    ∃ s j : ℤ, HasDim (F ∩ G) s ∧ HasDim J j ∧ s + j = d + d' := by
  obtain ⟨U, rfl, _, hU⟩ := hF
  obtain ⟨U', rfl, _, hU'⟩ := hG
  obtain rfl : J = projFlat (U ⊔ U') := hJ.unique (join_eq U U')
  have grassmann := Submodule.finrank_sup_add_finrank_inf_eq U U'
  refine ⟨finrank K ↥(U ⊓ U') - 1, finrank K ↥(U ⊔ U') - 1, ?_, ?_, ?_⟩
  · rw [inter_eq, hasDim_projFlat]
    exact ⟨inferInstance, by ring⟩
  · rw [hasDim_projFlat]
    exact ⟨inferInstance, by ring⟩
  · have : (finrank K ↥(U ⊔ U') : ℤ) + finrank K ↥(U ⊓ U') = finrank K U + finrank K U' := by
      exact_mod_cast grassmann
    linarith

/-- The dimension of a flat is determined by the set. -/
theorem HasDim.unique {F : Set (ℙ K W)} {d e : ℤ} (h : HasDim F d) (h' : HasDim F e) : d = e := by
  obtain ⟨U, rfl, hU⟩ := h
  have := (hasDim_projFlat.1 h').2
  linarith [hU.2]

/-- A flat of a dimension `d ≥ 0` is not empty. -/
theorem HasDim.nonempty {F : Set (ℙ K W)} {d : ℤ} (h : HasDim F d) (hd : 0 ≤ d) : F.Nonempty := by
  obtain ⟨U, rfl, _, hU⟩ := h
  have : 0 < finrank K U := by omega
  obtain ⟨u, hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K)).1 this
  have hu' : (u : W) ≠ 0 := fun h => hu (Subtype.ext h)
  exact ⟨_, (mk_mem hu').2 u.2⟩

/-- A flat has the dimension 0 exactly if it is a single point. -/
theorem hasDim_zero_iff {F : Set (ℙ K W)} : HasDim F 0 ↔ ∃ p, F = {p} := by
  have point : ∀ (w : W) (hw : w ≠ 0), projFlat (K ∙ w) = {Projectivization.mk K w hw} := by
    intro w hw
    ext p
    induction p using Projectivization.ind with
    | h v hv =>
      rw [mk_mem, Submodule.mem_span_singleton, Set.mem_singleton_iff,
        Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨U, rfl, _, hU⟩
    obtain ⟨u, hu, hspan⟩ := finrank_eq_one_iff'.1 (show finrank K U = 1 by omega)
    have hu' : (u : W) ≠ 0 := fun h => hu (Subtype.ext h)
    refine ⟨Projectivization.mk K u hu', ?_⟩
    rw [← point]
    congr 1
    refine le_antisymm (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 u.2)
    obtain ⟨c, hc⟩ := hspan ⟨v, hv⟩
    exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
  · rintro ⟨p, rfl⟩
    induction p using Projectivization.ind with
    | h w hw =>
      rw [← point, hasDim_projFlat, finrank_span_singleton hw]
      exact ⟨inferInstance, by norm_num⟩

/-- Step 3: if `d + d' ≥ n`, then `j ≤ n` gives `s = d + d' - j ≥ 0`, and the flats meet. -/
theorem meet_of_le [FiniteDimensional K W] {n : ℤ} (hn : (finrank K W : ℤ) = n + 1)
    {F G : Set (ℙ K W)} {d d' : ℤ} (hF : HasDim F d) (hG : HasDim G d') (h : n ≤ d + d') :
    (F ∩ G).Nonempty := by
  obtain ⟨J, hJ⟩ : ∃ J, IsJoin F G J := by
    obtain ⟨U, rfl, -⟩ := hF
    obtain ⟨U', rfl, -⟩ := hG
    exact ⟨_, join_eq U U'⟩
  obtain ⟨s, j, hs, ⟨T, -, -, hT⟩, hsj⟩ := dimension_formula hF hG hJ
  have hj : (finrank K T : ℤ) ≤ finrank K W := by exact_mod_cast T.finrank_le
  exact hs.nonempty (by linarith)

/-- In finite dimension `n` the hyperplanes are the flats of dimension `n - 1`. -/
theorem isHyperplane_iff [FiniteDimensional K W] {n : ℤ} (hn : (finrank K W : ℤ) = n + 1)
    {F : Set (ℙ K W)} : IsHyperplane F ↔ HasDim F (n - 1) := by
  have ker : ∀ f : W →ₗ[K] K, f ≠ 0 → (finrank K (LinearMap.ker f) : ℤ) = n := by
    intro f hf
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hf), finrank_top, finrank_self] at h1
    omega
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact hasDim_projFlat.2 ⟨inferInstance, by rw [ker f hf]; ring⟩
  · rintro ⟨U, rfl, _, hU⟩
    have hlt : U < ⊤ := by
      refine lt_top_iff_ne_top.2 ?_
      rintro rfl
      rw [finrank_top] at hU
      omega
    obtain ⟨f, hf, hle⟩ := U.exists_le_ker_of_lt_top hlt
    refine ⟨f, hf, congrArg projFlat (Submodule.eq_of_le_of_finrank_eq hle ?_)⟩
    have := ker f hf
    omega

end

/-- **geo.infinity.dimension.proof**. Let `F` and `G` be flats of `ℙ(W)`.

(a) If `F = ℙ(U)` and `G = ℙ(U')`, then `F ∩ G = ℙ(U ∩ U')`, and `ℙ(U + U')` is the smallest flat
that contains both.
(b) If `F` and `G` have the finite dimensions `d` and `d'`, then intersection and join have finite
dimensions, and their dimensions `s` and `j` satisfy `s + j = d + d'`.
(c) If `ℙ(W)` has the finite dimension `n` and `d + d' ≥ n`, then `F` and `G` have a common point.
Two lines of a projective plane meet, and a line and a hyperplane meet. -/
theorem dimension (K W : Type*) [Field K] [AddCommGroup W] [Module K W] :
    (∀ U U' : Submodule K W, projFlat U ∩ projFlat U' = projFlat (U ⊓ U') ∧
      IsJoin (projFlat U) (projFlat U') (projFlat (U ⊔ U'))) ∧
    (∀ (F G J : Set (ℙ K W)) (d d' : ℤ), HasDim F d → HasDim G d' → IsJoin F G J →
      (∃ s, HasDim (F ∩ G) s) ∧ (∃ j, HasDim J j) ∧
      ∀ s j, HasDim (F ∩ G) s → HasDim J j → s + j = d + d') ∧
    (∀ n : ℤ, FiniteDimensional K W → (finrank K W : ℤ) = n + 1 →
      (∀ (F G : Set (ℙ K W)) (d d' : ℤ), HasDim F d → HasDim G d' → n ≤ d + d' →
        (F ∩ G).Nonempty) ∧
      (n = 2 → ∀ F G : Set (ℙ K W), HasDim F 1 → HasDim G 1 → (F ∩ G).Nonempty) ∧
      (∀ F H : Set (ℙ K W), HasDim F 1 → IsHyperplane H → (F ∩ H).Nonempty)) := by
  refine ⟨fun U U' => ⟨inter_eq U U', join_eq U U'⟩, ?_, ?_⟩
  · intro F G J d d' hF hG hJ
    obtain ⟨s, j, hs, hj, h⟩ := dimension_formula hF hG hJ
    refine ⟨⟨s, hs⟩, ⟨j, hj⟩, fun s' j' hs' hj' => ?_⟩
    rw [hs'.unique hs, hj'.unique hj, h]
  · intro n _ hn
    refine ⟨fun F G d d' hF hG h => meet_of_le hn hF hG h, ?_, ?_⟩
    · rintro rfl F G hF hG
      exact meet_of_le hn hF hG (by norm_num)
    · intro F H hF hH
      exact meet_of_le hn hF ((isHyperplane_iff hn).1 hH) (by linarith)

end Arche.Lessons.First.G1Infinity.Dimension
