import Arche.Lessons.First.G1Affine.Fixed
import Arche.Lessons.First.G1Affine.Thales

set_option autoImplicit false

/-!
Certificate for `x.geo.affine.trapezium.solution`.

`line[K, P, Q]` is Mathlib's line through `P` and `Q`, and `mid K P Q` is the point
`P + 1/2 (Q - P)`, which is the average of `P` and `Q` with the weights `1/2` (`mid_eq_average`).
-/

namespace Arche.Lessons.First.G1Affine.Trapezium

open AffineSubspace
open Fixed (mid map_mid part_a fixedVectors mem_fixedVectors)
open Thales (IsLine isLine_line mem_line)

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The affine map `P ↦ Q + c (P - A)` with the linear part `v ↦ c v`. -/
def scale (c : K) (A Q : X) : X →ᵃ[K] X where
  toFun P := (c • (P -ᵥ A)) +ᵥ Q
  linear := c • LinearMap.id
  map_vadd' P v := by
    change (c • ((v +ᵥ P) -ᵥ A)) +ᵥ Q = (c • v) +ᵥ ((c • (P -ᵥ A)) +ᵥ Q)
    rw [vadd_vsub_assoc, smul_add, vadd_vadd]

theorem scale_apply (c : K) (A Q P : X) : scale c A Q P = (c • (P -ᵥ A)) +ᵥ Q := rfl

/-- The map multiplies every shift by `c`. -/
theorem scale_vsub (c : K) (A Q P R : X) :
    (scale c A Q P -ᵥ scale c A Q R : V) = c • (P -ᵥ R) := by
  rw [scale_apply, scale_apply, vadd_vsub_vadd_cancel_right, ← smul_sub, vsub_sub_vsub_cancel_right]

/-- If `c ≠ 1`, only the vector `0` is fixed by the linear part, so there is one fixed point. -/
theorem scale_fixed [FiniteDimensional K V] {c : K} (hc : c ≠ 1) (A Q : X) :
    ∃! P, scale c A Q P = P := by
  apply part_a
  rw [eq_bot_iff]
  intro v hv
  have h : c • v = v := hv
  have h1 : (c - 1) • v = 0 := by rw [sub_smul, h, one_smul, sub_self]
  exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hc)

/-- If `Q - T = c (P - T)` with `c ≠ 1`, then `T` is on the line `PQ`. -/
theorem centre_mem {c : K} (hc : c ≠ 1) {P Q T : X} (h : (Q -ᵥ T : V) = c • (P -ᵥ T)) :
    T ∈ line[K, P, Q] := by
  refine mem_line.2 ⟨(1 - c)⁻¹, ?_⟩
  rw [eq_inv_smul_iff₀ (sub_ne_zero.2 hc.symm), ← vsub_sub_vsub_cancel_right Q P T, h,
    ← neg_vsub_eq_vsub_rev P T]
  module

/-- Two different lines have at most one common point. -/
theorem common_unique {l l' : AffineSubspace K X} (hl : IsLine l) (hl' : IsLine l') (hne : l ≠ l')
    {P Q : X} (hP : P ∈ l) (hP' : P ∈ l') (hQ : Q ∈ l) (hQ' : Q ∈ l') : P = Q := by
  by_contra h
  refine hne (ext_of_direction_eq ?_ ⟨P, hP, hP'⟩)
  rw [hl.direction_eq hP hQ h, hl'.direction_eq hP' hQ' h]

/-- Two different lines with the common point `T` have only this point in common. -/
theorem inter_eq {l l' : AffineSubspace K X} (hl : IsLine l) (hl' : IsLine l') (hne : l ≠ l')
    {T : X} (hT : T ∈ l) (hT' : T ∈ l') : (l : Set X) ∩ l' = {T} := by
  ext P
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, h'⟩
    exact common_unique hl hl' hne h h' hT hT'
  · rintro rfl
    exact ⟨hT, hT'⟩

/-- A map `scale c A Q` with the fixed point `T` is the homothety with the centre `T`. -/
theorem scale_eq_homothety {c : K} {A Q T : X} (hT : scale c A Q T = T) :
    scale c A Q = AffineMap.homothety T c := by
  ext P
  rw [AffineMap.homothety_apply, eq_vadd_iff_vsub_eq]
  conv_lhs => rw [← hT]
  exact scale_vsub c A Q P T

end

/-- Certificate for `x.geo.affine.trapezium.solution`. The plane is an affine space of dimension 2, and
`C = D + k (B - A)`. The four sides and diagonals are lines, (a) the lines `AD`, `BC` meet exactly in
`T` and the lines `AC`, `BD` exactly in `S`, these points are the centres of the two homotheties of the
answer, and (b) `S` and `T` lie on the line through the different points `M` and `N`. -/
theorem trapezium (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (hV : Module.finrank K V = 2) (h2 : (1 + 1 : K) ≠ 0) (A B C D : X)
    (hABD : ¬ Collinear K {A, B, D}) (k : K) (_hk0 : k ≠ 0) (hk1 : k ≠ 1) (hk2 : k ≠ -1)
    (hC : C = (k • (B -ᵥ A)) +ᵥ D) :
    (A ≠ D ∧ B ≠ C ∧ A ≠ C ∧ B ≠ D) ∧
    ∃ T S : X,
      (line[K, A, D] : Set X) ∩ line[K, B, C] = {T} ∧
      (line[K, A, C] : Set X) ∩ line[K, B, D] = {S} ∧
      (AffineMap.homothety T k A = D ∧ AffineMap.homothety T k B = C ∧
        AffineMap.homothety T k (mid K A B) = mid K C D) ∧
      (AffineMap.homothety S (-k) A = C ∧ AffineMap.homothety S (-k) B = D ∧
        AffineMap.homothety S (-k) (mid K A B) = mid K C D) ∧
      mid K A B ≠ mid K C D ∧
      T ∈ line[K, mid K A B, mid K C D] ∧ S ∈ line[K, mid K A B, mid K C D] := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hk2' : -k ≠ 1 := fun h => hk2 (by rw [← h, neg_neg])
  -- what it means that `A, B, D` are not on one line
  have hB : B ∉ line[K, A, D] := fun h => hABD (by
    rw [Set.insert_comm]
    exact collinear_insert_of_mem_affineSpan_pair h)
  have hA : A ∉ line[K, B, D] := fun h => hABD (collinear_insert_of_mem_affineSpan_pair h)
  have hD : D ∉ line[K, A, B] := fun h => hABD (by
    have := collinear_insert_of_mem_affineSpan_pair h
    rwa [Set.insert_comm, Set.pair_comm D B] at this)
  have hAB : A ≠ B := fun h => hB (h ▸ left_mem_affineSpan_pair K A D)
  have hAD : A ≠ D := fun h => hD (h ▸ left_mem_affineSpan_pair K A B)
  have hBD : B ≠ D := fun h => hD (h ▸ right_mem_affineSpan_pair K A B)
  have hCD : (C -ᵥ D : V) = k • (B -ᵥ A) := by rw [hC, vadd_vsub]
  have hAC : A ≠ C := fun h => hD (mem_line.2 ⟨-k, by
    rw [neg_smul, ← hCD, ← h, neg_vsub_eq_vsub_rev]⟩)
  have hBC : B ≠ C := fun h => hD (mem_line.2 ⟨1 - k, by
    rw [sub_smul, ← hCD, ← h, one_smul, vsub_sub_vsub_cancel_left]⟩)
  -- Step 1: the maps `f` and `g`, their values and their fixed points
  let f := scale k A D
  let g := scale (-k) A C
  have fA : f A = D := by rw [scale_apply, vsub_self, smul_zero, zero_vadd]
  have fB : f B = C := by rw [scale_apply, hC]
  have gA : g A = C := by rw [scale_apply, vsub_self, smul_zero, zero_vadd]
  have gB : g B = D := by
    rw [scale_apply, neg_smul, ← hCD, neg_vsub_eq_vsub_rev, vsub_vadd]
  obtain ⟨T, hT, hTu⟩ := scale_fixed hk1 A D
  obtain ⟨S, hS, -⟩ := scale_fixed hk2' A C
  have fT : ∀ P, (f P -ᵥ T : V) = k • (P -ᵥ T) := fun P => by
    conv_lhs => rw [← hT]
    exact scale_vsub k A D P T
  have gS : ∀ P, (g P -ᵥ S : V) = (-k) • (P -ᵥ S) := fun P => by
    conv_lhs => rw [← hS]
    exact scale_vsub (-k) A C P S
  -- Step 2: the centres are the crossing points
  have T1 : T ∈ line[K, A, D] := centre_mem hk1 (fA ▸ fT A)
  have T2 : T ∈ line[K, B, C] := centre_mem hk1 (fB ▸ fT B)
  have S1 : S ∈ line[K, A, C] := centre_mem hk2' (gA ▸ gS A)
  have S2 : S ∈ line[K, B, D] := centre_mem hk2' (gB ▸ gS B)
  have n1 : line[K, A, D] ≠ line[K, B, C] := fun h =>
    hB (h ▸ left_mem_affineSpan_pair K B C)
  have n2 : line[K, A, C] ≠ line[K, B, D] := fun h =>
    hA (h ▸ left_mem_affineSpan_pair K A C)
  -- Step 3: both maps send `M` to `N`
  have fM : f (mid K A B) = mid K C D := by
    rw [map_mid, fA, fB]
    exact Fixed.mid_comm h2 D C
  have gM : g (mid K A B) = mid K C D := by rw [map_mid, gA, gB]
  have hMN : mid K A B ≠ mid K C D := by
    intro h
    -- `M` would be a fixed point of `f`, so `M = T` would be on `AD`
    have h1 : mid K A B = T := hTu _ (fM.trans h.symm)
    have h3 : mid K A B ∈ line[K, A, B] := mem_line.2 ⟨1 / (1 + 1), by rw [mid, vadd_vsub]⟩
    have n3 : line[K, A, B] ≠ line[K, A, D] := fun h =>
      hB (h ▸ right_mem_affineSpan_pair K A B)
    have h4 : mid K A B = A := common_unique (isLine_line hAB) (isLine_line hAD) n3 h3 (h1 ▸ T1)
      (left_mem_affineSpan_pair K A B) (left_mem_affineSpan_pair K A D)
    have h5 : (1 / (1 + 1) : K) • (B -ᵥ A : V) = 0 := by
      rw [← vadd_vsub ((1 / (1 + 1) : K) • (B -ᵥ A : V)) A]
      exact vsub_eq_zero_iff_eq.2 h4
    exact hAB (vsub_eq_zero_iff_eq.1
      ((smul_eq_zero.1 h5).resolve_left (one_div_ne_zero h2))).symm
  have hf : f = AffineMap.homothety T k := scale_eq_homothety hT
  have hg : g = AffineMap.homothety S (-k) := scale_eq_homothety hS
  refine ⟨⟨hAD, hBC, hAC, hBD⟩, T, S,
    inter_eq (isLine_line hAD) (isLine_line hBC) n1 T1 T2,
    inter_eq (isLine_line hAC) (isLine_line hBD) n2 S1 S2,
    ?_, ?_, hMN, centre_mem hk1 (fM ▸ fT _), centre_mem hk2' (gM ▸ gS _)⟩
  · rw [← hf]
    exact ⟨fA, fB, fM⟩
  · rw [← hg]
    exact ⟨gA, gB, gM⟩

end Arche.Lessons.First.G1Affine.Trapezium
