import Arche.Developments.PointsWithoutOrigin.Claim2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

/-!
Affine maps, independent points, frames, flats and barycentric coordinates.

An affine space `X` over `K` with the direction `V` is Mathlib's `AddTorsor V X`; `v +ᵥ P` is the
point `P + v` and `Q -ᵥ P` is the vector `Q - P`. From the certificate of
`dev.grp.actions.torsor.points-without-origin`, claim `m2`:
`average l P O = O + l_0 (P_0 - O) + ... + l_n (P_n - O)`.
-/

namespace Arche.Lessons.First.G1Affine.Frames

open Arche.Developments.PointsWithoutOrigin.Claim2 (average average_indep)

section Definitions
variable (K : Type*) {V W X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
  [AddCommGroup W] [Module K W] [AddTorsor W Y]

variable {K} in
/-- `f(P + v) = f(P) + L(v)` for all points `P` and vectors `v` (geo.affine.map). -/
def HasLinearPart (f : X → Y) (L : V →ₗ[K] W) : Prop :=
  ∀ (P : X) (v : V), f (v +ᵥ P) = L v +ᵥ f P

/-- `f` is affine: it has a linear part (geo.affine.map). -/
def IsAffine (f : X → Y) : Prop := ∃ L : V →ₗ[K] W, HasLinearPart f L

/-- `V` has the finite dimension `n`. The dimension of an affine space is that of its direction. -/
def HasDim (V : Type*) [AddCommGroup V] [Module K V] (n : ℕ) : Prop :=
  Module.Finite K V ∧ Module.finrank K V = n

/-- The points `P_0, ..., P_n` are independent: the vectors `P_1 - P_0, ..., P_n - P_0` are linearly
independent (geo.affine.independent). They are a frame if the space has the dimension `n`. -/
def Independent {n : ℕ} (P : Fin (n + 1) → X) : Prop :=
  LinearIndependent K fun i : Fin n => (P i.succ -ᵥ P 0 : V)

variable {K} in
/-- The numbers `l_0, ..., l_n` have the sum 1, and `R = l_0 P_0 + ... + l_n P_n`, computed from any
origin `O`. For a frame they are the barycentric coordinates of `R`. -/
def IsCoord {n : ℕ} (P : Fin (n + 1) → X) (R : X) (l : Fin (n + 1) → K) : Prop :=
  ∑ i, l i = 1 ∧ ∀ O : X, R = average l P O

variable {K} in
/-- The flat `Q + U` through the point `Q` with the direction `U` (geo.affine.flat). -/
def flat (Q : X) (U : Submodule K V) : Set X := {R | ∃ u ∈ U, R = u +ᵥ Q}

/-- `H` is a hyperplane of a space of dimension `n`: a flat of dimension `n - 1`. -/
def IsHyperplane (n : ℕ) (H : Set X) : Prop :=
  ∃ (Q : X) (U : Submodule K V), H = flat Q U ∧ Module.finrank K U + 1 = n

end Definitions

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] {n : ℕ}

/-- Formula (1) of the proof: computed from `P_0`, the weight of `P_0` is no longer visible. -/
theorem average_from_first (l : Fin (n + 1) → K) (P : Fin (n + 1) → X) :
    average l P (P 0) = (∑ i : Fin n, l i.succ • (P i.succ -ᵥ P 0 : V)) +ᵥ P 0 := by
  simp [average, Fin.sum_univ_succ]

theorem isCoord_iff {P : Fin (n + 1) → X} {R : X} {l : Fin (n + 1) → K} :
    IsCoord P R l ↔
      ∑ i, l i = 1 ∧ (R -ᵥ P 0 : V) = ∑ i : Fin n, l i.succ • (P i.succ -ᵥ P 0) := by
  refine and_congr_right fun h => ⟨fun hR => ?_, fun hR O => ?_⟩
  · rw [hR (P 0), average_from_first, vadd_vsub]
  · rw [average_indep h P O (P 0), average_from_first, ← hR, vsub_vadd]

/-- The vectors `P_i - P_0` of a frame form a basis of the direction. -/
noncomputable def frameBasis {P : Fin (n + 1) → X} (hd : HasDim K V n) (hP : Independent K P) :
    Module.Basis (Fin n) K V :=
  haveI := hd.1
  .mk hP (hP.span_eq_top_of_card_eq_finrank' (by simp [hd.2])).ge

theorem frameBasis_apply {P : Fin (n + 1) → X} (hd : HasDim K V n) (hP : Independent K P)
    (i : Fin n) : frameBasis hd hP i = P i.succ -ᵥ P 0 :=
  congrFun (Module.Basis.coe_mk _ _) i

/-- For a frame, the coordinates with `i ≥ 1` are those of `R - P_0` in the basis `P_i - P_0`. -/
theorem coord_succ {P : Fin (n + 1) → X} (hd : HasDim K V n) (hP : Independent K P) {R : X}
    {l : Fin (n + 1) → K} (h : IsCoord P R l) (i : Fin n) :
    l i.succ = (frameBasis hd hP).repr (R -ᵥ P 0) i := by
  rw [(isCoord_iff.1 h).2]
  simp only [← frameBasis_apply hd hP]
  rw [Module.Basis.repr_sum_self]

theorem coord_zero {P : Fin (n + 1) → X} {R : X} {l : Fin (n + 1) → K} (h : IsCoord P R l) :
    l 0 = 1 - ∑ i : Fin n, l i.succ := by
  rw [← h.1, Fin.sum_univ_succ, add_sub_cancel_right]

/-- Step 1: part (a). -/
theorem existsUnique_coord {P : Fin (n + 1) → X} (hd : HasDim K V n) (hP : Independent K P)
    (R : X) : ∃! l : Fin (n + 1) → K, IsCoord P R l := by
  set c := (frameBasis hd hP).repr (R -ᵥ P 0)
  refine ⟨Fin.cons (1 - ∑ i, c i) c, isCoord_iff.2 ⟨by simp [Fin.sum_univ_succ], ?_⟩, ?_⟩
  · simp only [Fin.cons_succ, ← frameBasis_apply hd hP]
    exact ((frameBasis hd hP).sum_repr _).symm
  · intro l hl
    have hs := coord_succ hd hP hl
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [coord_zero hl, hs, Fin.cons_zero]; rfl
    · rw [hs, Fin.cons_succ]

/-- Step 2: part (b). Only the point `P_0` is needed. -/
theorem independent_of_unique {P : Fin (n + 1) → X}
    (h : ∀ R : X, ∃! l : Fin (n + 1) → K, IsCoord P R l) : Independent K P := by
  refine Fintype.linearIndependent_iff.2 fun m hm i => ?_
  have h1 : IsCoord P (P 0) (Fin.cons 1 fun _ : Fin n => (0 : K)) :=
    isCoord_iff.2 ⟨by simp [Fin.sum_univ_succ], by simp⟩
  have h2 : IsCoord P (P 0) (Fin.cons (1 - ∑ i, m i) m) :=
    isCoord_iff.2 ⟨by simp [Fin.sum_univ_succ], by simp only [Fin.cons_succ, hm, vsub_self]⟩
  simpa using congrFun ((h (P 0)).unique h2 h1) i.succ

/-- `P_i = 1 · P_i`. -/
theorem isCoord_self (P : Fin (n + 1) → X) (i : Fin (n + 1)) :
    IsCoord P (P i) (Pi.single i (1 : K)) := by
  refine ⟨by simp, fun O => ?_⟩
  simp [average, Pi.single_apply, ite_smul]

/-- A flat can be written with any of its points. -/
theorem flat_eq_of_mem {Q R : X} {U : Submodule K V} (h : R ∈ flat Q U) : flat Q U = flat R U := by
  obtain ⟨u, hu, rfl⟩ := h
  ext S
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w - u, U.sub_mem hw hu, by rw [vadd_vadd, sub_add_cancel]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w + u, U.add_mem hw hu, by rw [vadd_vadd]⟩

/-- A flat contains the averages of its points (the direction of geo.affine.flat-averages that is
used). Points with the weight 0 need not lie in the flat. -/
theorem average_mem_flat {m : ℕ} {Q : X} {U : Submodule K V} {l : Fin m → K} {P : Fin m → X}
    (hl : ∑ i, l i = 1) (hP : ∀ i, l i ≠ 0 → P i ∈ flat Q U) (O : X) :
    average l P O ∈ flat Q U := by
  rw [average_indep hl P O Q]
  refine ⟨_, U.sum_mem fun i _ => ?_, rfl⟩
  by_cases h : l i = 0
  · simp [h]
  · obtain ⟨u, hu, e⟩ := hP i h
    rw [e, vadd_vsub]
    exact U.smul_mem _ hu

/-- Step 3, first half: every coordinate is an affine map. -/
theorem coord_isAffine {P : Fin (n + 1) → X} (hd : HasDim K V n) (hP : Independent K P)
    {c : Fin (n + 1) → X → K} (hc : ∀ R, IsCoord P R fun i => c i R) (i : Fin (n + 1)) :
    IsAffine K (c i) := by
  set b := frameBasis hd hP
  have hs : ∀ (i : Fin n) (R : X) (v : V), c i.succ (v +ᵥ R) = b.coord i v + c i.succ R := by
    intro i R v
    rw [coord_succ hd hP (hc (v +ᵥ R)) i, coord_succ hd hP (hc R) i, vadd_vsub_assoc, map_add]
    rfl
  refine Fin.cases ⟨-∑ i, b.coord i, fun R v => ?_⟩ (fun i => ⟨b.coord i, hs i⟩) i
  rw [coord_zero (hc (v +ᵥ R)), coord_zero (hc R)]
  simp only [hs, Finset.sum_add_distrib, LinearMap.neg_apply, LinearMap.sum_apply, vadd_eq_add]
  ring

/-- **geo.affine.coordinates.proof.** Let `X` have the dimension `n` and let `P_0, ..., P_n` be
points of `X`. -/
theorem coordinates (hd : HasDim K V n) (P : Fin (n + 1) → X) :
    -- (a) for a frame every point has exactly one list of coordinates
    (Independent K P → ∀ R : X, ∃! l : Fin (n + 1) → K, IsCoord P R l) ∧
    -- (b) and conversely
    ((∀ R : X, ∃! l : Fin (n + 1) → K, IsCoord P R l) → Independent K P) ∧
    -- (c) for a frame let `c i R` be the `i`-th coordinate of `R`
    (Independent K P → ∀ c : Fin (n + 1) → X → K, (∀ R, IsCoord P R fun i => c i R) →
      ∀ i, IsAffine K (c i) ∧ c i (P i) = 1 ∧ (∀ j, j ≠ i → c i (P j) = 0) ∧
        -- if `n ≥ 1`, the zeros of `c i` are the only hyperplane that contains the other points
        (1 ≤ n → IsHyperplane K n {R | c i R = 0} ∧ (∀ j, j ≠ i → P j ∈ {R | c i R = 0}) ∧
          ∀ H : Set X, IsHyperplane K n H → (∀ j, j ≠ i → P j ∈ H) → H = {R | c i R = 0})) := by
  refine ⟨existsUnique_coord hd, independent_of_unique, fun hP c hc i => ?_⟩
  -- the values at the points of the frame
  have val : ∀ j, c i (P j) = (Pi.single j (1 : K) : Fin (n + 1) → K) i := fun j =>
    congrFun ((existsUnique_coord hd hP (P j)).unique (hc (P j)) (isCoord_self P j)) i
  have v1 : c i (P i) = 1 := by simp [val]
  have v0 : ∀ j, j ≠ i → c i (P j) = 0 := fun j hj => by simp [val, hj.symm]
  have haff := coord_isAffine hd hP hc i
  refine ⟨haff, v1, v0, fun hn => ?_⟩
  obtain ⟨L, hL⟩ := haff
  have := hd.1
  -- a point `Q = P_j` with `j ≠ i`
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  -- `H = Q + ker L`
  have hH : {R | c i R = 0} = flat (P j) (LinearMap.ker L) := by
    ext R
    have hR : c i R = L (R -ᵥ P j) := by
      conv_lhs => rw [← vsub_vadd R (P j), hL, v0 j hj, vadd_eq_add, add_zero]
    constructor
    · exact fun h => ⟨R -ᵥ P j, hR.symm.trans h, (vsub_vadd _ _).symm⟩
    · rintro ⟨u, hu, rfl⟩
      rw [vadd_vsub] at hR
      exact hR.trans hu
  -- `L` is not 0, so its kernel has the dimension `n - 1`
  have hL0 : LinearMap.range L = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective fun h => ?_)
    have h1 := hL (P j) (P i -ᵥ P j)
    rw [vsub_vadd, v1, v0 j hj, h] at h1
    simp at h1
  have hker : Module.finrank K (LinearMap.ker L) + 1 = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    rw [hL0, finrank_top, Module.finrank_self, hd.2] at h1
    omega
  refine ⟨⟨P j, _, hH, hker⟩, v0, ?_⟩
  rintro _ ⟨Q, U, rfl, hU⟩ hmem
  -- every point of `H` is an average of the points `P_j` with `j ≠ i`
  have hsub : {R | c i R = 0} ⊆ flat Q U := by
    intro R hR
    rw [(hc R).2 R]
    refine average_mem_flat (hc R).1 (fun k hk => hmem k ?_) R
    rintro rfl
    exact hk hR
  rw [hH] at hsub ⊢
  rw [flat_eq_of_mem (hmem j hj)] at hsub ⊢
  have hle : LinearMap.ker L ≤ U := by
    intro u hu
    obtain ⟨w, hw, e⟩ := hsub ⟨u, hu, rfl⟩
    rwa [vadd_right_cancel (P j) e]
  rw [Submodule.eq_of_le_of_finrank_eq hle (by omega)]

end

end Arche.Lessons.First.G1Affine.Frames
