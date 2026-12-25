import Arche.Developments.ThreePentagons.Claim4
import Arche.Lessons.Reflections.RotationsOfSpace

set_option autoImplicit false

namespace Arche.Developments.ThreePentagons.Claim5

/-!
Certificate for the claim `m5` of `dev.geo.motions.solids.three-pentagons`, stated in the section
"Five solids, three groups".

The solids are the sets of corners of `Claim4`. A turn is determined by the images of two
neighbouring corners, since a turn that is not by `0°` leaves only the points of one line alone. For
each arrow there is a turn that carries a fixed arrow to it: its matrix is computed in `ℤ[φ]`, up to
a common factor, and all its properties are decided there.
-/

open scoped RealInnerProductSpace
open Claim4 Claim4.Z3
open Arche.Lessons.Reflections.RotationsOfSpace (O proper ends finitePoles poles representatives Pole)
open Arche.Lessons.Reflections.Rotations (enumerate order orbitSize count term)

/-! ### Turns, neighbours, arrows -/

/-- The linear isometries of the space with the determinant `1` that send `X` onto itself. -/
def Turns (X : Set V) : Subgroup O where
  carrier := {g | LinearMap.det g.toLinearEquiv.toLinearMap = 1 ∧ g '' X = X}
  one_mem' := ⟨LinearMap.det_id, Set.image_id X⟩
  mul_mem' := by
    rintro g h ⟨g1, g2⟩ ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have e : (g * h).toLinearEquiv.toLinearMap =
          g.toLinearEquiv.toLinearMap ∘ₗ h.toLinearEquiv.toLinearMap := rfl
      rw [e, LinearMap.det_comp, g1, h1, one_mul]
    · have e : (⇑(g * h) : V → V) = g ∘ h := rfl
      rw [e, Set.image_comp, h2, g2]
  inv_mem' := by
    rintro g ⟨g1, g2⟩
    have e : g⁻¹.toLinearEquiv.toLinearMap ∘ₗ g.toLinearEquiv.toLinearMap = LinearMap.id := by
      ext1 x; exact g.symm_apply_apply x
    refine ⟨?_, ?_⟩
    · have := congrArg LinearMap.det e
      rwa [LinearMap.det_comp, g1, mul_one, LinearMap.det_id] at this
    · conv_lhs => rw [← g2]
      rw [← Set.image_comp]
      have : (⇑g⁻¹ ∘ ⇑g : V → V) = id := funext g.symm_apply_apply
      rw [this, Set.image_id]

/-- The arrows of `X`: the ordered pairs of neighbouring corners. Two different corners are
neighbours if no two different corners are closer to each other. -/
def arrows (X : Set V) : Set (V × V) :=
  {a | a.1 ∈ X ∧ a.2 ∈ X ∧ a.1 ≠ a.2 ∧ ∀ u ∈ X, ∀ v ∈ X, u ≠ v → dist a.1 a.2 ≤ dist u v}

/-- The edges of `X`: the pairs of neighbouring corners without an order. -/
def edges (X : Set V) : Set (Set V) := (fun a : V × V => {a.1, a.2}) '' arrows X

/-! ### The computation in `ℤ[φ]` -/

/-- All pairs of an entry of the list and a later one. -/
def pairsOf : List Z3 → List (Z3 × Z3)
  | [] => []
  | u :: L => (L.map fun v => (u, v)) ++ pairsOf L

/-- The edges, each with one order of its ends. -/
def EL (L : List Z3) (m : Gold) : List (Z3 × Z3) := (pairsOf L).filter fun a => sqd a.1 a.2 = m

/-- The arrows. -/
def AL (L : List Z3) (m : Gold) : List (Z3 × Z3) := EL L m ++ (EL L m).map Prod.swap

/-- The square of the length of the vector product of `x` and `y`, if these have the same length. -/
def del (o : Z3 × Z3) : Gold := dot o.1 o.1 * dot o.1 o.1 - dot o.1 o.2 * dot o.1 o.2

/-- The image of `v` under the turn that carries the arrow `o` to the arrow `a`, times `del o`. -/
def img (o a : Z3 × Z3) (v : Z3) : Z3 :=
  smul (dot v o.1 * dot o.1 o.1 - dot v o.2 * dot o.1 o.2) a.1 +
  smul (dot v o.2 * dot o.1 o.1 - dot v o.1 * dot o.1 o.2) a.2 +
  smul (dot v (cross o.1 o.2)) (cross a.1 a.2)

/-- The columns of this turn, times `del o`. -/
def col (o a : Z3 × Z3) : Fin 3 → Z3 :=
  ![img o a ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, img o a ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩,
    img o a ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩]

/-- The linear map with the given columns. -/
def lin (c : Fin 3 → Z3) (v : Z3) : Z3 := smul v.x (c 0) + smul v.y (c 1) + smul v.z (c 2)

/-- What is checked for a list `L` of corners, the square `m` of the smallest distance and one arrow
`o`: which pairs are neighbours, and that for each arrow `a` the computed matrix is a turn which
carries `o` to `a` and corners to corners. -/
def Good (L : List Z3) (m : Gold) (o : Z3 × Z3) : Prop :=
  (∀ u ∈ L, ∀ v ∈ L, u = v ∨ (sqd u v = m ∧ (u, v) ∈ AL L m) ∨ (sqd u v - m).Pos) ∧
  (∀ a ∈ AL L m, a.1 ∈ L ∧ a.2 ∈ L ∧ sqd a.1 a.2 = m) ∧ (AL L m).Nodup ∧
  o ∈ AL L m ∧ cross o.1 o.2 ≠ ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ ∧ (del o).Pos ∧
  ∀ a ∈ AL L m,
    (∀ i j, dot (col o a i) (col o a j) = if i = j then del o * del o else ⟨0, 0⟩) ∧
    dot (col o a 0) (cross (col o a 1) (col o a 2)) = del o * del o * del o ∧
    lin (col o a) o.1 = smul (del o) a.1 ∧ lin (col o a) o.2 = smul (del o) a.2 ∧
    ∀ v ∈ L, ∃ w ∈ L, lin (col o a) v = smul (del o) w

instance (L : List Z3) (m : Gold) (o : Z3 × Z3) : Decidable (Good L m o) := by
  unfold Good; infer_instance

/-- An arrow of the tetrahedron. -/
def tetraO : Z3 × Z3 := (⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩⟩)
/-- An arrow of the cube. -/
def cubeO : Z3 × Z3 := (⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩)
/-- An arrow of the octahedron. -/
def octaO : Z3 × Z3 := (⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩)
/-- An arrow of the icosahedron. -/
def icoO : Z3 × Z3 := (⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩, ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩)
/-- An arrow of the dodecahedron. -/
def dodO : Z3 × Z3 := (⟨⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩⟩, ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 2⟩⟩)

theorem tetraGood : Good tetraL ⟨8, 0⟩ tetraO := by decide +kernel
theorem cubeGood : Good cubeL ⟨4, 0⟩ cubeO := by decide +kernel
theorem octaGood : Good octaL ⟨2, 0⟩ octaO := by decide +kernel
theorem icoGood : Good icoL ⟨4, 0⟩ icoO := by decide +kernel
theorem dodGood : Good dodL ⟨4, 4⟩ dodO := by decide +kernel

theorem lengths : (EL tetraL ⟨8, 0⟩).length = 6 ∧ (EL cubeL ⟨4, 0⟩).length = 12 ∧
    (EL octaL ⟨2, 0⟩).length = 12 ∧ (EL icoL ⟨4, 0⟩).length = 30 ∧
    (EL dodL ⟨4, 4⟩).length = 30 := by decide +kernel

/-- Twice the middles of the edges of the cube. -/
def midL : List Z3 := (EL cubeL ⟨4, 0⟩).map fun a => a.1 + a.2

/-- The turns of the cube, written with the arrow to which `cubeO` goes: how many leave a corner, a
centre of a face, the middle of an edge alone; and each that is not by `0°` leaves such a point
alone. -/
theorem cubePoles :
    (∀ u ∈ cubeL, ((AL cubeL ⟨4, 0⟩).filter fun a =>
      lin (col cubeO a) u = smul (del cubeO) u).length = 3) ∧
    (∀ u ∈ octaL, ((AL cubeL ⟨4, 0⟩).filter fun a =>
      lin (col cubeO a) u = smul (del cubeO) u).length = 4) ∧
    (∀ u ∈ midL, ((AL cubeL ⟨4, 0⟩).filter fun a =>
      lin (col cubeO a) u = smul (del cubeO) u).length = 2) ∧
    (∀ a ∈ AL cubeL ⟨4, 0⟩, a = cubeO ∨
      ∃ u ∈ cubeL ++ octaL ++ midL, lin (col cubeO a) u = smul (del cubeO) u) ∧
    (∀ u ∈ cubeL ++ octaL ++ midL, ∃ a ∈ AL cubeL ⟨4, 0⟩, a ≠ cubeO ∧
      lin (col cubeO a) u = smul (del cubeO) u) := by decide +kernel

theorem cubeLists : (∀ u ∈ cubeL, -u ∈ cubeL ∧ dot u u = ⟨3, 0⟩) ∧
    (∀ u ∈ octaL, -u ∈ octaL ∧ dot u u = ⟨1, 0⟩) ∧ (∀ u ∈ midL, -u ∈ midL ∧ dot u u = ⟨8, 0⟩) ∧
    midL.Nodup ∧ midL.length = 12 ∧
    (∀ a ∈ AL cubeL ⟨4, 0⟩, a.1 + a.2 ∈ midL) ∧
    (∀ u ∈ octaL, ∃ x ∈ cubeL, ∃ y ∈ cubeL, sqd x y = ⟨8, 0⟩ ∧ x + y = smul ⟨2, 0⟩ u) ∧
    (∀ x ∈ cubeL, ∀ y ∈ cubeL, sqd x y = ⟨8, 0⟩ → ∃ u ∈ octaL, x + y = smul ⟨2, 0⟩ u) ∧
    (∀ x ∈ cubeL, ∃ y, (x, y) ∈ AL cubeL ⟨4, 0⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  all_goals try decide +kernel
  have h : ∀ x ∈ cubeL, ∃ y ∈ cubeL, (x, y) ∈ AL cubeL ⟨4, 0⟩ := by decide +kernel
  obtain ⟨y, -, hy⟩ := h x hx
  exact ⟨y, hy⟩

/-! ### A turn from its columns -/

/-- Three orthogonal unit vectors with the determinant `1` are the columns of a turn. -/
theorem exists_turn {c : Fin 3 → V} (h : ∀ i j, ⟪c i, c j⟫ = if i = j then (1 : ℝ) else 0)
    (hd : ⟪c 0, cr (c 1) (c 2)⟫ = 1) :
    ∃ g : O, LinearMap.det g.toLinearEquiv.toLinearMap = 1 ∧
      ∀ v : V, g v = v 0 • c 0 + v 1 • c 1 + v 2 • c 2 := by
  let f : V →ₗ[ℝ] V :=
    { toFun := fun v => v 0 • c 0 + v 1 • c 1 + v 2 • c 2
      map_add' := fun v w => by simp only [PiLp.add_apply]; module
      map_smul' := fun r v => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  have hf (v : V) : f v = v 0 • c 0 + v 1 • c 1 + v 2 • c 2 := rfl
  have hn (v : V) : ‖f v‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hf, inner_three v v]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h]
    simp
  let i : V →ₗᵢ[ℝ] V := ⟨f, hn⟩
  refine ⟨i.toLinearIsometryEquiv rfl, ?_, fun v => rfl⟩
  have e : (i.toLinearIsometryEquiv rfl).toLinearEquiv.toLinearMap = f := rfl
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [e, ← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have m (k l : Fin 3) : LinearMap.toMatrix b b f k l = c l k := by
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, hf]
    fin_cases l <;> simp
  simp only [m]
  rw [inner_three] at hd
  have e0 : cr (c 1) (c 2) 0 = c 1 1 * c 2 2 - c 1 2 * c 2 1 := rfl
  have e1 : cr (c 1) (c 2) 1 = c 1 2 * c 2 0 - c 1 0 * c 2 2 := rfl
  have e2 : cr (c 1) (c 2) 2 = c 1 0 * c 2 1 - c 1 1 * c 2 0 := rfl
  rw [e0, e1, e2] at hd
  linear_combination hd

theorem ι_lin (c : Fin 3 → Z3) (v : Z3) :
    ι (lin c v) = (ι v) 0 • ι (c 0) + (ι v) 1 • ι (c 1) + (ι v) 2 • ι (c 2) := by
  rw [lin, ι_add, ι_add, ι_smul, ι_smul, ι_smul]; rfl

/-- A turn that is not by `0°` leaves only the points of one line alone. -/
theorem fixed_line {X : Set V} {g : O} (hg : g ∈ Turns X) {x y : V} (hx : g x = x) (hy : g y = y)
    (h : cr x y ≠ 0) : g = 1 := by
  by_contra hne
  obtain ⟨p, -, -, hp⟩ := ends (G := Turns X) (fun k => k.2.1) ⟨g, hg⟩
    (fun e => hne (congrArg Subtype.val e))
  have key {v : V} (hv : g v = v) : ∃ r : ℝ, v = r • p := by
    by_cases h0 : v = 0
    · exact ⟨0, by rw [h0, zero_smul]⟩
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have e : v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      rcases hp (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
        (by change g _ = _; rw [map_smul, hv]) with h | h
      · exact ⟨‖v‖, by rw [← h]; exact e⟩
      · exact ⟨-‖v‖, by rw [neg_smul, ← smul_neg, ← h]; exact e⟩
  obtain ⟨r, rfl⟩ := key hx
  obtain ⟨s, rfl⟩ := key hy
  apply h
  ext i
  fin_cases i <;> simp [cr, pt] <;> ring

theorem det_mul_inv_mem {X : Set V} {g h : O} (hg : g ∈ Turns X) (hh : h ∈ Turns X) {x y : V}
    (hx : g x = h x) (hy : g y = h y) (hc : cr x y ≠ 0) : g = h := by
  have e : h⁻¹ * g = 1 := by
    refine fixed_line ((Turns X).mul_mem ((Turns X).inv_mem hh) hg) (x := x) (y := y) ?_ ?_ hc
    · change h.symm (g x) = x
      rw [hx, h.symm_apply_apply]
    · change h.symm (g y) = y
      rw [hy, h.symm_apply_apply]
  exact (inv_mul_eq_one.1 e).symm

/-- A linear isometry with the determinant 1 that carries a finite set into itself is one of its
turns. -/
theorem mem_turns {X : Set V} (hX : X.Finite) {g : O}
    (hd : LinearMap.det g.toLinearEquiv.toLinearMap = 1) (h : ∀ x ∈ X, g x ∈ X) : g ∈ Turns X :=
  ⟨hd, Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 h)
    (Set.ncard_image_of_injective X g.injective).ge hX⟩

theorem turns_mem {X : Set V} {g : O} (hg : g ∈ Turns X) {x : V} (hx : x ∈ X) : g x ∈ X := by
  have := Set.mem_image_of_mem g hx
  rwa [hg.2] at this

theorem finite_pts (c : ℝ) (L : List Z3) : (pts c L).Finite := by
  have : {u | u ∈ L}.Finite := List.finite_toSet L
  exact this.image _

theorem arrows_move {X : Set V} {g : O} (hg : g ∈ Turns X) {a : V × V} (ha : a ∈ arrows X) :
    (g a.1, g a.2) ∈ arrows X := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  refine ⟨turns_mem hg h1, turns_mem hg h2, g.injective.ne h3, ?_⟩
  rw [g.dist_map]
  exact h4

section
variable {c : ℝ} (hc : 0 < c) {L : List Z3} {m : Gold} {o : Z3 × Z3} (hG : Good L m o)
include hc hG

theorem base_cr : cr (κ c o.1) (κ c o.2) ≠ 0 := by
  obtain ⟨-, -, -, -, h, -⟩ := hG
  rw [κ, κ, cr_smul, ← cross_ι, smul_ne_zero_iff]
  refine ⟨by positivity, fun z => h ?_⟩
  rw [← ι_zero] at z
  exact ι_inj z

/-- The arrows are the pairs in the list. -/
theorem arrows_eq : arrows (pts c L) = (fun a => (κ c a.1, κ c a.2)) '' {a | a ∈ AL L m} := by
  have hG' := hG
  obtain ⟨h1, h2, -, ho, -⟩ := hG'
  have hd {u v : Z3} (h : sqd u v = m) : dist (κ c u) (κ c v) = c * √m.r := by
    rw [dist_κ hc, ← h, sqd_r, Real.sqrt_sq dist_nonneg]
  have hlt {u v : Z3} (h : (sqd u v - m).Pos) : c * √m.r < dist (κ c u) (κ c v) := by
    have := h.r_pos
    rw [Gold.r_sub, sqd_r] at this
    rw [dist_κ hc]
    refine mul_lt_mul_of_pos_left ?_ hc
    rw [← Real.sqrt_sq (dist_nonneg (x := ι u) (y := ι v))]
    refine Real.sqrt_lt_sqrt ?_ (by linarith)
    rw [← (h2 o ho).2.2, sqd_r]
    positivity
  have hle {u v : Z3} (hu : u ∈ L) (hv : v ∈ L) (hne : u ≠ v) :
      c * √m.r ≤ dist (κ c u) (κ c v) := by
    rcases h1 u hu v hv with e | ⟨e, -⟩ | e
    · exact absurd e hne
    · exact (hd e).ge
    · exact (hlt e).le
  have hne : ∀ a ∈ AL L m, a.1 ≠ a.2 := by
    -- equal corners would have `m = 0`, and then the base arrow would have no vector product
    intro a ha e
    have z := (h2 a ha).2.2
    rw [e] at z
    have z' := congrArg Gold.r z
    rw [sqd_r, dist_self] at z'
    have o1 := congrArg Gold.r (h2 o ho).2.2
    rw [← z', sqd_r] at o1
    have : dist (ι o.1) (ι o.2) = 0 := by simpa using o1
    have e' := ι_inj (dist_eq_zero.1 this)
    refine base_cr hc hG ?_
    rw [e']
    ext i
    fin_cases i <;> simp [cr, pt] <;> ring
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hne', hmin⟩
    refine ⟨(u, v), ?_, rfl⟩
    rcases h1 u hu v hv with e | ⟨-, e⟩ | e
    · exact absurd (congrArg (κ c) e) hne'
    · exact e
    · exfalso
      obtain ⟨o1, o2, o3⟩ := h2 o ho
      have := hmin _ ⟨o.1, o1, rfl⟩ _ ⟨o.2, o2, rfl⟩ ((κ_inj hc).ne (hne o ho))
      rw [hd o3] at this
      exact absurd this (not_le.2 (hlt e))
  · rintro ⟨a, ha, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨a1, a2, a3⟩ := h2 a ha
    refine ⟨⟨_, a1, rfl⟩, ⟨_, a2, rfl⟩, (κ_inj hc).ne (hne a ha), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact (hd a3).le.trans (hle hu hv fun e => huv (congrArg _ e))

omit hc in
/-- For each arrow there is a turn that carries the arrow `o` to it, and it has the computed
matrix. -/
theorem exists_arrow {a : Z3 × Z3} (ha : a ∈ AL L m) : ∃ g ∈ Turns (pts c L),
    g (κ c o.1) = κ c a.1 ∧ g (κ c o.2) = κ c a.2 ∧
    ∀ (k : ℝ) (u : Z3), (del o).r • g (κ k u) = κ k (lin (col o a) u) := by
  obtain ⟨-, -, -, -, -, hp, h⟩ := hG
  obtain ⟨h1, h2, h3, h4, h5⟩ := h a ha
  have pos := hp.r_pos
  have hr : (del o).r ≠ 0 := pos.ne'
  obtain ⟨g, gd, hg⟩ := exists_turn (c := fun i => (del o).r⁻¹ • ι (col o a i)) (by
    intro i j
    rw [real_inner_smul_left, real_inner_smul_right, ← dot_r, h1]
    split
    · rw [Gold.r_mul]; field_simp
    · simp [Gold.r]) (by
    rw [cr_smul, ← cross_ι, real_inner_smul_left, real_inner_smul_right, ← dot_r, h2, Gold.r_mul,
      Gold.r_mul]
    field_simp)
  have all (k : ℝ) (u : Z3) : (del o).r • g (κ k u) = κ k (lin (col o a) u) := by
    rw [κ, κ, map_smul, smul_comm, hg, ι_lin]
    congr 1
    rw [smul_add, smul_add]
    simp only [smul_smul]
    congr 1
    · congr 1
      · congr 1; field_simp
      · congr 1; field_simp
    · congr 1; field_simp
  have goes {k : ℝ} {u w : Z3} (e : lin (col o a) u = smul (del o) w) : g (κ k u) = κ k w := by
    have := all k u
    rw [e, κ, κ, ι_smul, smul_comm k] at this
    exact smul_right_injective V hr this
  refine ⟨g, mem_turns (finite_pts c L) gd ?_, goes h3, goes h4, all⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨w, hw, e⟩ := h5 v hv
  exact ⟨w, hw, (goes e).symm⟩

theorem image_arrow {g : O} (hg : g ∈ Turns (pts c L)) :
    ∃ a ∈ AL L m, g (κ c o.1) = κ c a.1 ∧ g (κ c o.2) = κ c a.2 := by
  have ho : (κ c o.1, κ c o.2) ∈ arrows (pts c L) := by
    rw [arrows_eq hc hG]; exact ⟨o, hG.2.2.2.1, rfl⟩
  have := arrows_move hg ho
  rw [arrows_eq hc hG] at this
  obtain ⟨a, ha, e⟩ := this
  exact ⟨a, ha, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩

/-- Every turn of the solid is one of the computed ones. -/
theorem turn_form {g : O} (hg : g ∈ Turns (pts c L)) :
    ∃ a ∈ AL L m, (g (κ c o.1) = κ c a.1 ∧ g (κ c o.2) = κ c a.2) ∧
      ∀ (k : ℝ) (u : Z3), (del o).r • g (κ k u) = κ k (lin (col o a) u) := by
  obtain ⟨a, ha, h1, h2⟩ := image_arrow hc hG hg
  obtain ⟨g', hg', h1', h2', h⟩ := exists_arrow hG ha
  have : g = g' := det_mul_inv_mem hg hg' (h1.trans h1'.symm) (h2.trans h2'.symm) (base_cr hc hG)
  rw [this]
  exact ⟨a, ha, ⟨h1', h2'⟩, h⟩

/-- For two arrows there is exactly one turn that carries the first to the second. -/
theorem simply_transitive {a b : V × V} (ha : a ∈ arrows (pts c L)) (hb : b ∈ arrows (pts c L)) :
    ∃! g : O, g ∈ Turns (pts c L) ∧ g a.1 = b.1 ∧ g a.2 = b.2 := by
  rw [arrows_eq hc hG] at ha hb
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  obtain ⟨g, hg, g1, g2, -⟩ := exists_arrow hG ha
  obtain ⟨h, hh, h1, h2, -⟩ := exists_arrow hG hb
  refine ⟨h * g⁻¹, ⟨(Turns _).mul_mem hh ((Turns _).inv_mem hg), ?_, ?_⟩, ?_⟩
  · change h (g.symm (κ c a.1)) = κ c b.1
    rw [← g1, g.symm_apply_apply, h1]
  · change h (g.symm (κ c a.2)) = κ c b.2
    rw [← g2, g.symm_apply_apply, h2]
  · rintro k ⟨hk, k1, k2⟩
    rw [eq_mul_inv_iff_mul_eq]
    refine det_mul_inv_mem ((Turns _).mul_mem hk hg) hh ?_ ?_ (base_cr hc hG)
    · change k (g (κ c o.1)) = _
      rw [g1, h1]; exact k1
    · change k (g (κ c o.2)) = _
      rw [g2, h2]; exact k2

omit hG in
theorem pair_inj : Function.Injective fun a : Z3 × Z3 => (κ c a.1, κ c a.2) := by
  intro a b h
  exact Prod.ext (κ_inj hc (congrArg Prod.fst h)) (κ_inj hc (congrArg Prod.snd h))

/-- Turns with a property are counted with their arrows. -/
theorem card_turns_with (P : O → Prop) (Q : Z3 × Z3 → Prop) [DecidablePred Q]
    (h : ∀ g ∈ Turns (pts c L), ∀ a ∈ AL L m, g (κ c o.1) = κ c a.1 → g (κ c o.2) = κ c a.2 →
      (∀ (k : ℝ) (u : Z3), (del o).r • g (κ k u) = κ k (lin (col o a) u)) → (P g ↔ Q a)) :
    {g : O | g ∈ Turns (pts c L) ∧ P g}.ncard = ((AL L m).filter fun a => Q a).length := by
  let Φ : O → V × V := fun g => (g (κ c o.1), g (κ c o.2))
  have inj : Set.InjOn Φ {g : O | g ∈ Turns (pts c L) ∧ P g} := by
    rintro g ⟨hg, -⟩ g' ⟨hg', -⟩ e
    exact det_mul_inv_mem hg hg' (congrArg Prod.fst e) (congrArg Prod.snd e) (base_cr hc hG)
  have im : Φ '' {g : O | g ∈ Turns (pts c L) ∧ P g} =
      (fun a : Z3 × Z3 => (κ c a.1, κ c a.2)) ''
        (((AL L m).filter fun a => Q a).toFinset : Set (Z3 × Z3)) := by
    ext p
    constructor
    · rintro ⟨g, ⟨hg, hP⟩, rfl⟩
      obtain ⟨a, ha, ⟨h1, h2⟩, h3⟩ := turn_form hc hG hg
      refine ⟨a, ?_, (Prod.ext h1 h2).symm⟩
      have := (h g hg a ha h1 h2 h3).1 hP
      simp [ha, this]
    · rintro ⟨a, ha, rfl⟩
      have ha' : a ∈ AL L m ∧ Q a := by simpa using ha
      obtain ⟨g, hg, h1, h2, h3⟩ := exists_arrow hG ha'.1
      exact ⟨g, ⟨hg, (h g hg a ha'.1 h1 h2 h3).2 ha'.2⟩, Prod.ext h1 h2⟩
  rw [← inj.ncard_image, im, Set.ncard_image_of_injective _ (pair_inj hc), Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (hG.2.2.1.filter _)]

theorem card_turns : Nat.card (Turns (pts c L)) = 2 * (EL L m).length := by
  have := card_turns_with hc hG (fun _ => True) (fun _ => True) (fun _ _ _ _ _ _ _ => Iff.rfl)
  have e : {g : O | g ∈ Turns (pts c L) ∧ True} = (Turns (pts c L) : Set O) := by
    ext g; simp
  rw [e] at this
  change Nat.card (Turns (pts c L) : Set O) = _
  rw [Nat.card_coe_set_eq, this]
  simp [AL, two_mul]

theorem card_arrows : (arrows (pts c L)).ncard = 2 * (EL L m).length := by
  have e : {a | a ∈ AL L m} = ((AL L m).toFinset : Set (Z3 × Z3)) := by ext a; simp
  rw [arrows_eq hc hG, Set.ncard_image_of_injective _ (pair_inj hc), e, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hG.2.2.1]
  simp [AL, two_mul]

theorem card_edges : (edges (pts c L)).ncard = (EL L m).length := by
  have nd := List.nodup_append.1 hG.2.2.1
  have e : edges (pts c L) = (fun a : Z3 × Z3 => ({κ c a.1, κ c a.2} : Set V)) ''
      ((EL L m).toFinset : Set (Z3 × Z3)) := by
    rw [edges, arrows_eq hc hG, ← Set.image_comp]
    ext t
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases List.mem_append.1 ha with h | h
      · exact ⟨a, by simpa using h, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
        exact ⟨b, by simpa using hb, Set.pair_comm _ _⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, List.mem_append_left _ (by simpa using ha), rfl⟩
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup nd.1]
  intro a ha b hb h
  have ha' : a ∈ EL L m := by simpa using ha
  have hb' : b ∈ EL L m := by simpa using hb
  rcases Set.pair_eq_pair_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext (κ_inj hc h1) (κ_inj hc h2)
  · exact absurd (Prod.ext (κ_inj hc h1) (κ_inj hc h2) : a = b.swap)
      (nd.2.2 a ha' _ (List.mem_map_of_mem hb'))

theorem finite_turns : Finite (Turns (pts c L)) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_turns hc hG]
  have := hG.2.2.2.1
  intro h
  have : EL L m = [] := List.length_eq_zero_iff.1 (by omega)
  simp_all [AL]

end

/-- What the claim says of each solid, with the corners `X`, the length `d` of the edges and their
number `E`: neighbours are the corners at the distance `d`; there are `E` edges, `2 E` arrows and
`2 E` turns; the turns send arrows to arrows; and for any two arrows exactly one turn sends the first
to the second. -/
def Simply (X : Set V) (d : ℝ) (E : ℕ) : Prop :=
  (∀ a : V × V, a ∈ arrows X ↔ a.1 ∈ X ∧ a.2 ∈ X ∧ dist a.1 a.2 = d) ∧
  (edges X).ncard = E ∧ (arrows X).ncard = 2 * E ∧ Nat.card (Turns X) = 2 * E ∧
  (∀ g ∈ Turns X, ∀ a ∈ arrows X, (g a.1, g a.2) ∈ arrows X) ∧
  ∀ a ∈ arrows X, ∀ b ∈ arrows X, ∃! g : O, g ∈ Turns X ∧ g a.1 = b.1 ∧ g a.2 = b.2

theorem simply {c d : ℝ} (hc : 0 < c) {L : List Z3} {m : Gold} {o : Z3 × Z3} (hG : Good L m o)
    (hd : 0 < d) (hm : c ^ 2 * m.r = d ^ 2) {E : ℕ} (hE : (EL L m).length = E) :
    Simply (pts c L) d E := by
  subst hE
  refine ⟨fun a => ?_, card_edges hc hG, card_arrows hc hG, card_turns hc hG,
    fun g hg a ha => arrows_move hg ha, fun a ha b hb => simply_transitive hc hG ha hb⟩
  rw [arrows_eq hc hG]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hG.2.1 b hb
    exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩, (dist_eq_iff hc hd.le hm _ _).2 h3⟩
  · obtain ⟨x, y⟩ := a
    rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, h⟩
    refine ⟨(u, v), ?_, rfl⟩
    rcases hG.1 u hu v hv with rfl | ⟨-, e⟩ | e
    · change dist (κ c u) (κ c u) = d at h
      rw [dist_self] at h
      exact absurd h hd.ne
    · exact e
    · exact absurd h (lt_dist_iff hc hd.le hm e).ne'

/-! ### Cube and octahedron, icosahedron and dodecahedron -/

theorem tetra_simply : Simply tetra √8 6 := by
  rw [tetra_eq]
  exact simply one_pos tetraGood (by positivity) (by rw [eight_r]; ring) lengths.1

theorem cube_simply : Simply cube 2 12 := by
  rw [cube_eq]
  exact simply one_pos cubeGood two_pos (by rw [four_r]; ring) lengths.2.1

theorem octa_simply : Simply octa √2 12 := by
  rw [octa_eq]
  exact simply one_pos octaGood (by positivity) (by rw [two_r]; ring) lengths.2.2.1

theorem ico_simply : Simply ico 2 30 := by
  rw [ico_eq]
  exact simply one_pos icoGood two_pos (by rw [four_r]; ring) lengths.2.2.2.1

theorem dod_simply : Simply dod (2 * Real.goldenRatio / 3) 30 := by
  have := Real.goldenRatio_pos
  rw [dod_eq]
  exact simply third dodGood (by positivity) (by rw [diag_r]; ring) lengths.2.2.2.2

/-- The centres of the faces of the cube are the middles of the diagonals of its squares. -/
theorem octa_mid : octa = {m | ∃ x ∈ cube, ∃ y ∈ cube, dist x y = √8 ∧ m = (1 / 2 : ℝ) • (x + y)} := by
  obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := cubeLists
  have half {x y u : Z3} (h : x + y = smul ⟨2, 0⟩ u) :
      κ 1 u = (1 / 2 : ℝ) • (κ 1 x + κ 1 y) := by
    have := congrArg ι h
    have r2 : (⟨2, 0⟩ : Gold).r = 2 := by simp [Gold.r]
    rw [ι_add, ι_smul, r2] at this
    rw [κ_one, κ_one, κ_one, this, smul_smul]
    norm_num
  rw [octa_eq, cube_eq]
  ext m
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, hx, y, hy, h, e⟩ := h1 u hu
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, (d8 _ _).2 h, half e⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h, rfl⟩
    obtain ⟨u, hu, e⟩ := h2 x hx y hy ((d8 _ _).1 h)
    exact ⟨u, hu, half e⟩

theorem cube_octa : Turns cube = Turns octa := by
  have fin : Finite (Turns octa) := by rw [octa_eq]; exact finite_turns one_pos octaGood
  refine Subgroup.eq_of_le_of_card_ge (fun g hg => ?_)
    (by rw [cube_simply.2.2.2.1, octa_simply.2.2.2.1])
  refine mem_turns (by rw [octa_eq]; exact finite_pts _ _) hg.1 ?_
  rw [octa_mid]
  rintro _ ⟨x, hx, y, hy, h, rfl⟩
  exact ⟨g x, turns_mem hg hx, g y, turns_mem hg hy, by rw [g.dist_map, h],
    by rw [map_smul, map_add]⟩

theorem ico_dod : Turns ico = Turns dod := by
  have fin : Finite (Turns dod) := by rw [dod_eq]; exact finite_turns third dodGood
  refine Subgroup.eq_of_le_of_card_ge (fun g hg => ?_)
    (by rw [ico_simply.2.2.2.1, dod_simply.2.2.2.1])
  refine mem_turns (by rw [dod_eq]; exact finite_pts _ _) hg.1 ?_
  rintro _ ⟨x, hx, y, hy, z, hz, h1, h2, h3, rfl⟩
  exact ⟨g x, turns_mem hg hx, g y, turns_mem hg hy, g z, turns_mem hg hz, by rw [g.dist_map, h1],
    by rw [g.dist_map, h2], by rw [g.dist_map, h3],
    by rw [centre, centre, map_smul, map_add, map_add]⟩

/-! ### The poles of the cube -/

/-- The point of the unit sphere over `x`. -/
noncomputable def dir (x : V) : V := ‖x‖⁻¹ • x

/-- The middles of the edges. -/
def mids (X : Set V) : Set V := {m | ∃ a ∈ arrows X, m = (1 / 2 : ℝ) • (a.1 + a.2)}

/-- The poles of the turns of `X`: the points of the unit sphere that a turn which is not by `0°`
leaves alone. -/
def polesOf (X : Set V) : Set V := {p | ‖p‖ = 1 ∧ ∃ g ∈ Turns X, g ≠ 1 ∧ g p = p}

/-- `n` turns of `X` leave a point of `P` alone; the points of the unit sphere over `P` are `k`
poles, each left alone by `n` turns; and they are one class: the turns of `X` carry each of them
exactly to all of them. -/
def PoleClass (X P : Set V) (n k : ℕ) : Prop :=
  (∀ x ∈ P, {g : O | g ∈ Turns X ∧ g x = x}.ncard = n) ∧ (dir '' P).ncard = k ∧
  ∀ p ∈ dir '' P, {g : O | g ∈ Turns X ∧ g p = p}.ncard = n ∧
    {q | ∃ g ∈ Turns X, q = g p} = dir '' P

theorem dir_map (g : O) (x : V) : g (dir x) = dir (g x) := by
  rw [dir, dir, map_smul, g.norm_map]

theorem dir_inj {x y : V} (h : ‖x‖ = ‖y‖) (h0 : ‖x‖ ≠ 0) (e : dir x = dir y) : x = y := by
  rw [dir, dir, ← h] at e
  exact smul_right_injective V (inv_ne_zero h0) e

theorem dir_fix (g : O) {x : V} (h0 : ‖x‖ ≠ 0) : g (dir x) = dir x ↔ g x = x := by
  rw [dir_map]
  exact ⟨fun h => dir_inj (g.norm_map x) (by rwa [g.norm_map]) h, fun h => by rw [h]⟩

theorem mids_eq : mids cube = pts (1 / 2) midL := by
  have half (x y : Z3) : (1 / 2 : ℝ) • (κ 1 x + κ 1 y) = κ (1 / 2) (x + y) := by
    rw [κ_one, κ_one, κ, ι_add]
  rw [mids, cube_eq, arrows_eq one_pos cubeGood]
  ext m
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, cubeLists.2.2.2.2.2.1 a ha, (half _ _).symm⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
    exact ⟨_, ⟨a, List.mem_append_left _ ha, rfl⟩, (half _ _).symm⟩

theorem fix_iff {o a : Z3 × Z3} {g : O} (hp : (del o).Pos)
    (h : ∀ (k : ℝ) (u : Z3), (del o).r • g (κ k u) = κ k (lin (col o a) u)) {k : ℝ} (hk : 0 < k)
    (u : Z3) : g (κ k u) = κ k u ↔ lin (col o a) u = smul (del o) u := by
  have e : (del o).r • κ k u = κ k (smul (del o) u) := by rw [κ, κ, ι_smul, smul_comm]
  constructor
  · intro h1
    have := h k u
    rw [h1, e] at this
    exact (κ_inj hk this).symm
  · intro h1
    have := h k u
    rw [h1, ← e] at this
    exact smul_right_injective V hp.r_pos.ne' this

theorem fix_count {k : ℝ} (hk : 0 < k) (u : Z3) : {g : O | g ∈ Turns cube ∧ g (κ k u) = κ k u}.ncard =
    ((AL cubeL ⟨4, 0⟩).filter fun a => lin (col cubeO a) u = smul (del cubeO) u).length := by
  rw [cube_eq]
  exact card_turns_with one_pos cubeGood _ _
    fun g _ a _ _ _ h => fix_iff cubeGood.2.2.2.2.2.1 h hk u

theorem norm_κ {k : ℝ} (hk : 0 < k) (u : Z3) : ‖κ k u‖ = k * √(dot u u).r := by
  rw [κ, norm_smul, Real.norm_of_nonneg hk.le, dot_r, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- The three classes, from the lists. -/
theorem poleClass {k : ℝ} (hk : 0 < k) {L : List Z3} (hL : L.Nodup) {m : Gold} (hm : m.Pos)
    (hd : ∀ u ∈ L, dot u u = m) {n : ℕ} (hn : ∀ u ∈ L, ((AL cubeL ⟨4, 0⟩).filter fun a =>
      lin (col cubeO a) u = smul (del cubeO) u).length = n)
    (hmap : ∀ g ∈ Turns cube, ∀ x ∈ pts k L, g x ∈ pts k L)
    (htr : ∀ x ∈ pts k L, ∀ y ∈ pts k L, ∃ g ∈ Turns cube, g x = y) :
    PoleClass cube (pts k L) n L.length := by
  have nr : ∀ x ∈ pts k L, ‖x‖ = k * √m.r := by
    rintro _ ⟨u, hu, rfl⟩; rw [norm_κ hk, hd u hu]
  have n0 : k * √m.r ≠ 0 := (mul_pos hk (Real.sqrt_pos.2 hm.r_pos)).ne'
  have st : ∀ x ∈ pts k L, {g : O | g ∈ Turns cube ∧ g x = x}.ncard = n := by
    rintro _ ⟨u, hu, rfl⟩; rw [fix_count hk, hn u hu]
  refine ⟨st, ?_, ?_⟩
  · rw [Set.InjOn.ncard_image, ncard_pts hk hL]
    intro x hx y hy h
    exact dir_inj ((nr x hx).trans (nr y hy).symm) (by rwa [nr x hx]) h
  · rintro _ ⟨x, hx, rfl⟩
    constructor
    · simp only [dir_fix _ (show ‖x‖ ≠ 0 by rwa [nr x hx])]
      exact st x hx
    · ext q
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨g x, hmap g hg x hx, (dir_map g x).symm⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨g, hg, h⟩ := htr x hx y hy
        exact ⟨g, hg, by rw [dir_map, h]⟩

theorem corner_class : PoleClass cube cube 3 8 := by
  have key : PoleClass cube (pts 1 cubeL) 3 cubeL.length := by
    refine poleClass one_pos nodups.2.2.1 (by decide) (fun u hu => (cubeLists.1 u hu).2)
      cubePoles.1 ?_ ?_
    · rw [← cube_eq]; exact fun g hg x hx => turns_mem hg hx
    · have st : ∀ x ∈ pts 1 cubeL, ∃ y, (x, y) ∈ arrows cube := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy⟩ := cubeLists.2.2.2.2.2.2.2.2 x hx
        exact ⟨κ 1 y, by rw [cube_eq, arrows_eq one_pos cubeGood]; exact ⟨_, hy, rfl⟩⟩
      intro x hx y hy
      obtain ⟨x', hx'⟩ := st x hx
      obtain ⟨y', hy'⟩ := st y hy
      obtain ⟨g, ⟨hg, h, -⟩, -⟩ := cube_simply.2.2.2.2.2 _ hx' _ hy'
      exact ⟨g, hg, h⟩
  rwa [← cube_eq] at key

theorem face_class : PoleClass cube octa 4 6 := by
  have key : PoleClass cube (pts 1 octaL) 4 octaL.length := by
    refine poleClass one_pos nodups.2.2.2.2 (by decide) (fun u hu => (cubeLists.2.1 u hu).2)
      cubePoles.2.1 ?_ ?_
    · rw [← octa_eq, cube_octa]; exact fun g hg x hx => turns_mem hg hx
    · have st : ∀ x ∈ pts 1 octaL, ∃ y, (x, y) ∈ arrows octa := by
        have h : ∀ x ∈ octaL, ∃ y ∈ octaL, (x, y) ∈ AL octaL ⟨2, 0⟩ := by decide +kernel
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, -, hy⟩ := h x hx
        exact ⟨κ 1 y, by rw [octa_eq, arrows_eq one_pos octaGood]; exact ⟨_, hy, rfl⟩⟩
      intro x hx y hy
      obtain ⟨x', hx'⟩ := st x hx
      obtain ⟨y', hy'⟩ := st y hy
      obtain ⟨g, ⟨hg, h, -⟩, -⟩ := octa_simply.2.2.2.2.2 _ hx' _ hy'
      exact ⟨g, cube_octa ▸ hg, h⟩
  rwa [← octa_eq] at key

theorem edge_class : PoleClass cube (mids cube) 2 12 := by
  have key : PoleClass cube (pts (1 / 2) midL) 2 midL.length := by
    refine poleClass (by norm_num) cubeLists.2.2.2.1 (by decide)
      (fun u hu => (cubeLists.2.2.1 u hu).2) cubePoles.2.2.1 ?_ ?_
    · rw [← mids_eq]
      rintro g hg _ ⟨a, ha, rfl⟩
      exact ⟨_, arrows_move hg ha, by rw [map_smul, map_add]⟩
    · rw [← mids_eq]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨g, ⟨hg, h1, h2⟩, -⟩ := cube_simply.2.2.2.2.2 _ ha _ hb
      exact ⟨g, hg, by rw [map_smul, map_add, h1, h2]⟩
  rwa [← mids_eq, cubeLists.2.2.2.2.1] at key

/-- There are no other poles. -/
theorem all_poles : polesOf cube = dir '' mids cube ∪ dir '' cube ∪ dir '' octa := by
  have hΔ := cubeGood.2.2.2.2.2.1
  have pos : ∀ u ∈ cubeL ++ octaL ++ midL, (dot u u).Pos := by decide +kernel
  -- the point of the sphere over an entry of the three lists
  have to_union {u : Z3} (hu : u ∈ cubeL ++ octaL ++ midL) :
      dir (κ 1 u) ∈ dir '' mids cube ∪ dir '' cube ∪ dir '' octa := by
    rw [List.mem_append, List.mem_append] at hu
    rcases hu with (h | h) | h
    · exact .inl (.inr ⟨_, by rw [cube_eq]; exact ⟨u, h, rfl⟩, rfl⟩)
    · exact .inr ⟨_, by rw [octa_eq]; exact ⟨u, h, rfl⟩, rfl⟩
    · refine .inl (.inl ⟨κ (1 / 2) u, by rw [mids_eq]; exact ⟨u, h, rfl⟩, ?_⟩)
      rw [κ_one, κ, dir, dir, norm_smul, smul_smul]
      congr 1
      norm_num
      ring
  have neg_mem {u : Z3} (hu : u ∈ cubeL ++ octaL ++ midL) : -u ∈ cubeL ++ octaL ++ midL := by
    rw [List.mem_append, List.mem_append] at hu ⊢
    exact hu.imp (Or.imp (fun h => (cubeLists.1 u h).1) fun h => (cubeLists.2.1 u h).1)
      fun h => (cubeLists.2.2.1 u h).1
  have norm0 {u : Z3} (hu : u ∈ cubeL ++ octaL ++ midL) : ‖κ 1 u‖ ≠ 0 := by
    rw [norm_κ one_pos, one_mul]
    exact (Real.sqrt_pos.2 (pos u hu).r_pos).ne'
  have unit {x : V} (h : ‖x‖ ≠ 0) : ‖dir x‖ = 1 := by
    rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]
  apply Set.Subset.antisymm
  · rintro p ⟨hp, g, hg, hne, hgp⟩
    have hg' : g ∈ Turns (pts 1 cubeL) := cube_eq ▸ hg
    obtain ⟨a, ha, ⟨h1, h2⟩, h3⟩ := turn_form one_pos cubeGood hg'
    rcases cubePoles.2.2.2.1 a ha with rfl | ⟨u, hu, h⟩
    · exact absurd (det_mul_inv_mem hg' (Turns _).one_mem h1 h2 (base_cr one_pos cubeGood)) hne
    · have fu : g (dir (κ 1 u)) = dir (κ 1 u) :=
        (dir_fix g (norm0 hu)).2 ((fix_iff hΔ h3 one_pos u).2 h)
      obtain ⟨q, -, -, hq⟩ := ends (G := Turns cube) (fun k => k.2.1) ⟨g, hg⟩
        (fun e => hne (congrArg Subtype.val e))
      have e : p = dir (κ 1 u) ∨ p = dir (κ 1 (-u)) := by
        have en : dir (κ 1 (-u)) = -dir (κ 1 u) := by
          rw [κ_one, κ_one, ι_neg, dir, dir, norm_neg, smul_neg]
        rw [en]
        rcases hq p hp hgp with e1 | e1 <;> rcases hq _ (unit (norm0 hu)) fu with e2 | e2 <;>
          rw [e1, e2] <;> simp
      rcases e with rfl | rfl
      · exact to_union hu
      · exact to_union (neg_mem hu)
  · have from_list {u : Z3} (hu : u ∈ cubeL ++ octaL ++ midL) : dir (κ 1 u) ∈ polesOf cube := by
      obtain ⟨a, ha, hne, h⟩ := cubePoles.2.2.2.2 u hu
      obtain ⟨g, hg, h1, h2, h3⟩ := exists_arrow cubeGood ha
      refine ⟨unit (norm0 hu), g, cube_eq ▸ hg, ?_,
        (dir_fix g (norm0 hu)).2 ((fix_iff hΔ h3 one_pos u).2 h)⟩
      rintro rfl
      exact hne (Prod.ext (κ_inj one_pos h1.symm) (κ_inj one_pos h2.symm))
    rintro p ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · rw [mids_eq] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      have e : dir (κ (1 / 2) u) = dir (κ 1 u) := by
        rw [κ_one, κ, dir, dir, norm_smul, smul_smul]
        congr 1
        norm_num
        ring
      rw [e]
      exact from_list (List.mem_append_right _ hu)
    · rw [cube_eq] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact from_list (List.mem_append_left _ (List.mem_append_left _ hu))
    · rw [octa_eq] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact from_list (List.mem_append_left _ (List.mem_append_right _ hu))

/-! ### The equation -/

/-- The equation for three classes with the numbers `2`, `p`, `q`. -/
theorem three_classes {p q N : ℕ} (h : ([2, p, q].map term).sum = 2 - 2 / (N : ℚ)) :
    1 / (p : ℚ) + 1 / q = 1 / 2 + 2 / N := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term] at h
  push_cast at h
  linarith

/-- The claim `m5`. -/
theorem certificate :
    -- for each of the five solids: the length and the number `E` of the edges, `2 E` arrows and
    -- `2 E` turns, and exactly one turn from any arrow to any other
    Simply tetra √8 6 ∧ Simply cube 2 12 ∧ Simply octa √2 12 ∧ Simply ico 2 30 ∧
    Simply dod (2 * Real.goldenRatio / 3) 30 ∧
    -- the numbers of the turns
    Nat.card (Turns tetra) = 12 ∧ Nat.card (Turns cube) = 24 ∧ Nat.card (Turns octa) = 24 ∧
    Nat.card (Turns ico) = 60 ∧ Nat.card (Turns dod) = 60 ∧
    -- five solids, three groups: these are the same maps
    Turns cube = Turns octa ∧ Turns ico = Turns dod ∧
    -- the poles of the cube: 12 over the middles of the edges with the number 2, 8 over the corners
    -- with the number 3, 6 over the middles of the faces with the number 4, and no others
    PoleClass cube (mids cube) 2 12 ∧ PoleClass cube cube 3 8 ∧ PoleClass cube octa 4 6 ∧
    polesOf cube = dir '' mids cube ∪ dir '' cube ∪ dir '' octa ∧
    -- a finite group `G` of turns with `N ≥ 2` elements
    (∀ (G : Subgroup O) [Fintype G], (∀ g : G, LinearMap.det g.val.toLinearEquiv.toLinearMap = 1) →
      2 ≤ Fintype.card G →
      -- has finitely many poles; there is a list with one pole of each class
      Finite (Pole G) ∧ (∃ l : List (Pole G), enumerate G l) ∧
      -- a class with the number `n` has `N / n` poles
      (∀ p : Pole G, Nat.card (MulAction.orbit G p) * order G p = Fintype.card G) ∧
      ∀ l : List (Pole G), enumerate G l →
        -- the sum over the classes of `1 - 1 / n` is `2 - 2 / N`
        (l.map fun p => 1 - 1 / (order G p : ℚ)).sum = 2 - 2 / (Fintype.card G : ℚ) ∧
        -- for three classes with the numbers `2`, `p`, `q`; and with `N = 2 E`
        ∀ p q : ℕ, l.map (order G) = [2, p, q] →
          1 / (p : ℚ) + 1 / q = 1 / 2 + 2 / (Fintype.card G : ℚ) ∧
          ∀ E : ℕ, Fintype.card G = 2 * E → 1 / (p : ℚ) + 1 / q = 1 / 2 + 1 / (E : ℚ)) := by
  refine ⟨tetra_simply, cube_simply, octa_simply, ico_simply, dod_simply, tetra_simply.2.2.2.1,
    cube_simply.2.2.2.1, octa_simply.2.2.2.1, ico_simply.2.2.2.1, dod_simply.2.2.2.1, cube_octa,
    ico_dod, edge_class, corner_class, face_class, all_poles, ?_⟩
  intro G _ d _
  let _ := finitePoles (G := G) d
  refine ⟨inferInstance, ?_, fun p => ?_, fun l hl => ?_⟩
  · obtain ⟨l, hl, -⟩ := representatives G
    exact ⟨l, hl⟩
  · classical
    rw [← orbitSize (G := G) p, Nat.card_eq_fintype_card]
  · have h := count (poles d) l hl
    refine ⟨?_, fun p q e => ?_⟩
    · rw [List.map_map] at h
      exact h
    · rw [e] at h
      have h1 := three_classes h
      refine ⟨h1, fun E hE => ?_⟩
      rw [h1, hE]
      push_cast
      congr 1
      by_cases h0 : (E : ℚ) = 0
      · rw [h0]; norm_num
      · field_simp

end Arche.Developments.ThreePentagons.Claim5
