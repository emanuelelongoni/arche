import Arche.Developments.OneProof.Claim5
import Arche.Developments.OneProof.Claim15
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim16

/-!
Certificate for the claim `m16` of `dev.ana.contract.banach.one-proof-many-spaces`: the lens up to
its edge, and the symmetries of the picture of the problem "Symmetry for nothing".
-/

open Set Metric Pictures Filter Topology TopologicalSpace

/-! ### The lens -/

/-- For `|y| ≤ 8/9` the step does not lead out of the unit disc. -/
theorem stays {y p : Plane} (hy : ‖y‖ ≤ 8 / 9) (hp : ‖p‖ ≤ 1) :
    ‖y + (‖p‖ ^ 2 / 9) • p‖ ≤ 1 := by
  have h : ‖(‖p‖ ^ 2 / 9) • p‖ ≤ 1 / 9 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have := pow_le_one₀ (n := 3) (norm_nonneg p) hp
    linarith [show ‖p‖ ^ 2 / 9 * ‖p‖ = ‖p‖ ^ 3 / 9 by ring]
  linarith [norm_add_le y ((‖p‖ ^ 2 / 9) • p)]

/-- For `|y| ≤ 8/9` the lens can be undone. -/
theorem lens {y : Plane} (hy : ‖y‖ ≤ 8 / 9) :
    ∃! p : Plane, ‖p‖ ≤ 1 ∧ p - (‖p‖ ^ 2 / 9) • p = y := by
  have : CompleteSpace (closedBall (0 : Plane) 1) := isClosed_closedBall.completeSpace_coe
  have : Nonempty (closedBall (0 : Plane) 1) := ⟨⟨0, by simp⟩⟩
  have mem (p : closedBall (0 : Plane) 1) : ‖(p : Plane)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2
  obtain ⟨p, fix, uniq, -⟩ := Room.banach' (q := 1 / 3) (by norm_num)
    (fun p : closedBall (0 : Plane) 1 => (⟨y + (‖(p : Plane)‖ ^ 2 / 9) • (p : Plane),
      mem_closedBall_zero_iff.2 (stays hy (mem p))⟩ : closedBall (0 : Plane) 1)) fun p p' => by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_add_left, dist_eq_norm, dist_eq_norm]
      have e : (‖(p : Plane)‖ ^ 2 / 9) • (p : Plane) - (‖(p' : Plane)‖ ^ 2 / 9) • (p' : Plane) =
          (1 / 9 : ℝ) • (‖(p : Plane)‖ ^ 2 • (p : Plane) - ‖(p' : Plane)‖ ^ 2 • (p' : Plane)) := by
        module
      rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [Claim5.factor (mem p) (mem p')]
  refine ⟨p, ⟨mem p, sub_eq_iff_eq_add.2 (congrArg Subtype.val fix).symm⟩, fun p' hp' => ?_⟩
  exact congrArg Subtype.val (uniq ⟨p', mem_closedBall_zero_iff.2 hp'.1⟩
    (Subtype.ext (sub_eq_iff_eq_add.1 hp'.2).symm))

/-! ### The triangle -/

/-- The three points are the corners of a triangle whose sides all have the length `l > 0`. -/
def EqualSides (c : Fin 3 → Plane) (l : ℝ) : Prop :=
  0 < l ∧ ∀ i j, i ≠ j → dist (c i) (c j) = l

/-- The three maps: the `i`th halves all distances from the corner `c i`. -/
noncomputable def half (c : Fin 3 → Plane) (i : Fin 3) (x : Plane) : Plane :=
  (1 / 2 : ℝ) • (x + c i)

theorem half_shorten (c : Fin 3 → Plane) : Shorten (1 / 2) (half c) := fun i x y => by
  refine le_of_eq ?_
  rw [dist_eq_norm, dist_eq_norm, half, half, ← smul_sub, norm_smul, add_sub_add_right_eq_sub]
  norm_num

theorem dist_sq (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- A point of the triangle in weights. -/
theorem weights {c : Fin 3 → Plane} {x : Plane} (hx : x ∈ convexHull ℝ (range c)) :
    ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ w 0 + w 1 + w 2 = 1 ∧
      ∀ k, x k = w 0 * c 0 k + w 1 * c 1 k + w 2 * c 2 k := by
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨t, w, h0, h1, rfl⟩ := hx
  classical
  have h1' : ∑ i, (if i ∈ t then w i else 0) = 1 := by rw [← h1]; simp
  refine ⟨fun i => if i ∈ t then w i else 0, fun i => ?_, by
    rw [← h1', Fin.sum_univ_three],
    fun k => ?_⟩
  · dsimp only; split_ifs with h
    · exact h0 i h
    · exact le_rfl
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ h1]
    have : ∑ i ∈ t, w i • c i = ∑ i, (if i ∈ t then w i else 0) • c i := by simp [ite_smul]
    rw [this, Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Two points of the triangle whose distance is the side are corners. -/
theorem corner {c : Fin 3 → Plane} {l : ℝ} (hc : EqualSides c l) {x y : Plane}
    (hx : x ∈ convexHull ℝ (range c)) (hy : y ∈ convexHull ℝ (range c)) (h : dist x y = l) :
    ∃ i, x = c i := by
  obtain ⟨w, w0, w1, hw⟩ := weights hx
  obtain ⟨v, v0, v1, hv⟩ := weights hy
  obtain ⟨hl, hs⟩ := hc
  have a := dist_sq (c 0) (c 1)
  have b := dist_sq (c 0) (c 2)
  have d := dist_sq (c 1) (c 2)
  have e := dist_sq x y
  rw [hs 0 1 (by decide)] at a
  rw [hs 0 2 (by decide)] at b
  rw [hs 1 2 (by decide)] at d
  rw [h, hw, hw, hv, hv] at e
  have hw0 : w 0 = 1 - w 1 - w 2 := by linarith
  have hv0 : v 0 = 1 - v 1 - v 2 := by linarith
  have key : l ^ 2 * ((w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 + (w 2 - v 2) ^ 2) = l ^ 2 * 2 := by
    rw [hw0, hv0] at e ⊢
    linear_combination (-2) * e - 2 * (w 1 - v 1) * (-(w 1 - v 1) - (w 2 - v 2)) * a -
      2 * (w 2 - v 2) * (-(w 1 - v 1) - (w 2 - v 2)) * b - 2 * (w 1 - v 1) * (w 2 - v 2) * d
  have key := mul_left_cancel₀ (by positivity) key
  have le (u : Fin 3 → ℝ) (u0 : ∀ i, 0 ≤ u i) (u1 : u 0 + u 1 + u 2 = 1) (i) :
      0 ≤ u i * (1 - u i) := by
    refine mul_nonneg (u0 i) ?_
    have := u0 0; have := u0 1; have := u0 2
    fin_cases i <;> simp <;> linarith
  have z (i) : w i * (1 - w i) = 0 := by
    have := le w w0 w1 0; have := le w w0 w1 1; have := le w w0 w1 2
    have := le v v0 v1 0; have := le v v0 v1 1; have := le v v0 v1 2
    have := mul_nonneg (w0 0) (v0 0); have := mul_nonneg (w0 1) (v0 1)
    have := mul_nonneg (w0 2) (v0 2)
    have sum : w 0 * (1 - w 0) + w 1 * (1 - w 1) + w 2 * (1 - w 2) +
        (v 0 * (1 - v 0) + v 1 * (1 - v 1) + v 2 * (1 - v 2)) +
        2 * (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) = 0 := by
      linear_combination w1 + v1 - key
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have one : ∃ i, w i = 1 := by
    by_contra! n
    have zero (i : Fin 3) : w i = 0 := (mul_eq_zero.1 (z i)).resolve_right fun h => n i (by linarith)
    rw [zero, zero, zero] at w1
    norm_num at w1
  obtain ⟨i, hi⟩ := one
  refine ⟨i, ?_⟩
  have := w0 0; have := w0 1; have := w0 2
  ext k
  rw [hw]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢
  · rw [hi, show w 1 = 0 by linarith, show w 2 = 0 by linarith]; ring
  · rw [hi, show w 0 = 0 by linarith, show w 2 = 0 by linarith]; ring
  · rw [hi, show w 0 = 0 by linarith, show w 1 = 0 by linarith]; ring

/-- A point is known by its distances from the three corners. -/
theorem located {c : Fin 3 → Plane} {l : ℝ} (hc : EqualSides c l) {x y : Plane}
    (h : ∀ i, dist x (c i) = dist y (c i)) : x = y := by
  obtain ⟨hl, hs⟩ := hc
  have a := dist_sq (c 0) (c 1)
  have b := dist_sq (c 0) (c 2)
  have d := dist_sq (c 1) (c 2)
  rw [hs 0 1 (by decide)] at a
  rw [hs 0 2 (by decide)] at b
  rw [hs 1 2 (by decide)] at d
  have e (i) : (x 0 - c i 0) ^ 2 + (x 1 - c i 1) ^ 2 = (y 0 - c i 0) ^ 2 + (y 1 - c i 1) ^ 2 := by
    rw [← dist_sq, ← dist_sq, h]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  -- twice the area of the triangle
  set D := (c 1 0 - c 0 0) * (c 2 1 - c 0 1) - (c 1 1 - c 0 1) * (c 2 0 - c 0 0) with hD
  have hin : (c 1 0 - c 0 0) * (c 2 0 - c 0 0) + (c 1 1 - c 0 1) * (c 2 1 - c 0 1) = l ^ 2 / 2 := by
    linear_combination (-1 / 2) * a - 1 / 2 * b + 1 / 2 * d
  have hD2 : D ^ 2 = 3 / 4 * (l ^ 2) ^ 2 := by
    have : D ^ 2 = ((c 0 0 - c 1 0) ^ 2 + (c 0 1 - c 1 1) ^ 2) *
        ((c 0 0 - c 2 0) ^ 2 + (c 0 1 - c 2 1) ^ 2) -
        ((c 1 0 - c 0 0) * (c 2 0 - c 0 0) + (c 1 1 - c 0 1) * (c 2 1 - c 0 1)) ^ 2 := by
      rw [hD]; ring
    rw [this, ← a, ← b, hin]; ring
  have D0 : D ≠ 0 := by
    intro h0
    rw [h0] at hD2
    have : 0 < (l ^ 2) ^ 2 := by positivity
    linarith
  have p1 : (x 0 - y 0) * (c 1 0 - c 0 0) + (x 1 - y 1) * (c 1 1 - c 0 1) = 0 := by
    linear_combination (1 / 2) * e0 - 1 / 2 * e1
  have p2 : (x 0 - y 0) * (c 2 0 - c 0 0) + (x 1 - y 1) * (c 2 1 - c 0 1) = 0 := by
    linear_combination (1 / 2) * e0 - 1 / 2 * e2
  have q0 : (x 0 - y 0) * D = 0 := by
    rw [hD]; linear_combination (c 2 1 - c 0 1) * p1 - (c 1 1 - c 0 1) * p2
  have q1 : (x 1 - y 1) * D = 0 := by
    rw [hD]; linear_combination (c 1 0 - c 0 0) * p2 - (c 2 0 - c 0 0) * p1
  ext k
  fin_cases k
  · exact sub_eq_zero.1 ((mul_eq_zero.1 q0).resolve_right D0)
  · exact sub_eq_zero.1 ((mul_eq_zero.1 q1).resolve_right D0)

/-- The reflection that fixes `z` and exchanges `x` and `y`, if these are equally far from `z`. -/
theorem exchange {x y z : Plane} (h : dist x z = dist y z) :
    ∃ g : Plane ≃ᵢ Plane, g x = y ∧ g y = x ∧ g z = z := by
  let R := (Submodule.span ℝ {(x - z) - (y - z)})ᗮ.reflection
  have r1 : R (x - z) = y - z :=
    Submodule.reflection_sub (by rw [← dist_eq_norm, ← dist_eq_norm, h])
  have r2 : R (y - z) = x - z := by
    rw [← r1]; exact Submodule.reflection_reflection _ _
  refine ⟨((IsometryEquiv.subRight z).trans R.toIsometryEquiv).trans (IsometryEquiv.addRight z),
    ?_, ?_, ?_⟩
  · simp [r1]
  · simp [r2]
  · simp

/-- Every order of the corners comes from an isometry. -/
theorem exists_isometry {c : Fin 3 → Plane} {l : ℝ} (hc : EqualSides c l)
    (s : Equiv.Perm (Fin 3)) : ∃ g : Plane ≃ᵢ Plane, ∀ i, g (c i) = c (s i) := by
  induction s using Equiv.Perm.swap_induction_on with
  | one => exact ⟨IsometryEquiv.refl _, fun _ => rfl⟩
  | swap_mul f x y hxy ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨z, hzx, hzy, all⟩ : ∃ z, z ≠ x ∧ z ≠ y ∧ ∀ i, i = x ∨ i = y ∨ i = z := by
      revert x y; decide
    obtain ⟨r, r1, r2, r3⟩ := exchange (x := c x) (y := c y) (z := c z)
      (by rw [hc.2 x z hzx.symm, hc.2 y z hzy.symm])
    refine ⟨g.trans r, fun i => ?_⟩
    rw [IsometryEquiv.trans_apply, hg, Equiv.Perm.mul_apply]
    rcases all (f i) with h | h | h <;> rw [h]
    · rw [r1, Equiv.swap_apply_left]
    · rw [r2, Equiv.swap_apply_right]
    · rw [r3, Equiv.swap_apply_of_ne_of_ne hzx hzy]

section picture
variable {c : Fin 3 → Plane} {K : Picture} (hK : (K : Set Plane) = ⋃ i, half c i '' K)
include hK

/-- The corners lie in the picture: halve the distance from the corner again and again. -/
theorem corner_mem (i : Fin 3) : c i ∈ (K : Set Plane) := by
  have fix : half c i (c i) = c i := by rw [half]; module
  obtain ⟨x, hx⟩ := K.nonempty
  have inK (n : ℕ) : (half c i)^[n] x ∈ (K : Set Plane) := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply', hK]
      exact mem_iUnion.2 ⟨i, _, ih, rfl⟩
  obtain ⟨p, -, uniq, lim⟩ := Room.banach' (q := 1 / 2) (by norm_num) (half c i) (half_shorten c i)
  rw [uniq _ fix]
  exact K.isCompact.isClosed.mem_of_tendsto (lim x) (Eventually.of_forall inK)

/-- The picture lies in the triangle, since the sheets that begin with the triangle do. -/
theorem subset_triangle : (K : Set Plane) ⊆ convexHull ℝ (range c) := by
  have cont (i) := (half_shorten c).continuous i
  have step : copies (half c) (convexHull ℝ (range c)) ⊆ convexHull ℝ (range c) := by
    intro x hx
    obtain ⟨i, a, ha, rfl⟩ := mem_copies.1 hx
    rw [half, smul_add]
    exact convex_convexHull ℝ _ ha (subset_convexHull ℝ _ (mem_range_self i)) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨-, ne, co, fix⟩ := nested cont ((finite_range c).isCompact_convexHull ℝ)
    (convexHull_nonempty_iff.2 (range_nonempty c)) step
  let L : Picture := ⟨⟨_, co⟩, ne⟩
  have : K = L := round_unique (by norm_num) (by norm_num) (half_shorten c)
    (NonemptyCompacts.ext hK.symm) (NonemptyCompacts.ext fix)
  rw [this]
  exact iInter_subset (fun n => (copies (half c))^[n] (convexHull ℝ (range c))) 0

/-- An isometry leaves the picture alone exactly if it permutes the corners. -/
theorem symmetry_iff {l : ℝ} (hc : EqualSides c l) (g : Plane ≃ᵢ Plane) :
    g '' K = (K : Set Plane) ↔ ∃ s : Equiv.Perm (Fin 3), ∀ i, g (c i) = c (s i) := by
  constructor
  · intro h
    have tri (i) : g (c i) ∈ convexHull ℝ (range c) :=
      subset_triangle hK (h ▸ mem_image_of_mem g (corner_mem hK i))
    have ex (i) : ∃ j, g (c i) = c j := by
      obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by revert i; decide
      exact corner hc (tri i) (tri j) (by rw [g.dist_eq, hc.2 i j hj])
    choose s hs using ex
    have inj : Function.Injective s := by
      intro i j e
      by_contra n
      have := hc.2 i j n
      rw [← g.dist_eq, hs, hs, e, dist_self] at this
      exact hc.1.ne this
    exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 inj), hs⟩
  · rintro ⟨s, hs⟩
    exact (Claim15.certificate.2 c g s hs).2 K hK

/-- There are exactly six such isometries. -/
theorem six {l : ℝ} (hc : EqualSides c l) :
    {g : Plane ≃ᵢ Plane | g '' K = (K : Set Plane)}.ncard = 6 := by
  have cinj : Function.Injective c := fun i j e => by
    by_contra n
    have := hc.2 i j n
    rw [e, dist_self] at this
    exact hc.1.ne this
  choose G hG using exists_isometry hc
  have : {g : Plane ≃ᵢ Plane | g '' K = (K : Set Plane)} = range G := by
    ext g
    rw [mem_ofPred_eq, symmetry_iff hK hc]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s, IsometryEquiv.ext fun x => ?_⟩
      refine located (c := fun i => c (s i)) (l := l)
        ⟨hc.1, fun i j n => hc.2 _ _ (s.injective.ne n)⟩ fun i => ?_
      rw [← hs i, g.dist_eq, hs i, ← hG s i, (G s).dist_eq]
    · rintro ⟨s, rfl⟩
      exact ⟨s, hG s⟩
  rw [this, ← Nat.card_coe_set_eq, Nat.card_range_of_injective, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  · rfl
  · intro s t e
    ext i
    have : c (s i) = c (t i) := by rw [← hG, ← hG, e]
    rw [cinj this]

end picture

/-- The claim `m16`. -/
theorem certificate :
    -- (a) the lens can be undone for `|y| ≤ 8/9`, the walk has room, and the edge goes to `8/9`
    ((∀ y : Plane, ‖y‖ ≤ 8 / 9 →
      (∃! p : Plane, ‖p‖ ≤ 1 ∧ p - (‖p‖ ^ 2 / 9) • p = y) ∧
      ∀ p : Plane, ‖p‖ ≤ 1 → ‖y + (‖p‖ ^ 2 / 9) • p‖ ≤ 1) ∧
      ∀ p : Plane, ‖p‖ = 1 → ‖p - (‖p‖ ^ 2 / 9) • p‖ = 8 / 9) ∧
    -- (b) a triangle with equal sides of the length `l`, and the picture of the three maps
    ∀ (c : Fin 3 → Plane) (l : ℝ), 0 < l → (∀ i j, i ≠ j → dist (c i) (c j) = l) →
      (∃! K : Picture, (K : Set Plane) = ⋃ i, (fun x => (1 / 2 : ℝ) • (x + c i)) '' K) ∧
      ∀ K : Picture, (K : Set Plane) = ⋃ i, (fun x => (1 / 2 : ℝ) • (x + c i)) '' K →
        (∀ i, c i ∈ (K : Set Plane)) ∧ (K : Set Plane) ⊆ convexHull ℝ (range c) ∧
        convexHull ℝ (K : Set Plane) = convexHull ℝ (range c) ∧
        (∀ g : Plane ≃ᵢ Plane, g '' K = (K : Set Plane) ↔
          ∃ s : Equiv.Perm (Fin 3), ∀ i, g (c i) = c (s i)) ∧
        {g : Plane ≃ᵢ Plane | g '' K = (K : Set Plane)}.ncard = 6 := by
  refine ⟨⟨fun y hy => ⟨lens hy, fun p => stays hy⟩, fun p hp => ?_⟩, fun c l hl hs => ⟨?_, ?_⟩⟩
  · rw [hp, show p - ((1 : ℝ) ^ 2 / 9) • p = (8 / 9 : ℝ) • p by module, norm_smul, hp]
    norm_num
  · obtain ⟨K, hK⟩ := exists_fixed (by norm_num) (by norm_num) (half_shorten c)
    exact ⟨K, (congrArg (fun L : Picture => (L : Set Plane)) hK).symm, fun L hL =>
      round_unique (by norm_num) (by norm_num) (half_shorten c) (NonemptyCompacts.ext hL.symm) hK⟩
  · intro K hK
    have sub := subset_triangle (c := c) hK
    refine ⟨corner_mem (c := c) hK, sub, ?_, symmetry_iff (c := c) hK ⟨hl, hs⟩,
      six (c := c) hK ⟨hl, hs⟩⟩
    exact (convexHull_min sub (convex_convexHull ℝ _)).antisymm
      (convexHull_mono (range_subset_iff.2 (corner_mem (c := c) hK)))

end Arche.Developments.OneProof.Claim16
