import Arche.Developments.ImpossibleBrooch.Claim3
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

/-! Certificates for what the assignments `two-mirrors` and `strip` in
`library/inquiries/plane-motions.yaml` assert. The Euclidean plane is the plane `ℂ` of the complex
numbers, `ℂ ≃ᵢ ℂ` is the group of its maps that keep distances, and `g * f` is "first `f`, then `g`".
Shifts, turns, reflections and glides are the ones of the reading `impossible-brooch`. Angles are in
radians: `π / n` is `180° / n`. -/

namespace Arche.Drills.Claims.MirrorsAndStrips

open Arche.Developments.ImpossibleBrooch Claim1 Claim2 Claim3
open Complex Set
open scoped ComplexConjugate Real

/-! ### Two mirrors: the group -/

section Mirrors

/-- The turn about `0` by the angle `t`. -/
noncomputable abbrev T (t : ℝ) : ℂ ≃ᵢ ℂ := turn 0 (Circle.exp t)

/-- The reflection in the line through `0` that has the angle `β` with the first axis. -/
noncomputable abbrev S (β : ℝ) : ℂ ≃ᵢ ℂ := mirror 0 (Circle.exp β)

/-- The point with the distance `r` from `0` in the direction `φ`. -/
noncomputable def pt (r φ : ℝ) : ℂ := r * Circle.exp φ

theorem exists_pt (z : ℂ) : z = pt ‖z‖ (arg z) := by
  rw [pt, Circle.coe_exp, norm_mul_exp_arg_mul_I]

theorem norm_pt {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) : ‖pt r φ‖ = r := by
  rw [pt, norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg hr]

theorem pt_eq {r s φ ψ : ℝ} (hr : 0 < r) (hs : 0 < s) :
    pt r φ = pt s ψ ↔ r = s ∧ ∃ m : ℤ, φ = ψ + m * (2 * π) := by
  constructor
  · intro h
    have h1 : r = s := by rw [← norm_pt hr.le φ, h, norm_pt hs.le]
    subst h1
    refine ⟨rfl, Circle.exp_eq_exp.1 (Circle.ext ?_)⟩
    exact mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') h
  · rintro ⟨rfl, h⟩
    rw [pt, pt, Circle.exp_eq_exp.2 h]

theorem pt_congr (r : ℝ) {φ ψ : ℝ} (m : ℤ) (h : φ = ψ + m * (2 * π)) : pt r φ = pt r ψ := by
  rw [pt, pt, Circle.exp_eq_exp.2 ⟨m, h⟩]

theorem T_pt (t r φ : ℝ) : T t (pt r φ) = pt r (φ + t) := by
  rw [turn_apply, pt, pt, Circle.exp_add, Circle.coe_mul]
  ring

theorem S_pt (β r φ : ℝ) : S β (pt r φ) = pt r (2 * β - φ) := by
  rw [mirror_apply, pt, pt, two_mul, Circle.exp_sub, Circle.exp_add, Circle.coe_div, Circle.coe_mul,
    sub_zero, map_mul, conj_ofReal, div_eq_mul_inv, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  ring

theorem T_mul_T (s t : ℝ) : T s * T t = T (s + t) := by
  ext z
  rw [exists_pt z, IsometryEquiv.mul_apply, T_pt, T_pt, T_pt]
  congr 1; ring

theorem S_mul_S (β γ : ℝ) : S β * S γ = T (2 * (β - γ)) := by
  ext z
  rw [exists_pt z, IsometryEquiv.mul_apply, S_pt, S_pt, T_pt]
  congr 1; ring

theorem T_mul_S (t β : ℝ) : T t * S β = S (β + t / 2) := by
  ext z
  rw [exists_pt z, IsometryEquiv.mul_apply, S_pt, S_pt, T_pt]
  congr 1; ring

theorem S_mul_T (t β : ℝ) : S β * T t = S (β - t / 2) := by
  ext z
  rw [exists_pt z, IsometryEquiv.mul_apply, T_pt, S_pt, S_pt]
  congr 1; ring

theorem T_int (m : ℤ) : T (m * (2 * π)) = 1 := by
  ext z
  rw [exists_pt z, T_pt]
  exact pt_congr _ m rfl

theorem T_zero : T 0 = 1 := by simpa using T_int 0

theorem S_inv (β : ℝ) : (S β)⁻¹ = S β := by
  rw [inv_eq_iff_mul_eq_one, S_mul_S, sub_self, mul_zero, T_zero]

theorem T_inv (t : ℝ) : (T t)⁻¹ = T (-t) := by
  rw [inv_eq_iff_mul_eq_one, T_mul_T, add_neg_cancel, T_zero]

theorem S_ne_T (β t : ℝ) : S β ≠ T t := by
  intro h
  refine not_over_turn 0 (Circle.exp t) ?_
  change TurnsOver (T t)
  rw [← h]
  exact over_mirror 0 (Circle.exp β)

theorem S_ne_one (β : ℝ) : S β ≠ 1 := T_zero ▸ S_ne_T β 0

/-- The group made by the reflections in two lines through `0`. The first line has the angle `α` with
the first axis, and the angle from the first line to the second is `θ`. -/
noncomputable def Group2 (α θ : ℝ) : Subgroup (ℂ ≃ᵢ ℂ) := Subgroup.closure {S α, S (α + θ)}

theorem S_mem (α θ : ℝ) : S α ∈ Group2 α θ := Subgroup.subset_closure (by simp)
theorem S_mem' (α θ : ℝ) : S (α + θ) ∈ Group2 α θ := Subgroup.subset_closure (by simp)

theorem T_mem (α θ : ℝ) (k : ℤ) : T (2 * k * θ) ∈ Group2 α θ := by
  have h1 : T (2 * θ) ∈ Group2 α θ := by
    have := mul_mem (S_mem' α θ) (S_mem α θ)
    rwa [S_mul_S, add_sub_cancel_left] at this
  induction k with
  | zero => simp [T_zero]
  | succ n ih =>
    have := mul_mem ih h1
    rw [T_mul_T] at this
    convert this using 2
    push_cast; ring_nf
  | pred n ih =>
    have := mul_mem ih (inv_mem h1)
    rw [T_inv, T_mul_T] at this
    convert this using 2
    push_cast; ring_nf

/-- The elements: the turns by the even multiples of `θ`, and the reflections in the lines that one
gets from the first line by turning it by a multiple of `θ`. -/
theorem mem_group {α θ : ℝ} {g : ℂ ≃ᵢ ℂ} : g ∈ Group2 α θ ↔
    ∃ k : ℤ, g = T (2 * k * θ) ∨ g = S (α + k * θ) := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨0, .inr (by simp)⟩
      · exact ⟨1, .inr (by simp)⟩
    | one => exact ⟨0, .inl (by simp [T_zero])⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, rfl | rfl⟩ := hx <;> obtain ⟨l, rfl | rfl⟩ := hy
      · exact ⟨k + l, .inl (by rw [T_mul_T]; congr 2; push_cast; ring)⟩
      · exact ⟨k + l, .inr (by rw [T_mul_S]; congr 1; push_cast; ring_nf)⟩
      · exact ⟨k - l, .inr (by rw [S_mul_T]; congr 2; push_cast; ring)⟩
      · exact ⟨k - l, .inl (by rw [S_mul_S]; congr 1; push_cast; ring_nf)⟩
    | inv x _ hx =>
      obtain ⟨k, rfl | rfl⟩ := hx
      · exact ⟨-k, .inl (by rw [T_inv]; congr 2; push_cast; ring)⟩
      · exact ⟨k, .inr (S_inv _)⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact T_mem α θ k
    · have := mul_mem (T_mem α θ k) (S_mem α θ)
      rw [T_mul_S] at this
      convert this using 2
      ring_nf

/-- What the reader does: `Reached α θ P z` says that one comes from `P` to `z` by reflecting again
and again in one of the two lines. -/
inductive Reached (α θ : ℝ) (P : ℂ) : ℂ → Prop
  | start : Reached α θ P P
  | first {z : ℂ} : Reached α θ P z → Reached α θ P (S α z)
  | second {z : ℂ} : Reached α θ P z → Reached α θ P (S (α + θ) z)

/-- All points that one can reach from the coin `P`, the coin included. -/
def points (α θ : ℝ) (P : ℂ) : Set ℂ := {z | Reached α θ P z}

theorem points_eq_orbit (α θ : ℝ) (P : ℂ) : points α θ P = {z | ∃ g ∈ Group2 α θ, g P = z} := by
  ext z
  constructor
  · intro h
    induction h with
    | start => exact ⟨1, one_mem _, rfl⟩
    | first _ ih =>
      obtain ⟨g, hg, rfl⟩ := ih
      exact ⟨S α * g, mul_mem (S_mem α θ) hg, rfl⟩
    | second _ ih =>
      obtain ⟨g, hg, rfl⟩ := ih
      exact ⟨S (α + θ) * g, mul_mem (S_mem' α θ) hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    have key : ∀ x ∈ ({S α, S (α + θ)} : Set (ℂ ≃ᵢ ℂ)), ∀ y : ℂ ≃ᵢ ℂ,
        Reached α θ P (y P) → Reached α θ P ((x * y) P) := by
      rintro x (rfl | rfl) y hy
      · exact .first hy
      · exact .second hy
    induction hg using Subgroup.closure_induction_left with
    | one => exact .start
    | mul_left x hx y _ ih => exact key x hx y ih
    | inv_mul_cancel x hx y _ ih =>
      have e : x⁻¹ = x := by rcases hx with rfl | rfl <;> exact S_inv _
      rw [e]
      exact key x hx y ih

theorem mem_points {α θ r ψ : ℝ} {z : ℂ} : z ∈ points α θ (pt r (α + ψ)) ↔
    ∃ k : ℤ, z = pt r (α + ψ + 2 * k * θ) ∨ z = pt r (α - ψ + 2 * k * θ) := by
  rw [points_eq_orbit]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := mem_group.1 hg
    · exact ⟨k, .inl (T_pt _ _ _)⟩
    · exact ⟨k, .inr (by rw [S_pt]; congr 1; ring)⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨_, mem_group.2 ⟨k, .inl rfl⟩, T_pt _ _ _⟩
    · exact ⟨_, mem_group.2 ⟨k, .inr rfl⟩, by rw [S_pt]; congr 1; ring⟩

/-! ### Two mirrors: the number of points -/

/-- The corners of a regular polygon with `b` corners around `0`. -/
def ring (b : ℕ) (r φ : ℝ) : Set ℂ := {z | ∃ k : ℤ, z = pt r (φ + k * (2 * π / b))}

theorem ring_eq_image {b : ℕ} (hb : 0 < b) (r φ : ℝ) :
    ring b r φ = (fun k : ℕ => pt r (φ + k * (2 * π / b))) '' (Finset.range b : Set ℕ) := by
  have hb' : (b : ℝ) ≠ 0 := by positivity
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    have h0 : 0 ≤ k % b := Int.emod_nonneg _ (by positivity)
    have h1 : k % b < b := Int.emod_lt_of_pos _ (by positivity)
    refine ⟨(k % b).toNat, by simp only [Finset.coe_range, mem_Iio]; omega, ?_⟩
    have e : (((k % b).toNat : ℕ) : ℝ) = ((k % b : ℤ) : ℝ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h0)
    have e2 : (k : ℝ) = b * ((k / b : ℤ) : ℝ) + ((k % b : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod k b).symm
    refine pt_congr r (-(k / b)) ?_
    rw [e, e2]
    push_cast
    field_simp
    ring
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, by simp⟩

theorem ncard_ring {b : ℕ} (hb : 0 < b) {r : ℝ} (hr : 0 < r) (φ : ℝ) : (ring b r φ).ncard = b := by
  rw [ring_eq_image hb, InjOn.ncard_image, ncard_coe_finset, Finset.card_range]
  intro k hk l hl h
  simp only [Finset.coe_range, mem_Iio] at hk hl
  obtain ⟨-, m, hm⟩ := (pt_eq hr hr).1 h
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have h1 : (k : ℝ) = l + m * b := by
    field_simp at hm
    have := Real.pi_pos
    nlinarith
  have h2 : (k : ℤ) = l + m * b := by exact_mod_cast h1
  have h3 : m = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h | h
    · have : m * b ≤ -1 * b := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
    · have : 1 * (b : ℤ) ≤ m * b := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
  subst h3
  omega

theorem finite_ring {b : ℕ} (hb : 0 < b) (r φ : ℝ) : (ring b r φ).Finite := by
  rw [ring_eq_image hb]
  exact (Finset.finite_toSet _).image _

/-- For a fraction `a / b` in lowest terms, the turns by the even multiples of `a / b · 180°` are the
turns by the multiples of `360° / b`. -/
theorem points_eq {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b) (α r ψ : ℝ) :
    points α (a * π / b) (pt r (α + ψ)) = ring b r (α + ψ) ∪ ring b r (α - ψ) := by
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have h1 : ∀ φ (k : ℤ), pt r (φ + 2 * k * (a * π / b)) ∈ ring b r φ := fun φ k =>
    ⟨k * a, by congr 1; push_cast; ring⟩
  have h2 : ∀ φ (j : ℤ), ∃ k : ℤ, pt r (φ + j * (2 * π / b)) = pt r (φ + 2 * k * (a * π / b)) := by
    intro φ j
    obtain ⟨u, v, huv⟩ := hab
    refine ⟨j * u, pt_congr r (j * v) ?_⟩
    have h3 : (u : ℝ) * a + v * b = 1 := by exact_mod_cast huv
    push_cast
    field_simp
    linear_combination (-(2 * j * π : ℝ)) * h3
  ext z
  rw [mem_points]
  constructor
  · rintro ⟨k, rfl | rfl⟩
    · exact .inl (h1 _ k)
    · exact .inr (h1 _ k)
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨k, hk⟩ := h2 (α + ψ) j
      exact ⟨k, .inl hk⟩
    · obtain ⟨k, hk⟩ := h2 (α - ψ) j
      exact ⟨k, .inr hk⟩

theorem count_on {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b) (α : ℝ) {r ψ : ℝ} (hr : 0 < r)
    (h : ∃ m : ℤ, ψ = m * π / b) : (points α (a * π / b) (pt r (α + ψ))).ncard = b := by
  obtain ⟨m, rfl⟩ := h
  have : ring b r (α + m * π / b) = ring b r (α - m * π / b) := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k + m, by congr 1; push_cast; ring⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k - m, by congr 1; push_cast; ring⟩
  rw [points_eq hb hab, ← this, union_self, ncard_ring hb hr]

theorem count_off {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b) (α : ℝ) {r ψ : ℝ} (hr : 0 < r)
    (h : ¬ ∃ m : ℤ, ψ = m * π / b) :
    (points α (a * π / b) (pt r (α + ψ))).ncard = 2 * b := by
  have hb' : (b : ℝ) ≠ 0 := by positivity
  rw [points_eq hb hab, ncard_union_eq _ (finite_ring hb _ _) (finite_ring hb _ _),
    ncard_ring hb hr, ncard_ring hb hr, two_mul]
  rw [Set.disjoint_left]
  rintro z ⟨k, rfl⟩ ⟨l, hl⟩
  obtain ⟨-, m, hm⟩ := (pt_eq hr hr).1 hl
  refine h ⟨l - k + m * b, ?_⟩
  push_cast
  field_simp at hm ⊢
  linarith

theorem rational_form (q : ℚ) : ∃ (a : ℤ) (b : ℕ), 0 < b ∧ IsCoprime a b ∧
    (q : ℝ) * π = a * π / b := by
  refine ⟨q.num, q.den, q.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]
    exact q.reduced
  · conv_lhs => rw [← Rat.num_div_den q]
    push_cast
    ring

/-- Assignment `two-mirrors`, part 2. Let two lines through `0` have the angle `θ` between them, and
let the coin `P` lie anywhere but at the crossing. The points that one can reach by reflecting again
and again are the images of `P` under the group made by the two reflections, and there are finitely
many of them exactly if `θ` is a rational multiple of `180°`. (At the crossing there is one point,
for every angle.) -/
theorem finite_iff_rational (α θ : ℝ) :
    (∀ P : ℂ, points α θ P = {z | ∃ g ∈ Group2 α θ, g P = z}) ∧
    (∀ P : ℂ, P ≠ 0 → ((points α θ P).Finite ↔ ∃ q : ℚ, θ = q * π)) ∧
    points α θ 0 = {0} := by
  refine ⟨points_eq_orbit α θ, fun P hP => ?_, ?_⟩
  · have hr : 0 < ‖P‖ := norm_pos_iff.2 hP
    obtain ⟨ψ, hψ⟩ : ∃ ψ, P = pt ‖P‖ (α + ψ) := ⟨arg P - α, by
      rw [add_sub_cancel]; exact exists_pt P⟩
    generalize ‖P‖ = r at hr hψ
    subst hψ
    constructor
    · intro hf
      obtain ⟨k, -, l, -, hkl, e⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo
        (f := fun k : ℤ => pt r (α + ψ + 2 * k * θ)) (fun k _ => mem_points.2 ⟨k, .inl rfl⟩) hf
      obtain ⟨-, m, hm⟩ := (pt_eq hr hr).1 e
      have h0 : ((k - l : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hkl
      refine ⟨m / (k - l : ℤ), ?_⟩
      push_cast at h0 ⊢
      field_simp
      linarith
    · rintro ⟨q, rfl⟩
      obtain ⟨a, b, hb, hab, e⟩ := rational_form q
      rw [e, points_eq hb hab]
      exact (finite_ring hb _ _).union (finite_ring hb _ _)
  · rw [points_eq_orbit]
    ext z
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨k, rfl | rfl⟩ := mem_group.1 hg <;> simp [turn_apply, mirror_apply]
    · rintro rfl
      exact ⟨1, one_mem _, rfl⟩

theorem not_multiple {n : ℕ} (hn : 0 < n) {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ < π / n) :
    ¬ ∃ m : ℤ, ψ = m * π / n := by
  rintro ⟨m, rfl⟩
  have hn' : (0 : ℝ) < n := by positivity
  have hp := Real.pi_pos
  rw [div_lt_div_iff_of_pos_right hn'] at h1
  have h2 : 0 < m * π := by
    have := mul_pos h0 hn'
    rwa [div_mul_cancel₀ _ hn'.ne'] at this
  have h3 : (0 : ℝ) < m := by
    by_contra h
    nlinarith
  have h4 : (m : ℝ) < 1 := by nlinarith
  have h5 : 0 < m := by exact_mod_cast h3
  have h6 : m < 1 := by exact_mod_cast h4
  omega

/-- The number of points for every angle that is a rational multiple of `180°`, and the order of the
group. Let `θ = a / b · 180°` in lowest terms. The group has `2b` elements. If the coin lies on one of
the `b` lines that have an angle `m · 180° / b` with the first mirror, there are `b` points, and
elsewhere (the crossing excepted) there are `2b`. -/
theorem count (α : ℝ) (a : ℤ) (b : ℕ) (hb : 0 < b) (hab : IsCoprime a b) :
    Nat.card (Group2 α (a * π / b)) = 2 * b ∧
    ∀ r ψ : ℝ, 0 < r →
      ((∃ m : ℤ, ψ = m * π / b) → (points α (a * π / b) (pt r (α + ψ))).ncard = b) ∧
      ((¬ ∃ m : ℤ, ψ = m * π / b) → (points α (a * π / b) (pt r (α + ψ))).ncard = 2 * b) := by
  refine ⟨?_, fun r ψ hr => ⟨count_on hb hab α hr, count_off hb hab α hr⟩⟩
  have hb' : (0 : ℝ) < b := by positivity
  have hp := Real.pi_pos
  have hoff : ¬ ∃ m : ℤ, π / b / 2 = m * π / b :=
    not_multiple hb (by positivity) (half_lt_self (by positivity))
  have hinj : InjOn (fun g : ℂ ≃ᵢ ℂ => g (pt 1 (α + π / b / 2)))
      (Group2 α (a * π / b) : Set (ℂ ≃ᵢ ℂ)) := by
    intro g hg h hh e
    have h1 : (h⁻¹ * g) (pt 1 (α + π / b / 2)) = pt 1 (α + π / b / 2) := by
      rw [IsometryEquiv.mul_apply]
      have e' : g (pt 1 (α + π / b / 2)) = h (pt 1 (α + π / b / 2)) := e
      rw [e', ← IsometryEquiv.mul_apply, inv_mul_cancel]
      rfl
    have h2 : h⁻¹ * g = 1 := by
      obtain ⟨k, hk | hk⟩ := mem_group.1 (mul_mem (inv_mem hh) hg) <;> rw [hk] at h1 ⊢
      · rw [T_pt] at h1
        obtain ⟨-, m, hm⟩ := (pt_eq one_pos one_pos).1 h1
        rw [show 2 * (k : ℝ) * (a * π / b) = m * (2 * π) by linarith, T_int]
      · rw [S_pt] at h1
        obtain ⟨-, m, hm⟩ := (pt_eq one_pos one_pos).1 h1
        refine absurd ⟨k * a - m * b, ?_⟩ hoff
        push_cast
        field_simp at hm ⊢
        exact mul_left_cancel₀ hp.ne' (by linarith)
    exact (inv_mul_eq_one.1 h2).symm
  have h3 := count_off hb hab α one_pos hoff
  rw [points_eq_orbit] at h3
  rw [← h3, ← SetLike.coe_sort_coe, Nat.card_coe_set_eq, ← hinj.ncard_image]
  rfl

/-- Assignment `two-mirrors`, part 1. For the angle `180° / n` and a coin strictly between the
mirrors there are exactly `2n` points, wherever the coin lies, also on the line in the middle. A coin
on one of the two mirrors has `n` points, and at the crossing there is one. So for `90°`, `60°` and
`45°` a coin between the mirrors has `4`, `6` and `8` points, and a coin on a mirror `2`, `3`
and `4`. -/
theorem count_between (α r : ℝ) (hr : 0 < r) :
    (∀ (n : ℕ) (ψ : ℝ), 0 < n → 0 < ψ → ψ < π / n →
      (points α (π / n) (pt r (α + ψ))).ncard = 2 * n) ∧
    (∀ n : ℕ, 0 < n → (points α (π / n) (pt r α)).ncard = n ∧
      (points α (π / n) (pt r (α + π / n))).ncard = n) ∧
    (∀ ψ : ℝ, 0 < ψ → ψ < π / 2 → (points α (π / 2) (pt r (α + ψ))).ncard = 4) ∧
    (∀ ψ : ℝ, 0 < ψ → ψ < π / 3 → (points α (π / 3) (pt r (α + ψ))).ncard = 6) ∧
    (∀ ψ : ℝ, 0 < ψ → ψ < π / 4 → (points α (π / 4) (pt r (α + ψ))).ncard = 8) := by
  have h1 : ∀ n : ℕ, IsCoprime (1 : ℤ) n := fun n => isCoprime_one_left
  have key : ∀ (n : ℕ) (ψ : ℝ), 0 < n → 0 < ψ → ψ < π / n →
      (points α (π / n) (pt r (α + ψ))).ncard = 2 * n := by
    intro n ψ hn h0 hψ
    simpa using count_off hn (h1 n) α hr (not_multiple hn h0 hψ)
  refine ⟨key, fun n hn => ⟨?_, ?_⟩, fun ψ h0 h => ?_, fun ψ h0 h => ?_, fun ψ h0 h => ?_⟩
  · simpa using count_on hn (h1 n) α hr (ψ := 0) ⟨0, by simp⟩
  · simpa using count_on hn (h1 n) α hr (ψ := π / n) ⟨1, by simp⟩
  · exact_mod_cast key 2 ψ (by norm_num) h0 (by exact_mod_cast h)
  · exact_mod_cast key 3 ψ (by norm_num) h0 (by exact_mod_cast h)
  · exact_mod_cast key 4 ψ (by norm_num) h0 (by exact_mod_cast h)

/-- Assignment `two-mirrors`, part 3, for a coin. For `36°` a coin between the mirrors has always `10`
points. For `72°` it has `10` points, too, but only `5` if it lies on the line in the middle. -/
theorem count_36_72 (α r : ℝ) (hr : 0 < r) :
    (∀ ψ : ℝ, 0 < ψ → ψ < π / 5 → (points α (π / 5) (pt r (α + ψ))).ncard = 10) ∧
    (∀ ψ : ℝ, 0 < ψ → ψ < 2 * π / 5 →
      (points α (2 * π / 5) (pt r (α + ψ))).ncard = if ψ = π / 5 then 5 else 10) := by
  refine ⟨fun ψ h0 h => ?_, fun ψ h0 h => ?_⟩
  · exact_mod_cast (count_between α r hr).1 5 ψ (by norm_num) h0 (by exact_mod_cast h)
  · have h2 : IsCoprime (2 : ℤ) (5 : ℕ) := by norm_num [Int.isCoprime_iff_gcd_eq_one]
    split_ifs with e
    · exact_mod_cast count_on (by norm_num) h2 α hr ⟨1, by push_cast; linarith⟩
    · have := count_off (by norm_num) h2 α hr (ψ := ψ) (by
        rintro ⟨m, hm⟩
        have hp := Real.pi_pos
        push_cast at hm
        have h3 : (0 : ℝ) < m := by
          by_contra hn
          nlinarith
        have h4 : (m : ℝ) < 2 := by nlinarith
        have h5 : 0 < m := by exact_mod_cast h3
        have h6 : m < 2 := by exact_mod_cast h4
        obtain rfl : m = 1 := by omega
        exact e (by rw [hm]; push_cast; ring))
      exact_mod_cast this

end Mirrors

/-! ### Two mirrors: the images of the region -/

section Regions

/-- The open region between two lines through `0`: from the direction `α` to the direction `α + θ`. -/
def region (α θ : ℝ) : Set ℂ := {z | ∃ r ψ : ℝ, 0 < r ∧ 0 < ψ ∧ ψ < θ ∧ z = pt r (α + ψ)}

/-- The regions that one meets if one goes around `0` in steps of `θ`. -/
theorem image_T (α θ : ℝ) (k : ℤ) :
    T (2 * k * θ) '' region α θ = region (α + (2 * k : ℤ) * θ) θ := by
  ext z
  constructor
  · rintro ⟨_, ⟨r, ψ, hr, h0, h1, rfl⟩, rfl⟩
    exact ⟨r, ψ, hr, h0, h1, by rw [T_pt]; congr 1; push_cast; ring⟩
  · rintro ⟨r, ψ, hr, h0, h1, rfl⟩
    exact ⟨_, ⟨r, ψ, hr, h0, h1, rfl⟩, by rw [T_pt]; congr 1; push_cast; ring⟩

theorem image_S (α θ : ℝ) (k : ℤ) :
    S (α + k * θ) '' region α θ = region (α + (2 * k - 1 : ℤ) * θ) θ := by
  ext z
  constructor
  · rintro ⟨_, ⟨r, ψ, hr, h0, h1, rfl⟩, rfl⟩
    exact ⟨r, θ - ψ, hr, by linarith, by linarith, by rw [S_pt]; congr 1; push_cast; ring⟩
  · rintro ⟨r, ψ, hr, h0, h1, rfl⟩
    exact ⟨_, ⟨r, θ - ψ, hr, by linarith, by linarith, rfl⟩, by
      rw [S_pt]; congr 1; push_cast; ring⟩

/-- The images of the region under the maps of the group are these regions, no more and no less. -/
theorem images (α θ : ℝ) (A : Set ℂ) : (∃ g ∈ Group2 α θ, g '' region α θ = A) ↔
    ∃ j : ℤ, region (α + j * θ) θ = A := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := mem_group.1 hg
    · exact ⟨_, (image_T α θ k).symm⟩
    · exact ⟨_, (image_S α θ k).symm⟩
  · rintro ⟨j, rfl⟩
    rcases Int.even_or_odd' j with ⟨k, rfl | rfl⟩
    · exact ⟨_, mem_group.2 ⟨k, .inl rfl⟩, image_T α θ k⟩
    · refine ⟨_, mem_group.2 ⟨k + 1, .inr rfl⟩, ?_⟩
      rw [image_S]
      congr 3
      push_cast; ring

theorem region_add (α θ : ℝ) (m : ℤ) : region (α + m * (2 * π)) θ = region α θ := by
  have h : ∀ r ψ : ℝ, pt r (α + m * (2 * π) + ψ) = pt r (α + ψ) := fun r ψ =>
    pt_congr r m (by ring)
  simp only [region, h]

/-- The largest whole number of steps `θ` that fit into the angle `x`. -/
theorem steps {x θ : ℝ} (hθ : 0 < θ) (h : θ ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧ k * θ ≤ x ∧ x < (k + 1) * θ := by
  have hx : 0 ≤ x / θ := div_nonneg (hθ.le.trans h) hθ.le
  refine ⟨⌊x / θ⌋₊, ?_, ?_, ?_⟩
  · rw [Nat.one_le_floor_iff, one_le_div hθ]
    exact h
  · exact (le_div_iff₀ hθ).1 (Nat.floor_le hx)
  · exact (div_lt_iff₀ hθ).1 (Nat.lt_floor_add_one _)

/-- Different maps give images without a common point exactly for `θ = 180° / n`. -/
theorem no_overlap_iff (α : ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π) :
    (∀ g ∈ Group2 α θ, ∀ h ∈ Group2 α θ, g ≠ h → Disjoint (g '' region α θ) (h '' region α θ)) ↔
      ∃ n : ℕ, 1 ≤ n ∧ θ = π / n := by
  have hp := Real.pi_pos
  constructor
  · intro H
    obtain ⟨k, hk, h2, h3⟩ := steps h0 h1
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rcases h2.eq_or_lt with h2 | h2
    · exact ⟨k, hk, by rw [← h2]; field_simp⟩
    · -- the line with the angle `(k + 1) θ` runs through the open region
      exfalso
      have hz : pt 1 (α + ((k + 1) * θ - π)) ∈ region α θ :=
        ⟨1, _, one_pos, by linarith, by linarith, rfl⟩
      have hS : S (α + (k + 1 : ℤ) * θ) (pt 1 (α + ((k + 1) * θ - π))) =
          pt 1 (α + ((k + 1) * θ - π)) := by
        rw [S_pt, pt_eq one_pos one_pos]
        exact ⟨rfl, 1, by push_cast; ring⟩
      exact Set.disjoint_left.1 (H 1 (one_mem _) _ (mem_group.2 ⟨k + 1, .inr rfl⟩)
        (S_ne_one _).symm) ⟨_, hz, rfl⟩ ⟨_, hz, hS⟩
  · rintro ⟨n, hn, rfl⟩ g hg h hh hne
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨r, ψ, hr, a0, a1, rfl⟩, rfl⟩ ⟨_, ⟨s, χ, hs, b0, b1, rfl⟩, e⟩
    refine hne (inv_mul_eq_one.1 ?_).symm
    have e1 : (h⁻¹ * g) (pt r (α + ψ)) = pt s (α + χ) := by
      rw [IsometryEquiv.mul_apply, ← e, ← IsometryEquiv.mul_apply, inv_mul_cancel]
      rfl
    obtain ⟨k, hk | hk⟩ := mem_group.1 (mul_mem (inv_mem hh) hg) <;> rw [hk] at e1 ⊢
    · rw [T_pt] at e1
      obtain ⟨-, m, hm⟩ := (pt_eq hr hs).1 e1
      have e2 : χ - ψ = (2 * (k - m * n) : ℤ) * (π / n) := by
        push_cast; field_simp at hm ⊢; linarith
      have hx : (0 : ℝ) < π / n := by positivity
      have h4 : (-1 : ℝ) < (2 * (k - m * n) : ℤ) := by
        by_contra hh; nlinarith
      have h5 : ((2 * (k - m * n) : ℤ) : ℝ) < 1 := by
        by_contra hh; nlinarith
      have h6 : -1 < 2 * (k - m * n) := by exact_mod_cast h4
      have h7 : 2 * (k - m * n) < 1 := by exact_mod_cast h5
      have h8 : k = m * n := by omega
      rw [h8, show 2 * ((m * n : ℤ) : ℝ) * (π / n) = m * (2 * π) by push_cast; field_simp, T_int]
    · rw [S_pt] at e1
      obtain ⟨-, m, hm⟩ := (pt_eq hr hs).1 e1
      have e2 : χ + ψ = (2 * (k - m * n) : ℤ) * (π / n) := by
        push_cast; field_simp at hm ⊢; linarith
      have hx : (0 : ℝ) < π / n := by positivity
      have h4 : (0 : ℝ) < (2 * (k - m * n) : ℤ) := by
        by_contra hh; nlinarith
      have h5 : ((2 * (k - m * n) : ℤ) : ℝ) < 2 := by
        by_contra hh; nlinarith
      have h6 : 0 < 2 * (k - m * n) := by exact_mod_cast h4
      have h7 : 2 * (k - m * n) < 2 := by exact_mod_cast h5
      omega

/-- Seen only as sets, the images fit together exactly for `θ = 360° / m`. -/
theorem fit_iff (α : ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π) :
    (∀ g ∈ Group2 α θ, ∀ h ∈ Group2 α θ, g '' region α θ = h '' region α θ ∨
      Disjoint (g '' region α θ) (h '' region α θ)) ↔ ∃ m : ℕ, 2 ≤ m ∧ θ = 2 * π / m := by
  have hp := Real.pi_pos
  constructor
  · intro H
    obtain ⟨k, hk, h2, h3⟩ := steps h0 (h1.trans (by linarith : π ≤ 2 * π))
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rcases h2.eq_or_lt with h2 | h2
    · have h4 : θ = 2 * π / k := by rw [← h2]; field_simp
      refine ⟨k, ?_, h4⟩
      by_contra h5
      obtain rfl : k = 1 := by omega
      push_cast at h2
      linarith
    · exfalso
      obtain ⟨g, hg, e⟩ := (images α θ _).2 ⟨(k : ℤ), rfl⟩
      push_cast at e
      rcases H g hg 1 (one_mem _) with h | h <;>
        rw [e, show ((1 : ℂ ≃ᵢ ℂ) : ℂ → ℂ) = id from rfl, image_id] at h
      · have h4 : pt 1 (α + 2 * π) ∈ region α θ := by
          rw [← h]
          exact ⟨1, 2 * π - k * θ, one_pos, by linarith, by linarith, by congr 1; ring⟩
        obtain ⟨s, ψ, hs, a0, a1, e1⟩ := h4
        obtain ⟨-, m, hm⟩ := (pt_eq one_pos hs).1 e1
        have h5 : ψ = (1 - m : ℤ) * (2 * π) := by push_cast; linarith
        have h6 : (0 : ℝ) < (1 - m : ℤ) := by
          by_contra hh; nlinarith
        have h7 : ((1 - m : ℤ) : ℝ) < 1 := by
          by_contra hh; nlinarith
        have h8 : 0 < 1 - m := by exact_mod_cast h6
        have h9 : 1 - m < 1 := by exact_mod_cast h7
        omega
      · have h4 : pt 1 (α + ((k + 1) * θ - 2 * π) / 2) ∈ region (α + k * θ) θ :=
          ⟨1, 2 * π + ((k + 1) * θ - 2 * π) / 2 - k * θ, one_pos, by linarith, by linarith,
            pt_congr 1 (-1) (by push_cast; ring)⟩
        exact Set.disjoint_left.1 h h4 ⟨1, _, one_pos, by linarith, by linarith, rfl⟩
  · rintro ⟨m, hm, rfl⟩ g hg h hh
    have hm' : (0 : ℝ) < m := by positivity
    obtain ⟨i, hi⟩ := (images α _ _).1 ⟨g, hg, rfl⟩
    obtain ⟨j, hj⟩ := (images α _ _).1 ⟨h, hh, rfl⟩
    rw [← hi, ← hj, or_iff_not_imp_right, Set.not_disjoint_iff]
    rintro ⟨_, ⟨r, ψ, hr, a0, a1, rfl⟩, s, χ, hs, b0, b1, e⟩
    obtain ⟨-, l, hl⟩ := (pt_eq hr hs).1 e
    have e2 : χ - ψ = (i - j - l * m : ℤ) * (2 * π / m) := by
      push_cast; field_simp at hl ⊢; linarith
    have hx : (0 : ℝ) < 2 * π / m := by positivity
    have h4 : (-1 : ℝ) < (i - j - l * m : ℤ) := by
      by_contra hh; nlinarith
    have h5 : ((i - j - l * m : ℤ) : ℝ) < 1 := by
      by_contra hh; nlinarith
    have h6 : -1 < i - j - l * m := by exact_mod_cast h4
    have h7 : i - j - l * m < 1 := by exact_mod_cast h5
    have h8 : i = j + l * m := by omega
    rw [h8, ← region_add (α + j * (2 * π / m)) _ l]
    congr 1
    push_cast; field_simp; ring

theorem closure_region {α θ r ψ : ℝ} (hθ : 0 < θ) (hr : 0 ≤ r) (h0 : 0 ≤ ψ) (h1 : ψ ≤ θ) :
    pt r (α + ψ) ∈ closure (region α θ) := by
  have hc : Continuous fun p : ℝ × ℝ => pt p.1 (α + p.2) := by
    unfold pt
    fun_prop
  have h2 : (r, ψ) ∈ closure (Ioi (0 : ℝ) ×ˢ Ioo 0 θ) := by
    rw [closure_prod_eq, closure_Ioi, closure_Ioo hθ.ne]
    exact ⟨hr, h0, h1⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hc ⟨_, h2, rfl⟩)
  rintro _ ⟨⟨s, χ⟩, ⟨hs, h3, h4⟩, rfl⟩
  exact ⟨s, χ, hs, h3, h4, rfl⟩

/-- For every angle the images of the region with their borders cover the plane. -/
theorem cover (α : ℝ) {θ : ℝ} (h0 : 0 < θ) (z : ℂ) :
    ∃ g ∈ Group2 α θ, z ∈ closure (g '' region α θ) := by
  obtain ⟨g, hg, e⟩ := (images α θ _).2 ⟨⌊(arg z - α) / θ⌋, rfl⟩
  refine ⟨g, hg, ?_⟩
  have h1 : ⌊(arg z - α) / θ⌋ * θ ≤ arg z - α := (le_div_iff₀ h0).1 (Int.floor_le _)
  have h2 : arg z - α < (⌊(arg z - α) / θ⌋ + 1) * θ := (div_lt_iff₀ h0).1 (Int.lt_floor_add_one _)
  rw [e]
  have := closure_region (α := α + ⌊(arg z - α) / θ⌋ * θ) (ψ := arg z - α - ⌊(arg z - α) / θ⌋ * θ)
    h0 (norm_nonneg z) (by linarith) (by linarith)
  rwa [show α + ⌊(arg z - α) / θ⌋ * θ + (arg z - α - ⌊(arg z - α) / θ⌋ * θ) = arg z by ring,
    ← exists_pt] at this

/-- Assignment `two-mirrors`, part 3, for the whole open region between two mirrors with the angle
`θ`, `0 < θ ≤ 180°` (for `180°` both mirrors lie in one line, and the region is a half plane).
First: the images of the region together with their borders cover the plane, for every angle. Second:
images by different maps of the group have no common point exactly if `θ = 180° / n` with a whole
`n ≥ 1`; for two different lines this is `n ≥ 2`. Third: if one looks at the images only as sets, and
does not ask which map gave them, then any two of them are equal or have no common point exactly if
`θ = 360° / m` with a whole `m ≥ 2`. -/
theorem regions (α θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ π) :
    (∀ z, ∃ g ∈ Group2 α θ, z ∈ closure (g '' region α θ)) ∧
    ((∀ g ∈ Group2 α θ, ∀ h ∈ Group2 α θ, g ≠ h →
      Disjoint (g '' region α θ) (h '' region α θ)) ↔ ∃ n : ℕ, 1 ≤ n ∧ θ = π / n) ∧
    (θ < π → ((∀ g ∈ Group2 α θ, ∀ h ∈ Group2 α θ, g ≠ h →
      Disjoint (g '' region α θ) (h '' region α θ)) ↔ ∃ n : ℕ, 2 ≤ n ∧ θ = π / n)) ∧
    ((∀ g ∈ Group2 α θ, ∀ h ∈ Group2 α θ, g '' region α θ = h '' region α θ ∨
      Disjoint (g '' region α θ) (h '' region α θ)) ↔ ∃ m : ℕ, 2 ≤ m ∧ θ = 2 * π / m) := by
  refine ⟨cover α h0, no_overlap_iff α h0 h1, fun h2 => ?_, fit_iff α h0 h1⟩
  rw [no_overlap_iff α h0 h1]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨n, ?_, rfl⟩
    by_contra h3
    obtain rfl : n = 1 := by omega
    simp at h2
  · rintro ⟨n, hn, e⟩
    exact ⟨n, by omega, e⟩

/-- Assignment `two-mirrors`, part 3, the two angles of the text. For `36°` the ten images by the ten
maps have no common point. For `72°` the group has ten maps, too, but one of them, the reflection in
the line in the middle, is not the identity and sends the region onto itself. So each image comes
from two different maps, once turned over, and still any two images are equal or have no common
point: there are only five images, and they fit together. -/
theorem regions_36_72 (α : ℝ) :
    (Nat.card (Group2 α (π / 5)) = 10 ∧
      ∀ g ∈ Group2 α (π / 5), ∀ h ∈ Group2 α (π / 5), g ≠ h →
        Disjoint (g '' region α (π / 5)) (h '' region α (π / 5))) ∧
    (Nat.card (Group2 α (2 * π / 5)) = 10 ∧
      S (α + π / 5) ∈ Group2 α (2 * π / 5) ∧ S (α + π / 5) ≠ 1 ∧
      S (α + π / 5) '' region α (2 * π / 5) = region α (2 * π / 5) ∧
      (∀ g ∈ Group2 α (2 * π / 5), g * S (α + π / 5) ≠ g ∧
        (g * S (α + π / 5)) '' region α (2 * π / 5) = g '' region α (2 * π / 5)) ∧
      (∀ g ∈ Group2 α (2 * π / 5), ∀ h ∈ Group2 α (2 * π / 5),
        g '' region α (2 * π / 5) = h '' region α (2 * π / 5) ∨
        Disjoint (g '' region α (2 * π / 5)) (h '' region α (2 * π / 5))) ∧
      {A | ∃ g ∈ Group2 α (2 * π / 5), g '' region α (2 * π / 5) = A}.ncard = 5) := by
  have hp := Real.pi_pos
  have c1 := (count α 1 5 (by norm_num) isCoprime_one_left).1
  have c2 := (count α 2 5 (by norm_num) (by norm_num [Int.isCoprime_iff_gcd_eq_one])).1
  push_cast at c1 c2
  rw [one_mul] at c1
  have im : S (α + π / 5) '' region α (2 * π / 5) = region α (2 * π / 5) := by
    have h : ∀ z ∈ region α (2 * π / 5), S (α + π / 5) z ∈ region α (2 * π / 5) := by
      rintro _ ⟨r, ψ, hr, h0, h1, rfl⟩
      exact ⟨r, 2 * π / 5 - ψ, hr, by linarith, by linarith, by rw [S_pt]; congr 1; ring⟩
    refine Subset.antisymm (image_subset_iff.2 h) fun z hz => ⟨_, h z hz, ?_⟩
    rw [← IsometryEquiv.mul_apply, S_mul_S, sub_self, mul_zero, T_zero]
    rfl
  have fit := (fit_iff α (θ := 2 * π / 5) (by positivity) (by linarith)).2 ⟨5, by norm_num, by simp⟩
  refine ⟨⟨c1, (no_overlap_iff α (by positivity) (by linarith)).2 ⟨5, by norm_num, by simp⟩⟩,
    c2, ?_, S_ne_one _, im, fun g _ => ⟨fun h => S_ne_one _ (mul_eq_left.1 h), ?_⟩, fit, ?_⟩
  · refine mem_group.2 ⟨3, .inr ?_⟩
    ext z
    rw [exists_pt z, S_pt, S_pt]
    exact pt_congr _ (-1) (by push_cast; ring)
  · rw [show ⇑(g * S (α + π / 5)) = g ∘ S (α + π / 5) from rfl, image_comp, im]
  · have e : {A | ∃ g ∈ Group2 α (2 * π / 5), g '' region α (2 * π / 5) = A} =
        (fun j : ℕ => region (α + j * (2 * π / 5)) (2 * π / 5)) '' (Finset.range 5 : Set ℕ) := by
      ext A
      rw [mem_ofPred_eq, images]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨(j % 5).toNat, by simp only [Finset.coe_range, mem_Iio]; omega, ?_⟩
        dsimp only
        have e1 : j = ((j % 5).toNat : ℤ) + 5 * (j / 5) := by omega
        have e2 : (j : ℝ) = ((j % 5).toNat : ℝ) + 5 * ((j / 5 : ℤ) : ℝ) := by exact_mod_cast e1
        rw [← region_add _ _ (j / 5)]
        congr 1
        rw [e2]
        ring
      · rintro ⟨j, -, rfl⟩
        exact ⟨j, by simp⟩
    rw [e, InjOn.ncard_image, ncard_coe_finset, Finset.card_range]
    intro i hi j hj h
    simp only [Finset.coe_range, mem_Iio] at hi hj h
    have h1 : pt 1 (α + i * (2 * π / 5) + π / 5) ∈ region (α + j * (2 * π / 5)) (2 * π / 5) := by
      rw [← h]
      exact ⟨1, _, one_pos, by positivity, by linarith, rfl⟩
    obtain ⟨s, ψ, hs, a0, a1, e1⟩ := h1
    obtain ⟨-, m, hm⟩ := (pt_eq one_pos hs).1 e1
    have e2 : ψ = (2 * (i - j - 5 * m) + 1 : ℤ) * (π / 5) := by push_cast; linarith
    have h4 : (0 : ℝ) < (2 * (i - j - 5 * m) + 1 : ℤ) := by
      by_contra hh; nlinarith
    have h5 : ((2 * (i - j - 5 * m) + 1 : ℤ) : ℝ) < 2 := by
      by_contra hh; nlinarith
    have h6 : 0 < 2 * ((i : ℤ) - j - 5 * m) + 1 := by exact_mod_cast h4
    have h7 : 2 * ((i : ℤ) - j - 5 * m) + 1 < 2 := by exact_mod_cast h5
    omega

end Regions

/-! ### Three mirrors that form a corner -/

section Corner

open InnerProductGeometry
open scoped RealInnerProductSpace

/-- The space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The angle inside the region `{x | 0 < ⟪u, x⟫ ∧ 0 < ⟪v, x⟫}` between two walls through `0`, whose
normal vectors `u` and `v` point into the region. The theorem `innerAngle_region` says that this is
the angle of the region between two mirrors. -/
noncomputable def innerAngle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V) :
    ℝ := π - angle u v

theorem inner_pt (r s φ ψ : ℝ) : ⟪pt r φ, pt s ψ⟫ = r * s * Real.cos (ψ - φ) := by
  rw [Complex.inner, pt, pt, Circle.coe_exp, Circle.coe_exp, Real.cos_sub]
  simp only [exp_mul_I, ← ofReal_cos, ← ofReal_sin, map_mul, map_add, conj_ofReal, conj_I, mul_re,
    mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im]
  ring

/-- In the plane the region between two mirrors with the angle `θ` is the set of all points on the
inner side of both, and `innerAngle` of the two normal vectors is `θ`. -/
theorem innerAngle_region (α θ : ℝ) (h0 : 0 < θ) (h1 : θ < π) :
    region α θ = {z | 0 < ⟪pt 1 (α + π / 2), z⟫ ∧ 0 < ⟪pt 1 (α + θ - π / 2), z⟫} ∧
      innerAngle (pt 1 (α + π / 2)) (pt 1 (α + θ - π / 2)) = θ := by
  constructor
  · ext z
    constructor
    · rintro ⟨r, ψ, hr, h2, h3, rfl⟩
      rw [mem_ofPred_eq, inner_pt, inner_pt, one_mul]
      exact ⟨mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩),
        mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)⟩
    · rintro ⟨h2, h3⟩
      have hz : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; simp at h2)
      -- the direction of `z`, measured from `α` and put between `-π` and `π`
      obtain ⟨ψ, h4, h5, e⟩ : ∃ ψ, -π < ψ ∧ ψ ≤ π ∧ z = pt ‖z‖ (α + ψ) := by
        refine ⟨toIocMod Real.two_pi_pos (-π) (arg z - α), ?_, ?_, ?_⟩
        · exact (toIocMod_mem_Ioc _ _ _).1
        · have := (toIocMod_mem_Ioc Real.two_pi_pos (-π) (arg z - α)).2
          linarith
        · conv_lhs => rw [exists_pt z]
          refine pt_congr _ (toIocDiv Real.two_pi_pos (-π) (arg z - α)) ?_
          have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) (arg z - α)
          rw [zsmul_eq_mul] at this
          linarith
      generalize ‖z‖ = r at hz e
      subst e
      rw [inner_pt, one_mul] at h2 h3
      have h2 := (pos_iff_pos_of_mul_pos h2).1 hz
      have h3 := (pos_iff_pos_of_mul_pos h3).1 hz
      have h6 : 0 < ψ := by
        by_contra h
        rw [show α + ψ - (α + π / 2) = -(π / 2 - ψ) by ring, Real.cos_neg] at h2
        exact absurd h2 (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
          (by linarith)))
      refine ⟨r, ψ, hz, h6, ?_, rfl⟩
      by_contra h
      exact absurd h3 (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
        (by linarith)))
  · rw [innerAngle, angle, inner_pt, norm_pt one_pos.le, norm_pt one_pos.le]
    rw [show α + θ - π / 2 - (α + π / 2) = -(π - θ) by ring, Real.cos_neg]
    norm_num
    rw [← Real.cos_pi_sub, Real.arccos_cos (by linarith) (by linarith)]
    ring

theorem innerAngle_eq_iff {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ π) :
    innerAngle u v = A ↔ ⟪u, v⟫ = -Real.cos A := by
  have h : ⟪u, v⟫ = Real.cos (angle u v) := by rw [cos_angle, hu, hv]; norm_num
  rw [h, ← Real.cos_pi_sub, innerAngle]
  constructor
  · rintro rfl
    rw [sub_sub_cancel]
  · intro e
    have := Real.injOn_cos ⟨angle_nonneg u v, angle_le_pi u v⟩
      ⟨by linarith, by linarith⟩ e
    linarith

theorem inner_three (p q : E3) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem independent_iff (u : Fin 3 → E3) :
    LinearIndependent ℝ u ↔ (Matrix.of fun i j => u i j).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  exact (LinearMap.linearIndependent_iff (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    (LinearEquiv.ker _)).symm

/-- Three independent vectors of length 1 with the products `a, b, c` exist exactly if the determinant
of the matrix of all their products is positive. -/
theorem gram {a b c : ℝ} (ha : a ^ 2 < 1) :
    (∃ u : Fin 3 → E3, (∀ i, ‖u i‖ = 1) ∧ LinearIndependent ℝ u ∧
      ⟪u 0, u 1⟫ = a ∧ ⟪u 1, u 2⟫ = b ∧ ⟪u 2, u 0⟫ = c) ↔
      0 < 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c := by
  have norm_iff : ∀ v : E3, ‖v‖ = 1 ↔ v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := fun v => by
    rw [← inner_three, real_inner_self_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg v)
      two_ne_zero]
  constructor
  · rintro ⟨u, h1, h2, rfl, rfl, rfl⟩
    rw [independent_iff] at h2
    have n0 := (norm_iff _).1 (h1 0)
    have n1 := (norm_iff _).1 (h1 1)
    have n2 := (norm_iff _).1 (h1 2)
    have h3 := sq_pos_of_ne_zero h2
    rw [Matrix.det_fin_three] at h3
    simp only [Matrix.of_apply] at h3
    rw [inner_three, inner_three, inner_three]
    generalize u 0 0 = x0, u 0 1 = x1, u 0 2 = x2, u 1 0 = y0, u 1 1 = y1, u 1 2 = y2,
      u 2 0 = z0, u 2 1 = z1, u 2 2 = z2 at *
    refine h3.trans_eq ?_
    linear_combination
      ((y0 * y0 + y1 * y1 + y2 * y2) * (z0 * z0 + z1 * z1 + z2 * z2) -
        (y0 * z0 + y1 * z1 + y2 * z2) ^ 2) * n0 +
      ((z0 * z0 + z1 * z1 + z2 * z2) - (z0 * x0 + z1 * x1 + z2 * x2) ^ 2) * n1 +
      (1 - (x0 * y0 + x1 * y1 + x2 * y2) ^ 2) * n2
  · intro hG
    have hs : 0 < 1 - a ^ 2 := by linarith
    have hs' := Real.sqrt_pos.2 hs
    have es := Real.sq_sqrt hs.le
    have ht' := Real.sqrt_pos.2 hG
    have et := Real.sq_sqrt hG.le
    generalize √(1 - a ^ 2) = s at hs' es
    generalize √(1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c) = t at ht' et
    refine ⟨![!₂[1, 0, 0], !₂[a, s, 0], !₂[c, (b - a * c) / s, t / s]], ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [norm_iff]
      fin_cases i
      · simp
      · simp; linarith
      · simp
        field_simp
        rw [es, et]; ring
    · rw [independent_iff, Matrix.det_fin_three]
      simp
      exact ⟨hs'.ne', ht'.ne', hs'.ne'⟩
    · rw [inner_three]; simp
    · rw [inner_three]; simp; field_simp; ring
    · rw [inner_three]; simp

theorem angle_sum {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hA' : A ≤ π / 2)
    (hB' : B ≤ π / 2) (hC' : C ≤ π / 2) :
    0 < 1 - (-Real.cos A) ^ 2 - (-Real.cos B) ^ 2 - (-Real.cos C) ^ 2 +
      2 * (-Real.cos A) * (-Real.cos B) * (-Real.cos C) ↔ π < A + B + C := by
  have e : 1 - (-Real.cos A) ^ 2 - (-Real.cos B) ^ 2 - (-Real.cos C) ^ 2 +
      2 * (-Real.cos A) * (-Real.cos B) * (-Real.cos C) =
      (Real.cos (A - B) + Real.cos C) * (Real.cos (π - (A + B)) - Real.cos C) := by
    rw [Real.cos_pi_sub, Real.cos_add, Real.cos_sub]
    have h1 := Real.sin_sq_add_cos_sq A
    have h2 := Real.sin_sq_add_cos_sq B
    linear_combination (-Real.sin B ^ 2) * h1 - (1 - Real.cos A ^ 2) * h2
  have h1 : 0 < Real.cos (A - B) + Real.cos C := add_pos_of_pos_of_nonneg
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  rw [e, mul_pos_iff_of_pos_left h1, sub_pos,
    Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
  constructor <;> intro h <;> linarith

theorem solutions {p q r : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) :
    1 < 1 / (p : ℝ) + 1 / q + 1 / r ↔ (p = 2 ∧ q = 2) ∨ (p = 2 ∧ q = 3 ∧ (r = 3 ∨ r = 4 ∨ r = 5)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have e : 1 < 1 / (p : ℝ) + 1 / q + 1 / r ↔ p * q * r < q * r + p * r + p * q := by
    rw [show 1 / (p : ℝ) + 1 / q + 1 / r = (q * r + p * r + p * q) / (p * q * r) by field_simp,
      lt_div_iff₀ (by positivity), one_mul]
    exact_mod_cast Iff.rfl
  rw [e]
  constructor
  · intro h
    have h1 : p < 3 := by
      by_contra h1
      have a1 : 3 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right _ (by omega)
      have a2 : p * r ≤ q * r := Nat.mul_le_mul_right _ hpq
      have a3 : p * q ≤ q * r := by rw [mul_comm q r]; exact Nat.mul_le_mul_right _ (hpq.trans hqr)
      rw [mul_assoc] at h
      omega
    obtain rfl : p = 2 := by omega
    have h2 : q < 4 := by
      by_contra h1
      have a1 : 4 * r ≤ q * r := Nat.mul_le_mul_right _ (by omega)
      rw [mul_assoc] at h
      omega
    interval_cases q <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl | rfl⟩) <;> omega

/-- Assignment `two-mirrors`, part 4. Three walls through one point, with normal vectors `u 0`, `u 1`,
`u 2` of length 1 that point into the corner and are linearly independent (the three planes have only
one point in common, and each of them carries a wall), with the angles `180° / p`, `180° / q`,
`180° / r` inside the corner, exist exactly if `1/p + 1/q + 1/r > 1`. -/
theorem corner (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    (∃ u : Fin 3 → E3, (∀ i, ‖u i‖ = 1) ∧ LinearIndependent ℝ u ∧
      innerAngle (u 0) (u 1) = π / p ∧ innerAngle (u 1) (u 2) = π / q ∧
      innerAngle (u 2) (u 0) = π / r) ↔ 1 < 1 / (p : ℝ) + 1 / q + 1 / r := by
  have hpi := Real.pi_pos
  have key : ∀ n : ℕ, 2 ≤ n → 0 < π / n ∧ π / n ≤ π / 2 := fun n hn => by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by positivity, div_le_div_of_nonneg_left hpi.le (by norm_num) this⟩
  obtain ⟨p0, p1⟩ := key p hp
  obtain ⟨q0, q1⟩ := key q hq
  obtain ⟨r0, r1⟩ := key r hr
  have hs := Real.sin_pos_of_pos_of_lt_pi p0 (by linarith)
  have h1 : (-Real.cos (π / p)) ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq (π / p)]
  have h2 : π < π / p + π / q + π / r ↔ 1 < 1 / (p : ℝ) + 1 / q + 1 / r := by
    rw [show π / p + π / q + π / r = π * (1 / (p : ℝ) + 1 / q + 1 / r) by ring]
    exact lt_mul_iff_one_lt_right hpi
  rw [← h2, ← angle_sum p0 q0 r0 p1 q1 r1, ← gram h1]
  refine exists_congr fun u => and_congr_right fun hu => and_congr_right fun _ => ?_
  rw [innerAngle_eq_iff (hu 0) (hu 1) p0.le (by linarith),
    innerAngle_eq_iff (hu 1) (hu 2) q0.le (by linarith),
    innerAngle_eq_iff (hu 2) (hu 0) r0.le (by linarith)]

/-- Assignment `two-mirrors`, part 4, the list. If the three numbers are put in order,
`2 ≤ p ≤ q ≤ r`, the solutions are `(2, 2, r)` with every `r ≥ 2`, and `(2, 3, 3)`, `(2, 3, 4)`,
`(2, 3, 5)`. -/
theorem corner_list (p q r : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) :
    (∃ u : Fin 3 → E3, (∀ i, ‖u i‖ = 1) ∧ LinearIndependent ℝ u ∧
      innerAngle (u 0) (u 1) = π / p ∧ innerAngle (u 1) (u 2) = π / q ∧
      innerAngle (u 2) (u 0) = π / r) ↔
      (p = 2 ∧ q = 2) ∨ (p = 2 ∧ q = 3 ∧ (r = 3 ∨ r = 4 ∨ r = 5)) := by
  rw [corner p q r hp (by omega) (by omega), solutions hp hpq hqr]

/-- Why part 4 must speak of the angles inside the corner. There are three planes with only one common
point of which any two meet at an angle of `60°` (the angle between the planes is the angle between
normal vectors, if this is not larger than `90°`), although `1/3 + 1/3 + 1/3` is not greater than `1`
and no corner has three inner angles of `60°`. -/
theorem planes_60 :
    (∃ u : Fin 3 → E3, (∀ i, ‖u i‖ = 1) ∧ LinearIndependent ℝ u ∧
      angle (u 0) (u 1) = π / 3 ∧ angle (u 1) (u 2) = π / 3 ∧ angle (u 2) (u 0) = π / 3) ∧
    ¬ ∃ u : Fin 3 → E3, (∀ i, ‖u i‖ = 1) ∧ LinearIndependent ℝ u ∧
      innerAngle (u 0) (u 1) = π / 3 ∧ innerAngle (u 1) (u 2) = π / 3 ∧
      innerAngle (u 2) (u 0) = π / 3 := by
  constructor
  · obtain ⟨u, h1, h2, h3, h4, h5⟩ :=
      (gram (a := 1 / 2) (b := 1 / 2) (c := 1 / 2) (by norm_num)).2 (by norm_num)
    have key : ∀ i j, ⟪u i, u j⟫ = 1 / 2 → angle (u i) (u j) = π / 3 := fun i j h => by
      rw [angle, h, h1, h1, mul_one, div_one, ← Real.cos_pi_div_three,
        Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    exact ⟨u, h1, h2, key _ _ h3, key _ _ h4, key _ _ h5⟩
  · have := (corner_list 3 3 3 (by norm_num) le_rfl le_rfl).not.2 (by omega)
    exact_mod_cast this

end Corner
/-! ### The maps that send the strip to itself -/

section Strip

/-- The strip `ℝ × [-1, 1]`. -/
def strip : Set ℂ := {z | -1 ≤ z.im ∧ z.im ≤ 1}

/-- The data of a map `(x, y) ↦ (s x + a, t y)` with signs `s` and `t`. -/
@[ext] structure Mv where
  /-- the sign of the first coordinate -/
  s : ℤˣ
  /-- the sign of the second coordinate -/
  t : ℤˣ
  /-- the shift -/
  a : ℝ

namespace Mv

/-- First `n`, then `m`. -/
instance : Mul Mv := ⟨fun m n => ⟨m.s * n.s, m.t * n.t, m.a + m.s * n.a⟩⟩
instance : One Mv := ⟨⟨1, 1, 0⟩⟩
instance : Inv Mv := ⟨fun m => ⟨m.s, m.t, -(m.s * m.a)⟩⟩

theorem mul_def (m n : Mv) : m * n = ⟨m.s * n.s, m.t * n.t, m.a + m.s * n.a⟩ := rfl
theorem one_def : (1 : Mv) = ⟨1, 1, 0⟩ := rfl
theorem inv_def (m : Mv) : m⁻¹ = ⟨m.s, m.t, -(m.s * m.a)⟩ := rfl

theorem sq_sign (s : ℤˣ) : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

instance : Group Mv := Group.ofLeftAxioms
  (fun m n k => by
    simp only [mul_def, Mv.mk.injEq, mul_assoc, true_and]
    push_cast; ring)
  (fun m => by simp [mul_def, one_def])
  (fun m => by simp [mul_def, one_def, inv_def])

/-- The map itself. -/
noncomputable def map (m : Mv) : ℂ ≃ᵢ ℂ :=
  IsometryEquiv.mk' (fun z => ⟨m.s * z.re + m.a, m.t * z.im⟩)
    (fun z => ⟨m.s * z.re - m.s * m.a, m.t * z.im⟩)
    (fun z => by
      apply Complex.ext
      · linear_combination (z.re - m.a) * sq_sign m.s
      · linear_combination z.im * sq_sign m.t)
    (Isometry.of_dist_eq fun z w => by
      rw [dist_eq_re_im, dist_eq_re_im]
      congr 1
      linear_combination (z.re - w.re) ^ 2 * sq_sign m.s + (z.im - w.im) ^ 2 * sq_sign m.t)

theorem map_apply (m : Mv) (z : ℂ) : m.map z = ⟨m.s * z.re + m.a, m.t * z.im⟩ := rfl

/-- The product in `Mv` is the composition of maps. -/
noncomputable def hom : Mv →* (ℂ ≃ᵢ ℂ) where
  toFun := map
  map_one' := by
    ext z
    change (⟨((1 : ℤˣ) : ℤ) * z.re + 0, ((1 : ℤˣ) : ℤ) * z.im⟩ : ℂ) = z
    apply Complex.ext <;> simp
  map_mul' m n := by
    ext z
    rw [IsometryEquiv.mul_apply, map_apply, map_apply, map_apply]
    change (⟨((m.s * n.s : ℤˣ) : ℤ) * z.re + (m.a + m.s * n.a),
      ((m.t * n.t : ℤˣ) : ℤ) * z.im⟩ : ℂ) = _
    apply Complex.ext <;> push_cast <;> ring

theorem hom_apply (m : Mv) (z : ℂ) : hom m z = ⟨m.s * z.re + m.a, m.t * z.im⟩ := rfl

theorem sign_inj {s t : ℤˣ} (h : ((s : ℤ) : ℝ) = (t : ℤ)) : s = t := Units.ext (by exact_mod_cast h)

theorem hom_injective : Function.Injective hom := by
  intro m n h
  have h0 := congrArg (fun f : ℂ ≃ᵢ ℂ => f 0) h
  have h1 := congrArg (fun f : ℂ ≃ᵢ ℂ => f ⟨1, 1⟩) h
  simp only [hom_apply, Complex.mk.injEq, zero_re, mul_zero, zero_add, mul_one, zero_im] at h0 h1
  exact Mv.ext (sign_inj (by linarith)) (sign_inj h1.2) h0.1

theorem image_strip (m : Mv) : hom m '' strip = strip := by
  have key : ∀ m : Mv, ∀ z ∈ strip, hom m z ∈ strip := by
    rintro ⟨s, t, a⟩ z ⟨h1, h2⟩
    rw [hom_apply]
    rcases Int.units_eq_one_or t with rfl | rfl
    · exact ⟨by simpa using h1, by simpa using h2⟩
    · exact ⟨by simpa using h2, by simpa using neg_le.1 h1⟩
  refine Subset.antisymm (image_subset_iff.2 (key m)) fun z hz => ⟨hom m⁻¹ z, key _ z hz, ?_⟩
  rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

end Mv

open Mv

/-- A map that keeps distances and keeps a whole row of points near the first axis has the form
`(x, y) ↦ (± x + a, ± y + b)`. -/
theorem horizontal {f : ℂ → ℂ} (hf : ∀ x y, dist (f x) (f y) = dist x y) {p : ℂ} {d : ℝ} (hd : 0 < d)
    (h : ∀ k : ℤ, -1 ≤ (f (p + k * d)).im ∧ (f (p + k * d)).im ≤ 1) :
    ∃ (s t : ℤˣ) (a b : ℝ), ∀ z, f z = ⟨s * z.re + a, t * z.im + b⟩ := by
  obtain ⟨g, rfl⟩ := exists_isometryEquiv hf
  -- the direction of the row does not change its height
  have flat : ∀ u v : ℝ, (∀ k : ℤ, -1 ≤ v + k * u ∧ v + k * u ≤ 1) → u = 0 := by
    intro u v huv
    by_contra hu
    have h0 := huv 0
    obtain ⟨k, hk⟩ := exists_int_gt (3 / |u|)
    rw [div_lt_iff₀ (abs_pos.2 hu)] at hk
    have hk1 := huv k
    push_cast at h0
    rcases abs_cases u with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hk <;> linarith
  have unit : ∀ a : Circle, (a : ℂ).im = 0 → ∃ s : ℤˣ, (a : ℂ) = ((s : ℤ) : ℝ) := by
    intro a ha
    have h1 : (a : ℂ).re * (a : ℂ).re + (a : ℂ).im * (a : ℂ).im = 1 := by
      rw [← normSq_apply, Circle.normSq_coe]
    rw [ha, mul_zero, add_zero] at h1
    rcases mul_self_eq_one_iff.1 h1 with h2 | h2
    · exact ⟨1, Complex.ext (by simpa using h2) (by simpa using ha)⟩
    · exact ⟨-1, Complex.ext (by simpa using h2) (by simpa using ha)⟩
  have hg := part_apply g
  rcases linear_dichotomy (part g) with ⟨a, e⟩ | ⟨w, e⟩
  · have form : ∀ z, g z = a * z + g 0 := fun z => by rw [hg, e, rotation_apply]
    obtain ⟨s, hs⟩ := unit a (by
      have := flat ((a : ℂ).im * d) (g p).im fun k => by
        have e1 : (g (p + k * d)).im = (g p).im + k * ((a : ℂ).im * d) := by
          rw [form (p + k * d), form p]
          simp [mul_add, mul_im]
          ring
        rw [← e1]
        exact h k
      exact (mul_eq_zero.1 this).resolve_right hd.ne')
    refine ⟨s, s, (g 0).re, (g 0).im, fun z => ?_⟩
    rw [form, hs]
    apply Complex.ext <;> simp [mul_im, mul_re]
  · have form : ∀ z, g z = (w * w : Circle) * conj z + g 0 := fun z => by rw [hg, e]; rfl
    obtain ⟨s, hs⟩ := unit (w * w) (by
      have := flat (((w * w : Circle) : ℂ).im * d) (g p).im fun k => by
        have e1 : (g (p + k * d)).im = (g p).im + k * (((w * w : Circle) : ℂ).im * d) := by
          rw [form (p + k * d), form p]
          simp only [map_add, map_mul, conj_ofReal, map_intCast, mul_add, add_im, mul_im, ofReal_re,
            ofReal_im, intCast_re, intCast_im, mul_re]
          ring
        rw [← e1]
        exact h k
      exact (mul_eq_zero.1 this).resolve_right hd.ne')
    refine ⟨s, -s, (g 0).re, (g 0).im, fun z => ?_⟩
    rw [form, hs]
    apply Complex.ext <;> simp [mul_im, mul_re]

theorem strip_form {f : ℂ → ℂ} (hf : ∀ x y, dist (f x) (f y) = dist x y) (h : MapsTo f strip strip) :
    ∃ m : Mv, f = hom m := by
  obtain ⟨s, t, a, b, e⟩ := horizontal hf (p := 0) one_pos fun k => h (by simp [strip])
  have h1 := h (show (⟨0, 1⟩ : ℂ) ∈ strip by norm_num [strip])
  have h2 := h (show (⟨0, -1⟩ : ℂ) ∈ strip by norm_num [strip])
  rw [e] at h1 h2
  obtain ⟨h3, h4⟩ := h1
  obtain ⟨h5, h6⟩ := h2
  have hb : b = 0 := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> norm_num at h3 h4 h5 h6 <;> linarith
  exact ⟨⟨s, t, a⟩, funext fun z => by rw [e, hom_apply, hb, add_zero]⟩

/-- Assignment `strip`, part 2. Let `f` be a map of the plane that keeps distances. It sends the strip
`ℝ × [-1, 1]` into itself exactly if it sends the strip onto itself, and exactly if it has one of the
four forms `(x, y) ↦ (x + a, y)`, `(-x + a, y)`, `(x + a, -y)`, `(-x + a, -y)`: the shifts along the
strip, the mirrors across the strip, the mirror along the strip and the glides, and the half turns. -/
theorem strip_maps (f : ℂ → ℂ) (hf : ∀ x y, dist (f x) (f y) = dist x y) :
    (MapsTo f strip strip ↔ f '' strip = strip) ∧
    (f '' strip = strip ↔ ∃ a : ℝ, (∀ x y : ℝ, f ⟨x, y⟩ = ⟨x + a, y⟩) ∨
      (∀ x y : ℝ, f ⟨x, y⟩ = ⟨-x + a, y⟩) ∨ (∀ x y : ℝ, f ⟨x, y⟩ = ⟨x + a, -y⟩) ∨
      (∀ x y : ℝ, f ⟨x, y⟩ = ⟨-x + a, -y⟩)) := by
  have h1 : MapsTo f strip strip ↔ f '' strip = strip := by
    refine ⟨fun h => ?_, fun h => mapsTo_iff_image_subset.2 h.le⟩
    obtain ⟨m, rfl⟩ := strip_form hf h
    exact image_strip m
  refine ⟨h1, ?_⟩
  rw [← h1]
  constructor
  · intro h
    obtain ⟨⟨s, t, a⟩, rfl⟩ := strip_form hf h
    refine ⟨a, ?_⟩
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [hom_apply]
  · have key : ∀ s t : ℤˣ, ∀ a : ℝ, (∀ x y : ℝ, f ⟨x, y⟩ = hom ⟨s, t, a⟩ ⟨x, y⟩) →
        MapsTo f strip strip := by
      intro s t a h
      obtain rfl : f = hom ⟨s, t, a⟩ := funext fun z => h z.re z.im
      exact mapsTo_iff_image_subset.2 (image_strip _).le
    rintro ⟨a, h | h | h | h⟩
    · exact key 1 1 a (by simpa [hom_apply] using h)
    · exact key (-1) 1 a (by simpa [hom_apply] using h)
    · exact key 1 (-1) a (by simpa [hom_apply] using h)
    · exact key (-1) (-1) a (by simpa [hom_apply] using h)

/-! ### The groups of the patterns and the four questions -/

/-- `G` is a group of maps that keep distances and send the strip to itself, and among the shifts
`z ↦ z + a` with `a > 0` in `G` there is a shortest one, the shift by `d`. -/
structure IsStripGroup (G : Subgroup (ℂ ≃ᵢ ℂ)) (d : ℝ) : Prop where
  strip : ∀ g ∈ G, g '' strip = strip
  pos : 0 < d
  mem : shift d ∈ G
  least : ∀ a : ℝ, 0 < a → shift a ∈ G → d ≤ a

/-- `G` contains a half turn. -/
def HalfTurn (G : Subgroup (ℂ ≃ᵢ ℂ)) : Prop := ∃ c : ℂ, turn c (Circle.exp π) ∈ G

/-- `G` contains the reflection in a line across the strip. -/
def Across (G : Subgroup (ℂ ≃ᵢ ℂ)) : Prop := ∃ c : ℂ, mirror c (Circle.exp (π / 2)) ∈ G

/-- `G` contains the reflection in the middle line of the strip. -/
def Along (G : Subgroup (ℂ ≃ᵢ ℂ)) : Prop := mirror 0 1 ∈ G

/-- `G` contains a glide along the strip: the reflection in the middle line, followed by a shift
along this line that is not `0`. (This is the glide of the reading.) -/
def Glide (G : Subgroup (ℂ ≃ᵢ ℂ)) : Prop := ∃ a : ℝ, a ≠ 0 ∧ shift a * mirror 0 1 ∈ G

/-- `G` contains a glide along the strip whose shift does not itself lie in `G`. -/
def ProperGlide (G : Subgroup (ℂ ≃ᵢ ℂ)) : Prop :=
  ∃ a : ℝ, a ≠ 0 ∧ shift a * mirror 0 1 ∈ G ∧ shift a ∉ G

theorem hom_shift (a : ℝ) : hom ⟨1, 1, a⟩ = shift a := by
  ext z
  apply Complex.ext <;> simp [hom_apply]

theorem hom_glide (a : ℝ) : hom ⟨1, -1, a⟩ = shift a * mirror 0 1 := by
  ext z
  rw [IsometryEquiv.mul_apply, mirror_apply]
  apply Complex.ext <;> simp [hom_apply]

theorem hom_along : hom ⟨1, -1, 0⟩ = mirror 0 1 := by
  ext z
  rw [mirror_apply]
  apply Complex.ext <;> simp [hom_apply]

theorem turn_pi (c z : ℂ) : turn c (Circle.exp π) z = 2 * c - z := by
  rw [turn_apply]
  simp
  ring

theorem hom_half (a : ℝ) : hom ⟨-1, -1, a⟩ = turn ((a / 2 : ℝ) : ℂ) (Circle.exp π) := by
  ext z
  rw [turn_pi]
  apply Complex.ext <;> simp [hom_apply]
  ring

theorem mirror_up (c z : ℂ) : mirror c (Circle.exp (π / 2)) z = 2 * c.re - conj z := by
  have h : ((Circle.exp (π / 2) : Circle) : ℂ) = I := by
    rw [Circle.coe_exp]
    push_cast
    exact exp_pi_div_two_mul_I
  rw [mirror_apply, h, I_mul_I, map_sub]
  have := add_conj c
  push_cast at this
  linear_combination this

theorem hom_across (a : ℝ) : hom ⟨-1, 1, a⟩ = mirror ((a / 2 : ℝ) : ℂ) (Circle.exp (π / 2)) := by
  ext z
  rw [mirror_up]
  apply Complex.ext <;> simp [hom_apply]
  ring

/-- The same group, given by the data of its elements. -/
noncomputable def dat (G : Subgroup (ℂ ≃ᵢ ℂ)) : Subgroup Mv := G.comap hom

theorem mem_dat {G : Subgroup (ℂ ≃ᵢ ℂ)} {m : Mv} : m ∈ dat G ↔ hom m ∈ G := Iff.rfl

theorem exists_dat {G : Subgroup (ℂ ≃ᵢ ℂ)} {d : ℝ} (hG : IsStripGroup G d) {g : ℂ ≃ᵢ ℂ} (hg : g ∈ G) :
    ∃ m ∈ dat G, hom m = g := by
  obtain ⟨m, hm⟩ := strip_form (f := g) (fun x y => g.dist_eq x y)
    (mapsTo_iff_image_subset.2 (hG.strip g hg).le)
  have e : g = hom m := IsometryEquiv.ext fun z => congrFun hm z
  exact ⟨m, by rwa [mem_dat, ← e], e.symm⟩

theorem half_iff {G : Subgroup (ℂ ≃ᵢ ℂ)} {d : ℝ} (hG : IsStripGroup G d) :
    HalfTurn G ↔ ∃ a, (⟨-1, -1, a⟩ : Mv) ∈ dat G := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨⟨s, t, a⟩, hm, e⟩ := exists_dat hG hc
    have h0 := congrArg (fun f : ℂ ≃ᵢ ℂ => f 0) e
    have h1 := congrArg (fun f : ℂ ≃ᵢ ℂ => f ⟨1, 1⟩) e
    simp only [hom_apply, turn_pi, Complex.ext_iff] at h0 h1
    simp at h0 h1
    obtain rfl : s = -1 := sign_inj (by push_cast; linarith)
    obtain rfl : t = -1 := sign_inj (by push_cast; linarith)
    exact ⟨a, hm⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, by rwa [mem_dat, hom_half] at ha⟩

theorem across_iff {G : Subgroup (ℂ ≃ᵢ ℂ)} {d : ℝ} (hG : IsStripGroup G d) :
    Across G ↔ ∃ a, (⟨-1, 1, a⟩ : Mv) ∈ dat G := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨⟨s, t, a⟩, hm, e⟩ := exists_dat hG hc
    have h0 := congrArg (fun f : ℂ ≃ᵢ ℂ => f 0) e
    have h1 := congrArg (fun f : ℂ ≃ᵢ ℂ => f ⟨1, 1⟩) e
    simp only [hom_apply, mirror_up, Complex.ext_iff] at h0 h1
    simp at h0 h1
    obtain rfl : s = -1 := sign_inj (by push_cast; linarith)
    obtain rfl : t = 1 := h1.2
    exact ⟨a, hm⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, by rwa [mem_dat, hom_across] at ha⟩

theorem along_iff (G : Subgroup (ℂ ≃ᵢ ℂ)) : Along G ↔ (⟨1, -1, 0⟩ : Mv) ∈ dat G := by
  rw [Along, mem_dat, hom_along]

theorem glide_iff (G : Subgroup (ℂ ≃ᵢ ℂ)) : Glide G ↔ ∃ a, a ≠ 0 ∧ (⟨1, -1, a⟩ : Mv) ∈ dat G := by
  simp only [Glide, mem_dat, hom_glide]

/-- The data of a group with a shortest shift. -/
structure Lat (K : Subgroup Mv) (d : ℝ) : Prop where
  pos : 0 < d
  mem : (⟨1, 1, d⟩ : Mv) ∈ K
  least : ∀ a : ℝ, 0 < a → (⟨1, 1, a⟩ : Mv) ∈ K → d ≤ a

theorem IsStripGroup.lat {G : Subgroup (ℂ ≃ᵢ ℂ)} {d : ℝ} (hG : IsStripGroup G d) : Lat (dat G) d :=
  ⟨hG.pos, by rw [mem_dat, hom_shift]; exact hG.mem, fun a h0 ha => hG.least a h0 (by
    rwa [mem_dat, hom_shift] at ha)⟩

section Data

variable {K : Subgroup Mv} {d : ℝ}

theorem zpow_shift (t : ℤˣ) (e : ℝ) (k : ℤ) : (⟨1, t, e⟩ : Mv) ^ k = ⟨1, t ^ k, k * e⟩ := by
  induction k with
  | zero => simp [one_def]
  | succ n ih => rw [zpow_add_one, ih, mul_def, zpow_add_one]; simp; ring
  | pred n ih => rw [zpow_sub_one, ih, mul_def, Mv.inv_def, zpow_sub_one]; simp; ring

theorem Lat.shift_mem (h : Lat K d) (k : ℤ) : (⟨1, 1, k * d⟩ : Mv) ∈ K := by
  have := zpow_mem h.mem k
  rwa [zpow_shift, one_zpow] at this

theorem Lat.shift_iff (h : Lat K d) (a : ℝ) : (⟨1, 1, a⟩ : Mv) ∈ K ↔ ∃ k : ℤ, a = k * d := by
  constructor
  · intro ha
    refine ⟨⌊a / d⌋, ?_⟩
    have h1 : ⌊a / d⌋ * d ≤ a := (le_div_iff₀ h.pos).1 (Int.floor_le _)
    have h2 : a < (⌊a / d⌋ + 1) * d := (div_lt_iff₀ h.pos).1 (Int.lt_floor_add_one _)
    by_contra hne
    have h3 := mul_mem ha (h.shift_mem (-⌊a / d⌋))
    rw [mul_def] at h3
    have h4 := h.least (a - ⌊a / d⌋ * d) (sub_pos.2 (lt_of_le_of_ne h1 (Ne.symm hne))) (by
      convert h3 using 2 <;> simp
      ring)
    linarith
  · rintro ⟨k, rfl⟩
    exact h.shift_mem k

/-- All elements with the same signs differ by the shifts of the group. -/
theorem Lat.coset (h : Lat K d) {s t : ℤˣ} {a : ℝ} (ha : (⟨s, t, a⟩ : Mv) ∈ K) (b : ℝ) :
    (⟨s, t, b⟩ : Mv) ∈ K ↔ ∃ k : ℤ, b = a + k * d := by
  have e : (⟨s, t, b⟩ : Mv) = ⟨1, 1, b - a⟩ * ⟨s, t, a⟩ := by simp [mul_def]
  rw [e, K.mul_mem_cancel_right ha, h.shift_iff]
  exact exists_congr fun k => sub_eq_iff_eq_add'

theorem Lat.glide_cases (h : Lat K d) {a : ℝ} (ha : (⟨1, -1, a⟩ : Mv) ∈ K) :
    (⟨1, -1, 0⟩ : Mv) ∈ K ∨ (⟨1, -1, d / 2⟩ : Mv) ∈ K := by
  have h1 := mul_mem ha ha
  rw [mul_def] at h1
  obtain ⟨k, hk⟩ := (h.shift_iff (2 * a)).1 (by convert h1 using 2 <;> simp; ring)
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · exact .inl ((h.coset ha 0).2 ⟨-j, by push_cast at hk ⊢; linarith⟩)
  · exact .inr ((h.coset ha _).2 ⟨-j, by push_cast at hk ⊢; linarith⟩)

theorem glide_of_along (h : Lat K d) (hL : (⟨1, -1, 0⟩ : Mv) ∈ K) : (⟨1, -1, d⟩ : Mv) ∈ K :=
  (h.coset hL d).2 ⟨1, by simp⟩

end Data

/-- Assignment `strip`, the shifts: if there is a shortest one, all shifts are its multiples. -/
theorem shifts (G : Subgroup (ℂ ≃ᵢ ℂ)) (d : ℝ) (hG : IsStripGroup G d) (a : ℝ) :
    shift a ∈ G ↔ ∃ k : ℤ, a = k * d := by
  rw [← hG.lat.shift_iff, mem_dat, hom_shift]

/-- The two meanings of the fourth question. If the mirror along the strip is in the group, then its
product with each shift of the group is a glide in the sense of the reading. A glide whose shift is
not itself in the group exists exactly if there is a glide but no mirror along the strip; its shift is
then an odd multiple of half the shortest shift. -/
theorem two_meanings (G : Subgroup (ℂ ≃ᵢ ℂ)) (d : ℝ) (hG : IsStripGroup G d) :
    (Along G → Glide G) ∧ (ProperGlide G ↔ Glide G ∧ ¬ Along G) ∧
    (ProperGlide G → ∀ a : ℝ, shift a * mirror 0 1 ∈ G ↔ ∃ k : ℤ, a = (2 * k + 1) * (d / 2)) := by
  have h := hG.lat
  have iff : ProperGlide G ↔ Glide G ∧ ¬ Along G := by
    constructor
    · rintro ⟨a, h0, h1, h2⟩
      refine ⟨⟨a, h0, h1⟩, fun h3 => h2 ?_⟩
      have := mul_mem h1 (inv_mem h3)
      rwa [mul_inv_cancel_right] at this
    · rintro ⟨⟨a, h0, h1⟩, h2⟩
      refine ⟨a, h0, h1, fun h3 => h2 ?_⟩
      have := mul_mem (inv_mem h3) h1
      rwa [inv_mul_cancel_left] at this
  refine ⟨fun hL => (glide_iff G).2 ⟨d, hG.pos.ne', glide_of_along h ((along_iff G).1 hL)⟩, iff, ?_⟩
  intro hP a
  obtain ⟨hg, hL⟩ := iff.1 hP
  obtain ⟨b, -, hb⟩ := (glide_iff G).1 hg
  rw [along_iff] at hL
  have h2 := (h.glide_cases hb).resolve_left hL
  rw [← hom_glide, ← mem_dat, h.coset h2]
  exact exists_congr fun k => by constructor <;> intro e <;> linarith

/-! ### The seven kinds -/

/-- The answers to the four questions, in the order half turn, mirror across, mirror along, glide. -/
def Answers (G : Subgroup (ℂ ≃ᵢ ℂ)) (b : Fin 4 → Bool) : Prop :=
  (HalfTurn G ↔ b 0) ∧ (Across G ↔ b 1) ∧ (Along G ↔ b 2) ∧ (Glide G ↔ b 3)

/-- The seven rows of answers: only shifts; glides; mirrors across; half turns; mirrors across, half
turns and glides, but no mirror along; the mirror along alone (with its glides); everything. -/
def table : Fin 7 → Fin 4 → Bool :=
  ![![false, false, false, false],
    ![false, false, false, true],
    ![false, true, false, false],
    ![true, false, false, false],
    ![true, true, false, true],
    ![false, false, true, true],
    ![true, true, true, true]]

/-- The same rows if the fourth question asks for a glide whose shift is not in the group. -/
def properTable (i : Fin 7) : Fin 4 → Bool :=
  ![table i 0, table i 1, table i 2, table i 3 && !table i 2]

/-- The map `(x, y) ↦ (c x + e, y)`. -/
def stretch (c e : ℝ) (z : ℂ) : ℂ := ⟨c * z.re + e, z.im⟩

/-- `H = φ G φ⁻¹` for a map `φ(x, y) = (c x + e, y)` with `c > 0`: the maps `h` with
`h ∘ φ = φ ∘ g` for a `g` in `G` are exactly the elements of `H`. -/
def SameKind (G H : Subgroup (ℂ ≃ᵢ ℂ)) : Prop := ∃ c e : ℝ, 0 < c ∧
  (∀ g ∈ G, ∃ h ∈ H, ∀ z, h (stretch c e z) = stretch c e (g z)) ∧
  (∀ h ∈ H, ∃ g ∈ G, ∀ z, h (stretch c e z) = stretch c e (g z))

theorem stretch_hom {c e : ℝ} (hc : 0 < c) (m n : Mv) :
    (∀ z, hom n (stretch c e z) = stretch c e (hom m z)) ↔ n = ⟨m.s, m.t, c * m.a + e - m.s * e⟩ := by
  constructor
  · intro h
    have h0 := h ⟨0, 1⟩
    have h1 := h ⟨1, 1⟩
    simp only [hom_apply, stretch, Complex.mk.injEq] at h0 h1
    have hs : n.s = m.s := sign_inj (mul_right_cancel₀ hc.ne' (by linarith [h0.1, h1.1]))
    refine Mv.ext hs (sign_inj (by linarith [h0.2])) ?_
    have := h0.1
    rw [hs] at this
    dsimp only
    linarith
  · rintro rfl z
    apply Complex.ext <;> simp only [hom_apply, stretch]
    ring

/-- Being of the same kind, said with the data. -/
theorem sameKind_iff {G H : Subgroup (ℂ ≃ᵢ ℂ)} {d d' : ℝ} (hG : IsStripGroup G d)
    (hH : IsStripGroup H d') : SameKind G H ↔ ∃ c e : ℝ, 0 < c ∧
      ∀ s t a, (⟨s, t, a⟩ : Mv) ∈ dat G ↔ (⟨s, t, c * a + e - s * e⟩ : Mv) ∈ dat H := by
  constructor
  · rintro ⟨c, e, hc, h1, h2⟩
    refine ⟨c, e, hc, fun s t a => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain ⟨g, hg, hh⟩ := h1 _ h
      obtain ⟨n, hn, rfl⟩ := exists_dat hH hg
      rw [(stretch_hom hc _ _).1 hh] at hn
      exact hn
    · obtain ⟨g, hg, hh⟩ := h2 _ h
      obtain ⟨⟨s', t', a'⟩, hn, rfl⟩ := exists_dat hG hg
      have := (stretch_hom hc _ _).1 hh
      simp only [Mv.mk.injEq] at this
      obtain ⟨rfl, rfl, h3⟩ := this
      rwa [show a = a' from mul_left_cancel₀ hc.ne' (by linarith)]
  · rintro ⟨c, e, hc, h⟩
    refine ⟨c, e, hc, fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨⟨s, t, a⟩, hm, rfl⟩ := exists_dat hG hg
      exact ⟨_, (h s t a).1 hm, (stretch_hom hc _ _).2 rfl⟩
    · obtain ⟨⟨s, t, a⟩, hm, rfl⟩ := exists_dat hH hg
      have e1 : c * ((a - e + s * e) / c) + e - s * e = a := by field_simp; ring
      refine ⟨_, (h s t ((a - e + s * e) / c)).2 (by rwa [e1]), (stretch_hom hc _ _).2 ?_⟩
      dsimp only
      rw [e1]

theorem match_coset {K K' : Subgroup Mv} {d d' c e : ℝ} (h : Lat K d) (h' : Lat K' d') (hc : 0 < c)
    (hd : c * d = d') {s t : ℤˣ} {a₀ : ℝ} (h1 : (⟨s, t, a₀⟩ : Mv) ∈ K)
    (h2 : (⟨s, t, c * a₀ + e - s * e⟩ : Mv) ∈ K') (a : ℝ) :
    (⟨s, t, a⟩ : Mv) ∈ K ↔ (⟨s, t, c * a + e - s * e⟩ : Mv) ∈ K' := by
  rw [h.coset h1, h'.coset h2, ← hd]
  refine exists_congr fun k => ⟨fun h => by rw [h]; ring, fun h => ?_⟩
  exact mul_left_cancel₀ hc.ne' (by linarith)

/-- Two mirrors or half turns of different sorts make a glide or the mirror along the strip. -/
theorem third {K : Subgroup Mv} {t t' : ℤˣ} {a b : ℝ} (h1 : (⟨-1, t, a⟩ : Mv) ∈ K)
    (h2 : (⟨-1, t', b⟩ : Mv) ∈ K) : (⟨1, t * t', a - b⟩ : Mv) ∈ K := by
  have := mul_mem h1 h2
  rw [mul_def] at this
  convert this using 2 <;> simp
  ring

theorem conjugate {K K' : Subgroup Mv} {d d' : ℝ} (h : Lat K d) (h' : Lat K' d')
    (hH : (∃ a, (⟨-1, -1, a⟩ : Mv) ∈ K) ↔ ∃ a, (⟨-1, -1, a⟩ : Mv) ∈ K')
    (hV : (∃ a, (⟨-1, 1, a⟩ : Mv) ∈ K) ↔ ∃ a, (⟨-1, 1, a⟩ : Mv) ∈ K')
    (hL : (⟨1, -1, 0⟩ : Mv) ∈ K ↔ (⟨1, -1, 0⟩ : Mv) ∈ K')
    (hX : (∃ a, a ≠ 0 ∧ (⟨1, -1, a⟩ : Mv) ∈ K) ↔ ∃ a, a ≠ 0 ∧ (⟨1, -1, a⟩ : Mv) ∈ K') :
    ∃ c e : ℝ, 0 < c ∧
      ∀ s t a, (⟨s, t, a⟩ : Mv) ∈ K ↔ (⟨s, t, c * a + e - s * e⟩ : Mv) ∈ K' := by
  have hc : 0 < d' / d := div_pos h'.pos h.pos
  have hd : d' / d * d = d' := div_mul_cancel₀ _ h.pos.ne'
  generalize d' / d = c at hc hd
  -- shifts and glides fit for every `e`
  have shifts : ∀ e a, (⟨1, 1, a⟩ : Mv) ∈ K ↔ (⟨1, 1, c * a + e - (1 : ℤˣ) * e⟩ : Mv) ∈ K' :=
    fun e => match_coset h h' hc hd (a₀ := 0) (one_mem K)
      (by convert one_mem K' using 1; simp [one_def])
  have glides : ∀ e a, (⟨1, -1, a⟩ : Mv) ∈ K ↔ (⟨1, -1, c * a + e - (1 : ℤˣ) * e⟩ : Mv) ∈ K' := by
    intro e
    by_cases l : (⟨1, -1, 0⟩ : Mv) ∈ K
    · exact match_coset h h' hc hd l (by simpa using hL.1 l)
    by_cases x : ∃ a, a ≠ 0 ∧ (⟨1, -1, a⟩ : Mv) ∈ K
    · obtain ⟨b, -, hb⟩ := hX.1 x
      obtain ⟨a, -, ha⟩ := x
      refine match_coset h h' hc hd ((h.glide_cases ha).resolve_left l) ?_
      convert (h'.glide_cases hb).resolve_left (hL.not.1 l) using 2
      push_cast
      linarith
    · intro a
      have none : ∀ {M : Subgroup Mv}, (⟨1, -1, 0⟩ : Mv) ∉ M →
          (¬ ∃ a, a ≠ 0 ∧ (⟨1, -1, a⟩ : Mv) ∈ M) → ∀ a, (⟨1, -1, a⟩ : Mv) ∉ M := by
        intro M m1 m2 a ha
        by_cases h0 : a = 0
        · exact m1 (h0 ▸ ha)
        · exact m2 ⟨a, h0, ha⟩
      exact iff_of_false (none l x a) (none (hL.not.1 l) (hX.not.1 x) _)
  have finish : ∀ e, (∀ a, (⟨-1, 1, a⟩ : Mv) ∈ K ↔ (⟨-1, 1, c * a + e - (-1 : ℤˣ) * e⟩ : Mv) ∈ K') →
      (∀ a, (⟨-1, -1, a⟩ : Mv) ∈ K ↔ (⟨-1, -1, c * a + e - (-1 : ℤˣ) * e⟩ : Mv) ∈ K') →
      ∃ c e : ℝ, 0 < c ∧
        ∀ s t a, (⟨s, t, a⟩ : Mv) ∈ K ↔ (⟨s, t, c * a + e - s * e⟩ : Mv) ∈ K' := by
    intro e e1 e2
    refine ⟨c, e, hc, fun s t => ?_⟩
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
    exacts [shifts e, glides e, e1, e2]
  by_cases v : ∃ a, (⟨-1, 1, a⟩ : Mv) ∈ K
  · obtain ⟨a, ha⟩ := v
    obtain ⟨a', ha'⟩ := hV.1 ⟨a, ha⟩
    have e0 : c * a + (a' - c * a) / 2 - ((-1 : ℤˣ) : ℤ) * ((a' - c * a) / 2) = a' := by
      push_cast; ring
    refine finish ((a' - c * a) / 2) (match_coset h h' hc hd ha (by rwa [e0])) ?_
    by_cases u : ∃ b, (⟨-1, -1, b⟩ : Mv) ∈ K
    · obtain ⟨b, hb⟩ := u
      refine match_coset h h' hc hd hb ?_
      have h1 := (glides 0 _).1 (by simpa using third ha hb)
      have h2 := mul_mem ha' h1
      rw [mul_def] at h2
      convert h2 using 1
      refine Mv.ext (by simp) (by simp) ?_
      dsimp only
      push_cast
      ring
    · exact fun b => iff_of_false (fun hb => u ⟨b, hb⟩) fun hb => u (hH.2 ⟨_, hb⟩)
  · have none := fun e b => iff_of_false (a := (⟨-1, 1, b⟩ : Mv) ∈ K)
      (b := (⟨-1, 1, c * b + e - ((-1 : ℤˣ) : ℤ) * e⟩ : Mv) ∈ K')
      (fun hb => v ⟨b, hb⟩) fun hb => v (hV.2 ⟨_, hb⟩)
    by_cases u : ∃ b, (⟨-1, -1, b⟩ : Mv) ∈ K
    · obtain ⟨b, hb⟩ := u
      obtain ⟨b', hb'⟩ := hH.1 ⟨b, hb⟩
      have e0 : c * b + (b' - c * b) / 2 - ((-1 : ℤˣ) : ℤ) * ((b' - c * b) / 2) = b' := by
        push_cast; ring
      exact finish _ (none _) (match_coset h h' hc hd hb (by rwa [e0]))
    · exact finish 0 (none 0) fun b =>
        iff_of_false (fun hb => u ⟨b, hb⟩) fun hb => u (hH.2 ⟨_, hb⟩)

/-- Assignment `strip`, part 3. Two groups with a shortest shift are of the same kind, that is, a map
`(x, y) ↦ (c x + e, y)` with `c > 0` carries one to the other, exactly if the four questions have the
same answers. -/
theorem same_kind_iff (G H : Subgroup (ℂ ≃ᵢ ℂ)) (d d' : ℝ) (hG : IsStripGroup G d)
    (hH : IsStripGroup H d') : SameKind G H ↔
      (HalfTurn G ↔ HalfTurn H) ∧ (Across G ↔ Across H) ∧ (Along G ↔ Along H) ∧
        (Glide G ↔ Glide H) := by
  rw [sameKind_iff hG hH, half_iff hG, half_iff hH, across_iff hG, across_iff hH, along_iff,
    along_iff, glide_iff, glide_iff]
  constructor
  · rintro ⟨c, e, hc, h⟩
    have key : ∀ t : ℤˣ, (∃ a, (⟨-1, t, a⟩ : Mv) ∈ dat G) ↔ ∃ a, (⟨-1, t, a⟩ : Mv) ∈ dat H := by
      refine fun t => ⟨fun ⟨a, ha⟩ => ⟨_, (h _ _ _).1 ha⟩, fun ⟨a, ha⟩ => ⟨(a - 2 * e) / c, ?_⟩⟩
      rw [h]
      convert ha using 2
      push_cast
      field_simp
      ring
    refine ⟨key _, key _, ?_, fun ⟨a, h0, ha⟩ => ⟨c * a, mul_ne_zero hc.ne' h0, ?_⟩,
      fun ⟨a, h0, ha⟩ => ⟨a / c, div_ne_zero h0 hc.ne', ?_⟩⟩
    · rw [h]
      simp
    · simpa using (h _ _ _).1 ha
    · rw [h]
      convert ha using 2
      push_cast
      field_simp
      ring
  · rintro ⟨h1, h2, h3, h4⟩
    exact conjugate hG.lat hH.lat h1 h2 h3 h4


/-! ### Each kind occurs -/

/-- The shift that a map with the second sign `t` carries: `1/2` if it turns the strip over and `half`
is set, and `0` otherwise. -/
noncomputable def offset (half : Bool) (t : ℤˣ) : ℝ := if t = -1 ∧ half then 1 / 2 else 0

/-- A group of data: the allowed signs form the group `P`, the shifts are the whole numbers, and a map
that turns the strip over is moved by `0` or by `1/2` in addition. -/
noncomputable def model (P : Subgroup (ℤˣ × ℤˣ)) (half : Bool) : Subgroup Mv where
  carrier := {m | (m.s, m.t) ∈ P ∧ ∃ k : ℤ, m.a = k + offset half m.t}
  one_mem' := ⟨one_mem P, 0, by simp [one_def, offset]⟩
  mul_mem' := by
    rintro ⟨s, t, a⟩ ⟨s', t', a'⟩ ⟨h, k, hk⟩ ⟨h', k', hk'⟩
    dsimp only at hk hk'
    subst hk hk'
    refine ⟨mul_mem h h', ?_⟩
    simp only [mul_def]
    cases half
    · exact ⟨k + s * k', by simp [offset]⟩
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      rcases Int.units_eq_one_or t' with rfl | rfl
    · exact ⟨k + k', by simp [offset]⟩
    · exact ⟨k + k', by simp [offset]; ring⟩
    · exact ⟨k + k', by simp [offset]; ring⟩
    · exact ⟨k + k' + 1, by simp [offset]; ring⟩
    · exact ⟨k - k', by simp [offset]; ring⟩
    · exact ⟨k - k' - 1, by simp [offset]; ring⟩
    · exact ⟨k - k', by simp [offset]; ring⟩
    · exact ⟨k - k', by simp [offset]; ring⟩
  inv_mem' := by
    rintro ⟨s, t, a⟩ ⟨h, k, hk⟩
    dsimp only at hk
    subst hk
    refine ⟨by simpa [Mv.inv_def] using inv_mem h, ?_⟩
    simp only [Mv.inv_def]
    cases half
    · exact ⟨-(s * k), by simp [offset]⟩
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
    · exact ⟨-k, by simp [offset]⟩
    · exact ⟨-k - 1, by simp [offset]; ring⟩
    · exact ⟨k, by simp [offset]⟩
    · exact ⟨k, by simp [offset]⟩

theorem mem_model {P : Subgroup (ℤˣ × ℤˣ)} {half : Bool} {s t : ℤˣ} {a : ℝ} :
    (⟨s, t, a⟩ : Mv) ∈ model P half ↔
      (s, t) ∈ P ∧ ∃ k : ℤ, a = k + offset half t := Iff.rfl

theorem dat_map (K : Subgroup Mv) : dat (K.map hom) = K := Subgroup.comap_map_eq_self_of_injective
  hom_injective K

theorem model_group (P : Subgroup (ℤˣ × ℤˣ)) (half : Bool) :
    IsStripGroup ((model P half).map hom) 1 where
  strip := by
    rintro _ ⟨m, -, rfl⟩
    exact image_strip m
  pos := one_pos
  mem := by
    rw [← hom_shift, ← mem_dat, dat_map, mem_model]
    exact ⟨one_mem P, 1, by simp [offset]⟩
  least a h0 ha := by
    rw [← hom_shift, ← mem_dat, dat_map, mem_model] at ha
    obtain ⟨-, k, hk⟩ := ha
    simp only [offset, show (1 : ℤˣ) ≠ -1 by decide, false_and, ite_false, add_zero] at hk
    subst hk
    have : 0 < k := by exact_mod_cast h0
    exact_mod_cast this

theorem model_answers (P : Subgroup (ℤˣ × ℤˣ)) (half : Bool) :
    (HalfTurn ((model P half).map hom) ↔ (-1, -1) ∈ P) ∧
    (Across ((model P half).map hom) ↔ (-1, 1) ∈ P) ∧
    (Along ((model P half).map hom) ↔ (1, -1) ∈ P ∧ half = false) ∧
    (Glide ((model P half).map hom) ↔ (1, -1) ∈ P) := by
  have hG := model_group P half
  rw [half_iff hG, across_iff hG, along_iff, glide_iff, dat_map]
  simp only [mem_model]
  refine ⟨⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, 0, rfl⟩⟩, ⟨fun ⟨_, h, _⟩ => h,
    fun h => ⟨_, h, 0, rfl⟩⟩, and_congr_right fun _ => ?_, ⟨fun ⟨_, _, h, _⟩ => h,
    fun h => ⟨1 + if half then 1 / 2 else 0, by split_ifs <;> norm_num, h, 1, by simp [offset]⟩⟩⟩
  cases half
  · simp only [iff_true]
    exact ⟨0, by simp [offset]⟩
  · simp only [Bool.true_eq_false, iff_false]
    rintro ⟨k, hk⟩
    simp [offset] at hk
    have h1 : (2 * k + 1 : ℝ) = 0 := by linarith
    have h2 : 2 * k + 1 = 0 := by exact_mod_cast h1
    omega

/-- Assignment `strip`, part 3 and the note: which answers can occur together. For each group with a
shortest shift the answers to the four questions (half turn, mirror across, mirror along, glide) are
one of the seven rows of `table`, and each of the seven rows occurs. Since two groups are of the same
kind exactly if they have the same row (`same_kind_iff`), there are exactly seven kinds. If one asks
only for glides whose shift is not in the group, there are again seven rows, those of `properTable`,
and they, too, are all different. -/
theorem seven_kinds :
    (∀ G d, IsStripGroup G d → ∃! i, Answers G (table i)) ∧
    (∀ i, ∃ G, IsStripGroup G 1 ∧ Answers G (table i)) ∧
    Function.Injective table ∧ Function.Injective properTable ∧
    (∀ G d, IsStripGroup G d → ∀ i, Answers G (table i) →
      (ProperGlide G ↔ properTable i 3 = true)) := by
  have inj : Function.Injective table := by decide
  refine ⟨fun G d hG => ?_, fun i => ?_, inj, by decide, fun G d hG i h => ?_⟩
  · have ex : ∃ i, Answers G (table i) := by
      have h := hG.lat
      have hLG := (two_meanings G d hG).1
      have a1 : HalfTurn G → Across G → Glide G := by
        rw [half_iff hG, across_iff hG, glide_iff]
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        have h1 := third hb ha
        rw [one_mul] at h1
        rcases h.glide_cases h1 with h2 | h2
        · exact ⟨d, hG.pos.ne', glide_of_along h h2⟩
        · exact ⟨d / 2, (half_pos hG.pos).ne', h2⟩
      have a2 : Glide G → (HalfTurn G ↔ Across G) := by
        rw [half_iff hG, across_iff hG, glide_iff]
        rintro ⟨a, -, ha⟩
        have key : ∀ t : ℤˣ, (∃ a, (⟨-1, t, a⟩ : Mv) ∈ dat G) →
            ∃ a, (⟨-1, -t, a⟩ : Mv) ∈ dat G := by
          rintro t ⟨b, hb⟩
          have := mul_mem ha hb
          rw [mul_def] at this
          exact ⟨_, by simpa using this⟩
        exact ⟨fun h => by simpa using key _ h, key 1⟩
      by_cases h1 : HalfTurn G <;> by_cases h2 : Across G <;> by_cases h3 : Along G <;>
        by_cases h4 : Glide G
      · exact ⟨6, by simp [Answers, table, h1, h2, h3, h4]⟩
      · exact absurd (hLG h3) h4
      · exact ⟨4, by simp [Answers, table, h1, h2, h3, h4]⟩
      · exact absurd (a1 h1 h2) h4
      · exact absurd ((a2 h4).1 h1) h2
      · exact absurd (hLG h3) h4
      · exact absurd ((a2 h4).1 h1) h2
      · exact ⟨3, by simp [Answers, table, h1, h2, h3, h4]⟩
      · exact absurd ((a2 h4).2 h2) h1
      · exact absurd (hLG h3) h4
      · exact absurd ((a2 h4).2 h2) h1
      · exact ⟨2, by simp [Answers, table, h1, h2, h3, h4]⟩
      · exact ⟨5, by simp [Answers, table, h1, h2, h3, h4]⟩
      · exact absurd (hLG h3) h4
      · exact ⟨1, by simp [Answers, table, h1, h2, h3, h4]⟩
      · exact ⟨0, by simp [Answers, table, h1, h2, h3, h4]⟩
    obtain ⟨i, hi⟩ := ex
    refine ⟨i, hi, fun j hj => inj (funext fun q => ?_)⟩
    obtain ⟨i0, i1, i2, i3⟩ := hi
    obtain ⟨j0, j1, j2, j3⟩ := hj
    rw [Bool.eq_iff_iff]
    fin_cases q
    exacts [j0.symm.trans i0, j1.symm.trans i1, j2.symm.trans i2, j3.symm.trans i3]
  · have key : ∀ (P : Subgroup (ℤˣ × ℤˣ)) (half : Bool),
        ((-1, -1) ∈ P ↔ table i 0) → ((-1, 1) ∈ P ↔ table i 1) →
        ((1, -1) ∈ P ∧ half = false ↔ table i 2) → ((1, -1) ∈ P ↔ table i 3) →
        ∃ G, IsStripGroup G 1 ∧ Answers G (table i) := by
      intro P half h0 h1 h2 h3
      obtain ⟨a0, a1, a2, a3⟩ := model_answers P half
      exact ⟨_, model_group P half, a0.trans h0, a1.trans h1, a2.trans h2, a3.trans h3⟩
    let f := MonoidHom.fst ℤˣ ℤˣ
    let g := MonoidHom.snd ℤˣ ℤˣ
    fin_cases i
    · exact key ⊥ false (by simp [table]) (by simp [table]) (by simp [table]) (by simp [table])
    · exact key f.ker true (by simp [table, f, Subgroup.mem_prod]) (by simp [table, f, Subgroup.mem_prod])
        (by simp [table]) (by simp [table, f, Subgroup.mem_prod])
    · exact key g.ker false (by simp [table, g, Subgroup.mem_prod]) (by simp [table, g, Subgroup.mem_prod])
        (by simp [table, g, Subgroup.mem_prod]) (by simp [table, g, Subgroup.mem_prod])
    · exact key (f * g).ker false (by simp [table, f, g, MonoidHom.mem_ker])
        (by simp [table, f, g, MonoidHom.mem_ker]) (by simp [table, f, g, MonoidHom.mem_ker])
        (by simp [table, f, g, MonoidHom.mem_ker])
    · exact key ⊤ true (by simp [table]) (by simp [table]) (by simp [table]) (by simp [table])
    · exact key f.ker false (by simp [table, f, Subgroup.mem_prod]) (by simp [table, f, Subgroup.mem_prod])
        (by simp [table, f, Subgroup.mem_prod]) (by simp [table, f, Subgroup.mem_prod])
    · exact key ⊤ false (by simp [table]) (by simp [table]) (by simp [table]) (by simp [table])
  · rw [(two_meanings G d hG).2.1, h.2.2.1, h.2.2.2]
    simp [properTable]

/-! ### Each group is the group of a pattern -/

/-- Assignment `strip`, part 1 and the first line of `good`. Each of these groups comes from a
pattern: there is a set of points in the strip such that the maps of the whole plane that keep
distances and send this set onto itself are exactly the maps of the group. -/
theorem patterns (G : Subgroup (ℂ ≃ᵢ ℂ)) (d : ℝ) (hG : IsStripGroup G d) :
    ∃ F : Set ℂ, F ⊆ strip ∧ ∀ g : ℂ ≃ᵢ ℂ, g '' F = F ↔ g ∈ G := by
  have h := hG.lat
  have hd := hG.pos
  -- three points: at the border, a little to the right in the half height, and lower down
  let P : Set ℂ := {⟨0, 1⟩, ⟨d / 8, 1 / 2⟩, ⟨0, 1 / 4⟩}
  let F : Set ℂ := {z | ∃ m ∈ dat G, ∃ p ∈ P, hom m p = z}
  have mem : ∀ {m}, m ∈ dat G → ∀ {p}, p ∈ P → hom m p ∈ F := fun hm _ hp => ⟨_, hm, _, hp, rfl⟩
  have p1 : (⟨0, 1⟩ : ℂ) ∈ P := by simp [P]
  have p2 : (⟨d / 8, 1 / 2⟩ : ℂ) ∈ P := by simp [P]
  have p3 : (⟨0, 1 / 4⟩ : ℂ) ∈ P := by simp [P]
  have hF : F ⊆ strip := by
    rintro _ ⟨m, -, p, hp, rfl⟩
    rw [← image_strip m]
    refine mem_image_of_mem _ ?_
    rcases hp with rfl | rfl | rfl <;> norm_num [strip]
  refine ⟨F, hF, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  swap
  · have key : ∀ g ∈ G, ∀ z ∈ F, g z ∈ F := by
      rintro g hg _ ⟨m, hm, p, hp, rfl⟩
      obtain ⟨n, hn, rfl⟩ := exists_dat hG hg
      rw [← IsometryEquiv.mul_apply, ← map_mul]
      exact mem (mul_mem hn hm) hp
    refine Subset.antisymm (image_subset_iff.2 (key g hg)) fun z hz =>
      ⟨g⁻¹ z, key _ (inv_mem hg) z hz, ?_⟩
    rw [← IsometryEquiv.mul_apply, mul_inv_cancel]
    rfl
  have hgF : ∀ z ∈ F, g z ∈ F := fun z hz => hg ▸ mem_image_of_mem _ hz
  -- `g` has the form `(± x + a, ± y + b)`
  obtain ⟨s, t, a, b, e⟩ := horizontal (f := g) (fun x y => g.dist_eq x y) (p := ⟨0, 1⟩) hd
    fun k => hF (hgF _ (by
      have := mem (h.shift_mem k) p1
      convert this using 1
      apply Complex.ext <;> simp [hom_apply]))
  -- the heights of the points of the pattern
  have height : ∀ z ∈ F, ∃ (m : Mv), m ∈ dat G ∧
      ((z = hom m ⟨0, 1⟩ ∧ z.im = m.t) ∨ (z = hom m ⟨d / 8, 1 / 2⟩ ∧ z.im = m.t * (1 / 2)) ∨
        (z = hom m ⟨0, 1 / 4⟩ ∧ z.im = m.t * (1 / 4))) := by
    rintro _ ⟨m, hm, p, hp, rfl⟩
    refine ⟨m, hm, ?_⟩
    rcases hp with rfl | rfl | rfl <;> simp [hom_apply]
  have q1 := height _ (hgF ⟨0, 1⟩ (by simpa [one_def, hom_apply] using mem (one_mem _) p1))
  have q2 := height _ (hgF ⟨d / 8, 1 / 2⟩ (by
    simpa [one_def, hom_apply] using mem (one_mem _) p2))
  have q3 := height _ (hgF ⟨0, 1 / 4⟩ (by
    simpa [one_def, hom_apply] using mem (one_mem _) p3))
  have hb : b = 0 := by
    by_cases flips : ∃ m ∈ dat G, m.t = -1
    · obtain ⟨m, hm, ht⟩ := flips
      have r1 := hF (hgF _ (mem (one_mem _) p1))
      have r2 := hF (hgF _ (mem hm p1))
      rw [e] at r1 r2
      obtain ⟨r3, r4⟩ := r1
      obtain ⟨r5, r6⟩ := r2
      rcases Int.units_eq_one_or t with rfl | rfl <;>
        simp [hom_apply, ht, one_def] at r3 r4 r5 r6 <;> linarith
    · have up : ∀ m ∈ dat G, m.t = 1 := fun m hm =>
        (Int.units_eq_one_or m.t).resolve_right fun h => flips ⟨m, hm, h⟩
      obtain ⟨m1, hm1, q1⟩ := q1
      obtain ⟨m2, hm2, q2⟩ := q2
      obtain ⟨m3, hm3, q3⟩ := q3
      rw [up _ hm1] at q1
      rw [up _ hm2] at q2
      rw [up _ hm3] at q3
      simp only [e] at q1 q2 q3
      have q1 := q1.imp And.right (Or.imp And.right And.right)
      have q2 := q2.imp And.right (Or.imp And.right And.right)
      have q3 := q3.imp And.right (Or.imp And.right And.right)
      rcases Int.units_eq_one_or t with rfl | rfl <;> norm_num at q1 q2 q3 <;>
        rcases q1 with q1 | q1 | q1 <;> rcases q2 with q2 | q2 | q2 <;>
        rcases q3 with q3 | q3 | q3 <;> linarith
  subst hb
  have eg : g = hom ⟨s, t, a⟩ := IsometryEquiv.ext fun z => by rw [e, hom_apply, add_zero]
  rw [eg, ← mem_dat]
  obtain ⟨⟨s1, t1, a1⟩, hm1, q1⟩ := q1
  obtain ⟨⟨s2, t2, a2⟩, hm2, q2⟩ := q2
  simp only [e, hom_apply, Complex.mk.injEq] at q1 q2
  have r1 : a = a1 ∧ t = t1 := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> rcases Int.units_eq_one_or t1 with rfl | rfl <;>
      norm_num at q1 <;> exact ⟨q1, rfl⟩
  have r2 : s * (d / 8) + a = s2 * (d / 8) + a2 ∧ t = t2 := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> rcases Int.units_eq_one_or t2 with rfl | rfl <;>
      norm_num at q2 <;> exact ⟨by linarith, rfl⟩
  obtain ⟨rfl, rfl⟩ := r1
  obtain ⟨r2, rfl⟩ := r2
  by_cases hs1 : s = s1
  · rwa [hs1]
  by_cases hs2 : s = s2
  · subst hs2
    rwa [show a = a2 by linarith]
  -- otherwise two elements with the same signs would differ by a quarter of the shortest shift
  exfalso
  obtain rfl : s1 = s2 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or s1 with rfl | rfl <;>
      rcases Int.units_eq_one_or s2 with rfl | rfl <;> simp_all
  obtain ⟨k, hk⟩ := (h.coset hm1 a2).1 hm2
  have h4 : (4 * k : ℤ) = (s : ℤ) := by
    have e1 : ((s1 : ℤ) : ℝ) = -((s : ℤ) : ℝ) := by
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or s1 with rfl | rfl <;> simp_all
    rw [e1] at r2
    have e2 : (4 * k : ℝ) * d = ((s : ℤ) : ℝ) * d := by linarith
    exact_mod_cast mul_right_cancel₀ hd.ne' e2
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h4 <;> omega

/-! ### The groups without the strip -/

/-- The group contains an element other than `1` that is its own inverse and commutes with every
element. -/
def CentralTwo (A : Type*) [Group A] : Prop := ∃ x : A, x ≠ 1 ∧ x * x = 1 ∧ ∀ y, x * y = y * x

/-- Any two elements commute. -/
def Commutes (A : Type*) [Group A] : Prop := ∀ x y : A, x * y = y * x

theorem centralTwo_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    CentralTwo A → CentralTwo B := by
  rintro ⟨x, h1, h2, h3⟩
  refine ⟨e x, by simpa using h1, by rw [← map_mul, h2, map_one], fun y => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [← map_mul, h3, map_mul]

theorem commutes_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) (h : Commutes A) :
    Commutes B := by
  intro x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [← map_mul, h, map_mul]

/-- `G` is the same group as the group of its data. -/
noncomputable def datEquiv {G : Subgroup (ℂ ≃ᵢ ℂ)} {d : ℝ} (hG : IsStripGroup G d) : dat G ≃* G :=
  MulEquiv.ofBijective ((hom.comp (dat G).subtype).codRestrict G fun m => m.2)
    ⟨fun m n h => Subtype.ext (hom_injective (congrArg Subtype.val h)), fun g => by
      obtain ⟨m, hm, e⟩ := exists_dat hG g.2
      exact ⟨⟨m, hm⟩, Subtype.ext e⟩⟩

section Types

variable {K : Subgroup Mv} {d : ℝ}

/-- `K` contains a map that reverses the direction of the strip: a mirror across or a half turn. -/
def Rev (K : Subgroup Mv) : Prop := ∃ t a, (⟨-1, t, a⟩ : Mv) ∈ K

theorem commutes_iff (h : Lat K d) : Commutes K ↔ ¬ Rev K := by
  constructor
  · rintro hc ⟨t, a, ha⟩
    have := congrArg (fun x : K => x.1.a) (hc ⟨_, ha⟩ ⟨_, h.mem⟩)
    simp [mul_def] at this
    linarith [h.pos]
  · rintro hn ⟨⟨s, t, a⟩, hx⟩ ⟨⟨s', t', a'⟩, hy⟩
    obtain rfl := (Int.units_eq_one_or s).resolve_right fun h => hn ⟨t, a, h ▸ hx⟩
    obtain rfl := (Int.units_eq_one_or s').resolve_right fun h => hn ⟨t', a', h ▸ hy⟩
    refine Subtype.ext ?_
    simp [mul_def, mul_comm t, add_comm a]

theorem centralTwo_iff (h : Lat K d) : CentralTwo K ↔ (⟨1, -1, 0⟩ : Mv) ∈ K := by
  constructor
  · rintro ⟨⟨⟨s, t, a⟩, hx⟩, h1, h2, h3⟩
    have h4 := congrArg (fun x : K => x.1.a) (h3 ⟨_, h.mem⟩)
    have h5 := congrArg (fun x : K => x.1.a) h2
    simp [mul_def, one_def] at h4 h5
    rcases Int.units_eq_one_or s with rfl | rfl
    · obtain rfl : a = 0 := by simp at h5; linarith
      rcases Int.units_eq_one_or t with rfl | rfl
      · exact absurd rfl h1
      · exact hx
    · exfalso
      push_cast at h4
      linarith [h.pos]
  · intro hL
    refine ⟨⟨_, hL⟩, fun e => ?_, Subtype.ext (by simp [mul_def, one_def]), fun y =>
      Subtype.ext (by simp [mul_def, mul_comm])⟩
    have := congrArg (fun x : K => x.1.t) e
    simp [one_def] at this

/-- Without the mirror along the strip there is one map, a shift or a glide, whose powers are all
elements that do not reverse the direction. -/
theorem generator (h : Lat K d) (hL : (⟨1, -1, 0⟩ : Mv) ∉ K) : ∃ (τ : ℤˣ) (e : ℝ), 0 < e ∧
    (⟨1, τ, e⟩ : Mv) ∈ K ∧ ∀ t a, (⟨1, t, a⟩ : Mv) ∈ K → ∃ k : ℤ, (⟨1, t, a⟩ : Mv) = ⟨1, τ, e⟩ ^ k := by
  by_cases hX : ∃ a, (⟨1, -1, a⟩ : Mv) ∈ K
  · obtain ⟨a, ha⟩ := hX
    have h2 := (h.glide_cases ha).resolve_left hL
    refine ⟨-1, d / 2, half_pos h.pos, h2, fun t a ha => ?_⟩
    rcases Int.units_eq_one_or t with rfl | rfl
    · obtain ⟨k, rfl⟩ := (h.shift_iff a).1 ha
      refine ⟨2 * k, ?_⟩
      rw [zpow_shift, Even.neg_one_zpow ⟨k, two_mul k⟩]
      congr 1; push_cast; ring
    · obtain ⟨k, rfl⟩ := (h.coset h2 a).1 ha
      refine ⟨2 * k + 1, ?_⟩
      rw [zpow_shift, Odd.neg_one_zpow ⟨k, rfl⟩]
      congr 1; push_cast; ring
  · refine ⟨1, d, h.pos, h.mem, fun t a ha => ?_⟩
    obtain rfl := (Int.units_eq_one_or t).resolve_right fun h => hX ⟨a, h ▸ ha⟩
    obtain ⟨k, rfl⟩ := (h.shift_iff a).1 ha
    exact ⟨k, by rw [zpow_shift, one_zpow]⟩

theorem zpow_inj {τ : ℤˣ} {e : ℝ} (he : 0 < e) {k l : ℤ}
    (h : (⟨1, τ, e⟩ : Mv) ^ k = ⟨1, τ, e⟩ ^ l) : k = l := by
  rw [zpow_shift, zpow_shift, Mv.mk.injEq] at h
  exact_mod_cast mul_right_cancel₀ he.ne' h.2.2

theorem type_int (h : Lat K d) (hL : (⟨1, -1, 0⟩ : Mv) ∉ K) (hR : ¬ Rev K) :
    Nonempty (K ≃* Multiplicative ℤ) := by
  obtain ⟨τ, e, he, hg, hall⟩ := generator h hL
  refine ⟨(MulEquiv.ofBijective (zpowersHom K ⟨_, hg⟩) ⟨fun k l hkl => ?_, ?_⟩).symm⟩
  · exact zpow_inj he (congrArg Subtype.val hkl)
  · rintro ⟨⟨s, t, a⟩, hx⟩
    obtain rfl := (Int.units_eq_one_or s).resolve_right fun h => hR ⟨t, a, h ▸ hx⟩
    obtain ⟨k, hk⟩ := hall t a hx
    exact ⟨Multiplicative.ofAdd k, Subtype.ext hk.symm⟩

/-- An element of order 2 that turns a generator round gives a map from the infinite dihedral
group. -/
def dihedral {A : Type*} [Group A] (r s : A) (hs : s * s = 1) (h : s * r * s = r⁻¹) :
    DihedralGroup 0 →* A :=
  have key : ∀ k : ℤ, s * r ^ k * s = r ^ (-k) := fun k => by
    have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs
    have h1 : s * r * s⁻¹ = r⁻¹ := by rw [hs', h]
    rw [zpow_neg, ← inv_zpow, ← h1, conj_zpow, hs']
  have key2 : ∀ k : ℤ, r ^ k * s = s * r ^ (-k) := fun k => by
    rw [← key k, ← mul_assoc, ← mul_assoc, hs, one_mul]
  { toFun := fun x => match x with
      | .r (i : ℤ) => r ^ i
      | .sr (i : ℤ) => s * r ^ i
    map_one' := zpow_zero r
    map_mul' := by
      rintro (i | i) (j | j) <;> change ℤ at i j
      · exact zpow_add r i j
      · change s * r ^ (j - i) = r ^ i * (s * r ^ j)
        rw [← mul_assoc, key2, mul_assoc, ← zpow_add, neg_add_eq_sub]
      · change s * r ^ (i + j) = s * r ^ i * r ^ j
        rw [mul_assoc, zpow_add]
      · change r ^ (j - i) = s * r ^ i * (s * r ^ j)
        rw [← mul_assoc, key, ← zpow_add, neg_add_eq_sub] }

theorem type_dihedral (h : Lat K d) (hL : (⟨1, -1, 0⟩ : Mv) ∉ K) (hR : Rev K) :
    Nonempty (K ≃* DihedralGroup 0) := by
  obtain ⟨τ, e, he, hg, hall⟩ := generator h hL
  obtain ⟨t, a, ha⟩ := hR
  let r : K := ⟨_, hg⟩
  let s : K := ⟨_, ha⟩
  have hs : s * s = 1 := Subtype.ext (by simp [s, mul_def, one_def])
  have hrs : s * r * s = r⁻¹ := Subtype.ext (by
    simp only [s, r, Subgroup.coe_mul, Subgroup.coe_inv, mul_def, Mv.inv_def, Mv.mk.injEq]
    refine ⟨by simp, ?_, by push_cast; ring⟩
    rw [mul_right_comm, Int.units_mul_self, one_mul])
  have hr : ∀ k : ℤ, ((r ^ k : K) : Mv).s = 1 := fun k => by
    rw [Subgroup.coe_zpow, zpow_shift]
  have hsr : ∀ k : ℤ, ((s * r ^ k : K) : Mv).s = -1 := fun k => by
    change (-1 : ℤˣ) * ((r ^ k : K) : Mv).s = -1
    rw [hr, mul_one]
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  refine ⟨(MulEquiv.ofBijective (dihedral r s hs hrs) ⟨?_, ?_⟩).symm⟩
  · rintro (i | i) (j | j) hij <;> change ℤ at i j
    · exact congrArg _ (zpow_inj he (congrArg Subtype.val (show r ^ i = r ^ j from hij)))
    · have := congrArg (fun x : K => x.1.s) (show r ^ i = s * r ^ j from hij)
      simp only [hr, hsr] at this
      exact absurd this hne
    · have := congrArg (fun x : K => x.1.s) (show s * r ^ i = r ^ j from hij)
      simp only [hr, hsr] at this
      exact absurd this hne.symm
    · exact congrArg _ (zpow_inj he (congrArg Subtype.val
        (mul_left_cancel (show s * r ^ i = s * r ^ j from hij))))
  · rintro ⟨⟨s', t', a'⟩, hx⟩
    rcases Int.units_eq_one_or s' with rfl | rfl
    · obtain ⟨k, hk⟩ := hall t' a' hx
      exact ⟨.r k, Subtype.ext hk.symm⟩
    · have h1 : ((s * ⟨_, hx⟩ : K) : Mv) = ⟨1, t * t', a - a'⟩ := by
        simp [s, mul_def]; ring
      obtain ⟨k, hk⟩ := hall (t * t') (a - a') (h1 ▸ (s * ⟨_, hx⟩ : K).2)
      refine ⟨.sr k, ?_⟩
      change s * r ^ k = ⟨_, hx⟩
      rw [show r ^ k = s * ⟨_, hx⟩ from Subtype.ext (by rw [h1, hk]; rfl), ← mul_assoc, hs, one_mul]

/-- The elements that keep the upper border of the strip. -/
def upper (K : Subgroup Mv) : Subgroup Mv where
  carrier := {m | m ∈ K ∧ m.t = 1}
  one_mem' := ⟨one_mem K, rfl⟩
  mul_mem' := fun {m n} hm hn => ⟨mul_mem hm.1 hn.1, by
    change m.t * n.t = 1
    rw [hm.2, hn.2, one_mul]⟩
  inv_mem' := fun {m} hm => ⟨inv_mem hm.1, hm.2⟩

theorem mem_upper {m : Mv} : m ∈ upper K ↔ m ∈ K ∧ m.t = 1 := Iff.rfl

theorem upper_lat (h : Lat K d) : Lat (upper K) d :=
  ⟨h.pos, ⟨h.mem, rfl⟩, fun a h0 ha => h.least a h0 ha.1⟩

/-- With the mirror along the strip one can choose the side of the strip freely. -/
theorem split_mem (hL : (⟨1, -1, 0⟩ : Mv) ∈ K) {s t : ℤˣ} {a : ℝ} (h : (⟨s, t, a⟩ : Mv) ∈ K)
    (t' : ℤˣ) : (⟨s, t', a⟩ : Mv) ∈ K := by
  have h1 : (⟨s, -t, a⟩ : Mv) ∈ K := by simpa [mul_def] using mul_mem h hL
  rcases Int.units_eq_one_or t with rfl | rfl <;> rcases Int.units_eq_one_or t' with rfl | rfl
  exacts [h, h1, by simpa using h1, h]

/-- With the mirror along the strip the group is a product. -/
def split (hL : (⟨1, -1, 0⟩ : Mv) ∈ K) : K ≃* upper K × ℤˣ where
  toFun x := (⟨⟨x.1.s, 1, x.1.a⟩, split_mem hL (t := x.1.t) x.2 1, rfl⟩, x.1.t)
  invFun y := ⟨⟨y.1.1.s, y.2, y.1.1.a⟩, split_mem hL (t := y.1.1.t) y.1.2.1 y.2⟩
  left_inv _ := rfl
  right_inv y := by
    refine Prod.ext (Subtype.ext (Mv.ext rfl ?_ rfl)) rfl
    exact y.1.2.2.symm
  map_mul' x y := by
    refine Prod.ext (Subtype.ext (Mv.ext rfl ?_ rfl)) rfl
    exact (one_mul 1).symm

theorem upper_not_along : (⟨1, -1, 0⟩ : Mv) ∉ upper K := fun h => by
  have := h.2
  revert this
  decide

theorem upper_rev (hL : (⟨1, -1, 0⟩ : Mv) ∈ K) : Rev (upper K) ↔ Rev K :=
  ⟨fun ⟨t, a, h⟩ => ⟨t, a, h.1⟩, fun ⟨_, a, h⟩ => ⟨1, a, split_mem hL h 1, rfl⟩⟩

end Types

theorem rev_iff {G : Subgroup (ℂ ≃ᵢ ℂ)} {d : ℝ} (hG : IsStripGroup G d) :
    Rev (dat G) ↔ HalfTurn G ∨ Across G := by
  rw [half_iff hG, across_iff hG]
  constructor
  · rintro ⟨t, a, h⟩
    rcases Int.units_eq_one_or t with rfl | rfl
    exacts [.inr ⟨a, h⟩, .inl ⟨a, h⟩]
  · rintro (⟨a, h⟩ | ⟨a, h⟩)
    exacts [⟨_, a, h⟩, ⟨_, a, h⟩]

/-- Assignment `strip`, part 4: which group belongs to which answers. The group of the whole numbers
(only shifts; glides without anything else), the infinite dihedral group (mirrors across; half turns;
both, with glides), and the products of these two with a group of two elements (the mirror along
alone; everything). -/
theorem group_types (G : Subgroup (ℂ ≃ᵢ ℂ)) (d : ℝ) (hG : IsStripGroup G d) :
    (¬ Along G → ¬ (HalfTurn G ∨ Across G) → Nonempty (G ≃* Multiplicative ℤ)) ∧
    (¬ Along G → (HalfTurn G ∨ Across G) → Nonempty (G ≃* DihedralGroup 0)) ∧
    (Along G → ¬ (HalfTurn G ∨ Across G) → Nonempty (G ≃* Multiplicative ℤ × ℤˣ)) ∧
    (Along G → (HalfTurn G ∨ Across G) → Nonempty (G ≃* DihedralGroup 0 × ℤˣ)) := by
  have h := hG.lat
  have e := (datEquiv hG).symm
  rw [← rev_iff hG, along_iff]
  refine ⟨fun hL hR => (type_int h hL hR).map e.trans, fun hL hR =>
    (type_dihedral h hL hR).map e.trans, fun hL hR => ?_, fun hL hR => ?_⟩
  · obtain ⟨f⟩ := type_int (upper_lat h) upper_not_along ((upper_rev hL).not.2 hR)
    exact ⟨e.trans ((split hL).trans (f.prodCongr (MulEquiv.refl _)))⟩
  · obtain ⟨f⟩ := type_dihedral (upper_lat h) upper_not_along ((upper_rev hL).2 hR)
    exact ⟨e.trans ((split hL).trans (f.prodCongr (MulEquiv.refl _)))⟩

/-- Assignment `strip`, part 4: two of these groups are isomorphic exactly if they agree in two
answers: is there a half turn or a mirror across the strip, and is there the mirror along the strip?
The first says whether any two elements commute, the second whether there is an element other than `1`
that is its own inverse and commutes with every element. So of the seven kinds four remain: rows 0 and
1 of `table` have the same group, and so have the rows 2, 3 and 4, while the rows 5 and 6 stand
alone. -/
theorem isomorphic_iff (G H : Subgroup (ℂ ≃ᵢ ℂ)) (d d' : ℝ) (hG : IsStripGroup G d)
    (hH : IsStripGroup H d') :
    (Nonempty (G ≃* H) ↔
      ((HalfTurn G ∨ Across G ↔ HalfTurn H ∨ Across H) ∧ (Along G ↔ Along H))) ∧
    (Commutes G ↔ ¬ (HalfTurn G ∨ Across G)) ∧ (CentralTwo G ↔ Along G) := by
  have c1 : ∀ {G : Subgroup (ℂ ≃ᵢ ℂ)} {d : ℝ}, IsStripGroup G d →
      (Commutes G ↔ ¬ (HalfTurn G ∨ Across G)) := fun hG => by
    rw [← rev_iff hG, ← commutes_iff hG.lat]
    exact ⟨commutes_congr (datEquiv hG).symm, commutes_congr (datEquiv hG)⟩
  have c2 : ∀ {G : Subgroup (ℂ ≃ᵢ ℂ)} {d : ℝ}, IsStripGroup G d → (CentralTwo G ↔ Along G) :=
    fun hG => by
      rw [along_iff, ← centralTwo_iff hG.lat]
      exact ⟨centralTwo_congr (datEquiv hG).symm, centralTwo_congr (datEquiv hG)⟩
  refine ⟨⟨fun ⟨e⟩ => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩, c1 hG, c2 hG⟩
  · rw [← not_iff_not, ← c1 hG, ← c1 hH]
    exact ⟨commutes_congr e, commutes_congr e.symm⟩
  · rw [← c2 hG, ← c2 hH]
    exact ⟨centralTwo_congr e, centralTwo_congr e.symm⟩
  · obtain ⟨g1, g2, g3, g4⟩ := group_types G d hG
    obtain ⟨k1, k2, k3, k4⟩ := group_types H d' hH
    by_cases hL : Along G <;> by_cases hR : HalfTurn G ∨ Across G
    · obtain ⟨f⟩ := g4 hL hR
      obtain ⟨g⟩ := k4 (h2.1 hL) (h1.1 hR)
      exact ⟨f.trans g.symm⟩
    · obtain ⟨f⟩ := g3 hL hR
      obtain ⟨g⟩ := k3 (h2.1 hL) (h1.not.1 hR)
      exact ⟨f.trans g.symm⟩
    · obtain ⟨f⟩ := g2 hL hR
      obtain ⟨g⟩ := k2 (h2.not.1 hL) (h1.1 hR)
      exact ⟨f.trans g.symm⟩
    · obtain ⟨f⟩ := g1 hL hR
      obtain ⟨g⟩ := k1 (h2.not.1 hL) (h1.not.1 hR)
      exact ⟨f.trans g.symm⟩

/-! ### How few questions? -/

/-- The three answers that one gets for the row `x` if the first question is `q`, the second depends on
the first answer, and the third depends on the first two answers. -/
def ask (q : Fin 4) (q' : Bool → Fin 4) (q'' : Bool → Bool → Fin 4) (x : Fin 4 → Bool) :
    Bool × Bool × Bool := (x q, x (q' (x q)), x (q'' (x q) (x (q' (x q)))))

/-- Assignment `strip`, part 5. Two questions with yes or no as the answer, of whatever sort and even
if the second depends on the first answer, never tell seven kinds apart, since they have only four
pairs of answers. Three of the four questions of the note are enough, if one chooses each after the
answers before it and counts the mirror along the strip followed by a shift of the group as a glide:
ask first for a glide; if yes, for the mirror along the strip and then for a half turn; if no, for a
half turn and then for a mirror across. If only glides count whose shift is not in the group, then
three of these four questions are not enough, in whatever order one chooses them. -/
theorem questions :
    (∀ f : Fin 7 → Bool × Bool, ¬ Function.Injective f) ∧
    Function.Injective (fun i => ask 3 (fun b => if b then 2 else 0) (fun b _ => if b then 0 else 1)
      (table i)) ∧
    ∀ q q' q'', ¬ Function.Injective fun i => ask q q' q'' (properTable i) := by
  refine ⟨fun f hf => ?_, by decide, fun q q' q'' hf => ?_⟩
  · have := Fintype.card_le_of_injective f hf
    simp at this
  · -- for one pair of answers to the first two questions at least three rows remain
    have h : ∀ q : Fin 4, ∃ b, ∀ r : Fin 4, ∃ b', 3 ≤ (Finset.univ.filter fun i : Fin 7 =>
        properTable i q = b ∧ properTable i r = b').card := by decide
    obtain ⟨b, h⟩ := h q
    obtain ⟨b', h⟩ := h (q' b)
    obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (t := (Finset.univ : Finset Bool)) (f := fun i => properTable i (q'' b b'))
      (lt_of_lt_of_le (by decide) h) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    refine hij (hf ?_)
    simp only [ask, hi.1, hi.2, hj.1, hj.2]
    rw [show properTable i (q'' b b') = properTable j (q'' b b') from e]

end Strip

end Arche.Drills.Claims.MirrorsAndStrips
