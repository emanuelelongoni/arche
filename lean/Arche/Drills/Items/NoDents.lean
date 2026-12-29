import Arche.Lessons.First.W5Near.FiniteDimension
import Arche.Lessons.First.W5Near.Hexagon
import Arche.Lessons.First.W5Near.UnitBall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

namespace Arche.Drills.Items.NoDents

/-!
Certificates for the drills of `library/drills/dev.ana.near.unit-ball.no-dents.yaml`.

As in the certificates of the atoms `ana.near.*`, a norm on a real vector space `V` is a function
`N : V → ℝ` with `IsNorm ℝ N`, a distance on a set is a function `d` with `IsDistance d`, and `ball N`
is the set of all `v` with `N v ≤ 1`. The plane is `ℝ × ℝ`.
-/

open Arche.Lessons.First.W5Near
open NormMetric UnitBall Filter Topology

/-- The distance `d` comes from a norm: `d(P, Q)` is the length of `P - Q`. -/
def FromNorm {V : Type*} [AddCommGroup V] [Module ℝ V] (d : V → V → ℝ) : Prop :=
  ∃ N : V → ℝ, IsNorm ℝ N ∧ ∀ P Q, d P Q = N (P - Q)

/-- A positive multiple of a norm is a norm. -/
theorem isNorm_mul {V : Type*} [AddCommGroup V] [Module ℝ V] {N : V → ℝ} (h : IsNorm ℝ N) {c : ℝ}
    (hc : 0 < c) : IsNorm ℝ fun v => c * N v := by
  refine ⟨fun v => mul_nonneg hc.le (h.nonneg v), fun v h0 => ?_, fun t v => ?_, fun v w => ?_⟩
  · exact h.eq_zero v ((mul_eq_zero.mp h0).resolve_left hc.ne')
  · rw [h.smul]; ring
  · rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h.add_le v w) hc.le

/-- `p|x| + q|y|` is a norm on the plane if `p` and `q` are positive. -/
theorem weighted_isNorm {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IsNorm ℝ fun v : ℝ × ℝ => p * |v.1| + q * |v.2| := by
  refine ⟨fun v => by positivity, fun v h => ?_, fun t v => ?_, fun v w => ?_⟩
  · have h1 : 0 ≤ p * |v.1| := by positivity
    have h2 : 0 ≤ q * |v.2| := by positivity
    have e1 : p * |v.1| = 0 := by linarith
    have e2 : q * |v.2| = 0 := by linarith
    exact Prod.ext (abs_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left hp.ne'))
      (abs_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left hq.ne'))
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, Real.norm_eq_abs]; ring
  · have h1 := mul_le_mul_of_nonneg_left (abs_add_le v.1 w.1) hp.le
    have h2 := mul_le_mul_of_nonneg_left (abs_add_le v.2 w.2) hq.le
    simp only [Prod.fst_add, Prod.snd_add]
    linarith

/-- The root of a distance is a distance. -/
theorem sqrt_isDistance {X : Type*} {d : X → X → ℝ} (h : IsDistance d) :
    IsDistance fun P Q => √(d P Q) := by
  refine ⟨fun P Q => Real.sqrt_nonneg _, fun P Q => ?_, fun P Q => by rw [h.symm], fun P Q R => ?_⟩
  · rw [Real.sqrt_eq_zero (h.nonneg P Q), h.eq_zero]
  · refine (Real.sqrt_le_sqrt (h.triangle P Q R)).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith [Real.sq_sqrt (h.nonneg P Q), Real.sq_sqrt (h.nonneg Q R),
      mul_nonneg (Real.sqrt_nonneg (d P Q)) (Real.sqrt_nonneg (d Q R))]

/-- A norm gives a distance. -/
theorem isDistance_of_norm {V : Type*} [AddCommGroup V] [Module ℝ V] {N : V → ℝ}
    (h : IsNorm ℝ N) : IsDistance fun P Q : V => N (P - Q) := by
  have e : (fun P Q : V => N (P - Q)) = fun P Q : V => N (Q -ᵥ P) := by
    funext P Q; rw [vsub_eq_sub, h.sub_comm]
  rw [e]; exact (distance_of_norm (X := V) h).1

/-! ### Does it come from a length? -/

/-- Option 0: `|a| + 2|b|`. -/
noncomputable def f0 (v : ℝ × ℝ) : ℝ := |v.1| + 2 * |v.2|
/-- Option 1: the root of `|a| + |b|`. -/
noncomputable def f1 (v : ℝ × ℝ) : ℝ := √(|v.1| + |v.2|)
open Classical in
/-- Option 2: `1` if the points differ, and `0` if not. -/
noncomputable def f2 (v : ℝ × ℝ) : ℝ := if v = 0 then 0 else 1
/-- Option 3: the larger of `|a|` and `|a + b|`. -/
noncomputable def f3 (v : ℝ × ℝ) : ℝ := max |v.1| |v.1 + v.2|

theorem f0_isNorm : IsNorm ℝ f0 := by
  have h := weighted_isNorm one_pos two_pos
  simp only [one_mul] at h
  exact h

theorem f3_isNorm : IsNorm ℝ f3 := by
  have b : ∀ v, |v.1| ≤ f3 v ∧ |v.1 + v.2| ≤ f3 v := fun v => ⟨le_max_left _ _, le_max_right _ _⟩
  refine ⟨fun v => (abs_nonneg _).trans (b v).1, fun v h => ?_, fun t v => ?_, fun v w => ?_⟩
  · have h1 := (b v).1
    have h2 := (b v).2
    rw [h] at h1 h2
    have e1 := abs_nonpos_iff.mp h1
    have e2 := abs_nonpos_iff.mp h2
    exact Prod.ext e1 (by simpa [e1] using e2)
  · simp only [f3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_add, abs_mul,
      Real.norm_eq_abs, mul_max_of_nonneg _ _ (abs_nonneg t)]
  · refine max_le ((abs_add_le _ _).trans (add_le_add (b v).1 (b w).1)) ?_
    have e : (v + w).1 + (v + w).2 = (v.1 + v.2) + (w.1 + w.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (b v).2 (b w).2)

/-- Drill `dev.ana.near.unit-ball.no-dents/which-come-from-a-length`. With `(a, b) = P - Q` all four
are distances, and they are the same everywhere. Options 0 and 3 come from a norm, options 1 and 2
do not. If `(a, b)` is multiplied by `4`, options 0 and 3 are multiplied by `4`, option 1 only by `2`,
and option 2 does not change. -/
theorem which_come_from_a_length :
    (FromNorm (fun P Q => f0 (P - Q)) ∧ ¬ FromNorm (fun P Q => f1 (P - Q)) ∧
      ¬ FromNorm (fun P Q => f2 (P - Q)) ∧ FromNorm (fun P Q => f3 (P - Q))) ∧
    (∀ f ∈ [f0, f1, f2, f3], IsDistance (fun P Q => f (P - Q)) ∧
      ∀ P Q v : ℝ × ℝ, f ((P + v) - (Q + v)) = f (P - Q)) ∧
    (∀ v : ℝ × ℝ, f0 ((4 : ℝ) • v) = 4 * f0 v ∧ f1 ((4 : ℝ) • v) = 2 * f1 v ∧
      f2 ((4 : ℝ) • v) = f2 v ∧ f3 ((4 : ℝ) • v) = 4 * f3 v) := by
  have four : ∀ {N : ℝ × ℝ → ℝ}, IsNorm ℝ N → ∀ v, N ((4 : ℝ) • v) = 4 * N v := fun h v => by
    rw [h.smul]; norm_num
  have m1 : ∀ v, f1 ((4 : ℝ) • v) = 2 * f1 v := fun v => by
    have e : |((4 : ℝ) • v).1| + |((4 : ℝ) • v).2| = 2 ^ 2 * (|v.1| + |v.2|) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]; norm_num; ring
    rw [f1, e, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), f1]
  have m2 : ∀ v, f2 ((4 : ℝ) • v) = f2 v := fun v => by simp [f2]
  refine ⟨⟨⟨f0, f0_isNorm, fun _ _ => rfl⟩, ?_, ?_, ⟨f3, f3_isNorm, fun _ _ => rfl⟩⟩, ?_,
    fun v => ⟨four f0_isNorm v, m1 v, m2 v, four f3_isNorm v⟩⟩
  · rintro ⟨N, hN, e⟩
    have e' : ∀ v, f1 v = N v := fun v => by simpa using e v 0
    have h := four hN (1, 0)
    rw [← e', ← e', m1] at h
    norm_num [f1] at h
  · rintro ⟨N, hN, e⟩
    have e' : ∀ v, f2 v = N v := fun v => by simpa using e v 0
    have h := four hN (1, 0)
    rw [← e', ← e', m2] at h
    norm_num [f2] at h
  · intro f hf
    refine ⟨?_, fun P Q v => by rw [add_sub_add_right_eq_sub]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact isDistance_of_norm f0_isNorm
    · exact sqrt_isDistance (isDistance_of_norm one_isNorm)
    · refine ⟨fun P Q => ?_, fun P Q => ?_, fun P Q => ?_, fun P Q R => ?_⟩
      · simp only [f2]; split_ifs <;> norm_num
      · simp [f2, sub_eq_zero]
      · simp only [f2, sub_eq_zero, eq_comm]
      · simp only [f2, sub_eq_zero]
        by_cases h1 : P = Q
        · subst h1; simp
        · rw [ite_eq_right h1]; split_ifs <;> norm_num
    · exact isDistance_of_norm f3_isNorm

/-- Drill `dev.ana.near.unit-ball.no-dents/carry-over`. For every distance of the plane that comes from
a norm and has the two given values, the distance from `(5, 1)` to `(5, 7)` is `18`. And `5` is the
largest value that the distance from `(0, 0)` to `(1, 1)` takes for such distances. It is taken for
the norm `2|x| + 3|y|`. -/
theorem carry_over :
    (∀ d : ℝ × ℝ → ℝ × ℝ → ℝ, FromNorm d → d (0, 0) (1, 0) = 2 → d (0, 0) (0, 1) = 3 →
      d (5, 1) (5, 7) = 18) ∧
    IsGreatest {r : ℝ | ∃ d : ℝ × ℝ → ℝ × ℝ → ℝ, FromNorm d ∧ d (0, 0) (1, 0) = 2 ∧
      d (0, 0) (0, 1) = 3 ∧ d (0, 0) (1, 1) = r} 5 ∧
    (IsNorm ℝ (fun v : ℝ × ℝ => 2 * |v.1| + 3 * |v.2|) ∧
      (2 * |(1 : ℝ)| + 3 * |(0 : ℝ)| = 2 ∧ 2 * |(0 : ℝ)| + 3 * |(1 : ℝ)| = 3 ∧
        2 * |(1 : ℝ)| + 3 * |(1 : ℝ)| = 5)) := by
  have hw : IsNorm ℝ (fun v : ℝ × ℝ => 2 * |v.1| + 3 * |v.2|) :=
    weighted_isNorm two_pos three_pos
  -- the distance from `(0, 0)` to `v` is the length of `v`
  have from0 : ∀ {d : ℝ × ℝ → ℝ × ℝ → ℝ} {N : ℝ × ℝ → ℝ}, IsNorm ℝ N →
      (∀ P Q, d P Q = N (P - Q)) → ∀ v, d (0, 0) v = N v := by
    intro d N hN e v
    rw [e, hN.sub_comm, Prod.mk_zero_zero, sub_zero]
  refine ⟨?_, ⟨⟨fun P Q => 2 * |(P - Q).1| + 3 * |(P - Q).2|, ⟨_, hw, fun _ _ => rfl⟩, ?_, ?_, ?_⟩,
    ?_⟩, hw, by norm_num, by norm_num, by norm_num⟩
  · rintro d ⟨N, hN, e⟩ - h2
    rw [from0 hN e] at h2
    have e6 : ((5, 1) : ℝ × ℝ) - (5, 7) = (-6 : ℝ) • (0, 1) := by ext <;> norm_num
    rw [e, e6, hN.smul, h2]
    norm_num
  · norm_num
  · norm_num
  · norm_num
  · rintro r ⟨d, ⟨N, hN, e⟩, h1, h2, rfl⟩
    rw [from0 hN e] at h1 h2 ⊢
    have h := hN.add_le (1, 0) (0, 1)
    rw [h1, h2, Prod.mk_add_mk, add_zero, zero_add] at h
    linarith

/-- Drill `dev.ana.near.unit-ball.no-dents/half-the-way`. A distance on the real line that does not
change under shifts need not give half the distance to half the way. For `√|x - y|` the way from `0`
to `1` has the length `1`, and the way from `0` to `1/2` has the length `1/√2`, which is more than `1/2`.
The inequality that the explanation uses holds for all numbers that are not negative. -/
theorem half_the_way :
    (¬ ∀ d : ℝ → ℝ → ℝ, IsDistance d → (∀ x y z, d (x + z) (y + z) = d x y) →
      d 0 (1 / 2) = 1 / 2 * d 0 1) ∧
    (IsDistance (fun x y : ℝ => √|x - y|) ∧ (∀ x y z : ℝ, √|(x + z) - (y + z)| = √|x - y|) ∧
      √|(0 : ℝ) - 1| = 1 ∧ √|(0 : ℝ) - 1 / 2| = 1 / √2 ∧ 1 / 2 < 1 / √2) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √(a + b) ≤ √a + √b) := by
  have habs : IsNorm ℝ (fun x : ℝ => |x|) :=
    ⟨fun x => abs_nonneg x, fun x h => abs_eq_zero.mp h, fun t x => by simp [abs_mul], abs_add_le⟩
  have hd : IsDistance (fun x y : ℝ => √|x - y|) := sqrt_isDistance (isDistance_of_norm habs)
  have hs : ∀ x y z : ℝ, √|(x + z) - (y + z)| = √|x - y| := fun x y z => by
    rw [add_sub_add_right_eq_sub]
  have h1 : √|(0 : ℝ) - 1| = 1 := by norm_num
  have h2 : √|(0 : ℝ) - 1 / 2| = 1 / √2 := by
    rw [zero_sub, abs_neg, abs_of_pos (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h3 : 1 / 2 < 1 / √2 := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    rw [Real.sqrt_lt' two_pos]; norm_num
  refine ⟨fun H => ?_, ⟨hd, hs, h1, h2, h3⟩, fun a b ha hb => ?_⟩
  · have := H _ hd hs
    simp only [h1, h2] at this
    linarith
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-! ### Read the shape -/

/-- The full diamond with the corners `(±p, 0)` and `(0, ±q)`. -/
theorem diamond {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    convexHull ℝ {(p, (0 : ℝ)), (-p, 0), (0, q), (0, -q)} =
      {v : ℝ × ℝ | |v.1| / p + |v.2| / q ≤ 1} := by
  apply subset_antisymm
  · have hN := weighted_isNorm (inv_pos.mpr hp) (inv_pos.mpr hq)
    have e : {v : ℝ × ℝ | |v.1| / p + |v.2| / q ≤ 1} =
        ball fun v : ℝ × ℝ => p⁻¹ * |v.1| + q⁻¹ * |v.2| := by
      ext v; simp only [ball, Set.mem_ofPred_eq, div_eq_inv_mul]
    rw [e]
    refine convexHull_min ?_ (norm_ball_convex hN)
    rintro v (rfl | rfl | rfl | rfl) <;>
      simp [ball, abs_of_pos, hp, hq, hp.ne', hq.ne']
  · rintro ⟨x, y⟩ h
    simp only [Set.mem_ofPred_eq] at h
    set S := convexHull ℝ {(p, (0 : ℝ)), (-p, 0), (0, q), (0, -q)}
    have hS : Convex ℝ S := convex_convexHull ℝ _
    have m1 : (p, (0 : ℝ)) ∈ S := subset_convexHull ℝ _ (by simp)
    have m2 : (-p, (0 : ℝ)) ∈ S := subset_convexHull ℝ _ (by simp)
    have m3 : ((0 : ℝ), q) ∈ S := subset_convexHull ℝ _ (by simp)
    have m4 : ((0 : ℝ), -q) ∈ S := subset_convexHull ℝ _ (by simp)
    have m0 : (0 : ℝ × ℝ) ∈ S := by
      have := hS m1 m2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1; ext <;> simp
    have hx : 0 ≤ |x| / p := by positivity
    have hy : 0 ≤ |y| / q := by positivity
    rcases abs_cases x with ⟨ax, -⟩ | ⟨ax, -⟩ <;> rcases abs_cases y with ⟨ay, -⟩ | ⟨ay, -⟩ <;>
      rw [ax] at h hx <;> rw [ay] at h hy
    · convert comb_mem hS m0 m1 m3 hx hy h using 1; ext <;> simp [hp.ne', hq.ne']
    · convert comb_mem hS m0 m1 m4 hx hy h using 1; ext <;> simp [hp.ne', hq.ne']
    · convert comb_mem hS m0 m2 m3 hx hy h using 1; ext <;> simp [hp.ne', hq.ne']
    · convert comb_mem hS m0 m2 m4 hx hy h using 1; ext <;> simp [hp.ne', hq.ne']

/-- The unit ball determines the norm. -/
theorem norm_eq_of_ball {V : Type*} [AddCommGroup V] [Module ℝ V] {N N' : V → ℝ} (h : IsNorm ℝ N)
    (h' : IsNorm ℝ N') (e : ball N = ball N') : N = N' := by
  funext v
  have a := (unitBall N h.nonneg h.eq_zero h.smul).2 v
  have b := (unitBall N' h'.nonneg h'.eq_zero h'.smul).2 v
  rw [e] at a
  exact a.unique b

/-- Drill `dev.ana.near.unit-ball.no-dents/read-the-length`. There is a norm on the plane whose unit
ball is the full diamond with the corners `(±2, 0)` and `(0, ±1)`. Every such norm is `|x|/2 + |y|`, so
`(2, 1)` has the length `2` and `(0, 3)` the length `3`. The diamond is the set with
`|x|/2 + |y| ≤ 1`; the one stretched from `0` by the factor `2` has the corners `(±4, 0)` and `(0, ±2)` and consists of the
vectors of length at most `2`; and `(2, 1)` is the middle between `(4, 0)` and `(0, 2)`. -/
theorem read_the_length :
    let D : Set (ℝ × ℝ) := convexHull ℝ {((2 : ℝ), (0 : ℝ)), (-2, 0), (0, 1), (0, -1)}
    (∃ N, IsNorm ℝ N ∧ ball N = D) ∧
    (∀ N, IsNorm ℝ N → ball N = D → (N (2, 1) = 2 ∧ N (0, 3) = 3) ∧
      (∀ x y : ℝ, N (x, y) = |x| / 2 + |y|) ∧
      {v | N v ≤ 2} = convexHull ℝ {((4 : ℝ), (0 : ℝ)), (-4, 0), (0, 2), (0, -2)}) ∧
    D = {v | |v.1| / 2 + |v.2| ≤ 1} ∧
    midpoint ℝ ((4 : ℝ), (0 : ℝ)) (0, 2) = (2, 1) := by
  intro D
  have hD : D = {v | |v.1| / 2 + |v.2| ≤ 1} := by
    have := diamond two_pos one_pos
    simpa only [div_one] using this
  have hN0 : IsNorm ℝ fun v : ℝ × ℝ => |v.1| / 2 + |v.2| := by
    have := weighted_isNorm (p := 1 / 2) (q := 1) (by norm_num) one_pos
    convert this using 2; ring
  refine ⟨⟨_, hN0, hD.symm⟩, fun N hN e => ?_, hD, ?_⟩
  · obtain rfl := norm_eq_of_ball hN hN0 (e.trans hD)
    refine ⟨by norm_num, fun x y => rfl, ?_⟩
    rw [diamond four_pos two_pos]
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · rw [midpoint_eq_smul_add]; ext <;> norm_num

/-- The set `S` of the plane is the unit ball of a norm. -/
def IsUnitBall (S : Set (ℝ × ℝ)) : Prop := ∃ N, IsNorm ℝ N ∧ S = ball N

/-- Drill `dev.ana.near.unit-ball.no-dents/which-is-a-ball`. Option 0 is the unit ball of
`√(x²/4 + y²)` and option 3 that of the largest of `|x|`, `|y|` and `|x - y|`. Options 1 and 2, the moved
disc and the strip, are not the unit ball of any norm. The moved disc contains `(3/2, 0)` and not
`(-3/2, 0)`, and the strip contains all `(t, 0)`. -/
theorem which_is_a_ball :
    (IsUnitBall {v | v.1 ^ 2 + 4 * v.2 ^ 2 ≤ 4} ∧
      ¬ IsUnitBall {v | (v.1 - 1 / 2) ^ 2 + v.2 ^ 2 ≤ 1 ^ 2} ∧
      ¬ IsUnitBall {v | |v.2| ≤ 1} ∧
      IsUnitBall {v | |v.1| ≤ 1 ∧ |v.2| ≤ 1 ∧ |v.1 - v.2| ≤ 1}) ∧
    (IsNorm ℝ (fun v : ℝ × ℝ => √(v.1 ^ 2 / 4 + v.2 ^ 2)) ∧
      {v : ℝ × ℝ | v.1 ^ 2 + 4 * v.2 ^ 2 ≤ 4} = ball fun v => √(v.1 ^ 2 / 4 + v.2 ^ 2)) ∧
    (IsNorm ℝ (fun v : ℝ × ℝ => max (max |v.1| |v.2|) |v.1 - v.2|) ∧
      {v : ℝ × ℝ | |v.1| ≤ 1 ∧ |v.2| ≤ 1 ∧ |v.1 - v.2| ≤ 1} =
        ball fun v => max (max |v.1| |v.2|) |v.1 - v.2|) ∧
    (((3 / 2 : ℝ), (0 : ℝ)) ∈ {v : ℝ × ℝ | (v.1 - 1 / 2) ^ 2 + v.2 ^ 2 ≤ 1 ^ 2} ∧
      ((-(3 / 2) : ℝ), (0 : ℝ)) ∉ {v : ℝ × ℝ | (v.1 - 1 / 2) ^ 2 + v.2 ^ 2 ≤ 1 ^ 2}) ∧
    (∀ t : ℝ, (t, (0 : ℝ)) ∈ {v : ℝ × ℝ | |v.2| ≤ 1}) := by
  have n0 : IsNorm ℝ (fun v : ℝ × ℝ => √(v.1 ^ 2 / 4 + v.2 ^ 2)) := by
    have e : ∀ v : ℝ × ℝ, √(v.1 ^ 2 / 4 + v.2 ^ 2) = two (v.1 / 2, v.2) := fun v => by
      rw [two]; congr 1; ring
    simp only [e]
    refine ⟨fun v => two_isNorm.nonneg _, fun v h => ?_, fun t v => ?_, fun v w => ?_⟩
    · have := two_isNorm.eq_zero _ h
      rw [Prod.mk_eq_zero] at this
      exact Prod.ext (by simpa using this.1) this.2
    · rw [← two_isNorm.smul]; congr 1; ext <;> simp; ring
    · refine le_of_eq_of_le ?_ (two_isNorm.add_le _ _)
      congr 1; ext <;> simp; ring
  have b0 : {v : ℝ × ℝ | v.1 ^ 2 + 4 * v.2 ^ 2 ≤ 4} = ball fun v => √(v.1 ^ 2 / 4 + v.2 ^ 2) := by
    ext v
    simp only [ball, Set.mem_ofPred_eq, Real.sqrt_le_one]
    constructor <;> intro h <;> linarith
  have n3 : IsNorm ℝ (fun v : ℝ × ℝ => max (max |v.1| |v.2|) |v.1 - v.2|) := Hexagon.h_isNorm
  have b3 := Hexagon.three_strips.symm
  have mem : ((3 / 2 : ℝ), (0 : ℝ)) ∈ {v : ℝ × ℝ | (v.1 - 1 / 2) ^ 2 + v.2 ^ 2 ≤ 1 ^ 2} := by
    simp only [Set.mem_ofPred_eq]; norm_num
  have nmem : ((-(3 / 2) : ℝ), (0 : ℝ)) ∉
      {v : ℝ × ℝ | (v.1 - 1 / 2) ^ 2 + v.2 ^ 2 ≤ 1 ^ 2} := by
    simp only [Set.mem_ofPred_eq]; norm_num
  have line : ∀ t : ℝ, (t, (0 : ℝ)) ∈ {v : ℝ × ℝ | |v.2| ≤ 1} := fun t => by simp
  refine ⟨⟨⟨_, n0, b0⟩, ?_, ?_, ⟨_, n3, b3⟩⟩, ⟨n0, b0⟩, ⟨n3, b3⟩, ⟨mem, nmem⟩, line⟩
  · rintro ⟨N, hN, e⟩
    rw [e] at mem nmem
    apply nmem
    have := hN.neg (3 / 2, 0)
    rw [Prod.neg_mk, neg_zero] at this
    exact this.trans_le mem
  · rintro ⟨N, hN, e⟩
    rw [e] at line
    have pos : 0 < N (1, 0) := hN.pos (by simp)
    -- so `(1, 0)` has at most the length `1/t`; take `t = 2/N(1, 0)`
    have h : N (2 / N (1, 0), 0) ≤ 1 := line _
    have e' : ((2 / N (1, 0), 0) : ℝ × ℝ) = (2 / N (1, 0)) • (1, 0) := by ext <;> simp
    rw [e', hN.smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ pos.ne'] at h
    norm_num at h

/-- Drill `dev.ana.near.unit-ball.no-dents/larger-ball`, for two norms on any real vector space, in
particular on the plane. If every vector whose first length is at most `1` has a second length of at
most `1`, then no vector has a second length greater than its first. And for `v ≠ 0` with the first
length `a` the vector `v/a` has the first length `1`. The larger ball belongs to the smaller length:
the first ball lies in the second exactly if the second length is nowhere greater. -/
theorem larger_ball {V : Type*} [AddCommGroup V] [Module ℝ V] (N₁ N₂ : V → ℝ) (h₁ : IsNorm ℝ N₁)
    (h₂ : IsNorm ℝ N₂) :
    ((∀ v, N₁ v ≤ 1 → N₂ v ≤ 1) → ¬ ∃ v, N₁ v < N₂ v) ∧
    (∀ v, v ≠ 0 → N₁ ((N₁ v)⁻¹ • v) = 1) ∧
    (ball N₁ ⊆ ball N₂ ↔ ∀ v, N₂ v ≤ N₁ v) := by
  have unit : ∀ v, v ≠ 0 → N₁ ((N₁ v)⁻¹ • v) = 1 := fun v hv => by
    have pos := h₁.pos hv
    rw [h₁.smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ pos.ne']
  have key : (∀ v, N₁ v ≤ 1 → N₂ v ≤ 1) → ∀ v, N₂ v ≤ N₁ v := fun H v => by
    by_cases hv : v = 0
    · rw [hv, h₁.zero, h₂.zero]
    · have pos := h₁.pos hv
      have := H _ (unit v hv).le
      rwa [h₂.smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_le_one pos] at this
  exact ⟨fun H ⟨v, hv⟩ => (key H v).not_gt hv, unit,
    fun H => key fun _ hv => H hv, fun H v hv => (H v).trans hv⟩

/-! ### Do they agree? -/

/-- `|v|₁ = |x| + |y| + |z|`. -/
def sum3 (v : ℝ × ℝ × ℝ) : ℝ := |v.1| + |v.2.1| + |v.2.2|

/-- `|v|_∞`, the largest of `|x|`, `|y|` and `|z|`. -/
noncomputable def max3 (v : ℝ × ℝ × ℝ) : ℝ := max (max |v.1| |v.2.1|) |v.2.2|

/-- Drill `dev.ana.near.unit-ball.no-dents/best-constants`. `3` is the smallest `C`, and `1` the largest
`c`. For `(1, 1, 1)` both sides of `|v|₁ ≤ 3|v|_∞` are `3`, and for `(1, 0, 0)` both lengths are `1`. -/
theorem best_constants :
    (IsLeast {C : ℝ | ∀ v, sum3 v ≤ C * max3 v} 3 ∧
      IsGreatest {c : ℝ | ∀ v, c * max3 v ≤ sum3 v} 1) ∧
    (sum3 (1, 1, 1) = 3 ∧ 3 * max3 (1, 1, 1) = 3) ∧
    (sum3 (1, 0, 0) = 1 ∧ max3 (1, 0, 0) = 1) := by
  have s1 : sum3 (1, 1, 1) = 3 := by norm_num [sum3]
  have m1 : max3 (1, 1, 1) = 1 := by norm_num [max3]
  have s2 : sum3 (1, 0, 0) = 1 := by norm_num [sum3]
  have m2 : max3 (1, 0, 0) = 1 := by norm_num [max3]
  refine ⟨⟨⟨fun v => ?_, fun C hC => ?_⟩, fun v => ?_, fun c hc => ?_⟩, ⟨s1, by rw [m1, mul_one]⟩,
    s2, m2⟩
  · have a : |v.1| ≤ max3 v := (le_max_left _ _).trans (le_max_left _ _)
    have b : |v.2.1| ≤ max3 v := (le_max_right _ _).trans (le_max_left _ _)
    have c : |v.2.2| ≤ max3 v := le_max_right _ _
    rw [sum3]; linarith
  · have := hC (1, 1, 1)
    rwa [s1, m1, mul_one] at this
  · have a := abs_nonneg v.1
    have b := abs_nonneg v.2.1
    have c := abs_nonneg v.2.2
    rw [one_mul, sum3]
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  · have := hc (1, 0, 0)
    rwa [s2, m2, mul_one] at this

/-- Drill `dev.ana.near.unit-ball.no-dents/hundred-coordinates`. For any two norms on `ℝ¹⁰⁰` and any
vectors `v_k`, `k ≥ 1`, with the first length `1/k`, not all `v_k` have a second length of at least
`1000`. Indeed there is a `C` such that the second length is at most `C` times the first. For such a `C`
the second length of `v_k` is at most `C/k`, and less than `1` for `k > C`. But for each `K` there are two
norms and such vectors for which the first `K` of them all have a second length of at least `1000`. -/
theorem hundred_coordinates :
    (∀ N₁ N₂ : (Fin 100 → ℝ) → ℝ, IsNorm ℝ N₁ → IsNorm ℝ N₂ →
      (∀ v : ℕ → Fin 100 → ℝ, (∀ k ≥ 1, N₁ (v k) = 1 / k) → ¬ ∀ k ≥ 1, 1000 ≤ N₂ (v k)) ∧
      (∃ C : ℝ, ∀ w, N₂ w ≤ C * N₁ w) ∧
      ∀ C : ℝ, (∀ w, N₂ w ≤ C * N₁ w) → ∀ v : ℕ → Fin 100 → ℝ, (∀ k ≥ 1, N₁ (v k) = 1 / k) →
        ∀ k ≥ 1, N₂ (v k) ≤ C / k ∧ (C < k → N₂ (v k) < 1)) ∧
    (∀ K : ℕ, ∃ (N₁ N₂ : (Fin 100 → ℝ) → ℝ) (v : ℕ → Fin 100 → ℝ), IsNorm ℝ N₁ ∧ IsNorm ℝ N₂ ∧
      (∀ k ≥ 1, N₁ (v k) = 1 / k) ∧ ∀ k ≥ 1, k ≤ K → 1000 ≤ N₂ (v k)) := by
  constructor
  · intro N₁ N₂ h₁ h₂
    have small : ∀ C : ℝ, (∀ w, N₂ w ≤ C * N₁ w) → ∀ v : ℕ → Fin 100 → ℝ,
        (∀ k ≥ 1, N₁ (v k) = 1 / k) → ∀ k ≥ 1, N₂ (v k) ≤ C / k ∧ (C < k → N₂ (v k) < 1) := by
      intro C hC v hv k hk
      have pos : (0 : ℝ) < k := by exact_mod_cast hk
      have a : N₂ (v k) ≤ C / k := by
        have := hC (v k)
        rwa [hv k hk, mul_one_div] at this
      exact ⟨a, fun h => a.trans_lt ((div_lt_one pos).mpr h)⟩
    obtain ⟨c, C, -, -, hC⟩ :=
      (FiniteDimension.byCompactness (Pi.basisFun ℝ (Fin 100)) N₁ h₁).2.1 N₂ h₂
    refine ⟨fun v hv H => ?_, ⟨C, fun w => (hC w).2⟩, small⟩
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have hk' : C < (k + 1 : ℕ) := by push_cast; linarith
    have := (small C (fun w => (hC w).2) v hv (k + 1) (by omega)).2 hk'
    linarith [H (k + 1) (by omega)]
  · intro K
    let b := Pi.basisFun ℝ (Fin 100)
    have hN := coordSum_isNorm b
    have one : coordSum b (b 0) = 1 := by
      simp [coordSum, Finsupp.single_apply, apply_ite (norm : ℝ → ℝ)]
    have val : ∀ k : ℕ, k ≥ 1 → coordSum b ((1 / (k : ℝ)) • b 0) = 1 / k := fun k _ => by
      rw [hN.smul, one, mul_one, Real.norm_of_nonneg (by positivity)]
    refine ⟨coordSum b, fun w => (1000 * (K + 1)) * coordSum b w, fun k => (1 / (k : ℝ)) • b 0, hN,
      isNorm_mul hN (by positivity), val, fun k hk hK => ?_⟩
    have pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hK' : (k : ℝ) ≤ K := by exact_mod_cast hK
    simp only [val k hk]
    rw [mul_one_div, le_div_iff₀ pos]
    linarith

/-- The function `√n xⁿ`. -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ := √n * x ^ n

/-- The largest value of `f n` for `0 ≤ x ≤ 1` (that there is one is part of the theorem). -/
noncomputable def height (n : ℕ) : ℝ := sSup (f n '' Set.Icc 0 1)

/-- The area under the graph of `f n` from `0` to `1`. -/
noncomputable def area (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, f n x

/-- Drill `dev.ana.near.unit-ball.no-dents/high-and-thin`. The largest value grows beyond every bound,
and the area goes to `0`: option 1 is right. So the largest value does not go to `0` (option 0), and the
area does not grow beyond every bound (option 2). The largest value is `f_n(1) = √n`. The area under
`xⁿ` is `1/(n+1)`, and the area under `f_n` is `√n/(n+1)`, which is less than `1/√n` for `n ≥ 1`. -/
theorem high_and_thin :
    (Tendsto height atTop atTop ∧ Tendsto area atTop (𝓝 0)) ∧
    (¬ (Tendsto height atTop (𝓝 0) ∧ Tendsto area atTop (𝓝 0)) ∧
      ¬ (Tendsto height atTop atTop ∧ Tendsto area atTop atTop)) ∧
    (∀ n, IsGreatest (f n '' Set.Icc 0 1) (height n) ∧ height n = f n 1 ∧ f n 1 = √n) ∧
    (∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f n x) ∧
    (∀ n : ℕ, ∫ x in (0 : ℝ)..1, x ^ n = 1 / ((n : ℝ) + 1)) ∧
    (∀ n : ℕ, area n = √n / (n + 1) ∧ (1 ≤ n → area n < 1 / √n)) := by
  have f1 : ∀ n, f n 1 = √n := fun n => by simp [f]
  have great : ∀ n, IsGreatest (f n '' Set.Icc 0 1) (f n 1) := fun n => by
    refine ⟨⟨1, by simp, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [f1, f]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (pow_le_one₀ hx.1 hx.2)
  have hh : ∀ n, height n = f n 1 := fun n => (great n).csSup_eq
  have pow : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, x ^ n = 1 / ((n : ℝ) + 1) := fun n => by
    rw [integral_pow]; simp
  have ha : ∀ n : ℕ, area n = √n / (n + 1) := fun n => by
    simp only [area, f]
    rw [intervalIntegral.integral_const_mul, pow, mul_one_div]
  have lt : ∀ n : ℕ, 1 ≤ n → area n < 1 / √n := fun n hn => by
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [ha, div_lt_div_iff₀ (by positivity) (Real.sqrt_pos.mpr pos), Real.mul_self_sqrt pos.le]
    linarith
  have root : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have th : Tendsto height atTop atTop := by
    have e : height = fun n : ℕ => √(n : ℝ) := funext fun n => (hh n).trans (f1 n)
    rw [e]; exact root
  have ta : Tendsto area atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => by rw [ha]; positivity)
      ((eventually_ge_atTop 1).mono fun n hn => (lt n hn).le) ?_
    simp only [one_div]
    exact root.inv_tendsto_atTop
  refine ⟨⟨th, ta⟩, ⟨fun h => not_tendsto_nhds_of_tendsto_atTop th _ h.1,
    fun h => not_tendsto_nhds_of_tendsto_atTop h.2 _ ta⟩,
    fun n => ⟨by rw [hh]; exact great n, hh n, f1 n⟩, fun n x hx => ?_, pow,
    fun n => ⟨ha n, lt n⟩⟩
  have := hx.1
  unfold f; positivity

end Arche.Drills.Items.NoDents
