import Arche.Developments.CutAndJoin.Claim1
import Arche.Developments.CutAndJoin.Claim4

set_option autoImplicit false

namespace Arche.Drills.Items.CutAndJoin

/-!
Certificates for the drills of `library/drills/dev.top.built.patching.cut-and-join.yaml`.

A part `A` carries the topology of the traces (see `Claim1` of the reading), and `(↑) ⁻¹' V` is the set
`V`, as a subset of `A`. `A.domRestrict f` is the restriction of `f` to `A`.
-/

open Set Topology
open Arche.Developments.CutAndJoin
open Arche.Developments.SameSpace.Claim3 (IsWalk)
open Arche.Lessons.First.W4Topology.Patching (jump jump_of_neg jump_of_nonneg continuous_on_point
  not_continuous_jump continuous_of_open)

/-! ### Open in what? -/

/-- A subset `V` of a part `A` of the line is open in `A` if and only if around each of its points there
is an open interval in which every number of `A` belongs to `V`. -/
theorem isOpen_part_iff {A V : Set ℝ} (hV : V ⊆ A) : IsOpen ((↑) ⁻¹' V : Set A) ↔
    ∀ p ∈ V, ∃ a b, a < p ∧ p < b ∧ ∀ x ∈ A, a < x → x < b → x ∈ V := by
  rw [Metric.isOpen_iff]
  constructor
  · intro h p hp
    obtain ⟨r, hr, hb⟩ := h ⟨p, hV hp⟩ hp
    refine ⟨p - r, p + r, by linarith, by linarith, fun x hx h1 h2 => hb (a := ⟨x, hx⟩) ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rintro h ⟨p, hA⟩ hp
    obtain ⟨a, b, ha, hb, hx⟩ := h p hp
    refine ⟨min (p - a) (b - p), lt_min (by linarith) (by linarith), fun x hd => ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hd
    exact hx x x.2 (by linarith [min_le_left (p - a) (b - p)])
      (by linarith [min_le_right (p - a) (b - p)])

/-- Drill `dev.top.built.patching.cut-and-join/open-in-part`. All six sets are subsets of `A = [0, 2]`;
the first, the second and the fifth are open in `A`, the others are not. The first two are the traces of
`(-1, 1)` and `(1, 3)`. Every open interval around `1` contains numbers of `A` greater than `1`, and every
open interval around `2` contains other numbers of `A`. In the last set nothing is missing near `0`, and
in every open interval around `1` numbers of `A` are missing on both sides of `1`. -/
theorem open_in_part :
    let A : Set ℝ := Icc 0 2
    let Open (V : Set ℝ) : Prop := IsOpen ((↑) ⁻¹' V : Set A)
    (Ico 0 1 ⊆ A ∧ Ioc 1 2 ⊆ A ∧ Icc 0 1 ⊆ A ∧ {2} ⊆ A ∧ Ico 0 (1 / 2) ∪ {1} ⊆ A) ∧
    (Open (Ico 0 1) ∧ Open (Ioc 1 2) ∧ ¬ Open (Icc 0 1) ∧ ¬ Open {2} ∧ Open (Icc 0 2) ∧
      ¬ Open (Ico 0 (1 / 2) ∪ {1})) ∧
    (Ico 0 1 = Ioo (-1) 1 ∩ A ∧ Ioc 1 2 = Ioo 1 3 ∩ A) ∧
    (∀ a b : ℝ, a < 1 → 1 < b → ∃ x ∈ A, a < x ∧ x < b ∧ 1 < x) ∧
    (∀ a b : ℝ, a < 2 → 2 < b → ∃ x ∈ A, a < x ∧ x < b ∧ x ≠ 2) ∧
    ((∀ x ∈ A, -1 / 2 < x → x < 1 / 2 → x ∈ Ico (0 : ℝ) (1 / 2) ∪ {1}) ∧
      ∀ a b : ℝ, a < 1 → 1 < b →
        (∃ x ∈ A, a < x ∧ x < 1 ∧ x ∉ Ico (0 : ℝ) (1 / 2) ∪ {1}) ∧
        ∃ x ∈ A, 1 < x ∧ x < b ∧ x ∉ Ico (0 : ℝ) (1 / 2) ∪ {1}) := by
  intro A Open
  have s0 : Ico (0 : ℝ) 1 ⊆ A := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have s1 : Ioc (1 : ℝ) 2 ⊆ A := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have s2 : Icc (0 : ℝ) 1 ⊆ A := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have s3 : {2} ⊆ A := by rintro _ rfl; exact ⟨by norm_num, le_rfl⟩
  have s5 : Ico (0 : ℝ) (1 / 2) ∪ {1} ⊆ A := by
    rintro x (hx | rfl)
    · exact ⟨hx.1, by linarith [hx.2]⟩
    · exact ⟨by norm_num, by norm_num⟩
  -- a number of `A` a little greater than `1`, a little smaller than `1`, a little smaller than `2`
  have right (b : ℝ) (hb : 1 < b) : ∃ x ∈ A, 1 < x ∧ x < b := by
    obtain ⟨x, h1, h2⟩ := exists_between (lt_min hb one_lt_two)
    exact ⟨x, ⟨by linarith, (h2.trans_le (min_le_right _ _)).le⟩, h1, h2.trans_le (min_le_left _ _)⟩
  have left (a : ℝ) (ha : a < 1) : ∃ x ∈ A, a < x ∧ 1 / 2 < x ∧ x < 1 := by
    obtain ⟨x, h1, h2⟩ := exists_between (max_lt ha one_half_lt_one)
    have h3 := (le_max_right a (1 / 2)).trans_lt h1
    exact ⟨x, ⟨by linarith, by linarith⟩, (le_max_left _ _).trans_lt h1, h3, h2⟩
  have below (a : ℝ) (ha : a < 2) : ∃ x ∈ A, a < x ∧ x < 2 := by
    obtain ⟨x, h1, h2⟩ := exists_between (max_lt ha two_pos)
    exact ⟨x, ⟨((le_max_right _ _).trans_lt h1).le, h2.le⟩, (le_max_left _ _).trans_lt h1, h2⟩
  have out {x : ℝ} (h1 : 1 / 2 < x) (h2 : x ≠ 1) : x ∉ Ico (0 : ℝ) (1 / 2) ∪ {1} := by
    rintro (h | h)
    · linarith [h.2]
    · exact h2 h
  refine ⟨⟨s0, s1, s2, s3, s5⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, fun a b ha hb => ?_,
    fun a b ha hb => ?_, ⟨fun x hx _ h => Or.inl ⟨hx.1, h⟩, fun a b ha hb => ⟨?_, ?_⟩⟩⟩
  · exact (isOpen_part_iff s0).2 fun p hp => ⟨-1, 1, by linarith [hp.1], hp.2,
      fun x hx _ h => ⟨hx.1, h⟩⟩
  · exact (isOpen_part_iff s1).2 fun p hp => ⟨1, 3, hp.1, by linarith [hp.2],
      fun x hx h _ => ⟨h, hx.2⟩⟩
  · intro h
    obtain ⟨a, b, ha, hb, k⟩ := (isOpen_part_iff s2).1 h 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨x, hx, h1, h2⟩ := right b hb
    exact h1.not_ge (k x hx (ha.trans h1) h2).2
  · intro h
    obtain ⟨a, b, ha, hb, k⟩ := (isOpen_part_iff s3).1 h 2 rfl
    obtain ⟨x, hx, h1, h2⟩ := below a ha
    exact h2.ne (k x hx h1 (h2.trans hb))
  · exact (isOpen_part_iff subset_rfl).2 fun p _ => ⟨p - 1, p + 1, by linarith, by linarith,
      fun x hx _ _ => hx⟩
  · intro h
    obtain ⟨a, b, ha, hb, k⟩ := (isOpen_part_iff s5).1 h 1 (Or.inr rfl)
    obtain ⟨x, hx, h1, h2⟩ := right b hb
    exact out (by linarith) h1.ne' (k x hx (ha.trans h1) h2)
  · ext x
    exact ⟨fun h => ⟨⟨by linarith [h.1], h.2⟩, s0 h⟩, fun h => ⟨h.2.1, h.1.2⟩⟩
  · ext x
    exact ⟨fun h => ⟨⟨h.1, by linarith [h.2]⟩, s1 h⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
  · obtain ⟨x, hx, h1, h2⟩ := right b hb
    exact ⟨x, hx, ha.trans h1, h2, h1⟩
  · obtain ⟨x, hx, h1, h2⟩ := below a ha
    exact ⟨x, hx, h1, h2.trans hb, h2.ne⟩
  · obtain ⟨x, hx, h1, h2, h3⟩ := left a ha
    exact ⟨x, hx, h1, h3, out h2 h3.ne⟩
  · obtain ⟨x, hx, h1, h2⟩ := right b hb
    exact ⟨x, hx, h1, h2, out (by linarith) h1.ne'⟩

/-- Every set with one point is open in the part `A` of the line. -/
def PointsOpen (A : Set ℝ) : Prop := ∀ p : A, IsOpen ({p} : Set A)

/-- That is so if and only if around each point there is an open interval without other points of
`A`. -/
theorem pointsOpen_iff (A : Set ℝ) : PointsOpen A ↔
    ∀ p ∈ A, ∃ a b, a < p ∧ p < b ∧ ∀ x ∈ A, a < x → x < b → x = p := by
  have e (p : A) : ({p} : Set A) = (↑) ⁻¹' ({(p : ℝ)} : Set ℝ) := by
    ext x
    exact Subtype.ext_iff
  constructor
  · intro h p hp
    have := h ⟨p, hp⟩
    rw [e, isOpen_part_iff (singleton_subset_iff.2 hp)] at this
    exact this p rfl
  · intro h p
    rw [e, isOpen_part_iff (singleton_subset_iff.2 p.2)]
    rintro _ rfl
    exact h p p.2

/-- A positive distance from all others is enough. -/
theorem pointsOpen_of_gap {A : Set ℝ} (h : ∀ p ∈ A, ∃ d > 0, ∀ x ∈ A, x ≠ p → d ≤ |x - p|) :
    PointsOpen A := by
  refine (pointsOpen_iff A).2 fun p hp => ?_
  obtain ⟨d, hd, k⟩ := h p hp
  refine ⟨p - d, p + d, by linarith, by linarith, fun x hx h1 h2 => ?_⟩
  by_contra hn
  exact (abs_lt.2 ⟨by linarith, by linarith⟩ : |x - p| < d).not_ge (k x hx hn)

/-- The numbers `1/n` with `n = 1, 2, 3, …`. -/
def fractions : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / n}

/-- The other number `1/m` nearest to `1/n` is `1/(n+1)`. -/
theorem fraction_gap {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : m ≠ n) :
    (1 : ℝ) / n - 1 / (n + 1 : ℕ) ≤ |(1 : ℝ) / m - 1 / n| := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  rcases lt_or_gt_of_ne h with k | k
  · have k : (m : ℝ) + 1 ≤ n := by exact_mod_cast k
    refine le_trans ?_ (le_abs_self _)
    push_cast
    rw [div_sub_div _ _ n0.ne' (by positivity), div_sub_div _ _ m0.ne' n0.ne',
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos m0 n0, mul_nonneg n0.le (sub_nonneg.2 k)]
  · have k : ((n + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast k
    have := one_div_le_one_div_of_le (by positivity) k
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)

theorem finite_gap {A : Set ℝ} (hA : A.Finite) (p : ℝ) (h : ∃ x ∈ A, x ≠ p) :
    ∃ x ∈ A, x ≠ p ∧ ∀ y ∈ A, y ≠ p → |x - p| ≤ |y - p| := by
  obtain ⟨x, hx, hxp⟩ := h
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := (hA.subset (sep_subset A (· ≠ p))).exists_minimalFor (fun x => |x - p|)
    _ ⟨x, hx, hxp⟩
  exact ⟨x, h1, h2, fun y hy hyp => (le_total _ _).elim id fun k => h3 ⟨hy, hyp⟩ k⟩

/-- Drill `dev.top.built.patching.cut-and-join/points-open-by-themselves`. Every set with one point is
open in the integers, in the set of all `1/n`, and in every finite set; not in the set of all `1/n`
together with `0`, where `{0}` is not open, and not in the rational numbers, where no point is open. The
reasons are proved as well: `(n - 1, n + 1)` contains no other integer; `1/(n+1)` is the member nearest to
`1/n`; a point of a finite set has a nearest other member, if there is any other; every open interval
around `0` contains some `1/n`; and every open interval around a rational number contains others. -/
theorem points_open_by_themselves :
    (PointsOpen (range ((↑) : ℤ → ℝ)) ∧ PointsOpen fractions ∧ ¬ PointsOpen (fractions ∪ {0}) ∧
      (∀ A : Set ℝ, A.Finite → PointsOpen A) ∧ ¬ PointsOpen Claim1.rationals) ∧
    (∀ n m : ℤ, (m : ℝ) ∈ Ioo (n - 1 : ℝ) (n + 1) → m = n) ∧
    (∀ n : ℕ, 1 ≤ n → 0 < (1 : ℝ) / n - 1 / (n + 1 : ℕ) ∧
      ∀ m : ℕ, 1 ≤ m → m ≠ n → (1 : ℝ) / n - 1 / (n + 1 : ℕ) ≤ |(1 : ℝ) / m - 1 / n|) ∧
    (∀ A : Set ℝ, A.Finite → ∀ p, (∃ x ∈ A, x ≠ p) →
      ∃ x ∈ A, x ≠ p ∧ ∀ y ∈ A, y ≠ p → |x - p| ≤ |y - p|) ∧
    (¬ IsOpen ({⟨0, Or.inr rfl⟩} : Set (fractions ∪ {0} : Set ℝ)) ∧
      ∀ a b : ℝ, a < 0 → 0 < b → ∃ x ∈ fractions, a < x ∧ x < b) ∧
    ((∀ p : Claim1.rationals, ¬ IsOpen {p}) ∧
      ∀ p ∈ Claim1.rationals, ∀ a b : ℝ, a < p → p < b →
        ∃ x ∈ Claim1.rationals, x ≠ p ∧ a < x ∧ x < b) := by
  have int (n m : ℤ) (h : (m : ℝ) ∈ Ioo (n - 1 : ℝ) (n + 1)) : m = n := by
    have h1 : n - 1 < m := by exact_mod_cast h.1
    have h2 : m < n + 1 := by exact_mod_cast h.2
    omega
  have gap (n : ℕ) (hn : 1 ≤ n) : 0 < (1 : ℝ) / n - 1 / (n + 1 : ℕ) := by
    have := (Claim4.ends hn).2.1
    push_cast
    linarith
  have zero (a b : ℝ) (ha : a < 0) (hb : 0 < b) : ∃ x ∈ fractions, a < x ∧ x < b := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hb
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨_, ⟨n + 1, Nat.le_add_left 1 n, by push_cast; rfl⟩, ha.trans h0, hn⟩
  have rat (p : ℝ) (a b : ℝ) (ha : a < p) (hb : p < b) :
      ∃ x ∈ Claim1.rationals, x ≠ p ∧ a < x ∧ x < b := by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hb
    exact ⟨q, ⟨q, rfl⟩, h1.ne', ha.trans h1, h2⟩
  have single {A : Set ℝ} (p : A) (h : ∀ a b : ℝ, a < p → p < b → ∃ x ∈ A, x ≠ p ∧ a < x ∧ x < b) :
      ¬ IsOpen ({p} : Set A) := by
    intro ho
    have e : ({p} : Set A) = (↑) ⁻¹' ({(p : ℝ)} : Set ℝ) := by
      ext x
      exact Subtype.ext_iff
    rw [e, isOpen_part_iff (singleton_subset_iff.2 p.2)] at ho
    obtain ⟨a, b, ha, hb, k⟩ := ho p rfl
    obtain ⟨x, hx, hn, h1, h2⟩ := h a b ha hb
    exact hn (k x hx h1 h2)
  have hz : ¬ IsOpen ({⟨0, Or.inr rfl⟩} : Set (fractions ∪ {0} : Set ℝ)) := by
    refine single _ fun a b ha hb => ?_
    obtain ⟨x, hx, h1, h2⟩ := zero a b ha hb
    refine ⟨x, Or.inl hx, ?_, h1, h2⟩
    obtain ⟨n, hn, rfl⟩ := hx
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact (one_div_pos.2 n0).ne'
  have hr (p : Claim1.rationals) : ¬ IsOpen ({p} : Set Claim1.rationals) := single p (rat p)
  refine ⟨⟨?_, ?_, fun h => hz (h _), fun A hA => ?_, fun h => hr ⟨0, 0, Rat.cast_zero⟩ (h _)⟩, int,
    fun n hn => ⟨gap n hn, fun m hm h => fraction_gap hn hm h⟩, fun A hA p => finite_gap hA p,
    ⟨hz, zero⟩, ⟨hr, fun p _ => rat p⟩⟩
  · refine (pointsOpen_iff _).2 ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨n - 1, n + 1, by linarith, by linarith, ?_⟩
    rintro _ ⟨m, rfl⟩ h1 h2
    rw [int n m ⟨h1, h2⟩]
  · refine pointsOpen_of_gap ?_
    rintro _ ⟨n, hn, rfl⟩
    refine ⟨_, gap n hn, ?_⟩
    rintro _ ⟨m, hm, rfl⟩ h
    exact fraction_gap hn hm fun e => h (by rw [e])
  · refine pointsOpen_of_gap fun p _ => ?_
    by_cases h : ∃ x ∈ A, x ≠ p
    · obtain ⟨x, -, hn, k⟩ := finite_gap hA p h
      exact ⟨|x - p|, abs_pos.2 (sub_ne_zero.2 hn), k⟩
    · exact ⟨1, one_pos, fun x hx hn => absurd ⟨x, hx, hn⟩ h⟩

/-! ### Good cuts and bad cuts -/

/-- A family of parts whose union is the line. -/
def IsCut {ι : Type*} (A : ι → Set ℝ) : Prop := ⋃ j, A j = univ

/-- Every real function on the line that is continuous on each part is continuous. -/
def Good {ι : Type*} (A : ι → Set ℝ) : Prop :=
  ∀ f : ℝ → ℝ, (∀ j, Continuous ((A j).domRestrict f)) → Continuous f

/-- Drill `dev.top.built.patching.cut-and-join/good-cuts`. All five families are cuts. The first, the
third and the fourth are good, the second and the fifth are not. The function that is `0` for `x < 0` and
`1` for `x ≥ 0` is continuous on both parts of the second cut and not continuous; and every function is
continuous on each part of the last one. The first cut has two closed parts and the third two open parts;
in the fourth the open interval from `x - 1/2` to `x + 1/2` meets at most two parts. -/
theorem good_cuts :
    (IsCut ![Iic 0, Ici 0] ∧ IsCut ![Iio 0, Ici 0] ∧ IsCut ![Iio 1, Ioi 0] ∧
      IsCut (fun n : ℤ => Icc (n : ℝ) (n + 1)) ∧ IsCut (fun x : ℝ => {x})) ∧
    (Good ![Iic 0, Ici 0] ∧ ¬ Good ![Iio 0, Ici 0] ∧ Good ![Iio 1, Ioi 0] ∧
      Good (fun n : ℤ => Icc (n : ℝ) (n + 1)) ∧ ¬ Good (fun x : ℝ => {x})) ∧
    ((IsClosed (Iic (0 : ℝ)) ∧ IsClosed (Ici (0 : ℝ))) ∧ IsOpen (Iio (1 : ℝ)) ∧
      IsOpen (Ioi (0 : ℝ))) ∧
    (∀ x : ℝ, ∃ m : ℤ, ∀ n : ℤ,
      (Ioo (x - 1 / 2) (x + 1 / 2) ∩ Icc (n : ℝ) (n + 1)).Nonempty → n = m - 1 ∨ n = m) ∧
    (∀ f : ℝ → ℝ, (∀ x < 0, f x = 0) → (∀ x ≥ 0, f x = 1) →
      Continuous ((Iio (0 : ℝ)).domRestrict f) ∧ Continuous ((Ici (0 : ℝ)).domRestrict f) ∧
        ¬ Continuous f) ∧
    (∀ (f : ℝ → ℝ) (x : ℝ), Continuous (({x} : Set ℝ).domRestrict f)) := by
  have two {A B : Set ℝ} (h : ∀ x, x ∈ A ∨ x ∈ B) : IsCut ![A, B] :=
    eq_univ_of_forall fun x => mem_iUnion.2 ((h x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩)
  have c2 : IsCut ![Iio (1 : ℝ), Ioi 0] := two fun x => by
    rcases lt_or_ge x 1 with h | h
    · exact Or.inl h
    · exact Or.inr (zero_lt_one.trans_le h)
  refine ⟨⟨two fun x => le_total x 0, two fun x => lt_or_ge x 0, c2, Claim4.unit_intervals,
      iUnion_of_singleton ℝ⟩,
    ⟨fun f hf => Claim3.two_closed isClosed_Iic isClosed_Ici Claim3.halves (hf 0) (hf 1),
      fun h => not_continuous_jump (h jump (Fin.forall_fin_two.2
        ⟨Claim3.jump_left, Claim3.jump_right⟩)),
      fun f hf => continuous_of_open c2 (Fin.forall_fin_two.2 ⟨isOpen_Iio, isOpen_Ioi⟩) hf,
      fun f hf => Claim4.integers hf,
      fun h => not_continuous_jump (h jump fun x => continuous_on_point x _)⟩,
    ⟨⟨isClosed_Iic, isClosed_Ici⟩, isOpen_Iio, isOpen_Ioi⟩, fun x => ?_, fun f h0 h1 => ?_,
    fun f x => continuous_on_point x _⟩
  · obtain ⟨m, hm⟩ := Claim4.meets_two x
    exact ⟨m, fun n hn => hm hn⟩
  · exact Claim3.certificate.{0, 0, 0, 0, 0}.2.2.2.2.1 f h0 h1

/-- Drill `dev.top.built.patching.cut-and-join/make-it-fit`. There is a continuous function on the line
with the four formulas on the four closed pieces if and only if `a = 1`, `b = 1` and `c = 4/3`. The three
conditions at the common points `1`, `2` and `3` are those of the explanation. -/
theorem make_it_fit :
    (∀ a b c : ℝ, (∃ f : ℝ → ℝ, Continuous f ∧ (∀ x ≤ 1, f x = x + a) ∧
        (∀ x, 1 ≤ x → x ≤ 2 → f x = x ^ 2 + b) ∧ (∀ x, 2 ≤ x → x ≤ 3 → f x = 7 - x) ∧
        ∀ x ≥ 3, f x = c * x) ↔ a = 1 ∧ b = 1 ∧ c = 4 / 3) ∧
    (∀ a b c : ℝ, (1 + a = 1 ^ 2 + b ∧ 2 ^ 2 + b = 7 - 2 ∧ 7 - 3 = c * 3) ↔
      a = 1 ∧ b = 1 ∧ c = 4 / 3) := by
  have solve (a b c : ℝ) : (1 + a = 1 ^ 2 + b ∧ 2 ^ 2 + b = 7 - 2 ∧ 7 - 3 = c * 3) ↔
      a = 1 ∧ b = 1 ∧ c = 4 / 3 := by
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨rfl, rfl, rfl⟩; norm_num
  refine ⟨fun a b c => ⟨?_, ?_⟩, solve⟩
  · rintro ⟨f, -, h1, h2, h3, h4⟩
    exact (solve a b c).1 ⟨(h1 1 le_rfl).symm.trans (h2 1 le_rfl one_le_two),
      (h2 2 one_le_two le_rfl).symm.trans (h3 2 le_rfl (by norm_num)),
      (h3 3 (by norm_num) le_rfl).symm.trans (h4 3 le_rfl)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨fun x => if x ≤ 1 then x + 1 else if x ≤ 2 then x ^ 2 + 1 else if x ≤ 3 then 7 - x
      else 4 / 3 * x, ?_, fun x h => ite_eq_left h, fun x h1 h2 => ?_, fun x h1 h2 => ?_,
      fun x h => ?_⟩
    · refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop)
        (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_)
        continuous_id continuous_const ?_) continuous_id continuous_const ?_
      all_goals rintro x rfl; norm_num
    · dsimp only
      split_ifs with h
      · obtain rfl := le_antisymm h h1; norm_num
      · rfl
    · dsimp only
      rw [ite_eq_right (by linarith : ¬ x ≤ 1)]
      split_ifs with h
      · obtain rfl := le_antisymm h h1; norm_num
      · rfl
    · dsimp only
      rw [ite_eq_right (by linarith : ¬ x ≤ 1), ite_eq_right (by linarith : ¬ x ≤ 2)]
      split_ifs with h
      · obtain rfl := le_antisymm h ‹x ≥ 3›; norm_num
      · rfl

/-! ### The same with walks -/

/-- The interval `[0, 1]`. -/
abbrev I := Icc (0 : ℝ) 1

section formulas
variable {X : Type*}

/-- `u(2t)` for `t ≤ 1/2`, and `v(2t - 1)` for `t ≥ 1/2`. The members `s` and `t` of `[0, 1]` are used to
write `u(2t)` as `u(s)` with `s = 2t`, here and below. -/
def First (u v w : I → X) : Prop :=
  (∀ t s : I, (t : ℝ) ≤ 1 / 2 → (s : ℝ) = 2 * t → w t = u s) ∧
    ∀ t s : I, 1 / 2 ≤ (t : ℝ) → (s : ℝ) = 2 * t - 1 → w t = v s

/-- `u(t)` for `t ≤ 1/2`, and `v(t)` for `t > 1/2`. -/
def Second (u v w : I → X) : Prop :=
  (∀ t : I, (t : ℝ) ≤ 1 / 2 → w t = u t) ∧ ∀ t : I, 1 / 2 < (t : ℝ) → w t = v t

/-- `v(2t)` for `t ≤ 1/2`, and `u(2t - 1)` for `t > 1/2`. -/
def Third (u v w : I → X) : Prop :=
  (∀ t s : I, (t : ℝ) ≤ 1 / 2 → (s : ℝ) = 2 * t → w t = v s) ∧
    ∀ t s : I, 1 / 2 < (t : ℝ) → (s : ℝ) = 2 * t - 1 → w t = u s

/-- `u(3t)` for `t ≤ 1/3`, and `v((3t - 1)/2)` for `t ≥ 1/3`. -/
def Fourth (u v w : I → X) : Prop :=
  (∀ t s : I, (t : ℝ) ≤ 1 / 3 → (s : ℝ) = 3 * t → w t = u s) ∧
    ∀ t s : I, 1 / 3 ≤ (t : ℝ) → (s : ℝ) = (3 * t - 1) / 2 → w t = v s

theorem third_ends {u v w : I → X} (h : Third u v w) : w 0 = v 0 ∧ w 1 = u 1 :=
  ⟨h.1 0 0 (by simp) (by simp), h.2 1 1 (by norm_num) (by norm_num)⟩

end formulas

/-- The formula `F` gives, for all continuous `u` and `v` with `u(1) = v(0)` in every space, a continuous
map that begins at `u(0)` and ends at `v(1)`. -/
def Works (F : ∀ {X : Type}, (I → X) → (I → X) → (I → X) → Prop) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (u v : I → X), Continuous u → Continuous v → u 1 = v 0 →
    ∃ w, F u v w ∧ Continuous w ∧ w 0 = u 0 ∧ w 1 = v 1

/-- In the line, from `0` to `1` and from `1` to `2`: the second formula jumps from `1/2` to `3/2`. -/
theorem second_jumps {w : I → ℝ} (h : Second (fun t => (t : ℝ)) (fun t => 1 + (t : ℝ)) w) :
    ¬ Continuous w := by
  intro hw
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hw ⟨1 / 2, by norm_num, by norm_num⟩ 1 one_pos
  obtain ⟨t, h1, h2⟩ := exists_between (lt_min (lt_add_of_pos_right (1 / 2 : ℝ) hδ) one_half_lt_one)
  have h3 := h2.trans_le (min_le_left _ _)
  have h4 := h2.trans_le (min_le_right _ _)
  have := hd ⟨t, by linarith, h4.le⟩ (by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> dsimp only <;> linarith)
  rw [h.1 ⟨1 / 2, _⟩ le_rfl, h.2 ⟨t, _⟩ h1, Real.dist_eq] at this
  dsimp only at this
  linarith [(abs_lt.1 this).2]

/-- The first and the last formula, in any space: at the time of the change both parts say
`u(1) = v(0)`. -/
theorem first_and_fourth {X : Type*} [TopologicalSpace X] {u v : I → X} (hu : Continuous u)
    (hv : Continuous v) (h : u 1 = v 0) :
    (∃ w, First u v w ∧ Continuous w ∧ w 0 = u 0 ∧ w 1 = v 1) ∧
      ∃ w, Fourth u v w ∧ Continuous w ∧ w 0 = u 0 ∧ w 1 = v 1 := by
  constructor
  · obtain ⟨w, hw⟩ := Claim4.exists_joined (c := 1 / 2) (by norm_num) h
    exact ⟨w, (Claim4.joined_half u v w).1 hw, Claim4.walk_joined (by norm_num) (by norm_num)
      ⟨hu, rfl, rfl⟩ ⟨hv, h.symm, rfl⟩ hw⟩
  · obtain ⟨w, hw⟩ := Claim4.exists_joined (c := 1 / 3) (by norm_num) h
    exact ⟨w, ⟨fun t s ht hs => hw.1 t s ht (by rw [hs]; ring),
      fun t s ht hs => hw.2 t s ht (by rw [hs]; ring)⟩, Claim4.walk_joined (by norm_num)
      (by norm_num) ⟨hu, rfl, rfl⟩ ⟨hv, h.symm, rfl⟩ hw⟩

/-- Drill `dev.top.built.patching.cut-and-join/joined-walk`. The first and the last formula give a
continuous map from `u(0)` to `v(1)` for all `u` and `v` in every space, of any universe; the second and
the third do not. For the second formula and the walks `t` and `1 + t` in the line, the first part has only
come to `1/2` at the time `1/2`, and the map jumps. The map of the third formula always begins at `v(0)`
and ends at `u(1) = v(0)`; for the same two walks it begins at `1` and not at `0`, and ends at `1` and not
at `2`. -/
theorem joined_walk :
    (Works First ∧ ¬ Works Second ∧ ¬ Works Third ∧ Works Fourth) ∧
    (∀ (X : Type*) [TopologicalSpace X] (u v : I → X), Continuous u → Continuous v → u 1 = v 0 →
      (∃ w, First u v w ∧ Continuous w ∧ w 0 = u 0 ∧ w 1 = v 1) ∧
      (∃ w, Fourth u v w ∧ Continuous w ∧ w 0 = u 0 ∧ w 1 = v 1)) ∧
    (∀ (X : Type*) (u v w : I → X), Second u v w → w ⟨1 / 2, by norm_num, by norm_num⟩ =
      u ⟨1 / 2, by norm_num, by norm_num⟩) ∧
    (∀ (X : Type*) (u v w : I → X), Third u v w → w 0 = v 0 ∧ w 1 = u 1) ∧
    (∀ w : I → ℝ, Second (fun t => (t : ℝ)) (fun t => 1 + (t : ℝ)) w → ¬ Continuous w) ∧
    (∀ w : I → ℝ, Third (fun t => (t : ℝ)) (fun t => 1 + (t : ℝ)) w → w 0 = 1 ∧ w 1 = 1) := by
  have cu : Continuous fun t : I => (t : ℝ) := continuous_subtypeVal
  have cv : Continuous fun t : I => 1 + (t : ℝ) := by fun_prop
  have huv : ((1 : I) : ℝ) = 1 + ((0 : I) : ℝ) := by simp
  have third (w : I → ℝ) (h : Third (fun t => (t : ℝ)) (fun t => 1 + (t : ℝ)) w) :
      w 0 = 1 ∧ w 1 = 1 := by simpa using third_ends h
  refine ⟨⟨fun X _ u v hu hv h => (first_and_fourth hu hv h).1, fun h => ?_, fun h => ?_,
    fun X _ u v hu hv h => (first_and_fourth hu hv h).2⟩,
    fun X _ u v => first_and_fourth, fun X u v w h => h.1 _ le_rfl,
    fun X u v w => third_ends, fun w => second_jumps, third⟩
  · obtain ⟨w, hw, hc, -⟩ := h ℝ _ _ cu cv huv
    exact second_jumps hw hc
  · obtain ⟨w, hw, -, h0, -⟩ := h ℝ _ _ cu cv huv
    rw [(third w hw).1] at h0
    simp at h0

end Arche.Drills.Items.CutAndJoin
