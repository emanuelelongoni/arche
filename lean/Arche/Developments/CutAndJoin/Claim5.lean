import Arche.Developments.CutAndJoin.Claim1
import Arche.Developments.CutAndJoin.Claim4

set_option autoImplicit false

namespace Arche.Developments.CutAndJoin.Claim5

/-!
Certificate for the claim `m5` of `dev.top.built.patching.cut-and-join`: the three problems.

The classes are the elements of the quotient of a space by the relation `walks` ("one can walk from
`q` to `r`", see `Claim4`). The plane is `ℝ × ℝ`.
-/

open Set Topology
open SameSpace.Claim3 (IsWalk walk_value)
open Claim1 (rationals sqrt_not_rational)
open Claim4 (Reach walks meets_two unit_intervals)

/-! ### Infinitely many closed pieces, few at a time -/

theorem meets_card (x : ℝ) :
    {n : ℤ | (Ioo (x - 1 / 2) (x + 1 / 2) ∩ Icc (n : ℝ) (n + 1)).Nonempty}.encard ≤ 2 := by
  obtain ⟨m, hm⟩ := meets_two x
  exact (encard_le_encard hm).trans (encard_insert_le _ _ |>.trans (by rw [encard_singleton]; norm_num))

/-! ### Can a function be continued? -/

theorem continuous_step {f : rationals → ℝ} (h0 : ∀ x : rationals, (x : ℝ) < √2 → f x = 0)
    (h1 : ∀ x : rationals, √2 < (x : ℝ) → f x = 1) : Continuous f := by
  refine Arche.Lessons.First.W4Topology.Patching.continuous_of_open
    (A := fun b : Bool => cond b {x : rationals | (x : ℝ) < √2} {x | √2 < (x : ℝ)}) ?_ ?_ ?_
  · rw [← union_eq_iUnion]
    exact eq_univ_of_forall fun x =>
      lt_or_gt_of_ne fun h : (x : ℝ) = √2 => sqrt_not_rational (h ▸ x.2)
  · rintro (_ | _)
    · exact isOpen_lt continuous_const continuous_subtypeVal
    · exact isOpen_lt continuous_subtypeVal continuous_const
  · rintro (_ | _)
    · exact continuous_const.congr fun x => (h1 x x.2).symm
    · exact continuous_const.congr fun x => (h0 x x.2).symm

theorem not_continued {f : rationals → ℝ} (h0 : ∀ x : rationals, (x : ℝ) < √2 → f x = 0)
    (h1 : ∀ x : rationals, √2 < (x : ℝ) → f x = 1) {g : ℝ → ℝ} (hg : Continuous g) :
    ¬ ∀ x : rationals, g x = f x := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hg √2 (1 / 2) (by norm_num)
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_self √2 hδ)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (lt_add_of_pos_right √2 hδ)
  have ea := hd a (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have eb := hd b (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [h ⟨a, a, rfl⟩, h0 _ ha', Real.dist_eq] at ea
  rw [h ⟨b, b, rfl⟩, h1 _ hb, Real.dist_eq] at eb
  linarith [(abs_lt.1 ea).1, (abs_lt.1 eb).2]

theorem continued_once {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (e : ∀ x ∈ rationals, g x = h x) : g = h :=
  Rat.denseRange_cast.equalizer hg hh (funext fun q => e q ⟨q, rfl⟩)

/-! ### How many classes? -/

section straight
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- If the segment from `q` to `r` lies in the part, one can walk straight. -/
theorem straight {S : Set E} (q r : S) (h : segment ℝ (q : E) r ⊆ S) : Reach q r := by
  refine ⟨fun t => ⟨(1 - (t : ℝ)) • (q : E) + (t : ℝ) • (r : E),
    h ⟨1 - t, t, sub_nonneg.2 t.2.2, t.2.1, sub_add_cancel _ _, rfl⟩⟩, ?_, ?_, ?_⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)

/-- Take away the points where a linear function has the value `c`. One can walk from `q` to `r` if and
only if they lie on the same side. -/
theorem same_side (g : E →L[ℝ] ℝ) (c : ℝ) (q r : {x | g x ≠ c}) :
    Reach q r ↔ (c < g q ↔ c < g r) := by
  have hg : Continuous fun x : {x | g x ≠ c} => g x := g.continuous.comp continuous_subtypeVal
  have low (x : {x | g x ≠ c}) (h : ¬ c < g x) : g x < c := lt_of_le_of_ne (not_lt.1 h) x.2
  have no {q r : {x | g x ≠ c}} (hq : g q < c) (hr : c < g r) : ¬ Reach q r := by
    rintro ⟨w, hw⟩
    obtain ⟨t, ht⟩ := walk_value hg hq.le hr.le hw
    exact (w t).2 ht
  constructor
  · intro h
    by_contra hn
    rw [not_iff] at hn
    by_cases hr : c < g r
    · exact no (low q fun hq => (hn.2 hr) hq) hr h
    · exact no (low r hr) (not_not.1 fun hq => hr (hn.1 hq)) (Claim4.reach_symm h)
  · intro h
    refine straight q r ?_
    by_cases hr : c < g r
    · exact ((convex_Ioi c).linear_preimage g.toLinearMap).segment_subset (h.2 hr) hr |>.trans
        fun x hx => ne_of_gt hx
    · exact ((convex_Iio c).linear_preimage g.toLinearMap).segment_subset
        (low q fun hq => hr (h.1 hq)) (low r hr) |>.trans fun x hx => ne_of_lt hx

end straight

/-- In a part of the line one can walk from `q` to `r` if and only if no number between them is
missing. -/
theorem reach_line {A : Set ℝ} (q r : A) : Reach q r ↔ uIcc (q : ℝ) r ⊆ A := by
  have one {q r : A} (h : Reach q r) : Icc (q : ℝ) r ⊆ A := by
    rintro c ⟨h1, h2⟩
    obtain ⟨w, hw⟩ := h
    obtain ⟨t, rfl⟩ := walk_value continuous_subtypeVal h1 h2 hw
    exact (w t).2
  constructor
  · intro h
    rcases le_total (q : ℝ) r with k | k
    · rw [uIcc_of_le k]; exact one h
    · rw [uIcc_of_ge k]; exact one (Claim4.reach_symm h)
  · intro h
    exact straight q r (by rwa [segment_eq_uIcc])

/-- If between any two different points of a part of the line a number is missing, each point is a
class of its own. -/
theorem alone {A : Set ℝ} (hA : ∀ q ∈ A, ∀ r ∈ A, q < r → ∃ c, q < c ∧ c < r ∧ c ∉ A) (q r : A) :
    Reach q r ↔ q = r := by
  refine ⟨fun h => ?_, fun h => h ▸ Claim4.reach_refl q⟩
  rw [reach_line] at h
  rcases lt_trichotomy (q : ℝ) r with k | k | k
  · obtain ⟨c, h1, h2, h3⟩ := hA q q.2 r r.2 k
    exact absurd (h (Icc_subset_uIcc ⟨h1.le, h2.le⟩)) h3
  · exact Subtype.ext k
  · obtain ⟨c, h1, h2, h3⟩ := hA r r.2 q q.2 k
    exact absurd (h (Icc_subset_uIcc' ⟨h1.le, h2.le⟩)) h3

theorem alone_integers (q r : (range ((↑) : ℤ → ℝ) : Set ℝ)) : Reach q r ↔ q = r := by
  refine alone ?_ q r
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ h
  have h' : m + 1 ≤ n := by exact_mod_cast h
  have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h'
  refine ⟨m + 1 / 2, by linarith, by linarith, ?_⟩
  rintro ⟨k, hk⟩
  have h1 : (m : ℝ) < k := by linarith
  have h2 : (k : ℝ) < m + 1 := by linarith
  have h1 : m < k := by exact_mod_cast h1
  have h2 : k < m + 1 := by exact_mod_cast h2
  omega

theorem alone_rationals (q r : rationals) : Reach q r ↔ q = r := by
  refine alone (fun a _ b _ h => ?_) q r
  obtain ⟨c, hc, h1, h2⟩ := exists_irrational_btwn h
  exact ⟨c, h1, h2, hc⟩

/-- The origin does not lie on a segment between two points at a right angle. -/
theorem origin_beside {q s : ℝ × ℝ} (hq : q ≠ 0) (hs : s ≠ 0) (h : q.1 * s.1 + q.2 * s.2 = 0) :
    (0 : ℝ × ℝ) ∉ segment ℝ q s := by
  rintro ⟨a, b, ha, hb, hab, e⟩
  have e1 : a * q.1 + b * s.1 = 0 := congrArg Prod.fst e
  have e2 : a * q.2 + b * s.2 = 0 := congrArg Prod.snd e
  have pos {x : ℝ × ℝ} (hx : x ≠ 0) : x.1 ^ 2 + x.2 ^ 2 ≠ 0 := by
    intro h0
    exact hx (Prod.ext (by simp only [Prod.fst_zero]; nlinarith [sq_nonneg x.1, sq_nonneg x.2])
      (by simp only [Prod.snd_zero]; nlinarith [sq_nonneg x.1, sq_nonneg x.2]))
  have a0 : a * (q.1 ^ 2 + q.2 ^ 2) = 0 := by linear_combination q.1 * e1 + q.2 * e2 - b * h
  have b0 : b * (s.1 ^ 2 + s.2 ^ 2) = 0 := by linear_combination s.1 * e1 + s.2 * e2 - a * h
  have a0 := (mul_eq_zero.1 a0).resolve_right (pos hq)
  have b0 := (mul_eq_zero.1 b0).resolve_right (pos hs)
  linarith

/-- In the plane without the origin one can walk from every point to every other, by a point beside
the line through the two points if the origin lies between them. -/
theorem reach_plane (q r : {x : ℝ × ℝ | x ≠ 0}) : Reach q r := by
  have go {q r : {x : ℝ × ℝ | x ≠ 0}} (h : (0 : ℝ × ℝ) ∉ segment ℝ (q : ℝ × ℝ) r) : Reach q r :=
    straight q r fun x hx => by rintro rfl; exact h hx
  by_cases h : (0 : ℝ × ℝ) ∈ segment ℝ (q : ℝ × ℝ) r
  · have hq : (q : ℝ × ℝ) ≠ 0 := q.2
    have hr : (r : ℝ × ℝ) ≠ 0 := r.2
    have hs : (-(q : ℝ × ℝ).2, (q : ℝ × ℝ).1) ≠ (0 : ℝ × ℝ) := fun e =>
      hq (Prod.ext (congrArg Prod.snd e) (neg_eq_zero.1 (congrArg Prod.fst e)))
    obtain ⟨a, b, ha, hb, hab, e⟩ := h
    have e1 : a * (q : ℝ × ℝ).1 + b * (r : ℝ × ℝ).1 = 0 := congrArg Prod.fst e
    have e2 : a * (q : ℝ × ℝ).2 + b * (r : ℝ × ℝ).2 = 0 := congrArg Prod.snd e
    have b0 : b ≠ 0 := by
      rintro rfl
      obtain rfl : a = 1 := by linarith
      exact hq (by simpa using e)
    have hrs : (r : ℝ × ℝ).1 * -(q : ℝ × ℝ).2 + (r : ℝ × ℝ).2 * (q : ℝ × ℝ).1 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left b0
      linear_combination -(q : ℝ × ℝ).2 * e1 + (q : ℝ × ℝ).1 * e2
    exact Claim4.reach_trans (r := ⟨_, hs⟩) (go (origin_beside hq hs (by ring)))
      (Claim4.reach_symm (go (origin_beside hr hs hrs)))
  · exact go h

section count
variable {X : Type*} [TopologicalSpace X]

theorem card_one [Nonempty X] (h : ∀ q r : X, Reach q r) : Nat.card (Quotient (walks X)) = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ x⟩⟩
  induction a, b using Quotient.inductionOn₂ with | _ a b => exact Quotient.sound (h a b)

/-- Two sides, neither of them empty, give two classes. -/
theorem card_two {P : X → Prop} (h : ∀ q r : X, Reach q r ↔ (P q ↔ P r)) {a b : X} (ha : P a)
    (hb : ¬ P b) : Nat.card (Quotient (walks X)) = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨Quotient.mk _ a, Quotient.mk _ b, fun e => ?_,
    eq_univ_of_forall fun x => ?_⟩
  · exact hb (((h a b).1 (Quotient.exact e)).1 ha)
  · induction x using Quotient.inductionOn with | _ x =>
    by_cases hx : P x
    · exact Or.inl (Quotient.sound ((h x a).2 (iff_of_true hx ha)))
    · exact Or.inr (Quotient.sound ((h x b).2 (iff_of_false hx hb)))

/-- If each point is a class of its own, there are as many classes as points. -/
theorem infinite_classes [Infinite X] (h : ∀ q r : X, Reach q r ↔ q = r) :
    Infinite (Quotient (walks X)) :=
  Infinite.of_injective (Quotient.mk (walks X)) fun q r e => (h q r).1 (Quotient.exact e)

end count

instance : Infinite (range ((↑) : ℤ → ℝ) : Set ℝ) :=
  (infinite_range_of_injective Int.cast_injective).to_subtype

instance : Infinite rationals := (infinite_range_of_injective Rat.cast_injective).to_subtype

/-- The function `ax + by` on the plane. -/
noncomputable def form (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem form_apply (a b : ℝ) (x : ℝ × ℝ) : form a b x = a * x.1 + b * x.2 := by simp [form]

/-- The plane without the line `ax + by = c`. -/
theorem without_line {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (∀ q r : {x : ℝ × ℝ | a * x.1 + b * x.2 ≠ c}, Reach q r ↔
      (c < a * (q : ℝ × ℝ).1 + b * (q : ℝ × ℝ).2 ↔ c < a * (r : ℝ × ℝ).1 + b * (r : ℝ × ℝ).2)) ∧
    Nat.card (Quotient (walks {x : ℝ × ℝ | a * x.1 + b * x.2 ≠ c})) = 2 := by
  have h := same_side (form a b) c
  simp only [form_apply] at h
  have hn : a ^ 2 + b ^ 2 ≠ 0 := by
    rcases hab with k | k <;> positivity
  have val (d : ℝ) : a * (d * a / (a ^ 2 + b ^ 2)) + b * (d * b / (a ^ 2 + b ^ 2)) = d := by
    field_simp
  refine ⟨h, card_two h (a := ⟨((c + 1) * a / (a ^ 2 + b ^ 2), (c + 1) * b / (a ^ 2 + b ^ 2)), ?_⟩)
    (b := ⟨((c - 1) * a / (a ^ 2 + b ^ 2), (c - 1) * b / (a ^ 2 + b ^ 2)), ?_⟩) ?_ ?_⟩
  all_goals simp only [mem_ofPred_eq, val]; linarith

/-- The claim `m5`. -/
theorem certificate :
    -- (1) closed parts, only finitely many of them near each point
    (∀ (X Y ι : Type*) [TopologicalSpace X] [TopologicalSpace Y] (A : ι → Set X) (f : X → Y),
      ⋃ j, A j = univ → (∀ j, IsClosed (A j)) →
      (∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (A '' {j | (U ∩ A j).Nonempty}).Finite) →
      (∀ j, Continuous ((A j).domRestrict f)) → Continuous f) ∧
    (∀ x : ℝ, {n : ℤ | (Ioo (x - 1 / 2) (x + 1 / 2) ∩ Icc (n : ℝ) (n + 1)).Nonempty}.encard ≤ 2) ∧
    -- the cut into single points is not of this kind, and `(-∞, 0)` is not closed
    ((∀ U : Set ℝ, IsOpen U → U.Nonempty → U.Infinite) ∧ ¬ IsClosed (Iio (0 : ℝ))) ∧
    -- (2) `0` below `√2` and `1` above
    (√2 ∉ rationals ∧
      ∀ f : rationals → ℝ, (∀ x : rationals, (x : ℝ) < √2 → f x = 0) →
        (∀ x : rationals, √2 < (x : ℝ) → f x = 1) →
        Continuous f ∧ ¬ ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x : rationals, g x = f x) ∧
    (∀ g h : ℝ → ℝ, Continuous g → Continuous h → (∀ x ∈ rationals, g x = h x) → g = h) ∧
    -- (3) walks in a part of the line
    (∀ (A : Set ℝ) (q r : A), Reach q r ↔ uIcc (q : ℝ) r ⊆ A) ∧
    -- the line without `0`: the positive and the negative numbers
    ((∀ q r : {x : ℝ | x ≠ 0}, Reach q r ↔ (0 < (q : ℝ) ↔ 0 < (r : ℝ))) ∧
      Nat.card (Quotient (walks {x : ℝ | x ≠ 0})) = 2) ∧
    -- the integers and the rational numbers
    ((∀ q r : (range ((↑) : ℤ → ℝ) : Set ℝ), Reach q r ↔ q = r) ∧
      Infinite (Quotient (walks (range ((↑) : ℤ → ℝ) : Set ℝ)))) ∧
    ((∀ q r : rationals, Reach q r ↔ q = r) ∧ Infinite (Quotient (walks rationals))) ∧
    -- the plane without the origin
    ((∀ q r : {x : ℝ × ℝ | x ≠ 0}, Reach q r) ∧
      Nat.card (Quotient (walks {x : ℝ × ℝ | x ≠ 0})) = 1) ∧
    -- the plane without the first axis, and without any line `ax + by = c`
    ((∀ q r : {x : ℝ × ℝ | x.2 ≠ 0}, Reach q r ↔ (0 < (q : ℝ × ℝ).2 ↔ 0 < (r : ℝ × ℝ).2)) ∧
      Nat.card (Quotient (walks {x : ℝ × ℝ | x.2 ≠ 0})) = 2) ∧
    (∀ a b c : ℝ, a ≠ 0 ∨ b ≠ 0 →
      Nat.card (Quotient (walks {x : ℝ × ℝ | a * x.1 + b * x.2 ≠ c})) = 2) := by
  have line : ∀ q r : {x : ℝ | x ≠ 0}, Reach q r ↔ (0 < (q : ℝ) ↔ 0 < (r : ℝ)) :=
    same_side (ContinuousLinearMap.id ℝ ℝ) 0
  have axis : ∀ q r : {x : ℝ × ℝ | x.2 ≠ 0},
      Reach q r ↔ (0 < (q : ℝ × ℝ).2 ↔ 0 < (r : ℝ × ℝ).2) :=
    same_side (ContinuousLinearMap.snd ℝ ℝ ℝ) 0
  refine ⟨fun X Y ι _ _ A f hA hc hU hf => Claim3.few_at_a_time hA hc hU hf, meets_card,
    ⟨fun U hU ⟨x, hx⟩ => infinite_of_mem_nhds x (hU.mem_nhds hx), Claim3.not_isClosed_Iio⟩,
    ⟨sqrt_not_rational, fun f h0 h1 => ⟨continuous_step h0 h1,
      fun ⟨g, hg, h⟩ => not_continued h0 h1 hg h⟩⟩,
    fun g h hg hh => continued_once hg hh, fun A => reach_line,
    ⟨line, card_two line (a := ⟨1, one_ne_zero⟩) (b := ⟨-1, by simp⟩) ?_ ?_⟩,
    ⟨alone_integers, infinite_classes alone_integers⟩,
    ⟨alone_rationals, infinite_classes alone_rationals⟩, ⟨reach_plane, ?_⟩,
    ⟨axis, card_two axis (a := ⟨(0, 1), one_ne_zero⟩) (b := ⟨(0, -1), by simp⟩) ?_ ?_⟩,
    fun a b c hab => (without_line hab).2⟩
  · exact one_pos
  · change ¬ (0 : ℝ) < -1
    norm_num
  · have : Nonempty {x : ℝ × ℝ | x ≠ 0} := ⟨⟨(1, 0), by simp⟩⟩
    exact card_one reach_plane
  · exact one_pos
  · change ¬ (0 : ℝ) < -1
    norm_num

end Arche.Developments.CutAndJoin.Claim5
