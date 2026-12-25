import Arche.Developments.OrbitsApart.Claim2
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.OrbitsApart.Claim3

/-!
Certificate for the claim `m3` of `dev.top.built.orbit-space.when-orbits-stay-apart`, stated in the
section "Pairs without an order", its pause and the sentence on `|x - y|` and `x² + y²` in the
section "What a bad space still says".
-/

open Arche.Lessons.First.W4Topology.OrbitSpaces
open Arche.Developments.OrbitsApart.Claim2

/-- The exchange `(x, y) ↦ (y, x)` of the plane. -/
def exchange : Equiv.Perm (ℝ × ℝ) := Equiv.prodComm ℝ ℝ

/-- The space of the pairs without an order: the orbits of the group with the elements 1 and
`exchange`, with the quotient topology. -/
abbrev Pairs : Type := Orbits (Two exchange) (ℝ × ℝ)

/-- The orbit `{x, y}` of `(x, y)`. -/
def pair (x y : ℝ) : Pairs := q (Two exchange) (x, y)

/-- The half plane of all `(x, y)` with `x ≤ y`. -/
abbrev Half : Type := {p : ℝ × ℝ // p.1 ≤ p.2}

/-- The region of all `(s, p)` with `s² ≥ 4p`. -/
abbrev Region : Type := {p : ℝ × ℝ // 4 * p.2 ≤ p.1 ^ 2}

theorem region (x y : ℝ) : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]

/-- The point `(x + y, xy)` of the region. -/
def sumProd (p : ℝ × ℝ) : Region := ⟨(p.1 + p.2, p.1 * p.2), region p.1 p.2⟩

/-- The point (the smaller one, the larger one) of the half plane. -/
def fold (p : ℝ × ℝ) : Half := ⟨(min p.1 p.2, max p.1 p.2), min_le_max⟩

/-- The two roots of `t² - st + p`, the smaller one first. -/
noncomputable def roots (p : Region) : ℝ × ℝ :=
  ((p.1.1 - √(p.1.1 ^ 2 - 4 * p.1.2)) / 2, (p.1.1 + √(p.1.1 ^ 2 - 4 * p.1.2)) / 2)

theorem continuous_sumProd : Continuous sumProd := by unfold sumProd; fun_prop

theorem continuous_fold : Continuous fold := by unfold fold; fun_prop

theorem continuous_roots : Continuous roots := by unfold roots; fun_prop

theorem sumProd_roots (p : Region) : sumProd (roots p) = p := by
  have h := Real.sq_sqrt (show 0 ≤ p.1.1 ^ 2 - 4 * p.1.2 by linarith [p.2])
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change (p.1.1 - _) / 2 + (p.1.1 + _) / 2 = p.1.1
    ring
  · change (p.1.1 - _) / 2 * ((p.1.1 + _) / 2) = p.1.2
    linear_combination -h / 4

theorem pair_iff (p r : ℝ × ℝ) :
    q (Two exchange) p = q (Two exchange) r ↔ r = p ∨ r = (p.2, p.1) :=
  two_iff (fun _ => rfl) p r

/-- Sum and product determine the pair, for a polynomial determines its roots. -/
theorem sumProd_iff (p r : ℝ × ℝ) :
    q (Two exchange) p = q (Two exchange) r ↔ sumProd p = sumProd r := by
  rw [pair_iff]
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := r
  simp only [sumProd, Subtype.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, mul_comm _ _⟩
  · rintro ⟨h1, h2⟩
    have : (u - x) * (u - y) = 0 := by linear_combination u * (-h1) + h2
    rcases mul_eq_zero.1 this with h | h
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩

theorem fold_iff (p r : ℝ × ℝ) :
    q (Two exchange) p = q (Two exchange) r ↔ fold p = fold r := by
  constructor
  · rw [pair_iff]
    rintro (rfl | rfl)
    · rfl
    · exact Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _))
  · intro h
    rw [sumProd_iff]
    have h1 : min p.1 p.2 = min r.1 r.2 := congrArg (fun z : Half => z.1.1) h
    have h2 : max p.1 p.2 = max r.1 r.2 := congrArg (fun z : Half => z.1.2) h
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change p.1 + p.2 = r.1 + r.2
      rw [← min_add_max p.1, ← min_add_max r.1, h1, h2]
    · change p.1 * p.2 = r.1 * r.2
      rw [← min_mul_max p.1, ← min_mul_max r.1, h1, h2]

theorem isQuotientMap_sumProd : IsQuotientMap sumProd :=
  .of_comp continuous_roots continuous_sumProd
    ((funext sumProd_roots : sumProd ∘ roots = id) ▸ IsQuotientMap.id)

theorem isQuotientMap_fold : IsQuotientMap fold :=
  .of_comp continuous_subtypeVal continuous_fold
    ((funext fun p => Subtype.ext (Prod.ext (min_eq_left p.2) (max_eq_right p.2)) :
      fold ∘ Subtype.val = id) ▸ IsQuotientMap.id)

/-- The claim `m3`. -/
theorem certificate :
    -- the group has two elements, and the orbit of `(x, y)` consists of `(x, y)` and `(y, x)`
    Nat.card (Two exchange) = 2 ∧
    (∀ x y u v : ℝ, pair x y = pair u v ↔ (u, v) = (x, y) ∨ (u, v) = (y, x)) ∧
    -- the space of orbits is homeomorphic to the half plane by `{x, y} ↦ (min, max)`
    (∃ e : Pairs ≃ₜ Half, ∀ x y, (e (pair x y)).1 = (min x y, max x y)) ∧
    -- and to the region `s² ≥ 4p` by `{x, y} ↦ (x + y, xy)`
    (∃ e : Pairs ≃ₜ Region, ∀ x y, (e (pair x y)).1 = (x + y, x * y)) ∧
    -- which pairs of numbers are a sum and a product
    (∀ s p : ℝ, (∃ x y : ℝ, x + y = s ∧ x * y = p) ↔ 4 * p ≤ s ^ 2) ∧
    -- the polynomial, its discriminant and its roots
    (∀ t x y : ℝ, (t - x) * (t - y) = t ^ 2 - (x + y) * t + x * y) ∧
    (∀ x y : ℝ, (x + y) ^ 2 - 4 * (x * y) = (x - y) ^ 2) ∧
    (∀ s p t : ℝ, 4 * p ≤ s ^ 2 → (t ^ 2 - s * t + p = 0 ↔
      t = (s - √(s ^ 2 - 4 * p)) / 2 ∨ t = (s + √(s ^ 2 - 4 * p)) / 2)) ∧
    -- the smaller and the larger root are continuous functions on the region
    Continuous (fun p : Region => (p.1.1 - √(p.1.1 ^ 2 - 4 * p.1.2)) / 2) ∧
    Continuous (fun p : Region => (p.1.1 + √(p.1.1 ^ 2 - 4 * p.1.2)) / 2) ∧
    -- the two examples
    (∀ x y : ℝ, |x - y| = √((x + y) ^ 2 - 4 * (x * y))) ∧
    ∀ x y : ℝ, x ^ 2 + y ^ 2 = (x + y) ^ 2 - 2 * (x * y) := by
  refine ⟨?_, fun x y u v => pair_iff _ _, ?_, ?_, fun s p => ⟨?_, fun h => ?_⟩,
    fun t x y => by ring, fun x y => by ring, fun s p t h => ?_, by fun_prop, by fun_prop,
    fun x y => ?_, fun x y => by ring⟩
  · rw [Nat.card_zpowers]
    refine orderOf_eq_prime (Equiv.ext fun x => rfl) fun h => ?_
    have := congrArg (fun s : Equiv.Perm (ℝ × ℝ) => (s (0, 1)).1) h
    exact one_ne_zero this
  · obtain ⟨e, he⟩ := exists_homeomorph (Two exchange) isQuotientMap_fold fold_iff
    exact ⟨e, fun x y => congrArg Subtype.val (he (x, y))⟩
  · obtain ⟨e, he⟩ := exists_homeomorph (Two exchange) isQuotientMap_sumProd sumProd_iff
    exact ⟨e, fun x y => congrArg Subtype.val (he (x, y))⟩
  · rintro ⟨x, y, rfl, rfl⟩
    exact region x y
  · have := congrArg Subtype.val (sumProd_roots ⟨(s, p), h⟩)
    exact ⟨_, _, congrArg Prod.fst this, congrArg Prod.snd this⟩
  · have hr := Real.sq_sqrt (show 0 ≤ s ^ 2 - 4 * p by linarith)
    generalize √(s ^ 2 - 4 * p) = d at hr
    have : t ^ 2 - s * t + p = (t - (s - d) / 2) * (t - (s + d) / 2) := by
      linear_combination hr / 4
    rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · rw [show (x + y) ^ 2 - 4 * (x * y) = (x - y) ^ 2 by ring, Real.sqrt_sq_eq_abs]

end Arche.Developments.OrbitsApart.Claim3
