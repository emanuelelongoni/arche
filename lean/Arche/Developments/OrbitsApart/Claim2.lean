import Arche.Lessons.First.W4Topology.OrbitSpaces
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Algebra.Group.Action.End

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.OrbitsApart.Claim2

/-!
Certificate for the claim `m2` of `dev.top.built.orbit-space.when-orbits-stay-apart`, stated in the
section "Orbits" and its pause. `OrbitSpaces.Orbits G X` is the set of orbits with the quotient
topology and `OrbitSpaces.q G` sends each point to its orbit.

The file also holds what the other certificates of this reading share: the shifts of the line by the
elements of a group of numbers, the group of two elements that a map generates which is its own
inverse, and a test for the shape of a space of orbits.
-/

open Arche.Lessons.First.W4Topology.OrbitSpaces

/-! ### Shared by the other certificates -/

section Shape

variable (G : Type*) {X Z : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  [TopologicalSpace Z]

/-- If a quotient map takes the same value exactly at the points of one orbit, its target is the
space of orbits. -/
theorem exists_homeomorph {f : X → Z} (hf : IsQuotientMap f)
    (h : ∀ x y, q G x = q G y ↔ f x = f y) :
    ∃ e : Orbits G X ≃ₜ Z, ∀ x, e (q G x) = f x := by
  let k : Orbits G X → Z := Quotient.lift f fun x y hxy => (h x y).1 (Quotient.sound hxy)
  have hk : ∀ x, k (q G x) = f x := fun _ => rfl
  have hq : IsQuotientMap (q G : X → Orbits G X) := isQuotientMap_quotient_mk'
  have ks : Function.Surjective k := fun z =>
    let ⟨x, hx⟩ := hf.surjective z
    ⟨q G x, hx⟩
  have ko : ∀ s : Set Z, IsOpen (k ⁻¹' s) ↔ IsOpen s := fun s => by
    rw [← hf.isOpen_preimage, ← hq.isOpen_preimage]
    rfl
  have ki : Function.Injective k := by
    intro a b hab
    obtain ⟨x, rfl⟩ := hq.surjective a
    obtain ⟨y, rfl⟩ := hq.surjective b
    exact (h x y).2 hab
  exact ⟨(Equiv.ofBijective k ⟨ki, ks⟩).toHomeomorph ko, hk⟩

/-- A continuous function that the group does not change is a continuous function on the space of
orbits. -/
theorem exists_descent {f : X → Z} (hf : Continuous f) (h : ∀ (g : G) x, f (g • x) = f x) :
    ∃ k : Orbits G X → Z, Continuous k ∧ ∀ x, k (q G x) = f x := by
  have hc : ∀ x y, MulAction.orbitRel G X x y → f x = f y := by
    rintro _ y ⟨g, rfl⟩
    exact h g y
  exact ⟨Quotient.lift f hc, hf.quotient_lift hc, fun _ => rfl⟩

end Shape

/-- The group with the two elements 1 and `σ`, where `σ` is a map of `X` that is its own inverse. It
acts on `X`. -/
abbrev Two {X : Type*} (σ : Equiv.Perm X) : Type _ := Subgroup.zpowers σ

theorem two_cases {X : Type*} {σ : Equiv.Perm X} (h : ∀ x, σ (σ x) = x) (g : Two σ) :
    g.1 = 1 ∨ g.1 = σ := by
  have h2 : σ ^ 2 = 1 := Equiv.ext fun x => by simp [pow_two, h]
  obtain ⟨g, n, rfl⟩ := g
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact .inl (by simp [zpow_mul, h2])
  · exact .inr (by simp [zpow_add, zpow_mul, h2])

theorem two_finite {X : Type*} {σ : Equiv.Perm X} (h : ∀ x, σ (σ x) = x) : Finite (Two σ) := by
  have : (Set.range (Subtype.val : Two σ → Equiv.Perm X)).Finite :=
    (Set.toFinite {1, σ}).subset (by rintro _ ⟨g, rfl⟩; exact two_cases h g)
  exact (Set.finite_range_iff Subtype.val_injective).1 this

/-- The orbit of `x` consists of `x` and `σ x`. -/
theorem two_iff {X : Type*} [TopologicalSpace X] {σ : Equiv.Perm X} (h : ∀ x, σ (σ x) = x)
    (x y : X) : q (Two σ) x = q (Two σ) y ↔ y = x ∨ y = σ x := by
  rw [q_eq_iff]
  constructor
  · rintro ⟨g, hg : y = g.1 x⟩
    rcases two_cases h g with e | e
    · exact .inl (by rw [hg, e]; rfl)
    · exact .inr (by rw [hg, e])
  · rintro (rfl | rfl)
    · exact ⟨1, (one_smul _ _).symm⟩
    · exact ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩

theorem two_continuous {X : Type*} [TopologicalSpace X] {σ : Equiv.Perm X}
    (h : ∀ x, σ (σ x) = x) (hc : Continuous σ) (g : Two σ) : Continuous fun x : X => g • x := by
  rcases two_cases h g with e | e
  · exact (continuous_id : Continuous fun x : X => x).congr fun x => by
      change x = g.1 x
      rw [e]; rfl
  · exact hc.congr fun x => by
      change σ x = g.1 x
      rw [e]

/-- The group `H` of real numbers, written as a multiplication. It acts on the line by the shifts:
`h` moves `x` to `h + x`. -/
abbrev Shifts (H : AddSubgroup ℝ) : Type := Multiplicative H

theorem shifts_iff (H : AddSubgroup ℝ) (x y : ℝ) :
    q (Shifts H) x = q (Shifts H) y ↔ ∃ h ∈ H, y = x + h := by
  rw [q_eq_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, (Multiplicative.toAdd g).2, hg.trans (add_comm _ _)⟩
  · rintro ⟨h, hh, e⟩
    exact ⟨Multiplicative.ofAdd ⟨h, hh⟩, e.trans (add_comm _ _)⟩

theorem shifts_continuous (H : AddSubgroup ℝ) (g : Shifts H) : Continuous fun x : ℝ => g • x :=
  continuous_const.add continuous_id

/-! ### The claim -/

/-- In `[0, 1]` the ends 0 and 1 are glued, and nothing else. -/
def ends : Setoid (Icc (0 : ℝ) 1) where
  r s t := s = t ∨ (s.1 = 0 ∧ t.1 = 1) ∨ (s.1 = 1 ∧ t.1 = 0)
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := by
        rintro s t (h | h | h)
        exacts [.inl h.symm, .inr (.inr h.symm), .inr (.inl h.symm)]
      trans := by
        rintro s t u (rfl | h | h) (rfl | k | k)
        · exact .inl rfl
        · exact .inr (.inl k)
        · exact .inr (.inr k)
        · exact .inr (.inl h)
        · linarith [h.2, k.1]
        · exact .inl (Subtype.ext (h.1.trans k.2.symm))
        · exact .inr (.inr h)
        · exact .inl (Subtype.ext (h.1.trans k.2.symm))
        · linarith [h.2, k.1] }

/-- The points `t` of `[0, 1]` with `0 ≤ t < 1/2`. -/
def firstHalf : Set (Icc (0 : ℝ) 1) := {t | t.1 < 1 / 2}

theorem isOpen_firstHalf : IsOpen firstHalf :=
  isOpen_lt continuous_subtypeVal continuous_const

/-- The points in the classes of the first half are the first half and the point 1. -/
theorem classes_firstHalf :
    Quotient.mk ends ⁻¹' (Quotient.mk ends '' firstHalf) = {t | t.1 < 1 / 2 ∨ t.1 = 1} := by
  ext t
  constructor
  · rintro ⟨s, hs : s.1 < 1 / 2, h⟩
    rcases (Quotient.exact h : ends s t) with rfl | k | k
    · exact .inl hs
    · exact .inr k.2
    · linarith [k.1]
  · rintro (h | h)
    · exact ⟨t, h, rfl⟩
    · exact ⟨⟨0, by simp⟩, by norm_num [firstHalf], Quotient.sound (.inr (.inl ⟨rfl, h⟩))⟩

theorem not_isOpen_classes :
    ¬ IsOpen ({t | t.1 < 1 / 2 ∨ t.1 = 1} : Set (Icc (0 : ℝ) 1)) := by
  intro h
  obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.1 h ⟨1, by simp⟩ (.inr rfl)
  have h1 : 0 < min (e / 2) (1 / 4) := by positivity
  have h2 := min_le_left (e / 2) (1 / 4)
  have h3 := min_le_right (e / 2) (1 / 4)
  generalize min (e / 2) (1 / 4) = d at h1 h2 h3
  have : (⟨1 - d, by constructor <;> linarith⟩ : Icc (0 : ℝ) 1) ∈
      ({t | t.1 < 1 / 2 ∨ t.1 = 1} : Set (Icc (0 : ℝ) 1)) := hs (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    rw [abs_lt]
    constructor <;> linarith)
  rcases this with k | k
  · have : 1 - d < 1 / 2 := k
    linarith
  · have : 1 - d = 1 := k
    linarith

theorem not_isOpen_image : ¬ IsOpen (Quotient.mk ends '' firstHalf) := fun h =>
  not_isOpen_classes (classes_firstHalf ▸ h.preimage continuous_quotient_mk')

/-- The claim `m2`. -/
theorem certificate :
    (∀ (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X],
      (∀ g : G, Continuous fun x : X => g • x) →
      -- a set of orbits is open exactly if the points in these orbits form an open set
      (∀ V : Set (Orbits G X), IsOpen V ↔ IsOpen (q G ⁻¹' V)) ∧
      ∀ U : Set X, IsOpen U →
        -- the set `gU` is open, and it consists of the `x` with `g⁻¹x` in `U`
        (∀ g : G, IsOpen {y | ∃ u ∈ U, g • u = y} ∧ {y | ∃ u ∈ U, g • u = y} = {x | g⁻¹ • x ∈ U}) ∧
        -- the points in the orbits that meet `U` are the points of all `gU`
        q G ⁻¹' (q G '' U) = ⋃ g : G, {y | ∃ u ∈ U, g • u = y} ∧
        -- `q(U)` is open
        IsOpen (q G '' U)) ∧
    -- on `[0, 1]` with 0 and 1 glued: the `t` with `t < 1/2` form an open set
    IsOpen firstHalf ∧
    -- the points in the same classes are these `t` and 1, and they do not form an open set
    Quotient.mk ends ⁻¹' (Quotient.mk ends '' firstHalf) = {t | t.1 < 1 / 2 ∨ t.1 = 1} ∧
    ¬ IsOpen (Quotient.mk ends ⁻¹' (Quotient.mk ends '' firstHalf)) ∧
    -- so the set of their classes is not open, and the map to the glued space is not open
    ¬ IsOpen (Quotient.mk ends '' firstHalf) ∧ ¬ IsOpenMap (Quotient.mk ends) ∧
    -- this gluing does not come from a group that acts on `[0, 1]` by continuous maps
    ∀ (G : Type*) [Group G] [MulAction G (Icc (0 : ℝ) 1)],
      (∀ g : G, Continuous fun x : Icc (0 : ℝ) 1 => g • x) →
      MulAction.orbitRel G (Icc (0 : ℝ) 1) ≠ ends := by
  refine ⟨fun G X _ _ _ hc => ⟨isOpen_iff G, fun U hU =>
    ⟨fun g => ⟨isOpen_translate G hc g hU, ?_⟩, preimage_image G U, isOpen_image G hc hU⟩⟩,
    isOpen_firstHalf, classes_firstHalf, classes_firstHalf ▸ not_isOpen_classes, not_isOpen_image,
    fun h => not_isOpen_image (h _ isOpen_firstHalf), fun G _ _ hc h => ?_⟩
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa using hu
    · exact fun hy => ⟨g⁻¹ • y, hy, smul_inv_smul g y⟩
  · have key : ∀ r : Setoid (Icc (0 : ℝ) 1), r = ends →
        ¬ IsOpen (Quotient.mk r '' firstHalf) := by
      rintro _ rfl
      exact not_isOpen_image
    exact key _ h (isOpen_image G hc isOpen_firstHalf)

end Arche.Developments.OrbitsApart.Claim2
