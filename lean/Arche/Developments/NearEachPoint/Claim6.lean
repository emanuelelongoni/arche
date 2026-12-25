import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

namespace Arche.Developments.NearEachPoint.Claim6

open Polynomial

/-!
Certificate for the claim `m6` of `dev.top.sheaves.sheaf.near-each-point`, stated in the problem
"Is a polynomial seen from near by?".
-/

/-- `f` is polynomial on `U`: one polynomial gives all its values on `U`. -/
def IsPoly (U : Set ℝ) (f : U → ℝ) : Prop := ∃ p : ℝ[X], ∀ x : U, f x = p.eval x.1

/-- `f` is polynomial near each point of `U`. -/
def NearPoly (U : Set ℝ) (f : U → ℝ) : Prop :=
  ∀ a ∈ U, ∃ (V : Set ℝ) (_ : IsOpen V) (_ : a ∈ V) (h : V ⊆ U), IsPoly V fun x => f ⟨x.1, h x.2⟩

/-- Two polynomials that agree on a nonempty open set of the line are equal. -/
theorem eq_of_open {V : Set ℝ} (hV : IsOpen V) (hne : V.Nonempty) {p q : ℝ[X]}
    (h : ∀ x ∈ V, p.eval x = q.eval x) : p = q := by
  obtain ⟨a, ha⟩ := hne
  exact Polynomial.eq_of_infinite_eval_eq p q
    ((infinite_of_mem_nhds a (hV.mem_nhds ha)).mono h)

/-- A function on the whole line that is polynomial near each point is a polynomial function. -/
theorem isPoly_of_near (f : ℝ → ℝ)
    (h : ∀ a, ∃ V : Set ℝ, IsOpen V ∧ a ∈ V ∧ ∃ p : ℝ[X], ∀ x ∈ V, f x = p.eval x) :
    ∃ p : ℝ[X], ∀ x, f x = p.eval x := by
  choose V ho ha p hp using h
  have hc : IsLocallyConstant p := (IsLocallyConstant.iff_exists_open p).2 fun a =>
    ⟨V a, ho a, ha a, fun b hb => eq_of_open ((ho b).inter (ho a)) ⟨b, ha b, hb⟩
      fun x hx => (hp b x hx.1).symm.trans (hp a x hx.2)⟩
  refine ⟨p 0, fun x => ?_⟩
  rw [hp x x (ha x), hc.apply_eq_of_preconnectedSpace x 0]

/-- Let `I` and `J` be disjoint nonempty open sets, for example intervals. A function that is `0` on
`I` and `x` on `J` is polynomial near each point, and no single polynomial gives it. -/
theorem two_pieces {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) (nI : I.Nonempty)
    (nJ : J.Nonempty) (f : ↥(I ∪ J) → ℝ) (f0 : ∀ x : ↥(I ∪ J), x.1 ∈ I → f x = 0)
    (fx : ∀ x : ↥(I ∪ J), x.1 ∈ J → f x = x.1) : NearPoly (I ∪ J) f ∧ ¬IsPoly (I ∪ J) f := by
  constructor
  · rintro a (ha | ha)
    · exact ⟨I, hI, ha, Set.subset_union_left, 0, fun x => by simpa using f0 _ x.2⟩
    · exact ⟨J, hJ, ha, Set.subset_union_right, X, fun x => by simpa using fx _ x.2⟩
  · rintro ⟨p, hp⟩
    have h0 : p = 0 := eq_of_open hI nI fun x hx => by
      rw [← hp ⟨x, Or.inl hx⟩, f0 _ hx, eval_zero]
    have h1 : p = X := eq_of_open hJ nJ fun x hx => by
      rw [← hp ⟨x, Or.inr hx⟩, fx _ hx, eval_X]
    exact X_ne_zero (h1.symm.trans h0)

/-- The claim `m6`. -/
theorem certificate :
    -- on the whole line: polynomial near each point implies polynomial
    (∀ f : ℝ → ℝ, (∀ a, ∃ V : Set ℝ, IsOpen V ∧ a ∈ V ∧ ∃ p : ℝ[X], ∀ x ∈ V, f x = p.eval x) →
      ∃ p : ℝ[X], ∀ x, f x = p.eval x) ∧
    -- on the union of any two disjoint nonempty open sets (intervals, for example) there is a
    -- function that is polynomial near each point and not polynomial: `0` on `I` and `x` on `J`
    (∀ I J : Set ℝ, IsOpen I → IsOpen J → I.Nonempty → J.Nonempty → Disjoint I J →
      ∃ f : ↥(I ∪ J) → ℝ, (∀ x, x.1 ∈ I → f x = 0) ∧ (∀ x, x.1 ∈ J → f x = x.1) ∧
        NearPoly (I ∪ J) f ∧ ¬IsPoly (I ∪ J) f) ∧
    -- the example: `0` on `(0, 1)` and `x` on `(2, 3)`
    (∃ f : ↥(Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3) → ℝ, (∀ x, x.1 ∈ Set.Ioo (0 : ℝ) 1 → f x = 0) ∧
      (∀ x, x.1 ∈ Set.Ioo (2 : ℝ) 3 → f x = x.1) ∧
        NearPoly (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3) f ∧
        ¬IsPoly (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3) f) := by
  have key : ∀ I J : Set ℝ, IsOpen I → IsOpen J → I.Nonempty → J.Nonempty → Disjoint I J →
      ∃ f : ↥(I ∪ J) → ℝ, (∀ x, x.1 ∈ I → f x = 0) ∧ (∀ x, x.1 ∈ J → f x = x.1) ∧
        NearPoly (I ∪ J) f ∧ ¬IsPoly (I ∪ J) f := by
    classical
    intro I J hI hJ nI nJ hd
    have f0 : ∀ x : ↥(I ∪ J), x.1 ∈ I → (if x.1 ∈ I then (0 : ℝ) else x.1) = 0 :=
      fun x hx => ite_eq_left hx
    have fx : ∀ x : ↥(I ∪ J), x.1 ∈ J → (if x.1 ∈ I then (0 : ℝ) else x.1) = x.1 :=
      fun x hx => ite_eq_right fun hx' => Set.disjoint_left.1 hd hx' hx
    exact ⟨_, f0, fx, two_pieces hI hJ nI nJ _ f0 fx⟩
  refine ⟨isPoly_of_near, key, key _ _ isOpen_Ioo isOpen_Ioo ⟨1 / 2, by norm_num, by norm_num⟩
    ⟨5 / 2, by norm_num, by norm_num⟩ (Set.disjoint_left.2 fun x hx hx' => ?_)⟩
  linarith [hx.2, hx'.1]

end Arche.Developments.NearEachPoint.Claim6
