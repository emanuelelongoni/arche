import Arche.Developments.OrbitsApart.Claim3
import Arche.Developments.OrbitsApart.Claim4

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.OrbitsApart.Claim5

/-!
Certificate for the claim `m5` of `dev.top.built.orbit-space.when-orbits-stay-apart`, stated in the
section "What a bad space still says" and in the proof on the shifts by fractions.
-/

open Arche.Lessons.First.W4Topology.OrbitSpaces
open Arche.Developments.OrbitsApart.Claim2
open Arche.Developments.OrbitsApart.Claim3
open Arche.Developments.OrbitsApart.Claim4

/-- If every open interval contains an element of `H`, the space of the orbits of the shifts by `H`
has only two open sets. -/
theorem only_two (H : AddSubgroup ℝ) (hd : Dense (H : Set ℝ)) (V : Set (Orbits (Shifts H) ℝ)) :
    IsOpen V ↔ V = ∅ ∨ V = univ := by
  constructor
  · intro hV
    refine V.eq_empty_or_nonempty.imp_right fun ⟨v, hv⟩ => eq_univ_of_forall fun w => ?_
    obtain ⟨c, rfl⟩ := Quotient.exists_rep v
    obtain ⟨x, rfl⟩ := Quotient.exists_rep w
    obtain ⟨a, b, ⟨hac, hcb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (((isOpen_iff _ V).1 hV).mem_nhds hv)
    obtain ⟨h, hh, h1, h2⟩ := hd.exists_between (show a - x < b - x by linarith)
    have hm : q (Shifts H) (x + h) ∈ V := hab ⟨by linarith, by linarith⟩
    rwa [← (shifts_iff H x (x + h)).2 ⟨h, hh, rfl⟩] at hm
  · rintro (rfl | rfl)
    exacts [isOpen_empty, isOpen_univ]

/-- The argument of the text: a continuous function that the shifts by `H` do not change is a
continuous function on the space of orbits, and the orbits where it does not have the value `f 0`
form an open set that is not the whole. -/
theorem constant (H : AddSubgroup ℝ) (hd : Dense (H : Set ℝ)) {f : ℝ → ℝ} (hf : Continuous f)
    (hH : ∀ h ∈ H, ∀ x, f (x + h) = f x) (x : ℝ) : f x = f 0 := by
  obtain ⟨k, hk, e⟩ := exists_descent (Shifts H) hf fun g x =>
    (congrArg f (add_comm _ _)).trans (hH _ (Multiplicative.toAdd g).2 x)
  have ho : IsOpen {v | k v ≠ f 0} := isOpen_compl_singleton.preimage hk
  rcases (only_two H hd _).1 ho with h | h
  · by_contra hne
    have : q (Shifts H) x ∈ {v | k v ≠ f 0} := fun h => hne ((e x).symm.trans h)
    rw [h] at this
    exact this
  · have : q (Shifts H) 0 ∈ {v | k v ≠ f 0} := h ▸ mem_univ _
    exact absurd (e 0) this

theorem dense_ratGroup : Dense (rats : Set ℝ) := Rat.denseRange_cast

/-- The claim `m5`. -/
theorem certificate :
    -- the glued space of the proof has only two open sets
    (∀ V : Set (Orbits (Shifts rats) ℝ), IsOpen V ↔ V = ∅ ∨ V = univ) ∧
    -- a continuous function on the line that does not change if one adds a fraction is constant
    (∀ f : ℝ → ℝ, Continuous f → (∀ (x : ℝ) (r : ℚ), f (x + r) = f x) → ∃ c, ∀ x, f x = c) ∧
    -- a continuous function on the plane that does not change under the exchange is a continuous
    -- function of `x + y` and `xy` on the region `s² ≥ 4p`, in exactly one way
    (∀ F : ℝ × ℝ → ℝ, Continuous F → (∀ x y, F (x, y) = F (y, x)) →
      ∃! h : Region → ℝ, Continuous h ∧ ∀ x y, F (x, y) = h ⟨(x + y, x * y), region x y⟩) ∧
    -- and every such function of `x + y` and `xy` is one that does not change
    ∀ h : Region → ℝ, Continuous h →
      Continuous (fun p : ℝ × ℝ => h ⟨(p.1 + p.2, p.1 * p.2), region p.1 p.2⟩) ∧
      ∀ x y, h ⟨(x + y, x * y), region x y⟩ = h ⟨(y + x, y * x), region y x⟩ := by
  refine ⟨only_two rats dense_ratGroup, fun f hf hr => ⟨f 0, constant rats dense_ratGroup hf ?_⟩,
    fun F hF hs => ⟨F ∘ roots, ⟨hF.comp continuous_roots, fun x y => ?_⟩, ?_⟩,
    fun h hh => ⟨hh.comp continuous_sumProd, fun x y => ?_⟩⟩
  · rintro _ ⟨r, rfl⟩ x
    exact hr x r
  · have e := (sumProd_iff (x, y) (roots (sumProd (x, y)))).2 (sumProd_roots _).symm
    change F (x, y) = F (roots (sumProd (x, y)))
    rcases (pair_iff _ _).1 e with h | h
    · rw [h]
    · rw [h]
      exact hs x y
  · rintro h ⟨-, hh⟩
    funext p
    exact (congrArg h (sumProd_roots p)).symm.trans (hh _ _).symm
  · exact congrArg h (Subtype.ext (Prod.ext (add_comm _ _) (mul_comm _ _)))

end Arche.Developments.OrbitsApart.Claim5
