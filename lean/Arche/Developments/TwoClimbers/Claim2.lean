import Mathlib.Topology.Constructions
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoClimbers.Claim2

/-!
Certificate for the claim `m2` of `dev.top.limits.pushout.factor.two-climbers`, stated in the section
"The space of matching pairs".
-/

open Set Function

/-- The matching pairs of `f` and `g`: all `(x, y)` with `f x = g y`. -/
def matching {X Y Z : Type*} (f : X → Z) (g : Y → Z) : Set (X × Y) := {p | f p.1 = g p.2}

/-- The pairs of a remainder of the division by `4` and one of the division by `6` that agree when one
divides by `2`. -/
def remainders : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 4 ×ˢ Finset.Ico 0 6).filter fun p => p.1 % 2 = p.2 % 2

/-- `m2`. The space of matching pairs is the part `matching f g` of `X × Y`, with the topology of a
part of the product. -/
theorem certificate :
    -- a matching pair of maps is one map
    (∀ (X Y Z W : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      [TopologicalSpace W] (f : X → Z) (g : Y → Z), Continuous f → Continuous g →
      ∀ (a : W → X) (b : W → Y), Continuous a → Continuous b → (∀ w, f (a w) = g (b w)) →
        (∃! u : W → matching f g, ∀ w, (u w).1.1 = a w ∧ (u w).1.2 = b w) ∧
        ∀ u : W → matching f g, (∀ w, (u w).1.1 = a w ∧ (u w).1.2 = b w) → Continuous u) ∧
    -- which pairs of remainders belong to a common integer
    ((∀ r s : ℤ, 0 ≤ r → r < 4 → 0 ≤ s → s < 6 →
        ((∃ n : ℤ, n % 4 = r ∧ n % 6 = s) ↔ r % 2 = s % 2)) ∧
      (∀ p : ℤ × ℤ, p ∈ remainders ↔ ((0 ≤ p.1 ∧ p.1 < 4) ∧ 0 ≤ p.2 ∧ p.2 < 6) ∧
        p.1 % 2 = p.2 % 2) ∧
      remainders.card = 12 ∧
      BijOn (fun m : ℤ => (m % 4, m % 6)) (Ico 0 12) remainders ∧
      ∀ n : ℤ, (n % 4, n % 6) = (n % 12 % 4, n % 12 % 6)) ∧
    -- the matching pairs of a map with itself
    ∀ (X Z : Type*) (f : X → Z), Equivalence fun x x' => (x, x') ∈ matching f f := by
  have hmem (p : ℤ × ℤ) : p ∈ remainders ↔ ((0 ≤ p.1 ∧ p.1 < 4) ∧ 0 ≤ p.2 ∧ p.2 < 6) ∧
      p.1 % 2 = p.2 % 2 := by
    simp only [remainders, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  refine ⟨?_, ⟨fun r s h1 h2 h3 h4 => ⟨?_, fun h => ?_⟩, hmem, by decide, ⟨?_, ?_, ?_⟩,
    fun n => ?_⟩, fun X Z f => ⟨fun _ => rfl, fun h => Eq.symm h, fun h h' => Eq.trans h h'⟩⟩
  · intro X Y Z W _ _ _ _ f g _ _ a b ha hb h
    have key : ∀ u : W → matching f g, (∀ w, (u w).1.1 = a w ∧ (u w).1.2 = b w) →
        u = fun w => ⟨(a w, b w), h w⟩ :=
      fun u hu => funext fun w => Subtype.ext (Prod.ext (hu w).1 (hu w).2)
    exact ⟨⟨fun w => ⟨(a w, b w), h w⟩, fun _ => ⟨rfl, rfl⟩, key⟩,
      fun u hu => key u hu ▸ (ha.prodMk hb).subtype_mk _⟩
  · rintro ⟨n, rfl, rfl⟩
    omega
  · exact ⟨(9 * r + 4 * s), by omega, by omega⟩
  · intro m _
    refine Finset.mem_coe.2 ((hmem _).2 ?_)
    dsimp only
    omega
  · intro m hm n hn h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    obtain ⟨h3, h4⟩ := hm
    obtain ⟨h5, h6⟩ := hn
    omega
  · rintro ⟨r, s⟩ hp
    have := (hmem _).1 (Finset.mem_coe.1 hp)
    dsimp only at this
    refine ⟨(9 * r + 4 * s) % 12, ⟨by omega, by omega⟩, ?_⟩
    ext <;> dsimp only <;> omega
  · ext <;> dsimp only <;> omega

end Arche.Developments.TwoClimbers.Claim2
