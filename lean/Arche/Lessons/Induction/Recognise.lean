import Arche.Lessons.Induction.Brauer
import Arche.Lessons.Characters.SquareRoots

/-!
# Recognising characters by elementary subgroups (`x.grp.induction.recognise`)
-/
noncomputable section
namespace Arche.Lessons.Induction.Recognise
open Representation Support _root_.Arche.Lessons.Induction.Brauer
open scoped ComplexConjugate ComplexOrder Classical
attribute [local instance 2000] Fintype.ofFinite

universe u
variable {G : Type u} [Group G] [Finite G]

/-- For sums of characters with integer coefficients, `f(x⁻¹)` is the conjugate of `f(x)`. -/
lemma virt_inv {f : G → ℂ} (hf : f ∈ Virt ℂ G) (x : G) : conj (f x) = f x⁻¹ := by
  unfold Virt at hf
  induction hf using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨n, ρ, rfl⟩ := ha
    exact Characters.SquareRoots.conjugate ρ x
  | zero => simp
  | add a b _ _ ha hb => simp only [Pi.add_apply, map_add, ha, hb]
  | neg a _ ha => simp only [Pi.neg_apply, map_neg, ha]

/-- `x.grp.induction.recognise.solution`. Let `f` be a class function whose restriction to every
elementary subgroup is a sum of characters with integer coefficients. (a) So is `f`. (b) If also
`⟨f, f⟩ = 1` and `f(1) > 0`, then `f` is the character of an irreducible representation. -/
theorem recognise (f : G → ℂ) (cls : ∀ g x, f (g * x * g⁻¹) = f x)
    (h : ∀ E : Subgroup G, Elementary E → (fun x : E => f x.1) ∈ Virt ℂ E) :
    f ∈ Virt ℂ G ∧
    ((Nat.card G : ℂ)⁻¹ * ∑ x : G, f x * conj (f x) = 1 → 0 < f 1 →
      ∃ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), IsIrreducible ρ ∧ ρ.character = f) := by
  have a : f ∈ Virt ℂ G := by
    have one : (1 : G → ℂ) ∈ AddSubgroup.closure (LinInd fun E : Subgroup G => Elementary E) := by
      have := brauer (Representation.trivial ℂ G ℂ)
      rwa [show (Representation.trivial ℂ G ℂ).character = 1 by
        ext; simp [character, Representation.trivial]] at this
    -- multiply the combination for `1` by `f`
    have key : ∀ s ∈ AddSubgroup.closure (LinInd fun E : Subgroup G => Elementary E),
        f * s ∈ Virt ℂ G := by
      intro s hs
      induction hs using AddSubgroup.closure_induction with
      | mem s hs =>
        obtain ⟨E, hE, L, rfl⟩ := hs
        rw [coind_character, Decomposition.mul_ind _ _ _ cls]
        exact ind_closure E.subtype (fun t ht => AddSubgroup.subset_closure (chars_ind _ ht))
          (virt_mul (h E hE) (AddSubgroup.subset_closure (char_mem L)))
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | neg a _ ha => rw [mul_neg]; exact neg_mem ha
    simpa using key 1 one
  refine ⟨a, fun norm pos => ?_⟩
  have norm' : pr f f = 1 := by
    rw [← norm]
    unfold pr
    simp_rw [virt_inv a]
  obtain ⟨n, hn⟩ := virt_one a
  have : 0 < n := by rw [hn] at pos; exact_mod_cast pos
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le this.le
  exact irr_of_norm a norm' (n := k) (by rw [hn]; simp)
end Arche.Lessons.Induction.Recognise
