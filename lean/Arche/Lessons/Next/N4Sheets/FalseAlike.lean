import Arche.Lessons.Next.N4Sheets.Cubic
import Arche.Lessons.Coverings.FibreAction
import Arche.Lessons.Next.N4Turns.TwoNails

set_option autoImplicit false

/-! `top.sheets.false-alike.witness`: the three sheets of the cubic are not alike. -/

open scoped unitInterval
noncomputable section
namespace Arche.Lessons.Next.N4Sheets.FalseAlike
open Set Topology Arche.Lessons.Next.N4Sheets.Cubic
open Arche.Lessons.Coverings
open Arche.Lessons.Next.N4Turns

lemma fE_covering : IsCoveringMap fE ∧ ∀ b, (fE ⁻¹' {b}).ncard = 3 := by
  have h := Polynomials.covering (f := Polynomials.cubic) (E := E) (B := B)
    (by rw [Polynomials.cubic_degree]; norm_num) (by rw [Polynomials.cubic_S])
    (by rw [preimage_compl, Polynomials.cubic_preimage]) fE
    (fun z => (Polynomials.cubic_eval z).symm)
  rwa [Polynomials.cubic_degree] at h

instance : PathConnectedSpace E :=
  isPathConnected_iff_pathConnectedSpace.1 (Polynomials.plane (toFinite _))

/-- The points `0` and `√3` of `E`. -/
def zero : E := ⟨0, by simp⟩
def root : E := ⟨TwoNails.r, f_mem.1 (by
  rw [show f TwoNails.r = 0 from TwoNails.roots_zero.2 (.inr (.inl rfl))]; simp)⟩

/-- The lift of the loop `a` to `E` that begins and ends at `√3`. -/
lemma closed_lift : ∃ Z : C(I, E), Z 0 = root ∧ Z 1 = root ∧
    ∀ s, f (Z s) = (TwoNails.a s).1 := by
  obtain ⟨Z, Z0, Z1, hZ⟩ := TwoNails.along_a.1
  have hZ (s) : f (Z s) = (TwoNails.a s).1 := hZ s
  have mem (s) : Z s ∈ E := f_mem.1 (by
    rw [hZ s]
    have := (TwoNails.a s).2
    simpa using this)
  exact ⟨⟨fun s => ⟨Z s, mem s⟩, Z.continuous.subtype_mk _⟩, Subtype.ext Z0, Subtype.ext Z1, hZ⟩

/-- Only the lift from `√3` is closed. -/
lemma only_root {z : ℂ} (h0 : f z = 0) (h : TwoNails.Leads TwoNails.a z z) : z = TwoNails.r := by
  obtain ⟨-, l0, lr⟩ := TwoNails.along_a
  have := TwoNails.r_ne
  rcases TwoNails.roots_zero.1 h0 with e | e | e
  · rw [e] at h
    exact absurd (h.unique l0) (by simpa [eq_comm] using this)
  · exact e
  · rw [e] at h
    exact absurd (h.unique lr) (by simpa using this)

/-- A continuous rule that makes roots out of roots is the identity. -/
theorem only_identity {h : E → ℂ} (ch : Continuous h) (hf : ∀ z, f (h z) = f z) (z : E) :
    h z = z := by
  have mem (z) : h z ∈ E := f_mem.1 (hf z ▸ f_mem.2 z.2)
  -- the closed lift of `a` at `√3`, and its image under `h`
  obtain ⟨Z, e0, e1, hZ⟩ := closed_lift
  have closed : TwoNails.Leads TwoNails.a (h root) (h root) :=
    ⟨⟨fun s => h (Z s), ch.comp Z.continuous⟩, congrArg h e0, congrArg h e1,
      fun s => (hf (Z s)).trans (hZ s)⟩
  have zero_at : f root = 0 := TwoNails.roots_zero.2 (.inr (.inl rfl))
  have at_root : h root = root := only_root ((hf root).trans zero_at) closed
  let k : E → E := fun z => ⟨h z, mem z⟩
  have ck : Continuous k := ch.subtype_mk _
  have lifts : fE ∘ k = fE ∘ id := funext fun z => Subtype.ext (hf z)
  have := UniqueLift.uniqueLift fE_covering.1 ck continuous_id lifts root (Subtype.ext at_root)
  exact congrArg Subtype.val (congrFun this z)

/-- The refuted claim, for spaces in the lowest universe. -/
def Claim : Prop := ∀ (D X : Type) [TopologicalSpace D] [TopologicalSpace X] (p : D → X),
  IsCoveringMap p → PathConnectedSpace D → ∀ e e', p e = p e' →
    ∃ φ : D ≃ₜ D, p ∘ φ = p ∧ φ e = e'

section True
variable {D X : Type*} [TopologicalSpace D] [TopologicalSpace X] [PathConnectedSpace D]
  [LocallyPathConnectedSpace X] {p : D → X} (c : IsCoveringMap p)
include c

/-- The claim holds over the point `p d` exactly if the subgroup of the covering is normal. -/
lemma alike_iff (d : D) : (∀ e e', p e = p d → p e' = p d → ∃ φ : D ≃ₜ D, p ∘ φ = p ∧ φ e = e') ↔
    (FundamentalGroup.map (Deck.proj c) d).range.Normal := by
  have : (Deck.H c d).Normal ↔ (FundamentalGroup.map (Deck.proj c) d).range.Normal :=
    ⟨fun h => by simpa [Deck.H] using h.unop, fun h => h.op⟩
  rw [← this, ← Deck.transitive c d]
  constructor
  · intro h a b
    obtain ⟨φ, e, hφ⟩ := h a b a.2 b.2
    exact ⟨⟨φ, e⟩, Subtype.ext hφ⟩
  · intro h e e' he he'
    obtain ⟨φ, hφ⟩ := h ⟨e, he⟩ ⟨e', he'⟩
    exact ⟨φ, φ.2, congrArg Subtype.val hφ⟩

omit [LocallyPathConnectedSpace X] in
/-- A subgroup of index `2` is normal. -/
lemma two_sheets (h2 : ∀ x, (p ⁻¹' {x}).ncard = 2) (d : D) :
    (FundamentalGroup.map (Deck.proj c) d).range.Normal :=
  Subgroup.normal_of_index_eq_two ((FibreAction.cosets c d).2.symm.trans (h2 (p d)))

end True

/-- `top.sheets.false-alike.witness`. -/
theorem witness :
    (IsCoveringMap fE ∧ (∀ b, (fE ⁻¹' {b}).ncard = 3) ∧ PathConnectedSpace E) ∧
    (∀ h : E → ℂ, Continuous h → (∀ z, f (h z) = f z) → ∀ z, h z = z) ∧
    (fE zero = fE root ∧ ¬ ∃ φ : E ≃ₜ E, fE ∘ φ = fE ∧ φ zero = root) ∧
    ¬ Claim ∧
    -- what is true
    ∀ (D X : Type*) [TopologicalSpace D] [TopologicalSpace X] [PathConnectedSpace D]
      [PathConnectedSpace X] [LocallyPathConnectedSpace X] (p : D → X) (c : IsCoveringMap p),
      (∀ d, (∀ e e', p e = p d → p e' = p d → ∃ φ : D ≃ₜ D, p ∘ φ = p ∧ φ e = e') ↔
        (FundamentalGroup.map (Deck.proj c) d).range.Normal) ∧
      ((∀ x, (p ⁻¹' {x}).ncard = 2) →
        ∀ e e', p e = p e' → ∃ φ : D ≃ₜ D, p ∘ φ = p ∧ φ e = e') ∧
      ((∀ x, ∀ a b : FundamentalGroup X x, a * b = b * a) →
        ∀ e e', p e = p e' → ∃ φ : D ≃ₜ D, p ∘ φ = p ∧ φ e = e') := by
  have same : fE zero = fE root := Subtype.ext ((TwoNails.roots_zero.2 (.inl rfl)).trans
    (TwoNails.roots_zero.2 (.inr (.inl rfl))).symm)
  have no : ¬ ∃ φ : E ≃ₜ E, fE ∘ φ = fE ∧ φ zero = root := by
    rintro ⟨φ, e, h⟩
    have := only_identity (h := fun z => φ z) (continuous_subtypeVal.comp φ.continuous)
      (fun z => congrArg Subtype.val (congrFun e z)) zero
    rw [h] at this
    exact TwoNails.r_ne this
  refine ⟨⟨fE_covering.1, fE_covering.2, inferInstance⟩, fun h ch hf => only_identity ch hf,
    ⟨same, no⟩, fun C => no (C _ _ fE fE_covering.1 inferInstance _ _ same), ?_⟩
  intro D X _ _ _ _ _ p c
  refine ⟨alike_iff c, fun h2 e e' h => (alike_iff c e').2 (two_sheets c h2 e') e e' h rfl,
    fun hc e e' h => (alike_iff c e').2 ⟨fun a ha b => ?_⟩ e e' h rfl⟩
  rwa [hc, inv_mul_cancel_left]

end Arche.Lessons.Next.N4Sheets.FalseAlike
