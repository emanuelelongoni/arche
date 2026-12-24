import Arche.Lessons.Degrees.Oracle

/-! # The diagonal with an oracle (logic.degrees.jump.proof) -/

noncomputable section
open TauCeti.Oracle.Single Encodable Denumerable
open scoped Classical
namespace Arche.Lessons.Degrees.Jump
open Shared Oracle

/-! ### Step 1: listing with the jump -/

/-- The number `h(x)` of the program that ignores its input and computes `φ_i^A(x)`. -/
def ignoring (i x : ℕ) : ℕ := encode ((ofNat Code i).fixInput x)

lemma phi_ignoring (A : Set ℕ) (i x n : ℕ) : phi A (ignoring i x) n = phi A i x := by
  simp [phi, ignoring]

/-- The text of this program is computable from `x` without the oracle. -/
lemma computable_ignoring (i : ℕ) : Computable (ignoring i) :=
  (Primrec.encode.comp (Code.primrec₂_fixInput.comp (.const _) .id)).to_comp

/-- If `B` is the domain of `φ_i^A`, then `h(x) ∈ A' ↔ x ∈ B`. -/
lemma exists_map_of_listable {A B : Set ℕ} (h : Listable B A) :
    ∃ h : ℕ → ℕ, Computable h ∧ ∀ x, x ∈ B ↔ h x ∈ jump A := by
  obtain ⟨i, hi⟩ := h
  exact ⟨ignoring i, computable_ignoring i, fun x => by
    rw [hi, jump, Set.mem_ofPred_eq, phi_ignoring]⟩

/-- For computable `h` some program computes `φ_{h(x)}^A(h(x))` on the input `x`: it runs the program
with the number `h(x)` for more and more steps. -/
lemma listable_of_map {A B : Set ℕ} {h : ℕ → ℕ} (hh : Computable h)
    (hB : ∀ x, x ∈ B ↔ h x ∈ jump A) : Listable B A := by
  obtain ⟨e, he⟩ := listable_search
    (computableIn_phiFin_start A hh.computableIn hh.computableIn)
  exact ⟨e, fun x => by rw [← he, hB]; exact dom_phi_iff⟩

/-- Part (b). -/
theorem listable_iff {A B : Set ℕ} :
    Listable B A ↔ ∃ h : ℕ → ℕ, Computable h ∧ ∀ x, x ∈ B ↔ h x ∈ jump A :=
  ⟨exists_map_of_listable, fun ⟨_, hh, hB⟩ => listable_of_map hh hB⟩

/-- A set that is listable in `A` is computable from `A'`: ask whether `h(x) ∈ A'`. -/
lemma red_jump_of_listable {A B : Set ℕ} (h : Listable B A) : B ≤ₜ jump A := by
  obtain ⟨h, hh, hB⟩ := listable_iff.1 h
  refine red_iff_computableIn.2 (RecursiveIn.of_eq
    ((red_iff_computableIn.1 (red_refl (jump A))).comp hh.computableIn) fun x => ?_)
  exact congrArg Part.some (Bool.eq_iff_iff.2 (by rw [chi_iff, chi_iff, hB]))

/-! ### Step 2: not computable -/

/-- `A'` is the domain of `e ↦ φ_e^A(e)`. -/
theorem listable_jump (A : Set ℕ) : Listable (jump A) A :=
  listable_of_map Computable.id fun _ => Iff.rfl

theorem red_jump (A : Set ℕ) : A ≤ₜ jump A :=
  red_jump_of_listable (red_iff_listable.1 (red_refl A)).1

/-- If `A' ≤_T A`, some program `e` stops on `x` exactly if `φ_x^A(x)` is not defined. Take `x = e`. -/
theorem not_jump_red (A : Set ℕ) : ¬ jump A ≤ₜ A := by
  intro h
  obtain ⟨e, he⟩ := (red_iff_listable.1 h).2
  have hdiag : e ∈ (jump A)ᶜ ↔ e ∈ jump A := he e
  exact iff_not_self hdiag.symm

/-! ### Step 3: monotone -/

theorem jump_mono {A B : Set ℕ} (h : A ≤ₜ B) : jump A ≤ₜ jump B :=
  red_jump_of_listable (listable_of_red_listable (listable_jump A) h)

/-- logic.degrees.jump.proof. (a) `A'` is listable in `A`, `A ≤_T A'` and `A' ≰_T A`. (b) `B` is
listable in `A` if and only if there is a computable total `h` with `x ∈ B ↔ h(x) ∈ A'`. (c) If
`A ≤_T B`, then `A' ≤_T B'`. -/
theorem jumpTheorem :
    (∀ A : Set ℕ, Listable (jump A) A ∧ A ≤ₜ jump A ∧ ¬ jump A ≤ₜ A) ∧
    (∀ A B : Set ℕ, Listable B A ↔
      ∃ h : ℕ → ℕ, Computable h ∧ ∀ x, x ∈ B ↔ h x ∈ jump A) ∧
    ∀ A B : Set ℕ, A ≤ₜ B → jump A ≤ₜ jump B :=
  ⟨fun A => ⟨listable_jump A, red_jump A, not_jump_red A⟩, fun _ _ => listable_iff,
    fun _ _ => jump_mono⟩

end Arche.Lessons.Degrees.Jump
