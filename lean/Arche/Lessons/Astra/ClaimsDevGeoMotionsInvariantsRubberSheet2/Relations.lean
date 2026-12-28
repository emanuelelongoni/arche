import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Set.Card
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet2.Relations

open Equiv Equiv.Perm Set

/-- Lists may have repeated entries, and being kept means forward preservation. -/
def Kept {n k : ℕ} (R : Set (Fin k → Fin n)) (σ : Perm (Fin n)) : Prop :=
  ∀ x ∈ R, σ ∘ x ∈ R

def Blind (k : ℕ) : Prop :=
  ∀ R : Set (Fin k → Fin 5), (∀ σ : Perm (Fin 5), sign σ = 1 → Kept R σ) →
    ∀ σ, Kept R σ

private theorem short {k : ℕ} (hk : k ≤ 3) : Blind k := by
  intro R h σ x hx
  rcases Int.units_eq_one_or (sign σ) with e | e
  · exact h σ e x hx
  classical
  have two : 1 < Fintype.card (↥(range x)ᶜ : Type) := by
    rw [Fintype.card_compl_set, Fintype.card_fin]
    have b := Fintype.card_range_le x
    rw [Fintype.card_fin] at b
    omega
  obtain ⟨a,b,d⟩ := Fintype.exists_pair_of_one_lt_card two
  have ne : a.val ≠ b.val := fun he => d (Subtype.ext he)
  have he : sign (σ * swap a.val b.val) = 1 := by rw [Perm.sign_mul, e, sign_swap ne]; simp
  have eq : (σ * swap a.val b.val) ∘ x = σ ∘ x := by
    funext i
    rw [Function.comp_apply, Perm.mul_apply, swap_apply_of_ne_of_ne
      (fun ha => a.property ⟨i, ha⟩) (fun hb => b.property ⟨i, hb⟩)]
    rfl
  rw [← eq]
  exact h _ he _ hx

/-- Knowing the images of four distinct entries determines the last image as well. -/
private theorem determined {k : ℕ} (hk : 4 ≤ k) (x : Fin k ↪ Fin 5) :
    Function.Injective (fun σ : Perm (Fin 5) => σ ∘ x) := by
  classical
  have small : Subsingleton (↥(range x)ᶜ : Type) := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_compl_set,
      Fintype.card_range, Fintype.card_fin, Fintype.card_fin]
    omega
  intro σ τ he
  have eq (i : Fin k) : σ (x i) = τ (x i) := congrFun he i
  apply Equiv.ext
  intro a
  by_cases ha : a ∈ range x
  · obtain ⟨i,rfl⟩ := ha
    exact eq i
  have hb : τ.symm (σ a) ∉ range x := by
    rintro ⟨i,hi⟩
    exact ha ⟨i, σ.injective (by rw [eq, hi, apply_symm_apply])⟩
  have e : τ.symm (σ a) = a := congrArg Subtype.val
    (small.elim ⟨_,hb⟩ ⟨_,ha⟩)
  exact (τ.symm_apply_eq.mp e)

def orbitEven {k : ℕ} (x : Fin k → Fin 5) : Set (Fin k → Fin 5) :=
  range fun σ : alternatingGroup (Fin 5) => σ.val ∘ x

private theorem long {k : ℕ} (hk : 4 ≤ k) (x : Fin k ↪ Fin 5) :
    ¬ Blind k ∧ (orbitEven x).ncard = 60 := by
  have inj := determined hk x
  constructor
  · intro h
    have stable (σ : Perm (Fin 5)) (hs : sign σ = 1) : Kept (orbitEven x) σ := by
      rintro _ ⟨g,rfl⟩
      exact ⟨⟨σ * g.val, (alternatingGroup _).mul_mem (mem_alternatingGroup.mpr hs) g.property⟩, rfl⟩
    have start : (x : Fin k → Fin 5) ∈ orbitEven x := ⟨1,rfl⟩
    obtain ⟨g,hg⟩ := h (orbitEven x) stable (swap 0 1) x start
    have e : g.val = swap 0 1 := inj hg
    have bad := mem_alternatingGroup.mp g.property
    rw [e, sign_swap (by decide)] at bad
    exact absurd bad (by decide)
  · unfold orbitEven
    rw [ncard_range_of_injective (f := fun σ : alternatingGroup (Fin 5) => σ.val ∘ x) (inj.comp Subtype.val_injective), nat_card_alternatingGroup,
      Nat.card_fin]
    decide

theorem five_points :
    Blind 1 ∧ Blind 2 ∧ Blind 3 ∧ ¬ Blind 4 ∧ ¬ Blind 5 ∧
    Fintype.card (Fin 4 ↪ Fin 5) = 120 ∧
    (∀ x : Fin 4 ↪ Fin 5, (orbitEven x).ncard = 60) ∧
    (∀ x : Fin 5 ↪ Fin 5, (orbitEven x).ncard = 60) := by
  refine ⟨short (by decide), short (by decide), short (by decide),
    (long le_rfl (Fin.castLEEmb (by decide))).1, (long (by decide) (Function.Embedding.refl _)).1,
    ?_, fun x => (long le_rfl x).2, fun x => (long (by decide) x).2⟩
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  decide

/-- Use labels 0,1,2 for the three points in cyclic order. -/
def Preserves (P : Fin 3 → Fin 3 → Prop) (σ : Perm (Fin 3)) : Prop :=
  ∀ i j, P i j → P (σ i) (σ j)

def Rotations (P : Fin 3 → Fin 3 → Prop) : Prop :=
  ∀ n : ℕ, Preserves P (finRotate 3 ^ n)

def onePair (i j : Fin 3) : Prop := i = 0 ∧ j = 1

def cyclePairs (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

def bothWays (i j : Fin 3) : Prop := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

/-- Only the oriented cycle survives all rotations and fails the specified exchange. -/
theorem three_points_even :
    (∀ σ : Perm (Fin 3), Preserves (fun i j => i ≠ j) σ) ∧
    ¬ Rotations onePair ∧
    (Rotations cyclePairs ∧ ¬ Preserves cyclePairs (swap 0 1)) ∧
    ¬ Rotations bothWays := by
  refine ⟨fun σ _ _ h => σ.injective.ne h, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h
    have e := h 1 0 1 ⟨rfl,rfl⟩
    rw [pow_one] at e
    exact absurd e (by unfold onePair; decide)
  · have step : Preserves cyclePairs (finRotate 3) := by
      unfold Preserves cyclePairs
      decide
    intro n
    induction n with
    | zero => rw [pow_zero]; exact fun _ _ h => h
    | succ n ih =>
      rw [pow_succ']
      exact fun i j h => step _ _ (ih i j h)
  · intro h
    exact absurd (h 0 1 (.inl ⟨rfl,rfl⟩)) (by unfold cyclePairs; decide)
  · intro h
    have e := h 1 0 1 (.inl ⟨rfl,rfl⟩)
    rw [pow_one] at e
    exact absurd e (by unfold bothWays; decide)

end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet2.Relations
