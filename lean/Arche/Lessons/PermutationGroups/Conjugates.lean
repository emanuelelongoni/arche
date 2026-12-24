import Arche.Lessons.PermutationGroups.Derangements
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Elements in no conjugate of a subgroup (`x.grp.permutation-groups.conjugates`)
-/
noncomputable section
namespace Arche.Lessons.PermutationGroups.Conjugates
open MulAction Derangements

variable {G : Type*} [Group G]

/-- The elements that lie in no conjugate `g H g⁻¹`. -/
def Outside (H : Subgroup G) : Set G := {x | ∀ g : G, x ∉ H.map (MulAut.conj g).toMonoidHom}

lemma mem_conj (H : Subgroup G) (g x : G) :
    x ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [mul_assoc] using hh
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

/-- `x g H = g H` exactly if `x ∈ g H g⁻¹`. -/
lemma fixes_coset (H : Subgroup G) (g x : G) :
    x • (g : G ⧸ H) = g ↔ x ∈ H.map (MulAut.conj g).toMonoidHom := by
  rw [mem_conj, eq_comm]
  change ((g : G) : G ⧸ H) = ((x * g : G) : G ⧸ H) ↔ _
  rw [QuotientGroup.eq, mul_assoc]

/-- The elements in no conjugate are the elements without a fixed coset. -/
lemma card_outside (H : Subgroup G) : Nat.card (Outside H) = delta G (G ⧸ H) := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  constructor
  · intro h c
    induction c using QuotientGroup.induction_on with | H g =>
    exact fun e => h g ((fixes_coset H g x).mp e)
  · exact fun h g e => h g ((fixes_coset H g x).mpr e)

variable [Finite G]

/-- Step 1, part (a). -/
lemma partA (H : Subgroup G) (hH : H ≠ ⊤) : Nat.card H ≤ Nat.card (Outside H) := by
  have i2 : 2 ≤ Nat.card (G ⧸ H) := by
    have h1 : H.index ≠ 1 := fun e => hH (Subgroup.index_eq_one.mp e)
    have h0 : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    change 2 ≤ H.index
    omega
  have a := (main G (G ⧸ H) i2).1
  have h := a.2.trans a.1
  have n0 : (0 : ℚ) < Nat.card (G ⧸ H) := by exact_mod_cast (by omega : 0 < Nat.card (G ⧸ H))
  have e : (Nat.card G : ℚ) / Nat.card (G ⧸ H) = Nat.card H := by
    rw [div_eq_iff n0.ne', Subgroup.card_eq_card_quotient_mul_card_subgroup H]
    push_cast; ring
  rw [e, ← card_outside] at h
  exact_mod_cast h

/-- The cited theorem `grp.actions.union-of-conjugates`: at most `|G| - |G:H| + 1` elements lie in
a conjugate of `H`. The `|G:H|` conjugates share the element `1`. -/
lemma union (H : Subgroup G) :
    Nat.card ((Outside H)ᶜ : Set G) + H.index ≤ Nat.card G + 1 := by
  have cover : ((Outside H)ᶜ : Set G) ⊆ insert 1
      (Set.range fun a : (G ⧸ H) × {h : H // h ≠ 1} => a.1.out * a.2.1.1 * a.1.out⁻¹) := by
    intro x hx
    by_cases h1 : x = 1
    · exact Or.inl h1
    right
    have : ∃ g, x ∈ H.map (MulAut.conj g).toMonoidHom := by
      simpa only [Outside, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] using hx
    obtain ⟨g, hg⟩ := this
    have fix : x • ((g : G ⧸ H).out : G ⧸ H) = (g : G ⧸ H).out := by
      rw [QuotientGroup.out_eq']; exact (fixes_coset H g x).mpr hg
    have h := (mem_conj H _ x).mp ((fixes_coset H _ x).mp fix)
    refine ⟨((g : G ⧸ H), ⟨⟨_, h⟩, fun e => h1 ?_⟩), by simp [mul_assoc]⟩
    have := congrArg Subtype.val e
    simpa using conj_eq_one_iff.mp (by simpa using this :
      (g : G ⧸ H).out⁻¹ * x * ((g : G ⧸ H).out⁻¹)⁻¹ = 1)
  have c1 : Nat.card ((Outside H)ᶜ : Set G) ≤ H.index * (Nat.card H - 1) + 1 := by
    have h := (Set.ncard_le_ncard cover (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    refine h.trans (Nat.add_le_add_right ?_ 1)
    have hr : (Set.range fun a : (G ⧸ H) × {h : H // h ≠ 1} =>
        a.1.out * a.2.1.1 * a.1.out⁻¹).ncard ≤ Nat.card ((G ⧸ H) × {h : H // h ≠ 1}) :=
      Finite.card_range_le _
    refine hr.trans (le_of_eq ?_)
    rw [Nat.card_prod]
    congr 1
    have := Set.ncard_compl ({1} : Set H)
    rw [Set.ncard_singleton] at this
    exact this
  have c2 := H.index_mul_card
  have pos : 1 ≤ Nat.card H := Nat.card_pos
  have : H.index * (Nat.card H - 1) + H.index = Nat.card G := by
    rw [← c2]
    calc _ = H.index * (Nat.card H - 1 + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel pos]
  omega

/-- Step 3, part (c). -/
lemma partC (H : Subgroup G) (hH : H ≠ ⊤) :
    Nat.card G ≤ Nat.card (Outside H) * (Nat.card (Outside H) + 1) := by
  have h1 := partA H hH
  have h2 : H.index ≤ Nat.card (Outside H) + 1 := by
    have u := union H
    have s : Nat.card (Outside H) + Nat.card ((Outside H)ᶜ : Set G) = Nat.card G :=
      Set.ncard_add_ncard_compl (Outside H)
    omega
  rw [← H.card_mul_index]
  exact Nat.mul_le_mul h1 h2

/-! ### Step 2: the example `S₃` with `{1, (1 2)}` -/
open Equiv

/-- The subgroup `{1, (0 1)}` of `S₃`. -/
def two : Subgroup (Perm (Fin 3)) where
  carrier := {1, swap 0 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (swap_mul_self 0 1)
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (swap_inv 0 1)

lemma mem_two (σ : Perm (Fin 3)) : σ ∈ two ↔ σ = 1 ∨ σ = swap 0 1 := Iff.rfl

lemma card_two : Nat.card two = 2 := by
  have : (two : Set (Perm (Fin 3))).ncard = 2 := Set.ncard_pair (by decide)
  exact this

/-- The elements in no conjugate are the two `3`-cycles. -/
lemma outside_two : Outside two = {finRotate 3, (finRotate 3)⁻¹} := by
  ext σ
  have h : (∀ g : Perm (Fin 3), ¬ (g⁻¹ * σ * g = 1 ∨ g⁻¹ * σ * g = swap 0 1)) ↔
      (σ = finRotate 3 ∨ σ = (finRotate 3)⁻¹) := by
    revert σ; decide
  refine Iff.trans ?_ h
  simp only [Outside, Set.mem_ofPred_eq, mem_conj, mem_two]

/-- `x.grp.permutation-groups.conjugates.solution`. Parts (a) and (c) for every proper subgroup of
a finite group, and the example of part (b), in which equality also holds in (c). -/
theorem solution :
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ →
      Nat.card H ≤ Nat.card (Outside H) ∧
      Nat.card G ≤ Nat.card (Outside H) * (Nat.card (Outside H) + 1)) ∧
    (two ≠ ⊥ ∧ two ≠ ⊤ ∧ Nat.card two = 2 ∧ Nat.card (Outside two) = Nat.card two ∧
      Outside two = {finRotate 3, (finRotate 3)⁻¹} ∧
      Nat.card (Perm (Fin 3)) = Nat.card (Outside two) * (Nat.card (Outside two) + 1)) := by
  have c3 : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have co : Nat.card (Outside two) = 2 := by
    rw [outside_two]
    exact Set.ncard_pair (by decide)
  refine ⟨fun G _ _ H hH => ⟨partA H hH, partC H hH⟩, ?_, ?_, card_two, by rw [co, card_two],
    outside_two, by rw [c3, co]⟩
  · intro h
    have := card_two
    rw [h, Subgroup.card_bot] at this
    omega
  · intro h
    have := card_two
    rw [h, Subgroup.card_top, c3] at this
    omega
end Arche.Lessons.PermutationGroups.Conjugates
