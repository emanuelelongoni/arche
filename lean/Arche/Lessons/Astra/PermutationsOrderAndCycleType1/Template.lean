import Mathlib
import Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Shared
namespace Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Template
open Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Shared
noncomputable section

variable {n : ℕ} {m : Fin n → ℕ}

abbrev Rewriting (m : Fin n → ℕ) :=
  {e : Equiv.Perm (Slot m) // ∀ x, e (rot m x) = rot m (e x)}

/-- Specify the first point and the receiving bracket for each bracket. -/
abbrev Choices (m : Fin n → ℕ) :=
  ∀ i : Fin n, (Fin (m i) → ZMod (i.val+1)) × Equiv.Perm (Fin (m i))

def rewriteSlots (c : Choices m) : Rewriting m := by
  let e : Equiv.Perm (Slot m) := {
    toFun := fun ⟨i,j,z⟩ => ⟨i,(c i).2 j,(c i).1 j + z⟩
    invFun := fun ⟨i,j,z⟩ => ⟨i,(c i).2.symm j,z - (c i).1 ((c i).2.symm j)⟩
    left_inv := by rintro ⟨i,j,z⟩; simp
    right_inv := by rintro ⟨i,j,z⟩; simp }
  refine ⟨e,?_⟩
  rintro ⟨i,j,z⟩
  change (⟨i,(c i).2 j,(c i).1 j + (z+1)⟩ : Slot m) = ⟨i,(c i).2 j,(c i).1 j + z + 1⟩
  rw [add_assoc]

lemma different : Function.Injective (rewriteSlots (m := m)) := by
  intro c d h
  have eq (i : Fin n) (j : Fin (m i)) :
      (c i).2 j = (d i).2 j ∧ (c i).1 j = (d i).1 j := by
    have e := congrArg (fun x : Rewriting m => x.val ⟨i,j,0⟩) h
    change (⟨i,(c i).2 j,(c i).1 j + 0⟩ : Slot m) = ⟨i,(d i).2 j,(d i).1 j + 0⟩ at e
    simpa using e
  funext i
  exact Prod.ext (funext fun j => (eq i j).2) (Equiv.ext fun j => (eq i j).1)

/-- A commuting permutation carries successive points to successive points. -/
lemma along (e : Rewriting m) {i l : Fin n} {j : Fin (m i)} {k : Fin (m l)}
    {z : ZMod (l.val+1)} (first : e.val ⟨i,j,0⟩ = ⟨l,k,z⟩) (a : ℕ) :
    e.val ⟨i,j,(a:ZMod (i.val+1))⟩ = ⟨l,k,z+(a:ZMod (l.val+1))⟩ := by
  induction a with
  | zero => simpa using first
  | succ a ih =>
    rw [Nat.cast_succ,Nat.cast_succ,←add_assoc]
    exact (e.property _).trans (congrArg (rot m) ih)

/-- Comparing return times prevents a change of bracket length. -/
lemma sameLength (e : Rewriting m) {i l : Fin n} {j : Fin (m i)} {k : Fin (m l)}
    {z : ZMod (l.val+1)} (first : e.val ⟨i,j,0⟩ = ⟨l,k,z⟩) : i = l := by
  have periods (a : ℕ) : i.val+1 ∣ a ↔ l.val+1 ∣ a := by
    have eq := e.val.injective.eq_iff (a := ⟨i,j,(a:ZMod (i.val+1))⟩) (b := ⟨i,j,0⟩)
    rw [along e first a,first] at eq
    simpa [ZMod.natCast_eq_zero_iff] using eq.symm
  have eq := Nat.dvd_antisymm ((periods _).mpr dvd_rfl) ((periods _).mp dvd_rfl)
  exact Fin.ext (Nat.succ.inj eq)

lemma reindex {n : ℕ} (m : Fin n → ℕ) (e : Equiv.Perm (Slot m))
    (he : ∀ x, e (rot m x) = rot m (e x)) :
    ∃ f : ∀ i, Equiv.Perm (Fin (m i)), ∃ t : ∀ i, Fin (m i) → ZMod (i.val+1),
      ∀ i j k, e ⟨i,j,k⟩ = ⟨i,f i j,k+t i j⟩ := by
  have first (i : Fin n) (j : Fin (m i)) :
      ∃ l : Fin (m i), ∃ z : ZMod (i.val+1), e ⟨i,j,0⟩ = ⟨i,l,z⟩ := by
    rcases h : e ⟨i,j,0⟩ with ⟨l,k,z⟩
    have eq := sameLength (m := m) ⟨e,he⟩ h
    subst l
    exact ⟨k,z,rfl⟩
  choose f t ht using first
  have all (i : Fin n) (j : Fin (m i)) (k : ZMod (i.val+1)) :
      e ⟨i,j,k⟩ = ⟨i,f i j,k+t i j⟩ := by
    simpa only [ZMod.natCast_zmod_val,add_comm (t i j) k] using along (m := m) ⟨e,he⟩ (ht i j) k.val
  have inj (i : Fin n) : Function.Injective (f i) := by
    intro j l eq
    have h : e ⟨i,j,-t i j⟩ = e ⟨i,l,-t i l⟩ := by rw [all,all,eq,neg_add_cancel,neg_add_cancel]
    have q := e.injective h
    simp at q
    exact q.1
  exact ⟨fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inj i)),t,all⟩

lemma allChoices : Function.Surjective (rewriteSlots (m := m)) := by
  rintro ⟨e,he⟩
  obtain ⟨f,t,h⟩ := reindex m e he
  refine ⟨fun i => (t i,f i),Subtype.ext (Equiv.ext ?_)⟩
  rintro ⟨i,j,k⟩
  change (⟨i,f i j,t i j+k⟩ : Slot m) = e ⟨i,j,k⟩
  rw [h,add_comm (t i j) k]

theorem card (n : ℕ) (m : Fin n → ℕ) :
    Nat.card {e : Equiv.Perm (Slot m) // ∀ x, e (rot m x) = rot m (e x)} =
      ∏ i : Fin n, (i.val+1)^(m i) * (m i).factorial := by
  rw [← Nat.card_eq_of_bijective (rewriteSlots (m := m)) ⟨different,allChoices⟩]
  unfold Choices
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,ZMod.card,
    Fintype.card_perm,Fintype.card_fin]

end
end Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Template
