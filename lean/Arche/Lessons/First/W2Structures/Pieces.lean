import Arche.Lessons.First.W2Structures.Clock

/-! # Which small algebras fall apart

The groups with four and six elements and the chains with two and three elements. -/

namespace Arche.Lessons.First.W2Structures.Pieces
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.OneClass Arche.Lessons.First.W2Structures.Products
open Arche.Lessons.First.W2Structures.Subdirect Arche.Lessons.First.W2Structures.IrreducibleGroups
open Arche.Lessons.First.W2Structures.Clock
universe u v

/-! ## Four elements -/

lemma zero_set : (AddSubgroup.zmultiples (0 : ZMod 4) : Set (ZMod 4)) = {0} := by
  ext x
  rw [SetLike.mem_coe, mem_iff_dvd]
  change (∃ c, x = 0 * c) ↔ x = 0
  revert x; decide

lemma two_set : (AddSubgroup.zmultiples (2 : ZMod 4) : Set (ZMod 4)) = {0, 2} := by
  ext x
  rw [SetLike.mem_coe, mem_iff_dvd]
  change (∃ c, x = 2 * c) ↔ x = 0 ∨ x = 2
  revert x; decide

lemma one_set : (AddSubgroup.zmultiples (1 : ZMod 4) : Set (ZMod 4)) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  rw [SetLike.mem_coe, mem_iff_dvd]
  exact one_dvd x

/-- Every subgroup except `{0}` contains `2`. -/
lemma two_mem (H : AddSubgroup (ZMod 4)) (h : H ≠ ⊥) : (2 : ZMod 4) ∈ H := by
  rcases subgroups_four H with rfl | rfl | rfl
  · exact absurd AddSubgroup.zmultiples_zero_eq_bot h
  · exact (mem_iff_dvd _ _).mpr dvd_rfl
  · exact (mem_iff_dvd _ _).mpr (one_dvd _)

/-- Every congruence except equality relates `2` and `0`. -/
lemma two_rel (γ : Cong (abAlg (ZMod 4))) (h : γ ≠ eqCong _) : γ.rel (2 : ZMod 4) (0 : ZMod 4) := by
  refine two_mem (congSubgroup γ) fun e => h ?_
  rw [← diff_zero]
  refine congSubgroup.injective (e.trans ?_)
  rw [congSubgroup_diff, AddSubgroup.zmultiples_zero_eq_bot]

/-- So it contains the congruence that belongs to `{0, 2}`. -/
lemma two_least (γ : Cong (abAlg (ZMod 4))) (h : γ ≠ eqCong _) : diff (2 : ZMod 4) ≤ γ := by
  rw [← congSubgroup.le_iff_le, congSubgroup_diff, AddSubgroup.zmultiples_le]
  exact two_rel γ h

lemma two_ne : diff (2 : ZMod 4) ≠ eqCong (abAlg (ZMod 4)) := by
  intro e
  have h : (diff (2 : ZMod 4)).rel (2 : ZMod 4) (0 : ZMod 4) := ⟨1, by decide⟩
  exact (by decide : ¬ (2 : ZMod 4) = 0) ((eq_eqCong_iff _).mp e _ _ h)

lemma two_quotient : diff (2 : ZMod 4) = ker (rem (show 2 ∣ 4 by decide)) := by
  refine cong_ext fun a b => ?_
  exact (by decide : ∀ a b : ZMod 4, (∃ c, a - b = 2 * c) ↔
    ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) a = ZMod.castHom (show 2 ∣ 4 by decide) _ b) a b

/-! ## Six elements -/

lemma three_six_set : (AddSubgroup.zmultiples (3 : ZMod 6) : Set (ZMod 6)) = {0, 3} := by
  ext x
  rw [SetLike.mem_coe, mem_iff_dvd]
  change (∃ c, x = 3 * c) ↔ x = 0 ∨ x = 3
  revert x; decide

lemma two_six_set : (AddSubgroup.zmultiples (2 : ZMod 6) : Set (ZMod 6)) = {0, 2, 4} := by
  ext x
  rw [SetLike.mem_coe, mem_iff_dvd]
  change (∃ c, x = 2 * c) ↔ x = 0 ∨ x = 2 ∨ x = 4
  revert x; decide

lemma six_meet : AddSubgroup.zmultiples (3 : ZMod 6) ⊓ AddSubgroup.zmultiples 2 = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
  have h3 : x ∈ ({0, 3} : Set (ZMod 6)) := three_six_set ▸ hx.1
  have h2 : x ∈ ({0, 2, 4} : Set (ZMod 6)) := two_six_set ▸ hx.2
  exact (by decide : ∀ x : ZMod 6, (x = 0 ∨ x = 3) → (x = 0 ∨ x = 2 ∨ x = 4) → x = 0) x h3 h2

/-- The two congruences meet in equality because the two subgroups meet in `0`. -/
lemma six_inter : inter {diff (3 : ZMod 6), diff (2 : ZMod 6)} = eqCong (abAlg (ZMod 6)) := by
  refine (eq_eqCong_iff _).mpr fun (a b : ZMod 6) h =>
    (sub_eq_zero (G := ZMod 6)).mp ?_
  have : a - b ∈ AddSubgroup.zmultiples (3 : ZMod 6) ⊓ AddSubgroup.zmultiples 2 :=
    ⟨(mem_iff_dvd _ _).mpr (h _ (Or.inl rfl)), (mem_iff_dvd _ _).mpr (h _ (Or.inr rfl))⟩
  rwa [six_meet, AddSubgroup.mem_bot] at this

lemma three_six_ne : diff (3 : ZMod 6) ≠ eqCong (abAlg (ZMod 6)) := by
  intro e
  have h : (diff (3 : ZMod 6)).rel (3 : ZMod 6) (0 : ZMod 6) := ⟨1, by decide⟩
  exact (by decide : ¬ (3 : ZMod 6) = 0) ((eq_eqCong_iff _).mp e _ _ h)

lemma two_six_ne : diff (2 : ZMod 6) ≠ eqCong (abAlg (ZMod 6)) := by
  intro e
  have h : (diff (2 : ZMod 6)).rel (2 : ZMod 6) (0 : ZMod 6) := ⟨1, by decide⟩
  exact (by decide : ¬ (2 : ZMod 6) = 0) ((eq_eqCong_iff _).mp e _ _ h)

/-- Two congruences other than equality that meet in equality. -/
lemma not_irreducible_of_pair {σ : Signature} {A : Alg σ} {α β : Cong A}
    (e : inter {α, β} = eqCong A) (hα : α ≠ eqCong A) (hβ : β ≠ eqCong A) : ¬ Irreducible A := by
  intro h
  obtain ⟨γ, rfl | rfl, hγ⟩ := h _ e
  · exact hα hγ
  · exact hβ hγ

/-! ## Two chains -/

/-- The relation that holds always. -/
def full {σ : Signature} (A : Alg σ) : Cong A :=
  ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, fun _ _ _ _ => trivial⟩

/-- The chain `0 < 1` has only two congruences. -/
lemma chain_two (α : Cong (latAlg (Fin 2))) : α = eqCong _ ∨ α = full _ := by
  by_cases h : α.rel (0 : Fin 2) (1 : Fin 2)
  · refine Or.inr (cong_ext fun (a b : Fin 2) => iff_of_true ?_ trivial)
    fin_cases a <;> fin_cases b
    · exact α.equiv.refl _
    · exact h
    · exact α.equiv.symm h
    · exact α.equiv.refl _
  · refine Or.inl ((eq_eqCong_iff α).mpr fun (a b : Fin 2) r => ?_)
    fin_cases a <;> fin_cases b
    · rfl
    · exact (h r).elim
    · exact (h (α.equiv.symm r)).elim
    · rfl

lemma full_ne : full (latAlg (Fin 2)) ≠ eqCong _ := fun e =>
  (by decide : ¬ (0 : Fin 2) = 1) ((eq_eqCong_iff _).mp e (0 : Fin 2) (1 : Fin 2) trivial)

lemma lower_ne : lower ≠ eqCong _ := fun e =>
  (by decide : ¬ (0 : Fin 3) = 1)
    ((eq_eqCong_iff _).mp e (0 : Fin 3) (1 : Fin 3) ((lower_rel 0 1).mpr (by decide)))

lemma upper_ne : upper ≠ eqCong _ := fun e =>
  (by decide : ¬ (1 : Fin 3) = 2)
    ((eq_eqCong_iff _).mp e (1 : Fin 3) (2 : Fin 3) ((upper_rel 1 2).mpr (by decide)))

lemma chain_inter : inter {lower, upper} = eqCong (latAlg (Fin 3)) := by
  refine (eq_eqCong_iff _).mpr fun (a b : Fin 3) h => ?_
  have hl := (lower_rel a b).mp (h _ (Or.inl rfl))
  have hu := (upper_rel a b).mp (h _ (Or.inr rfl))
  exact (by decide : ∀ a b : Fin 3, (a = 2 ↔ b = 2) → (a = 0 ↔ b = 0) → a = b) a b hl hu

/-- The first component is `0, 0, 1` with the kernel `lower`, the second is `0, 1, 1` with the
kernel `upper`. -/
def place : Hom (latAlg (Fin 3)) (prod fun _ : Fin 2 => latAlg (Fin 2)) :=
  tuple ![monoHom ![0, 0, 1] (by unfold Monotone; decide),
    monoHom ![0, 1, 1] (by unfold Monotone; decide)]

lemma place_kernels : ker (component place 0) = lower ∧ ker (component place 1) = upper :=
  ⟨rfl, rfl⟩

lemma place_values : (place (0 : Fin 3) 0 = (0 : Fin 2) ∧ place (0 : Fin 3) 1 = (0 : Fin 2)) ∧
    (place (1 : Fin 3) 0 = (0 : Fin 2) ∧ place (1 : Fin 3) 1 = (1 : Fin 2)) ∧
    (place (2 : Fin 3) 0 = (1 : Fin 2) ∧ place (2 : Fin 3) 1 = (1 : Fin 2)) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

lemma place_representation : IsRepresentation place := by
  constructor
  · refine (injective_iff_inter place).mpr ?_
    rw [← chain_inter]
    congr 1
    ext γ
    rw [Set.mem_range, Fin.exists_fin_two, place_kernels.1, place_kernels.2, eq_comm (a := lower),
      eq_comm (a := upper)]
    rfl
  · refine (isSubdirect_range place).mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · exact (by decide : Function.Surjective (![0, 0, 1] : Fin 3 → Fin 2))
    · exact (by decide : Function.Surjective (![0, 1, 1] : Fin 3 → Fin 2))

/-- The place `(1, 0)`, and only this one, stays empty. -/
lemma place_empty (i j : Fin 2) :
    (∃ x : Fin 3, place x 0 = i ∧ place x 1 = j) ↔ ¬ (i = 1 ∧ j = 0) := by
  change (∃ x, (![0, 0, 1] : Fin 3 → Fin 2) x = i ∧ (![0, 1, 1] : Fin 3 → Fin 2) x = j) ↔ _
  revert i j; decide

/-- As `3` is a prime number, an algebra with three elements is not a product of two algebras with
at least two elements each. -/
lemma prime_not_product {σ : Signature} {A : Alg σ} (h : Nat.card A = 3) (B : Alg.{_, u} σ)
    (C : Alg.{_, v} σ) (hB : Nontrivial B) (hC : Nontrivial C) : ¬ Isomorphic A (times B C) := by
  rintro ⟨f, hf⟩
  have e : Nat.card B * Nat.card C = 3 :=
    (Nat.card_prod B C).symm.trans ((Nat.card_congr (Equiv.ofBijective f hf)).symm.trans h)
  rcases (Nat.dvd_prime Nat.prime_three).mp ⟨_, e.symm⟩ with k | k
  · exact not_subsingleton B (Nat.card_eq_one_iff_unique.mp k).1
  · rw [k] at e
    exact not_subsingleton C (Nat.card_eq_one_iff_unique.mp (by omega)).1

/-- `alg.structures.eg-four-and-six`. The group `ZMod 4`: its subgroups are `{0}`, `{0, 2}` and
`ZMod 4`, the congruences are `diff 0`, `diff 2`, `diff 1`, which belong to them, every congruence
except equality relates `0` and `2`, `diff 2` is the least of them, `ZMod 4` is subdirectly
irreducible, and it has a proper quotient with two elements. The group `ZMod 6`: `{0, 3}` and
`{0, 2, 4}` meet in `0`, the two congruences meet in equality, `ZMod 6` is not subdirectly
irreducible, and the remainders modulo `3` and `2` determine an element. The chain `0 < 1` has two
congruences and is subdirectly irreducible. The chain `0 < 1 < 2` is not; it sits in
`{0, 1} × {0, 1}` as `(0,0), (0,1), (1,1)`, a subdirect product in which `(1, 0)` is empty, and is
not isomorphic to a product of two algebras with at least two elements each. -/
theorem eg_four_and_six :
    -- the group with four elements
    ((∀ H : AddSubgroup (ZMod 4), (H : Set (ZMod 4)) = {0} ∨ (H : Set (ZMod 4)) = {0, 2} ∨
        (H : Set (ZMod 4)) = Set.univ) ∧
      (∀ γ : Cong (abAlg (ZMod 4)), γ = eqCong _ ∨ γ = diff (2 : ZMod 4) ∨ γ = full _) ∧
      ({x : ZMod 4 | (eqCong (abAlg (ZMod 4))).rel x (0 : ZMod 4)} = {0} ∧
        {x : ZMod 4 | (diff (2 : ZMod 4)).rel x (0 : ZMod 4)} = {0, 2} ∧
        {x : ZMod 4 | (full (abAlg (ZMod 4))).rel x (0 : ZMod 4)} = Set.univ) ∧
      (∀ H : AddSubgroup (ZMod 4), H ≠ ⊥ → (2 : ZMod 4) ∈ H) ∧
      (∀ γ : Cong (abAlg (ZMod 4)), γ ≠ eqCong _ → γ.rel (0 : ZMod 4) (2 : ZMod 4)) ∧
      (diff (2 : ZMod 4) ≠ eqCong (abAlg (ZMod 4)) ∧
        ∀ γ : Cong (abAlg (ZMod 4)), γ ≠ eqCong _ → diff (2 : ZMod 4) ≤ γ) ∧
      Irreducible (abAlg (ZMod 4)) ∧
      Nat.card (diff (2 : ZMod 4)).quotient = 2 ∧
      ∀ S : Set (Cong (abAlg (ZMod 4))), (∀ γ ∈ S, γ ≠ eqCong _) →
        ∀ γ ∈ S, γ.proj (0 : ZMod 4) = γ.proj (2 : ZMod 4)) ∧
    -- the group with six elements
    ((∃ H K : AddSubgroup (ZMod 6), (H : Set (ZMod 6)) = {0, 3} ∧ (K : Set (ZMod 6)) = {0, 2, 4} ∧
        H ⊓ K = ⊥ ∧ congSubgroup (diff (3 : ZMod 6)) = H ∧ congSubgroup (diff (2 : ZMod 6)) = K) ∧
      inter {diff (3 : ZMod 6), diff (2 : ZMod 6)} = eqCong (abAlg (ZMod 6)) ∧
      diff (3 : ZMod 6) ≠ eqCong (abAlg (ZMod 6)) ∧ diff (2 : ZMod 6) ≠ eqCong (abAlg (ZMod 6)) ∧
      ¬ Irreducible (abAlg (ZMod 6)) ∧
      ∀ a b : ZMod 6, a.val % 3 = b.val % 3 → a.val % 2 = b.val % 2 → a = b) ∧
    -- the chain with two elements
    ((∀ α : Cong (latAlg (Fin 2)), α = eqCong _ ∨ α = full _) ∧
      full (latAlg (Fin 2)) ≠ eqCong _ ∧ Irreducible (latAlg (Fin 2))) ∧
    -- the chain with three elements
    ((∀ x y : Fin 3, lower.rel x y ↔ (x = 2 ↔ y = 2)) ∧
      (∀ x y : Fin 3, upper.rel x y ↔ (x = 0 ↔ y = 0)) ∧
      inter {lower, upper} = eqCong (latAlg (Fin 3)) ∧ lower ≠ eqCong _ ∧ upper ≠ eqCong _ ∧
      ¬ Irreducible (latAlg (Fin 3)) ∧
      ((place (0 : Fin 3) 0 = (0 : Fin 2) ∧ place (0 : Fin 3) 1 = (0 : Fin 2)) ∧
        (place (1 : Fin 3) 0 = (0 : Fin 2) ∧ place (1 : Fin 3) 1 = (1 : Fin 2)) ∧
        (place (2 : Fin 3) 0 = (1 : Fin 2) ∧ place (2 : Fin 3) 1 = (1 : Fin 2))) ∧
      IsRepresentation place ∧
      (∀ i j : Fin 2, (∃ x : Fin 3, place x 0 = i ∧ place x 1 = j) ↔ ¬ (i = 1 ∧ j = 0)) ∧
      ∀ (B : Alg.{0, u} latSig) (C : Alg.{0, v} latSig), Nontrivial B → Nontrivial C →
        ¬ Isomorphic (latAlg (Fin 3)) (times B C)) := by
  have rel (γ : Cong (abAlg (ZMod 4))) (h : γ ≠ eqCong _) := γ.equiv.symm (two_rel γ h)
  refine ⟨⟨fun H => ?_, fun γ => ?_, ⟨rfl, ?_, Set.eq_univ_of_forall fun _ => trivial⟩, two_mem, rel,
      ⟨two_ne, two_least⟩, (irreducible_iff_least _).mpr ⟨_, two_ne, two_least⟩,
      card_quotient _ two_quotient, fun S hS γ h => (γ.proj_eq _ _).mpr (rel γ (hS γ h))⟩,
    ⟨⟨_, _, three_six_set, two_six_set, six_meet, congSubgroup_diff _, congSubgroup_diff _⟩,
      six_inter, three_six_ne, two_six_ne, not_irreducible_of_pair six_inter three_six_ne two_six_ne,
      by decide⟩,
    ⟨chain_two, full_ne, (irreducible_iff_least _).mpr ⟨_, full_ne, fun β h => ?_⟩⟩,
    lower_rel, upper_rel, chain_inter, lower_ne, upper_ne,
    not_irreducible_of_pair chain_inter lower_ne upper_ne, place_values, place_representation,
    place_empty, prime_not_product (Nat.card_fin 3)⟩
  · rcases subgroups_four H with rfl | rfl | rfl
    · exact Or.inl zero_set
    · exact Or.inr (Or.inl two_set)
    · exact Or.inr (Or.inr one_set)
  · rcases congruences_four γ with h | h | h
    · exact Or.inl (h.trans diff_zero)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h.trans
        (cong_ext fun a b => iff_of_true (diff_one (n := 4) a b) trivial)))
  · rw [← two_set, ← congSubgroup_diff]
    rfl
  · rw [(chain_two β).resolve_left h]

end Arche.Lessons.First.W2Structures.Pieces
