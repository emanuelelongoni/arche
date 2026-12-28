import Arche.Drills.Items.PiecesOfActions

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Transitive

open MulAction Arche.Drills.Items.PiecesOfActions

variable (X : Type*) [MulAction S3 X] [Finite X] [Nonempty X] [IsPretransitive S3 X]

omit [Nonempty X] [IsPretransitive S3 X] in
private lemma uniform (g : S3) (P : Prop) [Decidable P]
    (h : ∀ x : X, g ∈ stabilizer S3 x ↔ P) :
    fixed X g = if P then Nat.card X else 0 := by
  classical
  let := Fintype.ofFinite X
  have H (x : X) : g • x = x ↔ P := h x
  rw [fixed, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hp : P <;> simp [H, hp, Nat.card_eq_fintype_card]

omit [Finite X] in
/-- On three points, match the orbit with the natural action. Conjugacy of
the two point stabilizers follows from their equal index. -/
private lemma three (size : Nat.card X = 3) (g : S3) :
    fixed X g = if g = 1 then 3 else if g ^ 2 = 1 then 1 else 0 := by
  have subX : Subsingleton (Orbits S3 X) :=
    (pretransitive_iff_subsingleton_quotient S3 X).mp inferInstance
  have subY : Subsingleton (Orbits S3 (Fin 3)) :=
    (pretransitive_iff_subsingleton_quotient S3 (Fin 3)).mp inferInstance
  let e : Orbits S3 X ≃ Orbits S3 (Fin 3) :=
    ⟨fun _ => orb S3 (0 : Fin 3), fun _ => orb S3 (Classical.arbitrary X),
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨b, equiv⟩ := iso_of_match e fun x y _ => s3_conj _ _ (by
    rw [index_stabilizer_of_transitive, index_stabilizer_of_transitive, size, Nat.card_fin])
  have calc3 : ∀ s : S3, Fintype.card {i : Fin 3 // s • i = i} =
      if s = 1 then 3 else if s ^ 2 = 1 then 1 else 0 := by decide
  rw [← calc3 g, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (b.subtypeEquiv fun x => by
    change g • x = x ↔ g • b x = b x
    rw [← equiv, b.injective.eq_iff])

/-- The fixed point counts for each of the four possible transitive actions of S₃. -/
theorem marks (g : S3) :
    fixed X g = (if Nat.card X = 1 then 1 else 0) +
      (if Nat.card X = 2 then (if g ^ 3 = 1 then 2 else 0) else 0) +
      (if Nat.card X = 3 then (if g = 1 then 3 else if g ^ 2 = 1 then 1 else 0) else 0) +
      (if Nat.card X = 6 then (if g = 1 then 6 else 0) else 0) := by
  have prod (x : X) : Nat.card X * Nat.card (stabilizer S3 x) = 6 := by
    rw [← index_stabilizer_of_transitive S3 x, Subgroup.index_mul_card, card_s3]
  have dvd := index_mem card_s3 (stabilizer S3 (Classical.arbitrary X))
  rw [index_stabilizer_of_transitive] at dvd
  have cases : Nat.card X ∈ Nat.divisors 6 := Nat.mem_divisors.mpr ⟨dvd, by decide⟩
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at cases
  simp only [Finset.mem_insert, Finset.mem_singleton] at cases
  rcases cases with h | h | h | h
  · have mem (x : X) : g ∈ stabilizer S3 x ↔ True := by
      have := prod x
      rw [h, one_mul] at this
      rw [Subgroup.eq_top_of_card_eq _ (this.trans card_s3.symm)]
      simp
    simp [uniform X g True mem, h]
  · have mem (x : X) : g ∈ stabilizer S3 x ↔ g ^ 3 = 1 := by
      have hx := prod x
      rw [h] at hx
      let H := stabilizer S3 x
      have size : Nat.card H = 3 := by change Nat.card (stabilizer S3 x) = 3; omega
      have sub : (H : Set S3) ⊆ {s | s ^ 3 = 1} := by
        intro s hs
        have pow := pow_card_eq_one' (x := (⟨s, hs⟩ : H))
        rw [size] at pow
        exact congrArg Subtype.val pow
      have count : ({s : S3 | s ^ 3 = 1}).ncard = 3 := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        decide
      have eq := Set.eq_of_subset_of_ncard_le sub (by
        rw [count, ← Nat.card_coe_set_eq]; exact size.ge) (Set.toFinite _)
      exact Set.ext_iff.mp eq g
    simp [uniform X g _ mem, h]
  · simp [three X h g, h]
  · have mem (x : X) : g ∈ stabilizer S3 x ↔ g = 1 := by
      have hx := prod x
      rw [h] at hx
      have size : Nat.card (stabilizer S3 x) = 1 := by omega
      rw [Subgroup.card_eq_one.mp size, Subgroup.mem_bot]
    simp [uniform X g _ mem, h]

end Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Transitive
