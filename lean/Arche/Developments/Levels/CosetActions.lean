import Mathlib

/-!
Certificates for the claims of the essay `docs/proposals/narrative/pages/coset-actions.md`
(claims in `docs/proposals/narrative/mathematics/coset-actions.yaml`).

The places left, middle, right are `0, 1, 2 : Fin 3`. A move is an element `g` of
`S3 = Equiv.Perm (Fin 3)`: it carries what stands at the place `x` to the place `g x`.
-/

namespace Arche.Developments.Levels.CosetActions

open Equiv Pointwise

/-- The six moves of three cups. -/
abbrev S3 := Perm (Fin 3)

/-- The moves that bring a ball at `x` back to `x`. -/
abbrev stab (x : Fin 3) : Subgroup S3 := MulAction.stabilizer S3 x

/-- The passage "The ball": for each place exactly two moves carry `0` there, those that fix `0`
are exactly the elements of a subgroup, and those that carry `0` to `y` are a left coset of it. -/
theorem m1 :
    (∀ y : Fin 3, Nat.card {g : S3 // g 0 = y} = 2) ∧
    ∃ H : Subgroup S3, (∀ g : S3, g ∈ H ↔ g 0 = 0) ∧
      ∀ y : Fin 3, ∃ a : S3, {g : S3 | g 0 = y} = a • (H : Set S3) := by
  refine ⟨?_, stab 0, fun g => Iff.rfl, fun y => ⟨swap 0 y, ?_⟩⟩
  · simp only [Nat.card_eq_fintype_card]
    decide
  · ext g
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change g 0 = y ↔ (swap 0 y)⁻¹ (g 0) = 0
    rw [Perm.inv_eq_iff_eq, swap_apply_left]

/-- The sets of moves that contain `1` and are closed under products. -/
private def closedSets : Finset (Finset S3) :=
  Finset.univ.filter fun s => 1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s

/-- Two such sets with equally many elements are conjugate: a finite check. -/
private lemma conj_of_card : ∀ s ∈ closedSets, ∀ t ∈ closedSets, s.card = t.card →
      ∃ g : S3, s.image (fun x => g * x * g⁻¹) = t := by
  decide +kernel

private lemma conj_iff (S T : Subgroup S3) :
    (∃ g : S3, MulAut.conj g • S = T) ↔ S.index = T.index := by
  classical
  constructor
  · rintro ⟨g, rfl⟩
    exact (Subgroup.index_map_equiv S (MulAut.conj g)).symm
  · intro h
    have hc : Nat.card S = Nat.card T := by
      have h1 := S.card_mul_index
      have h2 := T.card_mul_index
      rw [h, ← h2] at h1
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero T.index_ne_zero_of_finite) h1
    have key := conj_of_card (Finset.univ.filter (· ∈ S))
      (by simpa [closedSets] using fun a ha b hb => S.mul_mem ha hb)
      (Finset.univ.filter (· ∈ T))
      (by simpa [closedSets] using fun a ha b hb => T.mul_mem ha hb)
      (by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card]
        exact hc)
    obtain ⟨g, hg⟩ := key
    refine ⟨g, ?_⟩
    ext x
    have := Finset.ext_iff.mp hg x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at this
    rw [← this, Subgroup.mem_smul_pointwise_iff_exists]
    rfl

private lemma stab_index (x : Fin 3) : (stab x).index = 3 := by
  have h : Nat.card (stab x) = 2 := by
    change Nat.card {g : S3 // g x = x} = 2
    rw [Nat.card_eq_fintype_card]
    revert x; decide
  have h1 := (stab x).card_mul_index
  rw [h, Nat.card_eq_fintype_card, show Fintype.card S3 = 6 from by decide] at h1
  omega

private lemma index_range : Set.range (fun S : Subgroup S3 => S.index) = {6, 3, 2, 1} := by
  have h6 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  ext n
  constructor
  · rintro ⟨S, rfl⟩
    have h : S.index ∣ 6 := h6 ▸ S.index_dvd_card
    have : S.index ∈ Nat.divisors 6 := Nat.mem_divisors.mpr ⟨h, by norm_num⟩
    rw [show Nat.divisors 6 = {6, 3, 2, 1} from by decide] at this
    simpa using this
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⊥, Subgroup.index_bot.trans h6⟩
    · exact ⟨stab 0, stab_index 0⟩
    · exact ⟨alternatingGroup (Fin 3), alternatingGroup.index_eq_two⟩
    · exact ⟨⊤, Subgroup.index_top⟩

/-- The passage "Another place to begin": the stabilisers of the three places are pairwise
different and pairwise conjugate. Two subgroups of `S3` are conjugate exactly when they have the
same index, the indices that occur are `6, 3, 2, 1`, and the number of conjugacy classes of
subgroups (orbits of `S3` acting by conjugation on its subgroups) is four. -/
theorem m2 :
    (∀ x y : Fin 3, x ≠ y → stab x ≠ stab y) ∧
    (∀ x y : Fin 3, ∃ g : S3, MulAut.conj g • stab x = stab y) ∧
    (∀ S T : Subgroup S3, (∃ g : S3, MulAut.conj g • S = T) ↔ S.index = T.index) ∧
    Set.range (fun S : Subgroup S3 => S.index) = {6, 3, 2, 1} ∧
    {C : Set (Subgroup S3) | ∃ S, C = {T | ∃ g : S3, MulAut.conj g • S = T}}.ncard = 4 := by
  refine ⟨?_, fun x y => (conj_iff _ _).mpr (by rw [stab_index, stab_index]), conj_iff,
    index_range, ?_⟩
  · intro x y hxy h
    have key : ∀ x y : Fin 3, x ≠ y → ∃ g : S3, g x = x ∧ g y ≠ y := by decide
    obtain ⟨g, h1, h2⟩ := key x y hxy
    have : g ∈ stab x := h1
    rw [h] at this
    exact h2 this
  · have e : {C : Set (Subgroup S3) | ∃ S, C = {T | ∃ g : S3, MulAut.conj g • S = T}} =
        (fun n : ℕ => {T : Subgroup S3 | n = T.index}) ''
          Set.range (fun S : Subgroup S3 => S.index) := by
      ext C
      constructor
      · rintro ⟨S, rfl⟩
        exact ⟨S.index, ⟨S, rfl⟩, Set.ext fun T => (conj_iff S T).symm⟩
      · rintro ⟨_, ⟨S, rfl⟩, rfl⟩
        exact ⟨S, Set.ext fun T => (conj_iff S T).symm⟩
    rw [e, Set.InjOn.ncard_image, index_range]
    · rw [show ({6, 3, 2, 1} : Set ℕ) = (({6, 3, 2, 1} : Finset ℕ) : Set ℕ) by simp,
        Set.ncard_coe_finset]
      decide
    · rintro _ ⟨S, rfl⟩ n _ h
      have : S ∈ {T : Subgroup S3 | n = T.index} := by
        rw [← show {T : Subgroup S3 | S.index = T.index} = {T | n = T.index} from h]
        rfl
      exact (show n = S.index from this).symm

/-- The passage "What a watcher forgets": exactly three moves are even, a move that fixes all three
places is the identity, and so is already a move that fixes both `0` and `1`. -/
theorem m3 :
    Nat.card {g : S3 // Perm.sign g = 1} = 3 ∧
    (∀ g : S3, (∀ y : Fin 3, g y = y) ↔ g = 1) ∧
    (∀ g : S3, (g 0 = 0 ∧ g 1 = 1) ↔ g = 1) := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- The passage "Who can tell whom": the place of the ball does not determine the sign of the move.
The full arrangement determines both; it is read here first as `g` itself, and then as what one
sees, namely at each place `y` the colour `g⁻¹ y` of the cup that now stands there. -/
theorem m4 :
    (¬ ∃ f : Fin 3 → ℤˣ, ∀ g : S3, f (g 0) = Perm.sign g) ∧
    (∃ (p : S3 → Fin 3) (s : S3 → ℤˣ), ∀ g : S3, p g = g 0 ∧ s g = Perm.sign g) ∧
    (∃ (p : (Fin 3 → Fin 3) → Fin 3) (s : (Fin 3 → Fin 3) → ℤˣ),
      ∀ g : S3, p (fun y => g⁻¹ y) = g 0 ∧ s (fun y => g⁻¹ y) = Perm.sign g) := by
  refine ⟨?_, ⟨fun g => g 0, fun g => Perm.sign g, fun g => ⟨rfl, rfl⟩⟩, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 := hf 1
    have h2 := hf (swap 1 2)
    rw [show (swap (1 : Fin 3) 2) 0 = (1 : S3) 0 from by decide, h1] at h2
    exact absurd h2 (by decide)
  · have hinj : Function.Injective (fun (g : S3) (y : Fin 3) => g⁻¹ y) := fun g h e =>
      inv_injective (Equiv.ext (congrFun e))
    exact ⟨fun c => Function.invFun (fun (g : S3) (y : Fin 3) => g⁻¹ y) c 0,
      fun c => Perm.sign (Function.invFun (fun (g : S3) (y : Fin 3) => g⁻¹ y) c),
      fun g => by simp only [Function.leftInverse_invFun hinj g, and_self]⟩

/-- The passage "Moving and painting": the maps `S3 → S3` (no bijectivity assumed) that commute with
all left multiplications are exactly the right multiplications, and there are six of them. The only
map from the places to themselves that commutes with every move is the identity. -/
theorem m5 :
    {f : S3 → S3 | ∀ g x : S3, f (g * x) = g * f x} = Set.range (fun a x : S3 => x * a) ∧
    {f : S3 → S3 | ∀ g x : S3, f (g * x) = g * f x}.ncard = 6 ∧
    {f : Fin 3 → Fin 3 | ∀ (g : S3) (x : Fin 3), f (g x) = g (f x)} = {id} := by
  have h : {f : S3 → S3 | ∀ g x : S3, f (g * x) = g * f x} =
      Set.range (fun a x : S3 => x * a) := by
    ext f
    constructor
    · intro hf
      exact ⟨f 1, funext fun x => by simpa using (hf x 1).symm⟩
    · rintro ⟨a, rfl⟩ g x
      exact mul_assoc g x a
  refine ⟨h, ?_, ?_⟩
  · have hinj : Function.Injective (fun a x : S3 => x * a) := fun a b e => by
      simpa using congrFun e 1
    rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card]
    decide
  · ext f
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hf
      have key : ∀ x z : Fin 3, (∀ g : S3, g x = x → g z = z) → z = x := by decide
      exact funext fun x => key x (f x) fun g hg => by rw [← hf g x, hg]
    · rintro rfl g x
      rfl

/-- The passage "Two balls": `S3` moves pairs of places by `g • (a, b) = (g a, g b)`. There are nine
pairs; two pairs lie in one orbit exactly when both or neither have equal entries, so the orbits are
the three pairs `(a, a)` and the six pairs with different entries, and they are two in number. On
the six, for any two there is exactly one move from the one to the other. The three correspond to
the places by a bijection that commutes with every move. -/
theorem m6 :
    (∀ (g : S3) (a b : Fin 3), g • (a, b) = (g a, g b)) ∧
    Nat.card (Fin 3 × Fin 3) = 9 ∧
    Set.range (fun p : Fin 3 × Fin 3 => MulAction.orbit S3 p) =
      {{p | p.1 = p.2}, {p | p.1 ≠ p.2}} ∧
    (Set.range (fun p : Fin 3 × Fin 3 => MulAction.orbit S3 p)).ncard = 2 ∧
    {p : Fin 3 × Fin 3 | p.1 = p.2}.ncard = 3 ∧
    {p : Fin 3 × Fin 3 | p.1 ≠ p.2}.ncard = 6 ∧
    (∀ p q : Fin 3 × Fin 3, p.1 ≠ p.2 → q.1 ≠ q.2 → ∃! g : S3, g • p = q) ∧
    ∃ e : Fin 3 ≃ {p : Fin 3 × Fin 3 // p.1 = p.2},
      ∀ (g : S3) (a : Fin 3), (e (g a) : Fin 3 × Fin 3) = g • (e a : Fin 3 × Fin 3) := by
  have horb : ∀ p q : Fin 3 × Fin 3, (∃ g : S3, g • p = q) ↔ (p.1 = p.2 ↔ q.1 = q.2) := by
    decide +kernel
  have hd (p : Fin 3 × Fin 3) (h : p.1 = p.2) : MulAction.orbit S3 p = {p | p.1 = p.2} := by
    ext q
    exact (horb p q).trans (by simp [h])
  have ho (p : Fin 3 × Fin 3) (h : p.1 ≠ p.2) : MulAction.orbit S3 p = {p | p.1 ≠ p.2} := by
    ext q
    exact (horb p q).trans (by simp [h])
  have hr : Set.range (fun p : Fin 3 × Fin 3 => MulAction.orbit S3 p) =
      {{p | p.1 = p.2}, {p | p.1 ≠ p.2}} := by
    ext C
    constructor
    · rintro ⟨p, rfl⟩
      by_cases h : p.1 = p.2
      · exact Or.inl (hd p h)
      · exact Or.inr (ho p h)
    · rintro (rfl | rfl)
      · exact ⟨(0, 0), hd _ rfl⟩
      · exact ⟨(0, 1), ho _ (by decide)⟩
  refine ⟨fun _ _ _ => rfl, by simp, hr, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, Set.ncard_pair]
    intro h
    have : ((0, 0) : Fin 3 × Fin 3) ∈ {p : Fin 3 × Fin 3 | p.1 ≠ p.2} := h ▸ rfl
    exact this rfl
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    decide
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    decide
  · have key : ∀ p q : Fin 3 × Fin 3, p.1 ≠ p.2 → q.1 ≠ q.2 →
        ∃ g : S3, g • p = q ∧ ∀ g' : S3, g' • p = q → g' = g := by decide +kernel
    exact key
  · exact ⟨⟨fun a => ⟨(a, a), rfl⟩, fun p => p.1.1, fun _ => rfl,
      fun p => Subtype.ext (Prod.ext rfl p.2)⟩, fun _ _ => rfl⟩

end Arche.Developments.Levels.CosetActions

#print axioms Arche.Developments.Levels.CosetActions.m1
#print axioms Arche.Developments.Levels.CosetActions.m2
#print axioms Arche.Developments.Levels.CosetActions.m3
#print axioms Arche.Developments.Levels.CosetActions.m4
#print axioms Arche.Developments.Levels.CosetActions.m5
#print axioms Arche.Developments.Levels.CosetActions.m6
