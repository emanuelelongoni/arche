import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# A conjugate inside a subgroup, and the relation defined by a subset of a group
-/

namespace Arche.Lessons.GroupProofs.Order.ConjugatesAndSubsetRelations

open scoped Pointwise

universe u

section Conjugates

variable {G : Type u} [Group G]

/-- The conjugate `gHg⁻¹`, the image of `H` under `x ↦ gxg⁻¹`. -/
def conj (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

theorem coe_conj (g : G) (H : Subgroup G) :
    (conj g H : Set G) = (fun x => g * x * g⁻¹) '' (H : Set G) := rfl

theorem mem_conj {g y : G} {H : Subgroup G} : y ∈ conj g H ↔ ∃ h ∈ H, g * h * g⁻¹ = y := Iff.rfl

theorem conj_one (H : Subgroup G) : conj 1 H = H := by
  ext y; simp [mem_conj]

theorem conj_mul (a b : G) (H : Subgroup G) : conj (a * b) H = conj a (conj b H) := by
  ext y
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨b * h * b⁻¹, ⟨h, hh, rfl⟩, by simp [mul_assoc]⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h, hh, by simp [mul_assoc]⟩

/-- Conjugation preserves inclusion. -/
theorem conj_mono (g : G) {H K : Subgroup G} (h : H ≤ K) : conj g H ≤ conj g K := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

/-- The consequence: if no conjugate of `H` lies properly inside `H`, then comparable conjugates
of `H` are equal. Conjugate by `y⁻¹`, use the equality, and conjugate back. -/
theorem comparable_conjugates {H : Subgroup G} (h : ∀ g : G, conj g H ≤ H → conj g H = H)
    (x y : G) (le : conj x H ≤ conj y H) : conj x H = conj y H := by
  have h1 : conj (y⁻¹ * x) H ≤ H := by
    have := conj_mono y⁻¹ le
    rwa [← conj_mul, ← conj_mul, inv_mul_cancel, conj_one] at this
  have h2 := congrArg (conj y) (h _ h1)
  rwa [← conj_mul, mul_inv_cancel_left] at h2

/-- `g^k H g^{-k} ⊆ H` for every `k ≥ 0`, by induction. -/
theorem iterate_inside {g : G} {H : Subgroup G} (h : conj g H ≤ H) (k : ℕ) :
    conj (g ^ k) H ≤ H := by
  induction k with
  | zero => rw [pow_zero, conj_one]
  | succ k ih =>
    rw [pow_succ', conj_mul]
    exact (conj_mono g ih).trans h

/-- `grp.order.conjugates-form-antichain.proof-iterate-until-the-identity`. If `g^n = e` with
`n ≥ 1`, then `g⁻¹ = g^(n-1)`, so conjugation by `g⁻¹` also pushes `H` inside itself, and conjugating
by `g` gives the reverse inclusion. -/
theorem conjugates_by_finite_order :
    (∀ (H : Subgroup G) (g : G), IsOfFinOrder g → conj g H ≤ H → conj g H = H) ∧
    ((∀ g : G, IsOfFinOrder g) → ∀ (H : Subgroup G) (x y : G),
      conj x H ≠ conj y H → ¬ conj x H ≤ conj y H ∧ ¬ conj y H ≤ conj x H) := by
  have c : ∀ (H : Subgroup G) (g : G), IsOfFinOrder g → conj g H ≤ H → conj g H = H := by
    intro H g fin h
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
    have inv : g⁻¹ = g ^ (n - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hn, e]
    have h1 : conj g⁻¹ H ≤ H := inv ▸ iterate_inside h (n - 1)
    have h2 := conj_mono g h1
    rw [← conj_mul, mul_inv_cancel, conj_one] at h2
    exact le_antisymm h h2
  refine ⟨c, fun tor H x y ne => ⟨fun le => ne ?_, fun le => ne ?_⟩⟩
  · exact comparable_conjugates (fun g => c H g (tor g)) x y le
  · exact (comparable_conjugates (fun g => c H g (tor g)) y x le).symm

/-- Case (b): `c(xH) = c(x)K`, so `c` induces a bijection of the left cosets of `H` with those of
`K = gHg⁻¹`. -/
theorem index_conj (g : G) (H : Subgroup G) : (conj g H).index = H.index := by
  have key : ∀ x y : G, (x : G ⧸ H) = y ↔
      ((g * x * g⁻¹ : G) : G ⧸ conj g H) = (g * y * g⁻¹ : G) := by
    intro x y
    rw [QuotientGroup.eq, QuotientGroup.eq, mem_conj]
    constructor
    · intro h
      exact ⟨x⁻¹ * y, h, by group⟩
    · rintro ⟨h, hh, e⟩
      have : x⁻¹ * y = h := by
        have e' : g * h * g⁻¹ = g * (x⁻¹ * y) * g⁻¹ := by rw [e]; group
        exact (mul_left_cancel (mul_right_cancel e')).symm
      rwa [this]
  let f : G ⧸ H → G ⧸ conj g H :=
    Quotient.lift (fun x : G => ((g * x * g⁻¹ : G) : G ⧸ conj g H)) fun x y h =>
      (key x y).mp (Quotient.sound h)
  have bij : Function.Bijective f := by
    constructor
    · intro a b
      induction a using QuotientGroup.induction_on
      induction b using QuotientGroup.induction_on
      exact (key _ _).mpr
    · intro b
      induction b using QuotientGroup.induction_on with
      | H y =>
        refine ⟨((g⁻¹ * y * g : G) : G ⧸ H), ?_⟩
        change ((g * (g⁻¹ * y * g) * g⁻¹ : G) : G ⧸ conj g H) = y
        rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group]
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm

/-- `grp.order.conjugates-form-antichain.proof-same-size-or-same-index`. The conjugate `K` has as
many elements as `H`, and the same index; so `K ⊆ H` forces `K = H` when `H` is finite, and
`[G:K] = [G:H][H:K]` forces it when the index is finite. -/
theorem conjugates_same_size_or_index (H : Subgroup G) (h : Finite H ∨ H.FiniteIndex) :
    (∀ g : G, conj g H ≤ H → conj g H = H) ∧
    ∀ x y : G, conj x H ≠ conj y H → ¬ conj x H ≤ conj y H ∧ ¬ conj y H ≤ conj x H := by
  have c : ∀ g : G, conj g H ≤ H → conj g H = H := by
    intro g le
    rcases h with fin | fin
    · have inj : Function.Injective fun x : G => g * x * g⁻¹ := fun a b e =>
        mul_left_cancel (mul_right_cancel e)
      have card : (conj g H : Set G).ncard = (H : Set G).ncard := by
        rw [coe_conj, Set.ncard_image_of_injective _ inj]
      exact SetLike.coe_injective
        (Set.eq_of_subset_of_ncard_le le card.ge (Set.toFinite (H : Set G)))
    · have mult := Subgroup.relIndex_mul_index le
      rw [index_conj] at mult
      have one : (conj g H).relIndex H = 1 :=
        Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero fin.index_ne_zero) (by rw [mult, one_mul])
      exact le_antisymm le (Subgroup.relIndex_eq_one.mp one)
  refine ⟨c, fun x y ne => ⟨fun le => ne ?_, fun le => ne ?_⟩⟩
  · exact comparable_conjugates c x y le
  · exact (comparable_conjugates c y x le).symm

end Conjugates

section SubsetRelation

variable {G : Type u} [Group G]

/-- `x ∼_H y` when `x⁻¹y ∈ H`, for any subset `H`. -/
def rel (H : Set G) (x y : G) : Prop := x⁻¹ * y ∈ H

theorem reflexive_iff (H : Set G) : (∀ x, rel H x x) ↔ (1 : G) ∈ H := by
  constructor
  · intro h
    have := h 1
    rwa [rel, inv_mul_cancel] at this
  · intro h x
    rwa [rel, inv_mul_cancel]

theorem from_one (H : Set G) (h : G) : rel H 1 h ↔ h ∈ H := by
  rw [rel, inv_one, one_mul]

theorem symmetric_iff (H : Set G) :
    (∀ x y, rel H x y → rel H y x) ↔ ∀ h ∈ H, h⁻¹ ∈ H := by
  constructor
  · intro s h hh
    have := s 1 h ((from_one H h).mpr hh)
    rwa [rel, mul_one] at this
  · intro inv x y hxy
    have := inv _ hxy
    rwa [mul_inv_rev, inv_inv] at this

theorem transitive_iff (H : Set G) :
    (∀ x y z, rel H x y → rel H y z → rel H x z) ↔ ∀ h ∈ H, ∀ k ∈ H, h * k ∈ H := by
  constructor
  · intro t h hh k hk
    have second : rel H h (h * k) := by rwa [rel, inv_mul_cancel_left]
    exact (from_one H _).mp (t 1 h (h * k) ((from_one H h).mpr hh) second)
  · intro mul x y z hxy hyz
    have := mul _ hxy _ hyz
    rwa [mul_assoc, mul_inv_cancel_left] at this

/-- `grp.order.equivalence-from-subset.proof-match-axiom-with-axiom`. Each property of the relation
is tested at pairs that start at `e`. Then the class of `x` is `xH`, the left cosets partition `G`,
and the class of `e` is `H`. -/
theorem equivalence_from_subset (H : Set G) :
    ((∀ x, rel H x x) ↔ (1 : G) ∈ H) ∧
    ((∀ x y, rel H x y → rel H y x) ↔ ∀ h ∈ H, h⁻¹ ∈ H) ∧
    ((∀ x y z, rel H x y → rel H y z → rel H x z) ↔ ∀ h ∈ H, ∀ k ∈ H, h * k ∈ H) ∧
    (Equivalence (rel H) ↔ ∃ K : Subgroup G, (K : Set G) = H) ∧
    (Equivalence (rel H) →
      (∀ x : G, {y | rel H x y} = x • H) ∧
      ((∀ C ∈ Set.range (fun x : G => x • H), C.Nonempty) ∧
        ∀ x : G, ∃! C, C ∈ Set.range (fun x : G => x • H) ∧ x ∈ C) ∧
      {y | rel H 1 y} = H) := by
  refine ⟨reflexive_iff H, symmetric_iff H, transitive_iff H, ⟨fun e => ?_, ?_⟩, fun e => ?_⟩
  · exact ⟨{ carrier := H
             one_mem' := (reflexive_iff H).mp e.refl
             inv_mem' := fun {h} hh => (symmetric_iff H).mp (fun _ _ => e.symm) h hh
             mul_mem' := fun {h k} hh hk =>
               (transitive_iff H).mp (fun _ _ _ => e.trans) h hh k hk }, rfl⟩
  · rintro ⟨K, rfl⟩
    have r := (reflexive_iff (K : Set G)).mpr K.one_mem
    have s := (symmetric_iff (K : Set G)).mpr fun _ h => K.inv_mem h
    have t := (transitive_iff (K : Set G)).mpr fun _ h _ k => K.mul_mem h k
    exact ⟨r, fun {x y} => s x y, fun {x y z} => t x y z⟩
  · have cls : ∀ x : G, {y | rel H x y} = x • H := by
      intro x
      ext y
      constructor
      · intro h
        exact ⟨x⁻¹ * y, h, mul_inv_cancel_left x y⟩
      · rintro ⟨h, hh, rfl⟩
        change x⁻¹ * (x * h) ∈ H
        rwa [inv_mul_cancel_left]
    refine ⟨cls, ⟨?_, fun x => ⟨x • H, ⟨⟨x, rfl⟩, ?_⟩, ?_⟩⟩, ?_⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨x, ?_⟩
      change x ∈ x • H
      rw [← cls]; exact e.refl x
    · rw [← cls]; exact e.refl x
    · rintro _ ⟨⟨z, rfl⟩, hx⟩
      have zx : rel H z x := by
        have : x ∈ {y | rel H z y} := (cls z).symm ▸ hx
        exact this
      change z • H = x • H
      rw [← cls, ← cls]
      ext y
      exact ⟨fun h => e.trans (e.symm zx) h, fun h => e.trans zx h⟩
    · ext y
      exact from_one H y

end SubsetRelation

end Arche.Lessons.GroupProofs.Order.ConjugatesAndSubsetRelations
