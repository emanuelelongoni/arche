import Arche.Lessons.Astra.NilpotentCentralSeries1.Products

namespace Arche.Lessons.Astra.NilpotentFiniteCharacterisation1.Series

open Subgroup Arche.Lessons.Astra.NilpotentCentralSeries1.Products

universe u v

private lemma lo {P Q : Type*} [Group P] [Group Q] (e : P ≃* Q) (n : ℕ) (x : P) :
    x ∈ lower P n ↔ e x ∈ lower Q n :=
  ⟨fun hx => lower_map e.toMonoidHom n hx, fun hx => by
    simpa using lower_map e.symm.toMonoidHom n hx⟩

private lemma up {P Q : Type*} [Group P] [Group Q] (e : P ≃* Q) (n : ℕ) (x : P) :
    x ∈ upperCentralSeries P n ↔ e x ∈ upperCentralSeries Q n := by
  rw [← comap_upperCentralSeries e n]
  rfl

private lemma components (ι : Type u) [Finite ι] (n : ℕ) :
    ∀ (A : ι → Type v) [∀ i, Group (A i)] (x : ∀ i, A i),
    (x ∈ lower (∀ i, A i) n ↔ ∀ i, x i ∈ lower (A i) n) ∧
    (x ∈ upperCentralSeries (∀ i, A i) n ↔ ∀ i, x i ∈ upperCentralSeries (A i) n) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro A _ x
    let f : (∀ i, A i) ≃* (∀ j, A (e j)) :=
      { (Equiv.piCongrLeft A e).symm with map_mul' := fun _ _ => rfl }
    rw [lo f, up f, (ih _ (f x)).1, (ih _ (f x)).2]
    constructor <;> symm <;> apply e.surjective.forall
  | h_empty =>
    intro A _ x
    rw [Subsingleton.elim x 1]
    simp
  | @h_option α _ ih =>
    intro A _ x
    let f : (∀ i, A i) ≃* A none × (∀ j, A (some j)) :=
      { Equiv.piOptionEquivProd with map_mul' := fun _ _ => rfl }
    rw [lo f, up f, binary_lower, Subgroup.mem_prod, binary,
      (ih _ (f x).2).1, (ih _ (f x).2).2]
    constructor <;> symm <;> apply Option.forall

variable {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)] {G : Type*} [Group G]

theorem series [Fintype ι] [∀ i, Group.IsNilpotent (A i)] (e : (∀ i, A i) ≃* G) :
    (pi Set.univ (fun i => center (A i))).map e.toMonoidHom = center G ∧
    (pi Set.univ (fun i => commutator (A i))).map e.toMonoidHom = commutator G ∧
    (∀ n, (pi Set.univ (fun i => lower (A i) n)).map e.toMonoidHom = lower G n) ∧
    (∀ n, (pi Set.univ (fun i => upperCentralSeries (A i) n)).map e.toMonoidHom =
      upperCentralSeries G n) ∧
    Group.nilpotencyClass G = Finset.univ.sup (fun i => Group.nilpotencyClass (A i)) := by
  have l (n : ℕ) : (pi Set.univ (fun i => lower (A i) n)).map e.toMonoidHom = lower G n := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← lo e, (components ι n A x).1]
    simp [mem_map, mem_pi]
  have u (n : ℕ) : (pi Set.univ (fun i => upperCentralSeries (A i) n)).map e.toMonoidHom =
      upperCentralSeries G n := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← up e, (components ι n A x).2]
    simp [mem_map, mem_pi]
  refine ⟨by simpa only [upperCentralSeries_one] using u 1,
    by simpa only [lower, top_lowerCentralSeries_one] using l 1, l, u, ?_⟩
  have : Group.IsNilpotent G := Group.nilpotent_of_mulEquiv e
  rw [← Group.nilpotencyClass_pi]
  exact le_antisymm (Group.nilpotencyClass_le_of_surjective e.toMonoidHom e.surjective)
    (Group.nilpotencyClass_le_of_surjective e.symm.toMonoidHom e.symm.surjective)

end Arche.Lessons.Astra.NilpotentFiniteCharacterisation1.Series
