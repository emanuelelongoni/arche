import Arche.Lessons.Probabilistic.LocalLemma

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.FalsePairwise
open Arche.Lessons.FiniteChance Arche.Lessons.FiniteChance.LocalLemma LocalLemma

/-- The points of the plane over the field with three elements. -/
abbrev Plane := ZMod 3 × ZMod 3

/-- The lines `x = 0`, `y = 0`, `x = y`, `x = -y`. -/
def onLine (i : Fin 4) (p : Plane) : Prop :=
  match i with
  | 0 => p.1 = 0
  | 1 => p.2 = 0
  | 2 => p.1 = p.2
  | 3 => p.1 = -p.2

instance (i : Fin 4) (p : Plane) : Decidable (onLine i p) := by
  unfold onLine; split <;> infer_instance

/-- The point is chosen uniformly. -/
def law : Space.Law Plane := Space.uniform Plane

def line (i : Fin 4) : Finset Plane := univ.filter (onLine i)

lemma mass_eq (F : Finset Plane) : mass law F = F.card / 9 := by
  simp [mass, law, Space.uniform, div_eq_mul_inv, ZMod.card]

lemma count (i : Fin 4) : (line i).card = 3 := by
  have : ∀ i : Fin 4, (@Finset.filter Plane (onLine i) (fun p => inferInstance) univ).card = 3 := by
    decide
  rw [← this i]; unfold line; congr!

/-- Two different lines meet only in the origin. -/
lemma meet (i j : Fin 4) (h : i ≠ j) : line i ∩ line j = {(0, 0)} := by
  have : ∀ i j : Fin 4, i ≠ j → ∀ p : Plane, (onLine i p ∧ onLine j p) ↔ p = (0, 0) := by decide
  ext p; simp [line, this i j h]

/-- Every point lies on one of the lines: the origin and the `4 * 2` other points. -/
lemma cover : (univ : Finset (Fin 4)).biUnion line = univ := by
  have disjoint : ∀ i ∈ (univ : Finset (Fin 4)), ∀ j ∈ univ, i ≠ j →
      Disjoint ((line i).erase (0, 0)) ((line j).erase (0, 0)) := by
    intro i _ j _ h
    rw [disjoint_left]
    intro p hi hj
    have : p ∈ line i ∩ line j := mem_inter.mpr ⟨mem_of_mem_erase hi, mem_of_mem_erase hj⟩
    rw [meet i j h, mem_singleton] at this
    exact (mem_erase.mp hi).1 this
  have origin i : ((0, 0) : Plane) ∈ line i := by
    fin_cases i <;> simp [line, onLine]
  have eight : (univ.biUnion fun i => (line i).erase (0, 0)).card = 8 := by
    rw [card_biUnion disjoint]
    simp [card_erase_of_mem (origin _), count]
  have nine : (insert ((0, 0) : Plane) (univ.biUnion fun i => (line i).erase (0, 0))).card = 9 := by
    rw [card_insert_of_notMem (by simp), eight]
  have all := eq_univ_of_card _ (nine.trans (by simp [ZMod.card]))
  refine eq_univ_of_forall fun p => ?_
  rcases mem_insert.mp (all ▸ mem_univ p) with rfl | hp
  · exact mem_biUnion.mpr ⟨0, mem_univ _, origin 0⟩
  · obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨i, hi, mem_of_mem_erase hp⟩

/-- comb.probabilistic.false-pairwise-lemma.witness, the four lines. They are pairwise independent
of the probability `1/3`, and one of them always happens, although the numbers `1/3` with empty
sets of dependencies would promise the probability `16/81`. -/
theorem lines :
    (∀ i, mass law (line i) = 1 / 3) ∧
    (∀ i j, i ≠ j → mass law (line i ∩ line j) = 1 / 9 ∧
      mass law (line i ∩ line j) = mass law (line i) * mass law (line j)) ∧
    avoid line univ = ∅ ∧ mass law (avoid line univ) = 0 ∧
    (∀ i, mass law (line i) ≤ 1 / 3 * ∏ _j ∈ (∅ : Finset (Fin 4)), (1 - (1 / 3 : ℝ))) ∧
    ∏ _i : Fin 4, (1 - (1 / 3 : ℝ)) = 16 / 81 := by
  have third i : mass law (line i) = 1 / 3 := by rw [mass_eq, count]; norm_num
  have ninth i j (h : i ≠ j) : mass law (line i ∩ line j) = 1 / 9 := by
    rw [mass_eq, meet i j h]; norm_num
  have none : avoid line univ = ∅ := by
    ext p
    have : p ∈ (univ : Finset (Fin 4)).biUnion line := cover ▸ mem_univ p
    simpa [avoid] using this
  refine ⟨third, fun i j h => ⟨ninth i j h, ?_⟩, none, by simp [none, mass], fun i => ?_, ?_⟩
  · rw [ninth i j h, third, third]; norm_num
  · simp [third]
  · norm_num [prod_const]

/-- The claim, for all finite probability spaces. -/
def Claim : Prop := ∀ (Ω : Type) (_ : Fintype Ω) (P : Space.Law Ω) (n : ℕ) (A : Fin n → Finset Ω),
  (∀ i j, i ≠ j → mass P (A i ∩ A j) = mass P (A i) * mass P (A j)) →
  (∀ i, mass P (A i) < 1) → 0 < mass P (avoid A univ)

/-- What is true: if all events together are independent, the probability of avoiding them is
the product. -/
lemma independent {Ω : Type} [Fintype Ω] (P : Space.Law Ω) {ι : Type*} [Fintype ι]
    (A : ι → Finset Ω)
    (h : ∀ T : Finset ι, mass P (univ.filter fun x => ∀ i ∈ T, x ∈ A i) = ∏ i ∈ T, mass P (A i)) :
    mass P (avoid A univ) = ∏ i, (1 - mass P (A i)) := by
  have all (S : Finset ι) : ∀ T, Disjoint T S →
      mass P ((univ.filter fun x => ∀ i ∈ T, x ∈ A i) ∩ avoid A S) =
        (∏ i ∈ T, mass P (A i)) * ∏ i ∈ S, (1 - mass P (A i)) := by
    induction S using Finset.induction_on with
    | empty => intro T _; simp [avoid, h]
    | @insert j S hj rec =>
      intro T hT
      obtain ⟨hjT, hT⟩ := disjoint_insert_right.mp hT
      have split : (univ.filter fun x => ∀ i ∈ T, x ∈ A i) ∩ avoid A (insert j S) =
          ((univ.filter fun x => ∀ i ∈ T, x ∈ A i) ∩ avoid A S) \
            ((univ.filter fun x => ∀ i ∈ insert j T, x ∈ A i) ∩ avoid A S) := by
        ext x; simp [avoid]; tauto
      have sub : ((univ.filter fun x => ∀ i ∈ insert j T, x ∈ A i) ∩ avoid A S) ⊆
          ((univ.filter fun x => ∀ i ∈ T, x ∈ A i) ∩ avoid A S) := by
        intro x; simp; tauto
      rw [split, mass, sum_sdiff_eq_sub sub]
      change mass P _ - mass P _ = _
      rw [rec T hT, rec (insert j T) (disjoint_insert_left.mpr ⟨hj, hT⟩), prod_insert hjT,
        prod_insert hj]
      ring
  simpa using all univ ∅ (disjoint_empty_left _)

/-- comb.probabilistic.false-pairwise-lemma.witness. The claim is false, the first line is not
independent of the event that the second and the third happen, and mutual independence suffices. -/
theorem witness :
    ¬ Claim ∧
    (line 1 ∩ line 2 = {(0, 0)} ∧
      mass law (line 0 ∩ (line 1 ∩ line 2)) ≠ mass law (line 0) * mass law (line 1 ∩ line 2)) ∧
    (∀ (Ω : Type) (_ : Fintype Ω) (P : Space.Law Ω) (n : ℕ) (A : Fin n → Finset Ω),
      (∀ T : Finset (Fin n),
        mass P (univ.filter fun x => ∀ i ∈ T, x ∈ A i) = ∏ i ∈ T, mass P (A i)) →
      (∀ i, mass P (A i) < 1) →
      mass P (avoid A univ) = ∏ i, (1 - mass P (A i)) ∧ 0 < mass P (avoid A univ)) := by
  obtain ⟨third, pair, _, zero, _⟩ := lines
  refine ⟨fun h => ?_, ⟨meet 1 2 (by decide), ?_⟩, fun Ω _ P n A h h1 => ?_⟩
  · have := h Plane _ law 4 line (fun i j hij => by convert (pair i j hij).2) fun i => by
      rw [third]; norm_num
    exact this.ne' zero
  · have : line 0 ∩ {((0, 0) : Plane)} = {(0, 0)} := by
      rw [← meet 0 1 (by decide)]; ext; simp
    rw [third, (pair 1 2 (by decide)).1, meet 1 2 (by decide), this, mass_eq]
    norm_num
  · have e := independent P A fun T => by convert h T
    exact ⟨e, e ▸ prod_pos fun i _ => sub_pos.mpr (h1 i)⟩

end Arche.Lessons.Probabilistic.FalsePairwise
