import Arche.Lessons.Next.N13Procedures.Reduction

/-! If waiting can confirm a property of functions, then more values never spoil it, and finitely
many values were enough for it. -/
namespace Arche.Lessons.Next.N13Procedures.SeenInPart
open Computable
open Undecidable.Universal Undecidable.Halting Undecidable.Listable Reducible Together Reduction

/-- The program `s x` runs the computation of `φ e y` beside the computation of `φ x x` that is
followed by that of `φ e' y`, and gives the value of the one that ends first. If both end, their
values are the same, because `φ e'` has all values of `φ e`. -/
theorem side_by_side {e e' : ℕ} (more : ∀ y, (φ e y).Dom → φ e' y = φ e y) :
    ∃ s : ℕ → ℕ, Computable s ∧ (∀ x, ¬ K x → φ (s x) = φ e) ∧ ∀ x, K x → φ (s x) = φ e' := by
  have first : Partrec fun p : ℕ × ℕ => φ e p.2 := universal.comp (Computable.const e) snd
  have second : Partrec fun p : ℕ × ℕ => (φ p.1 p.1).bind fun _ => φ e' p.2 :=
    (universal.comp fst fst).bind (universal.comp (Computable.const e') (snd.comp fst)).to₂
  have agree : ∀ p : ℕ × ℕ, ∀ v ∈ φ e p.2, ∀ w ∈ (φ p.1 p.1).bind (fun _ => φ e' p.2), v = w := by
    intro p v hv w hw
    obtain ⟨_, -, hw⟩ := Part.mem_bind_iff.mp hw
    rw [more p.2 hv.fst] at hw
    exact Part.mem_unique hv hw
  obtain ⟨g, hg, G⟩ := Partrec.merge first second agree
  obtain ⟨s, hs, H⟩ := specializeInput (g := fun x y => g (x, y)) hg
  refine ⟨s, hs, fun x hx => funext fun y => Part.ext fun v => ?_,
    fun x hx => funext fun y => Part.ext fun v => ?_⟩
  · -- Only the first computation can end.
    rw [H, G]
    refine ⟨fun h => h.resolve_right fun h => ?_, Or.inl⟩
    obtain ⟨z, hz, -⟩ := Part.mem_bind_iff.mp h
    exact hx hz.fst
  · obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hx
    rw [H, G]
    constructor
    · rintro (h | h)
      · rw [more y h.fst]; exact h
      · obtain ⟨_, -, h⟩ := Part.mem_bind_iff.mp h
        exact h
    · exact fun h => Or.inr (Part.mem_bind_iff.mpr ⟨z, hz, h⟩)

/-- Step 1, part (a): if `e' ∉ S`, then `s` reduces the complement of `K` to `S`. -/
theorem more_values {S : Set ℕ} (hS : ListSet S) (inv : ∀ i j, φ i = φ j → i ∈ S → j ∈ S)
    {e e' : ℕ} (he : e ∈ S) (more : ∀ y, (φ e y).Dom → φ e' y = φ e y) : e' ∈ S := by
  by_contra he'
  obtain ⟨s, hs, quiet, stops⟩ := side_by_side more
  refine not_listed ⟨s, hs, fun x => ⟨fun hx => ?_, fun hx hk => ?_⟩⟩ hS
  · exact inv _ _ (quiet x hx).symm he
  · exact he' (inv _ _ (stops x hk) hx)

/-- The program `q x` computes `φ e y` if `φ x x` does not stop within `y` steps, and otherwise it
gives nothing. -/
theorem stops_adding (e : ℕ) : ∃ q : ℕ → ℕ, Computable q ∧
    ∀ x y, φ (q x) y = if clock ((x, x), y) = 0 then φ e y else Part.none := by
  have hc : Computable fun p : ℕ × ℕ => decide (clock ((p.1, p.1), p.2) = 0) :=
    Primrec.eq.decide.to_comp.comp
      (timed.1.to_comp.comp ((fst.pair fst).pair snd)) (Computable.const 0)
  obtain ⟨q, hq, H⟩ := specializeInput
    (g := fun x y => cond (decide (clock ((x, x), y) = 0)) (φ e y) Part.none)
    (Partrec.cond hc (universal.comp (Computable.const e) snd) Partrec.none)
  refine ⟨q, hq, fun x y => (H x y).trans ?_⟩
  by_cases h : clock ((x, x), y) = 0 <;> simp [h]

/-- Step 2, part (b): if there is no such `e'` in `S`, then `q` reduces the complement of `K` to
`S`. -/
theorem finitely_many_enough {S : Set ℕ} (hS : ListSet S)
    (inv : ∀ i j, φ i = φ j → i ∈ S → j ∈ S) {e : ℕ} (he : e ∈ S) :
    ∃ e' ∈ S, {y | (φ e' y).Dom}.Finite ∧ ∀ y, (φ e' y).Dom → φ e' y = φ e y := by
  by_contra none
  obtain ⟨q, hq, H⟩ := stops_adding e
  refine not_listed ⟨q, hq, fun x => ⟨fun hx => ?_, fun mem hx => none ⟨q x, mem, ?_, ?_⟩⟩⟩ hS
  · have same : φ (q x) = φ e := funext fun y => by rw [H, ite_eq_left (Programs.quiet hx y)]
    exact inv _ _ same.symm he
  · obtain ⟨k, hk⟩ := Programs.rings hx
    refine (Set.finite_Iio k).subset fun y (hy : (φ (q x) y).Dom) => ?_
    by_contra large
    rw [H, ite_eq_right (hk y (not_lt.mp large))] at hy
    exact hy
  · intro y hy
    by_cases h : clock ((x, x), y) = 0
    · rw [H, ite_eq_left h]
    · rw [H, ite_eq_right h] at hy
      exact hy.elim

/-- logic.procedures.seen-in-part.proof. Parts (a) and (b). -/
theorem seen_in_part (S : Set ℕ) (hS : ListSet S)
    (inv : ∀ e e', φ e = φ e' → e ∈ S → e' ∈ S) (e : ℕ) (he : e ∈ S) :
    (∀ e', (∀ y, (φ e y).Dom → φ e' y = φ e y) → e' ∈ S) ∧
    ∃ e' ∈ S, {y | (φ e' y).Dom}.Finite ∧ ∀ y, (φ e' y).Dom → φ e' y = φ e y :=
  ⟨fun _ => more_values hS inv he, finitely_many_enough hS inv he⟩

/-- There is a number of the function that is defined nowhere. -/
theorem exists_nowhere : ∃ o, ∀ y, φ o y = Part.none := by
  obtain ⟨o, ho⟩ := indexOfPart (Partrec.none (α := ℕ) (σ := ℕ))
  exact ⟨o, congrFun ho⟩

/-- Every function has all values of the function that is defined nowhere, so a listable set of this
kind that contains a number of it contains all numbers. -/
theorem everything {S : Set ℕ} (hS : ListSet S) (inv : ∀ i j, φ i = φ j → i ∈ S → j ∈ S)
    {o : ℕ} (ho : ∀ y, φ o y = Part.none) (mem : o ∈ S) : S = Set.univ :=
  Set.eq_univ_of_forall fun e => (seen_in_part S hS inv o mem).1 e fun y hy => by
    rw [ho y] at hy
    exact hy.elim

/-- logic.procedures.seen-in-part.proof, the first remark: Rice's theorem follows from part (a). -/
theorem rice_from_part_a (S : Set ℕ) (hS : DecSet S)
    (inv : ∀ e e', φ e = φ e' → e ∈ S → e' ∈ S) : S = ∅ ∨ S = Set.univ := by
  obtain ⟨yes, no⟩ : ListSet S ∧ ListSet Sᶜ := (listable _).2.2.mp hS
  obtain ⟨o, ho⟩ := exists_nowhere
  by_cases mem : o ∈ S
  · exact Or.inr (everything yes inv ho mem)
  · exact Or.inl (Set.compl_univ_iff.mp
      (everything no (fun i j eq hi hj => hi (inv j i eq.symm hj)) ho mem))

end Arche.Lessons.Next.N13Procedures.SeenInPart
