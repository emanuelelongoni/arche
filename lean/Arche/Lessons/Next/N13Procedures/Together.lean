import Arche.Lessons.Undecidable.Listable

namespace Arche.Lessons.Next.N13Procedures.Together
open Arche.Lessons.Undecidable.Halting Arche.Lessons.Undecidable.Listable

/-- A listable set of numbers: empty, or the set of values of a total computable function. -/
def ListSet (S : Set ℕ) : Prop := Listed (· ∈ S)

/-- A listable set of pairs. Pairs are represented by numbers, as in the prose. -/
def ListPairs (R : Set (ℕ × ℕ)) : Prop := Listed fun n => n.unpair ∈ R

/-- The coding does no harm: a set of pairs is listable exactly if it is empty or the set of values
of a total computable function from the numbers to the pairs. -/
theorem listPairs_iff (R : Set (ℕ × ℕ)) :
    ListPairs R ↔ R = ∅ ∨ ∃ f : ℕ → ℕ × ℕ, Computable f ∧ Set.range f = R := by
  constructor
  · rintro (h | ⟨f, hf, H⟩)
    · left
      ext p
      simpa using h (Nat.pair p.1 p.2)
    · refine Or.inr ⟨fun n => (f n).unpair, Computable.unpair.comp hf, ?_⟩
      ext p
      have hp := H (Nat.pair p.1 p.2)
      simp only [Nat.unpair_pair, Prod.mk.eta] at hp
      rw [hp]
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨n, by simp⟩
      · rintro ⟨n, hn⟩; exact ⟨n, by simp [hn]⟩
  · rintro (rfl | ⟨f, hf, rfl⟩)
    · exact Or.inl fun x => by simp
    · refine Or.inr ⟨fun n => Nat.pair (f n).1 (f n).2,
        Primrec₂.natPair.to_comp.comp (Computable.fst.comp hf) (Computable.snd.comp hf),
        fun x => ?_⟩
      constructor
      · rintro ⟨n, hn⟩; exact ⟨n, by simp [hn]⟩
      · rintro ⟨n, rfl⟩; exact ⟨n, by simp⟩

/-- Step 1, the union: the union of the two decidable sets of pairs. -/
theorem union {S S' : Set ℕ} (h : ListSet S) (h' : ListSet S') : ListSet (S ∪ S') := by
  obtain ⟨Q, hQ, H⟩ := (listable _).2.1.mp h
  obtain ⟨Q', hQ', H'⟩ := (listable _).2.1.mp h'
  have hU : ComputablePred fun p => Q p ∨ Q' p := by
    obtain ⟨_, c⟩ := hQ
    obtain ⟨_, c'⟩ := hQ'
    apply Computable.computablePred
    exact (Primrec.or.to_comp.comp c c').of_eq fun p => by simp
  refine (listable _).2.1.mpr ⟨_, hU, fun x => ?_⟩
  exact (or_congr (H x) (H' x)).trans exists_or.symm

/-- Step 1, the intersection: the domain of the sum of two partial functions. -/
theorem inter {S S' : Set ℕ} (h : ListSet S) (h' : ListSet S') : ListSet (S ∩ S') := by
  obtain ⟨g, hg, H⟩ := (listable _).1.mp h
  obtain ⟨g', hg', H'⟩ := (listable _).1.mp h'
  have hs : Partrec fun x => (g x).bind fun a => (g' x).map fun b => a + b :=
    hg.bind ((hg'.comp Computable.fst).map
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂).to₂
  refine (listable _).1.mpr ⟨_, hs, fun x => ?_⟩
  refine (and_congr (H x) (H' x)).trans ?_
  simp [Part.bind_dom]

/-- Step 2: search for the second member of the pair and the time together, as one number `z`. -/
theorem projection {R : Set (ℕ × ℕ)} (h : ListPairs R) : ListSet {x | ∃ y, (x, y) ∈ R} := by
  obtain ⟨Q, ⟨_, hQ⟩, H⟩ := (listable _).2.1.mp h
  have hz : ComputablePred fun p : ℕ × ℕ => Q (Nat.pair p.1 p.2.unpair.1, p.2.unpair.2) := by
    refine ⟨inferInstance, hQ.comp ?_⟩
    have hu : Computable fun p : ℕ × ℕ => p.2.unpair := Computable.unpair.comp Computable.snd
    exact (Primrec₂.natPair.to_comp.comp Computable.fst (Computable.fst.comp hu)).pair
      (Computable.snd.comp hu)
  refine (listable _).2.1.mpr ⟨_, hz, fun x => ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨t, ht⟩ := (H (Nat.pair x y)).mp (by simpa using hy)
    exact ⟨Nat.pair y t, by simpa using ht⟩
  · rintro ⟨z, hz⟩
    exact ⟨z.unpair.1, by simpa using (H (Nat.pair x z.unpair.1)).mpr ⟨_, hz⟩⟩

/-- Step 3: the set `K`. -/
theorem complement : ListSet {e | K e} ∧ ¬ ListSet {e | K e}ᶜ := haltListed

/-- logic.procedures.together.proof. Parts (a), (b) and (c). -/
theorem together :
    (∀ S S' : Set ℕ, ListSet S → ListSet S' → ListSet (S ∪ S') ∧ ListSet (S ∩ S')) ∧
    (∀ R : Set (ℕ × ℕ), ListPairs R → ListSet {x | ∃ y, (x, y) ∈ R}) ∧
    (∃ S : Set ℕ, ListSet S ∧ ¬ ListSet Sᶜ) :=
  ⟨fun _ _ h h' => ⟨union h h', inter h h'⟩, fun _ => projection, _, complement⟩

end Arche.Lessons.Next.N13Procedures.Together
