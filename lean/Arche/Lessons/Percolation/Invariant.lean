import Mathlib
import Arche.Lessons.Percolation.Lattice

/-! Step 1 of `Uniqueness`: an event that is invariant under all translations of `ℤ^d` has the
probability `0` or `1`. -/

noncomputable section
open MeasureTheory unitInterval Set
open scoped Classical ENNReal symmDiff
namespace Arche.Lessons.Percolation.Invariant
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Symmetry
open Arche.Lessons.Percolation.Lattice

/-- The events that depend on finitely many edges. -/
def cylinders (E : Type*) : Set (Set (E → Bool)) :=
  {B | MeasurableSet B ∧ ∃ S : Finset E, DependsOn (· ∈ B) (S : Set E)}

lemma cylinders_ring (E : Type*) : IsSetRing (cylinders E) := by
  have two : ∀ {A B : Set (E → Bool)} {S T : Finset E}, DependsOn (· ∈ A) (S : Set E) →
      DependsOn (· ∈ B) (T : Set E) → ∀ {x y : E → Bool}, (∀ i ∈ ((S ∪ T : Finset E) : Set E), x i = y i) →
      (x ∈ A ↔ y ∈ A) ∧ (x ∈ B ↔ y ∈ B) := by
    intro A B S T hA hB x y h
    exact ⟨(hA fun i hi => h i (by simp [Finset.mem_coe.mp hi])).to_iff,
      (hB fun i hi => h i (by simp [Finset.mem_coe.mp hi])).to_iff⟩
  refine ⟨⟨.empty, ∅, fun _ _ _ => rfl⟩, ?_, ?_⟩
  · rintro A B ⟨mA, S, hA⟩ ⟨mB, T, hB⟩
    exact ⟨mA.union mB, S ∪ T, fun x y h => propext (or_congr (two hA hB h).1 (two hA hB h).2)⟩
  · rintro A B ⟨mA, S, hA⟩ ⟨mB, T, hB⟩
    exact ⟨mA.diff mB, S ∪ T, fun x y h =>
      propext (and_congr (two hA hB h).1 (not_congr (two hA hB h).2))⟩

lemma generate (E : Type*) :
    (MeasurableSpace.pi : MeasurableSpace (E → Bool)) = .generateFrom (cylinders E) := by
  refine le_antisymm (iSup_le fun e => ?_) (MeasurableSpace.generateFrom_le fun B hB => hB.1)
  rintro _ ⟨s, -, rfl⟩
  refine MeasurableSpace.measurableSet_generateFrom ⟨measurable_pi_apply e .of_discrete, {e}, ?_⟩
  intro x y h
  simp only [mem_preimage, h e (by simp)]

/-- An event is approximated by an event that depends on finitely many edges. -/
lemma approximate {E : Type*} (p : I) {A : Set (E → Bool)} (mA : MeasurableSet A) {ε : ℝ}
    (hε : 0 < ε) : ∃ B, MeasurableSet B ∧ (∃ S : Finset E, DependsOn (· ∈ B) (S : Set E)) ∧
      (law E p).real (B ∆ A) ≤ ε := by
  obtain ⟨B, ⟨mB, S, hS⟩, h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := law E p) (cylinders_ring E)
    ⟨{univ}, countable_singleton _, by
      rintro _ rfl; exact ⟨.univ, ∅, fun _ _ _ => rfl⟩, by simp⟩ (generate E) mA
    (ENNReal.ofReal_pos.mpr hε)
  exact ⟨B, mB, ⟨S, hS⟩, ENNReal.toReal_le_of_le_ofReal hε.le h.le⟩

variable {d : ℕ}

/-- For a large translation `t` the edges of a finite set and the translated edges are different. -/
lemma exists_far (hd : 0 < d) (S : Finset (lattice d).edgeSet) :
    ∃ t : Point d, ∀ e ∈ S, (shift t).mapEdgeSet e ∉ S := by
  have fin : {v : Point d | ∃ e ∈ S, v ∈ e.1}.Finite := by
    have : {v : Point d | ∃ e ∈ S, v ∈ e.1} = ⋃ e ∈ S, {v | v ∈ e.1} := by ext; simp
    rw [this]
    refine S.finite_toSet.biUnion fun e _ => ?_
    obtain ⟨⟨u, v⟩, -⟩ := e
    refine (Set.toFinite {u, v}).subset fun x hx => ?_
    exact Sym2.mem_iff.mp hx
  obtain ⟨r, hr⟩ := exists_box fin
  let i : Fin d := ⟨0, hd⟩
  refine ⟨Pi.single i (2 * r + 1), fun e he he' => ?_⟩
  obtain ⟨⟨u, v⟩, a⟩ := e
  have h1 := hr ⟨_, he, Sym2.mem_mk_left u v⟩ i
  have h2 := hr ⟨_, he', Sym2.mem_mk_left (shift _ u) (shift _ v)⟩ i
  simp only [shift_apply, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, sub_zero, abs_le] at h1 h2
  omega

/-- Step 1. -/
theorem zero_or_one (hd : 0 < d) {p : I} {A : Set ((lattice d).edgeSet → Bool)}
    (mA : MeasurableSet A) (hA : ∀ t ω, pull (shift t) ω ∈ A ↔ ω ∈ A) :
    (law (lattice d).edgeSet p).real A = 0 ∨ (law (lattice d).edgeSet p).real A = 1 := by
  set μ := law (lattice d).edgeSet p
  set a := μ.real A
  have key : ∀ ε > 0, |a - a ^ 2| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨B, mB, ⟨S, hS⟩, h⟩ := approximate p mA hε
    obtain ⟨t, ht⟩ := exists_far hd S
    let tB : Set ((lattice d).edgeSet → Bool) := {ω | pull (shift t) ω ∈ B}
    have mtB : MeasurableSet tB := measurable_pull _ mB
    have htB : DependsOn (· ∈ tB) ((shift t).mapEdgeSet '' (S : Set (lattice d).edgeSet)) :=
      fun x y e => hS fun i hi => e _ ⟨i, hi, rfl⟩
    have eq : μ.real tB = μ.real B := congrArg ENNReal.toReal (law_pull (shift t) p mB)
    have ind : μ.real (B ∩ tB) = μ.real B ^ 2 := by
      rw [sq]
      nth_rw 2 [← eq]
      rw [measureReal_def, law_inter mB mtB hS htB, ENNReal.toReal_mul]
      · rfl
      · refine Set.disjoint_right.mpr ?_
        rintro _ ⟨e, he, rfl⟩
        exact ht e he
    have h' : μ.real (tB ∆ A) ≤ ε := by
      have : tB ∆ A = {ω | pull (shift t) ω ∈ B ∆ A} := by
        ext ω
        simp only [Set.mem_symmDiff, tB, mem_ofPred_eq, hA t ω]
      rw [this]
      exact (congrArg ENNReal.toReal (law_pull (shift t) p (mB.symmDiff mA))).trans_le h
    have h1 : |μ.real B - a| ≤ ε :=
      (abs_measureReal_sub_le_measureReal_symmDiff mB.nullMeasurableSet mA.nullMeasurableSet).trans h
    have h2 : |μ.real (B ∩ tB) - a| ≤ 2 * ε := by
      refine (abs_measureReal_sub_le_measureReal_symmDiff (mB.inter mtB).nullMeasurableSet
        mA.nullMeasurableSet).trans ?_
      have sub : (B ∩ tB) ∆ A ⊆ B ∆ A ∪ tB ∆ A := by
        intro ω
        simp only [Set.mem_symmDiff, mem_inter_iff, mem_union]
        tauto
      exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (by linarith))
    rw [ind] at h2
    have b0 : 0 ≤ μ.real B := measureReal_nonneg
    have b1 : μ.real B ≤ 1 := measureReal_le_one
    have a0 : 0 ≤ a := measureReal_nonneg
    have a1 : a ≤ 1 := measureReal_le_one
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith
  have z : a - a ^ 2 = 0 := by
    by_contra n
    have pos := abs_pos.mpr n
    have := key (|a - a ^ 2| / 8) (by positivity)
    linarith
  have : a * (1 - a) = 0 := by linarith [sq a]
  rcases mul_eq_zero.mp this with h | h
  · exact .inl h
  · exact .inr (by linarith)

end Arche.Lessons.Percolation.Invariant
