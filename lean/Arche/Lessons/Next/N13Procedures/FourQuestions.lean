import Arche.Lessons.Next.N13Procedures.Reduction

/-! Four questions about programs, sorted by what waiting can confirm. -/
namespace Arche.Lessons.Next.N13Procedures.FourQuestions
open Computable
open Undecidable.Universal Undecidable.Halting Undecidable.Listable Reducible Together Reduction

/-- (a) `φ e 0` stops within `100` steps, which means `T (e, 0, 100) > 0`. -/
def A : Set ℕ := {e | 0 < clock ((e, 0), 100)}

/-- (b) `φ e 0` is defined. -/
def B : Set ℕ := {e | (φ e 0).Dom}

/-- (c) `φ e` has no value greater than `100`. -/
def C : Set ℕ := {e | ¬ ∃ x, ∃ v ∈ φ e x, 100 < v}

/-- (d) `φ e` is defined at only finitely many places. -/
def D : Set ℕ := {e | {y | (φ e y).Dom}.Finite}

/-- Step 1: compute one value of the clock. -/
theorem a_decidable : DecSet A :=
  (Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) (timed.1.to_comp.comp
    ((Computable.id.pair (Computable.const 0)).pair (Computable.const 100)))).computablePred

/-- Step 2: the set in (b) is the domain of `e ↦ φ e 0`. -/
theorem b_listed : ListSet B :=
  (listable _).1.mpr ⟨fun e => φ e 0, universal.comp Computable.id (Computable.const 0),
    fun _ => Iff.rfl⟩

/-- Step 2: the program that ignores its input. -/
theorem b_compl : ¬ ListSet Bᶜ := by
  obtain ⟨s, hs, H⟩ := Programs.ignoring
  refine not_listed ⟨s, hs, fun x => ?_⟩
  change ¬ K x ↔ ¬ (φ (s x) 0).Dom
  rw [H]
  exact Iff.rfl

/-- Step 3: a value greater than `100` shows itself on the clock. -/
theorem large_iff (e : ℕ) :
    (∃ x, ∃ v ∈ φ e x, 100 < v) ↔ ∃ x t, 101 < clock ((e, x), t) := by
  constructor
  · rintro ⟨x, v, hv, big⟩
    obtain ⟨k, hk⟩ := timed.2.1 e x v hv
    exact ⟨x, k, by rw [hk k le_rfl]; omega⟩
  · rintro ⟨x, t, big⟩
    obtain ⟨v, hv⟩ : ∃ v, clock ((e, x), t) = v + 1 := ⟨_, (Nat.succ_pred (by omega)).symm⟩
    exact ⟨x, v, timed.2.2.2.1 e x t v hv, by omega⟩

/-- Step 3: the complement of the set in (c), by a search over the inputs and the times. -/
theorem c_compl : ListSet Cᶜ := by
  let R : Set (ℕ × ℕ) := {p | 101 < clock ((p.1, p.2.unpair.1), p.2.unpair.2)}
  have dec : ComputablePred fun n : ℕ => n.unpair ∈ R := by
    have hu : Computable fun n : ℕ => n.unpair.2.unpair := unpair.comp (snd.comp unpair)
    exact (Primrec.nat_lt.decide.to_comp.comp (Computable.const 101) (timed.1.to_comp.comp
      (((fst.comp unpair).pair (fst.comp hu)).pair (snd.comp hu)))).computablePred
  have eq : Cᶜ = {e | ∃ z, (e, z) ∈ R} := by
    ext e
    refine not_not.trans ((large_iff e).trans ⟨?_, ?_⟩)
    · rintro ⟨x, t, h⟩
      exact ⟨Nat.pair x t, by simpa [R] using h⟩
    · rintro ⟨z, h⟩
      exact ⟨_, _, h⟩
  rw [eq]
  exact together.2.1 R ((listable _).2.2.mp dec).1

/-- Step 3: the program that gives `101` if `φ x x` is defined. -/
theorem c_not_listed : ¬ ListSet C := by
  obtain ⟨r, hr, yes, no⟩ := Programs.completing 101
  refine not_listed ⟨r, hr, fun x => ⟨?_, fun small hx => small ?_⟩⟩
  · rintro hx ⟨y, v, hv, -⟩
    rw [no x hx y] at hv
    exact Part.notMem_none v hv
  · exact ⟨0, 101, by rw [yes x hx 0]; exact Part.mem_some _, by norm_num⟩

/-- Step 4: with `s` of Step 2, `φ (s x)` is defined at finitely many places if and only if
`x ∉ K`. -/
theorem d_not_listed : ¬ ListSet D := by
  obtain ⟨s, hs, H⟩ := Programs.ignoring
  refine not_listed ⟨s, hs, fun x => ⟨fun hx => ?_, fun fin hx => ?_⟩⟩
  · have nowhere : {y | (φ (s x) y).Dom} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y (hy : (φ (s x) y).Dom) => hx (by rwa [H] at hy)
    change {y | (φ (s x) y).Dom}.Finite
    rw [nowhere]
    exact Set.finite_empty
  · have everywhere : {y | (φ (s x) y).Dom} = Set.univ :=
      Set.eq_univ_of_forall fun y => show (φ (s x) y).Dom by rw [H]; exact hx
    exact Set.infinite_univ (everywhere ▸ (show {y | (φ (s x) y).Dom}.Finite from fin))

/-- Step 4: `φ (q x)` is defined at infinitely many places if and only if `x ∉ K`. -/
theorem d_compl : ¬ ListSet Dᶜ := by
  obtain ⟨q, hq, H⟩ := Programs.destroying
  refine not_listed ⟨q, hq, fun x => ⟨fun hx => ?_, fun inf hx => inf ?_⟩⟩
  · have everywhere : {y | (φ (q x) y).Dom} = Set.univ :=
      Set.eq_univ_of_forall fun y => show (φ (q x) y).Dom by
        rw [H, ite_eq_left (Programs.quiet hx y)]; trivial
    change ¬ {y | (φ (q x) y).Dom}.Finite
    rw [everywhere]
    exact Set.infinite_univ
  · obtain ⟨k, hk⟩ := Programs.rings hx
    refine (Set.finite_Iio k).subset fun y (hy : (φ (q x) y).Dom) => ?_
    by_contra large
    rw [H, ite_eq_right (hk y (not_lt.mp large))] at hy
    exact hy

/-- x.logic.procedures.four-questions.solution. (a) Decidable. (b) Not decidable, but listable;
the complement is not listable. (c) Not decidable, not listable, but the complement is listable.
(d) Neither the set nor its complement is listable, so it is not decidable either. -/
theorem four_questions :
    DecSet {e | 0 < clock ((e, 0), 100)} ∧
    (¬ DecSet {e | (φ e 0).Dom} ∧ ListSet {e | (φ e 0).Dom} ∧ ¬ ListSet {e | (φ e 0).Dom}ᶜ) ∧
    (¬ DecSet {e | ¬ ∃ x, ∃ v ∈ φ e x, 100 < v} ∧ ¬ ListSet {e | ¬ ∃ x, ∃ v ∈ φ e x, 100 < v} ∧
      ListSet {e | ¬ ∃ x, ∃ v ∈ φ e x, 100 < v}ᶜ) ∧
    (¬ DecSet {e | {y | (φ e y).Dom}.Finite} ∧ ¬ ListSet {e | {y | (φ e y).Dom}.Finite} ∧
      ¬ ListSet {e | {y | (φ e y).Dom}.Finite}ᶜ) := by
  have both {S : Set ℕ} (h : DecSet S) : ListSet S ∧ ListSet Sᶜ := (listable _).2.2.mp h
  exact ⟨a_decidable, ⟨fun h => b_compl (both h).2, b_listed, b_compl⟩,
    ⟨fun h => c_not_listed (both h).1, c_not_listed, c_compl⟩,
    fun h => d_not_listed (both h).1, d_not_listed, d_compl⟩

end Arche.Lessons.Next.N13Procedures.FourQuestions
