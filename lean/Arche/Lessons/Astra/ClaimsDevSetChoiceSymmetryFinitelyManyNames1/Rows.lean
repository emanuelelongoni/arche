import Arche.Lessons.ModelsOfSetTheory.NotCH
import Arche.Lessons.Forcing.FiniteFunctions

/-!
# Finite prescriptions in a generic matrix

Rows are indexed by the natural numbers in the transitive ground model.
A bag may be larger than its infinite ground-model set of indices.
The final lemma explains why membership of each index separately would not suffice.
-/

noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Rows

open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting CohenOrder
open Arche.Lessons.Forcing.FiniteFunctions

universe u

abbrev MatrixBits := ℕ → ℕ → Bool
abbrev Pattern := Fn ℕ Bool

/-- Zero and one as von Neumann ordinals. -/
def bit : Bool → ZFSet.{u}
  | false => ∅
  | true => {∅}

def Fits (s : Pattern) (x : ℕ → Bool) : Prop :=
  ∀ j b, s.val j = some b → x j = b

/-- Infinitely many indices, and infinitely many distinct sequences at those indices. -/
def Many (a : MatrixBits) (s : Pattern) (B : Set ℕ) : Prop :=
  {i ∈ B | Fits s (a i)}.Infinite ∧ (a '' {i ∈ B | Fits s (a i)}).Infinite

variable (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf]

/-- The order and its relation are both elements of the ground set. -/
abbrev Conditions : M := NotCH.P (omega_mem (M := M))
abbrev Stronger : M := NotCH.le (omega_mem (M := M))

def IsMatrix (G : ZFSet.{u}) (a : MatrixBits) : Prop :=
  ∀ i j b, pair (pair (num i : M).1 (num j : M).1) (bit b) ∈ ⋃₀ G ↔ a i j = b

def IsGeneric (a : MatrixBits) : Prop :=
  ∃ G, Generic (Conditions M) (Stronger M) G ∧ IsMatrix M G a

/-- The bag contains an infinite collection of row numbers given by a set in M. -/
def GroundPart (B : Set ℕ) : Prop :=
  ∃ X : M, X.1 ⊆ (om : M).1 ∧ {i : ℕ | (num i : M).1 ∈ X.1}.Infinite ∧
    ∀ i : ℕ, (num i : M).1 ∈ X.1 → i ∈ B

variable {M}

private lemma mem_two (b : Bool) : bit.{u} b ∈ two := by
  cases b
  · exact NotCH.zero_two
  · exact NotCH.one_two

private lemma of_two {e : ZFSet.{u}} (he : e ∈ two) : ∃ b, e = bit b := by
  rcases mem_pair.mp he with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private lemma bit_injective : Function.Injective bit.{u} := by
  rintro (_ | _) (_ | _) e
  · rfl
  · exact (NotCH.zero_ne_one e).elim
  · exact (NotCH.zero_ne_one e.symm).elim
  · rfl

private lemma in_omega (n : ℕ) : (num n : M).1 ∈ (om : M).1 :=
  mem_om.mpr ⟨n, rfl⟩

variable {G : ZFSet.{u}} {a : MatrixBits}

/-- The union really is a total bit matrix. -/
lemma decode (hg : Generic (Conditions M) (Stronger M) G) :
    ∃ a : MatrixBits, IsMatrix M G a := by
  have hf := NotCH.g_func (omega_mem (M := M)) hg
  have h (i j : ℕ) : ∃ b, pair (pair (num i : M).1 (num j : M).1) (bit b) ∈ ⋃₀ G := by
    obtain ⟨e, he, _⟩ := hf.2 _ (pair_mem_prod.mpr
      ⟨in_omega (M := M) i, in_omega (M := M) j⟩)
    obtain ⟨b, rfl⟩ := of_two (pair_mem_prod.mp (hf.1 he)).2
    exact ⟨b, he⟩
  choose a ha using h
  refine ⟨a, fun i j b => ⟨fun h => ?_, ?_⟩⟩
  · exact bit_injective (NotCH.g_unique (omega_mem (M := M)) hg (ha i j) h)
  · rintro rfl
    exact ha i j

/-- Distinct row numbers index different sequences. -/
lemma rows_injective (hg : Generic (Conditions M) (Stronger M) G) (ha : IsMatrix M G a) :
    Function.Injective a := by
  intro i j h
  by_contra hij
  have hf := NotCH.g_func (omega_mem (M := M)) hg
  obtain ⟨k, d, e, hd, he, hne⟩ := NotCH.rows_differ (omega_mem (M := M)) hg
    (in_omega (M := M) i) (in_omega (M := M) j) (fun h => hij (num_inj (Subtype.ext h)))
  have hk := (pair_mem_prod.mp (pair_mem_prod.mp (hf.1 hd)).1).2
  obtain ⟨n, hn⟩ := (mem_om (x := el (y := (om : M)) hk)).mp hk
  have hkn : k = (num n : M).1 := congrArg Subtype.val hn
  subst k
  obtain ⟨b, rfl⟩ := of_two (pair_mem_prod.mp (hf.1 hd)).2
  obtain ⟨c, rfl⟩ := of_two (pair_mem_prod.mp (hf.1 he)).2
  exact hne (congrArg bit (((ha i n b).mp hd).symm.trans
    ((congrFun h n).trans ((ha j n c).mp he))))

/-- Record all row numbers touched by a condition. -/
private def used (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (p : ZFSet.{u}) :
    Set ℕ := {i | ∃ n e, pair (pair (num i : M).1 n) e ∈ p}

private lemma used_finite {p : ZFSet.{u}} (hp : (p : Set ZFSet.{u}).Finite) :
    (used M p).Finite := by
  have hw (i : ℕ) (hi : i ∈ used M p) :
      ∃ n e, pair (pair (num i : M).1 n) e ∈ p := hi
  choose! n e he using hw
  refine hp.of_injOn (f := fun i => pair (pair (num i : M).1 (n i)) (e i))
    (fun i hi => he i hi) ?_
  intro i _ j _ h
  exact num_inj (M := M) (Subtype.ext (pair_inj.mp (pair_inj.mp h).1).1)

/-- The finite list of requirements on one row, expressed on a condition in M. -/
private def Writes (J : Finset ℕ) (f : ℕ → Bool) (x q : M) : Prop :=
  ∀ j ∈ J, pair (pair x.1 (num j : M).1) (bit (f j)) ∈ q.1

/-- No assumption that the dense set belongs to M. Each test is built out of
a finite conjunction of membership formulas with parameters in M. -/
private lemma writes_definable (J : Finset ℕ) (f : ℕ → Bool) :
    Dfb Set.univ fun v : Fin 2 → M => Writes J f (v 0) (v 1) := by
  induction J using Finset.induction_on with
  | empty => exact (Dfb.const True).congr fun v => by simp [Writes]
  | @insert j J _ ih =>
    let b : M := ⟨bit (f j), tr.mem_trans (mem_two _) two_mem⟩
    have d : Dfb Set.univ fun v : Fin 2 → M =>
        (pr (pr (v 0) (num j)) b).1 ∈ (v 1).1 := by dfb [DfbF.const (Set.mem_univ _)]
    apply (d.and ih).congr
    intro v
    simp only [Writes, Finset.forall_mem_insert, pr_val, b]

/-- Fill the prescribed columns of a fresh row. New cells have no clashes
with the old condition or with those already inserted. -/
private lemma fill {p : ZFSet.{u}} (hp : p ∈ cohen (om : M).1)
    (i : ℕ) (hi : i ∉ used M p) (J : Finset ℕ) (f : ℕ → Bool) :
    ∃ q : M, q.1 ∈ (Conditions M).1 ∧ p ⊆ q.1 ∧ Writes J f (num i) q ∧
      ∀ j ∉ J, ∀ e, pair (pair (num i : M).1 (num j : M).1) e ∉ q.1 := by
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨el (y := Conditions M) hp, hp, fun _ h => h, by simp [Writes],
      fun j _ e h => hi ⟨_, e, h⟩⟩
  | @insert j J hj ih =>
    obtain ⟨q, hq, sub, w, free⟩ := ih
    have hr := NotCH.extend (κ := (om : M).1) (p := q.1) hq (in_omega (M := M) i) (in_omega (M := M) j)
      (mem_two (f j)) (free j hj)
    refine ⟨el (y := Conditions M) hr, hr, fun _ h => mem_insert_of_mem _ (sub h), ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (w k hk)
    · intro k hk e h
      rcases mem_insert_iff.mp h with h | h
      · have : k = j := num_inj (M := M) (Subtype.ext (pair_inj.mp (pair_inj.mp h).1).2)
        exact hk (Finset.mem_insert.mpr (.inl this))
      · exact free k (fun h => hk (Finset.mem_insert.mpr (.inr h))) e h

/-- For an arbitrary bound and arbitrary infinite collection of ground-model
indices, separate the test inside M, then prove it dense by filling an unused row. -/
lemma many_in_bag (hg : Generic (Conditions M) (Stronger M) G) (ha : IsMatrix M G a)
    (s : Pattern) {B : Set ℕ} (hB : GroundPart M B) : Many a s B := by
  classical
  obtain ⟨X, sub, inf, inside⟩ := hB
  have many : {i ∈ B | Fits s (a i)}.Infinite := by
    refine Set.infinite_iff_exists_gt.mpr ?_
    intro k
    let J := s.finite.toFinset
    let f (j : ℕ) := (s.val j).getD false
    obtain ⟨D, hD⟩ := separate (p := fun q : M => ∃ x : M,
      x.1 ∈ X.1 ∧ (num k : M).1 ∈ x.1 ∧ Writes J f x q)
      (by dfb [Dfb.comp₂ (p := Writes J f) (writes_definable J f) ?_ ?_,
        DfbF.const (Set.mem_univ _)]) (Conditions M)
    have dense (p : M) (hp : p.1 ∈ (Conditions M).1) :
        ∃ q : M, q.1 ∈ D.1 ∧ Le (Conditions M) (Stronger M) q p := by
      have few := used_finite (M := M) ((mem_cohen (κ := (om : M).1) (p := p.1)).mp hp).2.1
      obtain ⟨i, ⟨hx, hi⟩, hki⟩ := (inf.sdiff few).exists_gt k
      obtain ⟨q, hq, incl, w, _⟩ := fill (M := M) (p := p.1) hp i hi J f
      exact ⟨q, (hD q).mpr ⟨hq, num i, hx, mem_num.mpr ⟨k, hki, rfl⟩, w⟩,
        (le_iff (omega_mem (M := M))).mpr ⟨hq, hp, incl⟩⟩
    obtain ⟨q, hq, hqD⟩ := hg.meets D (fun _ hp => ((hD (el hp)).mp hp).1) dense
    obtain ⟨_, x, hx, hkx, w⟩ := (hD q).mp hqD
    obtain ⟨i, rfl⟩ := (mem_om (x := x)).mp (sub hx)
    obtain ⟨k', hki, hkk'⟩ := (mem_num (m := (num k : M)) (n := i)).mp hkx
    obtain rfl : k = k' := num_inj hkk'
    refine ⟨i, ⟨inside i hx, ?_⟩, hki⟩
    intro j b hj
    have hj' : j ∈ J := s.finite.mem_toFinset.mpr ⟨b, hj⟩
    have hf : f j = b := by simp [f, hj]
    rw [← hf]
    exact (ha i j (f j)).mp (mem_sUnion.mpr ⟨q.1, hq, w j hj'⟩)
  exact ⟨many, many.image (rows_injective hg ha).injOn⟩

private lemma all_indices (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] :
    GroundPart M Set.univ := by
  refine ⟨om, fun _ h => h, ?_, fun _ _ => Set.mem_univ _⟩
  exact Set.infinite_univ.mono fun i _ => in_omega i

/-- m6. Countability supplies generics. Every such matrix has the stated recurrence,
both among all rows and separately in each of two bags. -/
theorem generic_rows (hc : (M : Set ZFSet.{u}).Countable) :
    (∃ a : MatrixBits, IsGeneric M a) ∧
    ∀ a : MatrixBits, IsGeneric M a → ∀ s : Pattern,
      Many a s Set.univ ∧ ∀ B C : Set ℕ, GroundPart M B → GroundPart M C →
        Many a s B ∧ Many a s C := by
  constructor
  · have order := ground (omega_mem (M := M))
    obtain ⟨p, hp⟩ := order.nonempty
    obtain ⟨G, hg, _⟩ := Cardinals.exists_generic order hc hp
    obtain ⟨a, ha⟩ := decode hg
    exact ⟨a, G, hg, ha⟩
  · rintro a ⟨G, hg, ha⟩ s
    exact ⟨many_in_bag hg ha s (all_indices M),
      fun _ _ hB hC => ⟨many_in_bag hg ha s hB, many_in_bag hg ha s hC⟩⟩

/-- The pattern with domain exactly {0}. -/
def first (b : Bool) : Pattern := Fn.empty.extend 0 b

lemma fits_first (b : Bool) (x : ℕ → Bool) : Fits (first b) x ↔ x 0 = b := by
  constructor
  · intro h
    exact h 0 b (Fn.extend_self ..)
  · intro h j c hj
    by_cases hj0 : j = 0
    · subst j
      rw [first, Fn.extend_self] at hj
      exact h.trans (Option.some.inj hj)
    · rw [first, Fn.extend_of_ne _ _ hj0] at hj
      cases hj

/-- If one only required that each individual row number belong to M, the
two infinite bags sorted by the first bit would be a counterexample. -/
theorem pointwise_split (ha : IsGeneric M a) :
    let B := {i | a i 0 = false}
    let C := {i | a i 0 = true}
    B ∪ C = Set.univ ∧ Disjoint B C ∧ (∀ i ∈ B ∪ C, (num i : M).1 ∈ M) ∧
      (a '' B).Infinite ∧ (a '' C).Infinite ∧ ¬ ∃ i ∈ B, Fits (first true) (a i) := by
  obtain ⟨G, hg, ha⟩ := ha
  have h (b : Bool) : (a '' {i | a i 0 = b}).Infinite := by
    simpa only [fits_first, Set.mem_univ, true_and] using
      (many_in_bag hg ha (first b) (all_indices M)).2
  refine ⟨?_, ?_, fun i _ => (num i : M).2, h false, h true, ?_⟩
  · ext i
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    cases a i 0 <;> simp
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ =>
      Bool.false_ne_true ((show _ = false from h₁).symm.trans h₂)
  · rintro ⟨i, hi, hfit⟩
    exact Bool.false_ne_true ((show a i 0 = false from hi).symm.trans ((fits_first ..).mp hfit))

end Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Rows
