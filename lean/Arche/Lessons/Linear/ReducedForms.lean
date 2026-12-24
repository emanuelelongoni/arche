import Arche.Lessons.Rings.RowRepresentatives
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! The reduced matrices with two rows and three columns: the seven kinds, their number over a
finite field, and the row classes over the field with two elements. Columns are numbered from
zero here and from one in the atom. -/

open Matrix Arche.Pivots Arche.RowRepresentatives
namespace Arche.Lessons.Linear.ReducedForms

variable {K : Type*} [Field K]

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 3) K

/-- The set of columns in which the pivots stand. -/
noncomputable def pivotColumns (R : Mat K) : Finset (Fin 3) := by
  classical exact Finset.univ.filter fun j => ∃ i, Leads R i j

/-! The seven kinds, named by their pivot columns. -/
def none : Mat K := !![0, 0, 0; 0, 0, 0]
def one (p : K × K) : Mat K := !![1, p.1, p.2; 0, 0, 0]
def two (s : K) : Mat K := !![0, 1, s; 0, 0, 0]
def three : Mat K := !![0, 0, 1; 0, 0, 0]
def oneTwo (p : K × K) : Mat K := !![1, 0, p.1; 0, 1, p.2]
def oneThree (s : K) : Mat K := !![1, s, 0; 0, 0, 1]
def twoThree : Mat K := !![0, 1, 0; 0, 0, 1]

variable {R : Mat K}

lemma mem_pivots {j : Fin 3} : j ∈ pivotColumns R ↔ ∃ i, Leads R i j := by
  classical simp [pivotColumns]

/-- A row starts at one place only. -/
lemma sameStart {i : Fin 2} {j p : Fin 3} (h : Leads R i j) (g : Leads R i p) : j = p := by
  have start {a b : Fin 3} (ha : Leads R i a) (hb : Leads R i b) : ¬ a < b := fun lt => by
    have := hb.2.1 a lt
    rw [ha.1 i, ite_eq_left rfl] at this
    exact one_ne_zero this
  exact le_antisymm (not_lt.mp (start g h)) (not_lt.mp (start h g))

/-- A zero row has no pivot. -/
lemma noStart {i : Fin 2} (z : ∀ j, R i j = 0) (j : Fin 3) : ¬ Leads R i j := fun h => by
  have := h.1 i
  rw [z j, ite_eq_left rfl] at this
  exact zero_ne_one this

/-- The zero rows come last, and the second pivot stands further to the right than the first. -/
lemma firstRow (hR : Reduced R) {j : Fin 3} (h : Leads R 1 j) : ∃ p < j, Leads R 0 p := by
  obtain ⟨b, lt, nz⟩ := h.2.2 0 (by decide)
  obtain z | ⟨p, hp⟩ := hR 0
  · exact (nz (z b)).elim
  · exact ⟨p, (not_lt.mp fun l => nz (hp.2.1 b l)).trans_lt lt, hp⟩

lemma pivots_zero (z : ∀ i j, R i j = 0) : pivotColumns R = ∅ := by
  ext j
  simp only [mem_pivots, Finset.notMem_empty, iff_false]
  exact fun ⟨i, h⟩ => noStart (z i) j h

lemma pivots_single {p : Fin 3} (h : Leads R 0 p) (z : ∀ j, R 1 j = 0) :
    pivotColumns R = {p} := by
  ext j
  rw [mem_pivots, Fin.exists_fin_two, Finset.mem_singleton]
  constructor
  · rintro (g | g)
    · exact sameStart g h
    · exact (noStart z j g).elim
  · rintro rfl
    exact Or.inl h

lemma pivots_pair {p r : Fin 3} (h : Leads R 0 p) (g : Leads R 1 r) :
    pivotColumns R = {p, r} := by
  ext j
  rw [mem_pivots, Fin.exists_fin_two, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (e | e)
    · exact Or.inl (sameStart e h)
    · exact Or.inr (sameStart e g)
  · rintro (rfl | rfl)
    · exact Or.inl h
    · exact Or.inr g

/-- With at most one pivot the second row is zero: a pivot there comes with one in the first. -/
lemma secondZero (hR : Reduced R) (few : (pivotColumns R).card ≤ 1) : ∀ j, R 1 j = 0 := by
  obtain z | ⟨r, hr⟩ := hR 1
  · exact z
  · obtain ⟨p, lt, hp⟩ := firstRow hR hr
    rw [pivots_pair hp hr, Finset.card_pair lt.ne] at few
    omega

/-- With two pivots each row has one. -/
lemma bothStart (hR : Reduced R) (many : (pivotColumns R).card = 2) :
    ∃ p r, p < r ∧ Leads R 0 p ∧ Leads R 1 r := by
  obtain z | ⟨r, hr⟩ := hR 1
  · obtain y | ⟨p, hp⟩ := hR 0
    · rw [pivots_zero (Fin.forall_fin_two.mpr ⟨y, z⟩)] at many
      simp at many
    · rw [pivots_single hp z] at many
      simp at many
  · obtain ⟨p, lt, hp⟩ := firstRow hR hr
    exact ⟨p, r, lt, hp, hr⟩

/-! The matrices of the seven kinds are reduced, with the stated pivot columns. -/

lemma single_reduced {p : Fin 3} (h : Leads R 0 p) (z : ∀ j, R 1 j = 0) :
    Reduced R ∧ pivotColumns R = {p} :=
  ⟨Fin.forall_fin_two.mpr ⟨Or.inr ⟨p, h⟩, Or.inl z⟩, pivots_single h z⟩

lemma pair_reduced {p r : Fin 3} (h : Leads R 0 p) (g : Leads R 1 r) :
    Reduced R ∧ pivotColumns R = {p, r} :=
  ⟨Fin.forall_fin_two.mpr ⟨Or.inr ⟨p, h⟩, Or.inr ⟨r, g⟩⟩, pivots_pair h g⟩

lemma none_kind : Reduced (none : Mat K) ∧ pivotColumns (none : Mat K) = ∅ := by
  have z : ∀ i j, (none : Mat K) i j = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  exact ⟨fun i => Or.inl (z i), pivots_zero z⟩

lemma one_kind (p : K × K) : Reduced (one p) ∧ pivotColumns (one p) = {0} := by
  apply single_reduced
  · simp [Leads, one, Fin.forall_fin_succ]
  · simp [one, Fin.forall_fin_succ]

lemma two_kind (s : K) : Reduced (two s) ∧ pivotColumns (two s) = {1} := by
  apply single_reduced
  · simp [Leads, two, Fin.forall_fin_succ]
  · simp [two, Fin.forall_fin_succ]

lemma three_kind : Reduced (three : Mat K) ∧ pivotColumns (three : Mat K) = {2} := by
  apply single_reduced
  · simp [Leads, three, Fin.forall_fin_succ, Fin.exists_fin_succ]
  · simp [three, Fin.forall_fin_succ]

lemma oneTwo_kind (p : K × K) : Reduced (oneTwo p) ∧ pivotColumns (oneTwo p) = {0, 1} := by
  apply pair_reduced <;> simp [Leads, oneTwo, Fin.forall_fin_succ]

lemma oneThree_kind (s : K) : Reduced (oneThree s) ∧ pivotColumns (oneThree s) = {0, 2} := by
  apply pair_reduced <;> simp [Leads, oneThree, Fin.forall_fin_succ, Fin.exists_fin_succ]

lemma twoThree_kind : Reduced (twoThree : Mat K) ∧ pivotColumns (twoThree : Mat K) = {1, 2} := by
  apply pair_reduced <;> simp [Leads, twoThree, Fin.forall_fin_succ, Fin.exists_fin_succ]

/-- Step 1. The reduced matrices with at most one pivot. -/
theorem atMostOne (R : Mat K) : Reduced R ∧ (pivotColumns R).card ≤ 1 ↔
    R = none ∨ (∃ p, R = one p) ∨ (∃ s, R = two s) ∨ R = three := by
  constructor
  · rintro ⟨hR, few⟩
    have z := secondZero hR few
    obtain y | ⟨p, hp⟩ := hR 0
    · left
      ext i j; fin_cases i <;> fin_cases j <;> simp [none, y, z]
    · right
      -- The entries before the pivot are zero, and those after it are kept as parameters.
      have pivot : R 0 p = 1 := by rw [hp.1 0, ite_eq_left rfl]
      have before := hp.2.1
      fin_cases p
      · refine Or.inl ⟨(R 0 1, R 0 2), ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp_all [one]
      · refine Or.inr (Or.inl ⟨R 0 2, ?_⟩)
        have a := before 0 (by decide)
        ext i j; fin_cases i <;> fin_cases j <;> simp_all [two]
      · refine Or.inr (Or.inr ?_)
        have a := before 0 (by decide)
        have b := before 1 (by decide)
        ext i j; fin_cases i <;> fin_cases j <;> simp_all [three]
  · rintro (rfl | ⟨p, rfl⟩ | ⟨s, rfl⟩ | rfl)
    · exact ⟨none_kind.1, by simp [none_kind.2]⟩
    · exact ⟨(one_kind p).1, by simp [(one_kind p).2]⟩
    · exact ⟨(two_kind s).1, by simp [(two_kind s).2]⟩
    · exact ⟨three_kind.1, by simp [three_kind.2]⟩

/-- Step 2. The reduced matrices with two pivots. -/
theorem twoPivots (R : Mat K) : Reduced R ∧ (pivotColumns R).card = 2 ↔
    (∃ p, R = oneTwo p) ∨ (∃ s, R = oneThree s) ∨ R = twoThree := by
  constructor
  · rintro ⟨hR, many⟩
    obtain ⟨p, r, lt, hp, hr⟩ := bothStart hR many
    -- Each pivot is alone in its column, and the entries before it in its row are zero.
    have p0 : R 0 p = 1 := by rw [hp.1 0, ite_eq_left rfl]
    have p1 : R 1 p = 0 := by rw [hp.1 1, ite_eq_right (by decide)]
    have r0 : R 0 r = 0 := by rw [hr.1 0, ite_eq_right (by decide)]
    have r1 : R 1 r = 1 := by rw [hr.1 1, ite_eq_left rfl]
    have places : ∀ p r : Fin 3, p < r →
        (p = 0 ∧ r = 1) ∨ (p = 0 ∧ r = 2) ∨ (p = 1 ∧ r = 2) := by decide
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := places p r lt
    · refine Or.inl ⟨(R 0 2, R 1 2), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp_all [oneTwo]
    · refine Or.inr (Or.inl ⟨R 0 1, ?_⟩)
      have a := hr.2.1 1 (by decide)
      ext i j; fin_cases i <;> fin_cases j <;> simp_all [oneThree]
    · refine Or.inr (Or.inr ?_)
      have a := hp.2.1 0 (by decide)
      have b := hr.2.1 0 (by decide)
      ext i j; fin_cases i <;> fin_cases j <;> simp_all [twoThree]
  · rintro (⟨p, rfl⟩ | ⟨s, rfl⟩ | rfl)
    · exact ⟨(oneTwo_kind p).1, by simp [(oneTwo_kind p).2]⟩
    · exact ⟨(oneThree_kind s).1, by simp [(oneThree_kind s).2]⟩
    · exact ⟨twoThree_kind.1, by simp [twoThree_kind.2]⟩

/-- The seven sets of pivot columns. -/
def seven : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}

/-- The seven kinds cover the reduced matrices. -/
lemma cover (hR : Reduced R) :
    (R = none ∨ (∃ p, R = one p) ∨ (∃ s, R = two s) ∨ R = three) ∨
      (∃ p, R = oneTwo p) ∨ (∃ s, R = oneThree s) ∨ R = twoThree := by
  by_cases few : (pivotColumns R).card ≤ 1
  · exact Or.inl ((atMostOne R).mp ⟨hR, few⟩)
  · refine Or.inr ((twoPivots R).mp ⟨hR, ?_⟩)
    obtain z | ⟨r, hr⟩ := hR 1
    · obtain y | ⟨p, hp⟩ := hR 0
      · simp [pivots_zero (Fin.forall_fin_two.mpr ⟨y, z⟩)] at few
      · simp [pivots_single hp z] at few
    · obtain ⟨p, lt, hp⟩ := firstRow hR hr
      rw [pivots_pair hp hr, Finset.card_pair lt.ne]

/-- Part (a): the kind of a reduced matrix is read off its set of pivot columns. -/
theorem kinds (R : Mat K) :
    (Reduced R → pivotColumns R ∈ seven) ∧
    (Reduced R ∧ pivotColumns R = ∅ ↔ R = none) ∧
    (Reduced R ∧ pivotColumns R = {0} ↔ ∃ p, R = one p) ∧
    (Reduced R ∧ pivotColumns R = {1} ↔ ∃ s, R = two s) ∧
    (Reduced R ∧ pivotColumns R = {2} ↔ R = three) ∧
    (Reduced R ∧ pivotColumns R = {0, 1} ↔ ∃ p, R = oneTwo p) ∧
    (Reduced R ∧ pivotColumns R = {0, 2} ↔ ∃ s, R = oneThree s) ∧
    (Reduced R ∧ pivotColumns R = {1, 2} ↔ R = twoThree) := by
  refine ⟨fun hR => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain (rfl | ⟨p, rfl⟩ | ⟨s, rfl⟩ | rfl) | ⟨p, rfl⟩ | ⟨s, rfl⟩ | rfl := cover hR <;>
      simp only [none_kind.2, (one_kind _).2, (two_kind _).2, three_kind.2, (oneTwo_kind _).2,
        (oneThree_kind _).2, twoThree_kind.2] <;> decide
  all_goals first
    | (rintro rfl; exact none_kind)
    | (rintro rfl; exact three_kind)
    | (rintro rfl; exact twoThree_kind)
    | (rintro ⟨p, rfl⟩; exact one_kind p)
    | (rintro ⟨p, rfl⟩; exact two_kind p)
    | (rintro ⟨p, rfl⟩; exact oneTwo_kind p)
    | (rintro ⟨p, rfl⟩; exact oneThree_kind p)
    | (rintro ⟨hR, e⟩
       obtain (rfl | ⟨p, rfl⟩ | ⟨s, rfl⟩ | rfl) | ⟨p, rfl⟩ | ⟨s, rfl⟩ | rfl := cover hR <;>
       simp only [none_kind.2, (one_kind _).2, (two_kind _).2, three_kind.2, (oneTwo_kind _).2,
         (oneThree_kind _).2, twoThree_kind.2] at e <;>
       first | rfl | exact ⟨_, rfl⟩ | exact absurd e (by decide))

/-- The free entries are read off the matrix, so different choices give different matrices. -/
theorem free : Function.Injective (one (K := K)) ∧ Function.Injective (two (K := K)) ∧
    Function.Injective (oneTwo (K := K)) ∧ Function.Injective (oneThree (K := K)) := by
  refine ⟨fun p r h => ?_, fun s t h => ?_, fun p r h => ?_, fun s t h => ?_⟩
  · exact Prod.ext (congrFun (congrFun h 0) 1) (congrFun (congrFun h 0) 2)
  · exact congrFun (congrFun h 0) 2
  · exact Prod.ext (congrFun (congrFun h 0) 2) (congrFun (congrFun h 1) 2)
  · exact congrFun (congrFun h 0) 1

/-- The number of reduced matrices with a given set of pivot columns. -/
noncomputable def size (K : Type*) [Field K] (S : Finset (Fin 3)) : ℕ :=
  Nat.card {R : Mat K // Reduced R ∧ pivotColumns R = S}

/-- The sizes of the seven kinds. -/
lemma sizes (K : Type*) [Field K] : size K ∅ = 1 ∧ size K {0} = Nat.card K ^ 2 ∧
    size K {1} = Nat.card K ∧ size K {2} = 1 ∧ size K {0, 1} = Nat.card K ^ 2 ∧
    size K {0, 2} = Nat.card K ∧ size K {1, 2} = 1 := by
  have single {S : Finset (Fin 3)} (B : Mat K)
      (h : ∀ R : Mat K, Reduced R ∧ pivotColumns R = S ↔ R = B) : size K S = 1 := by
    rw [size, Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_unique]
  have param {S : Finset (Fin 3)} {T : Type _} (f : T → Mat K) (inj : Function.Injective f)
      (h : ∀ R : Mat K, Reduced R ∧ pivotColumns R = S ↔ ∃ t, R = f t) :
      size K S = Nat.card T := by
    rw [size, Nat.card_congr (Equiv.subtypeEquivRight fun R =>
      (h R).trans (exists_congr fun _ => eq_comm))]
    exact (Nat.card_congr (Equiv.ofInjective f inj)).symm
  have square : Nat.card (K × K) = Nat.card K ^ 2 := by rw [Nat.card_prod, sq]
  obtain ⟨i1, i2, i12, i13⟩ := free (K := K)
  exact ⟨single _ fun R => (kinds R).2.1,
    (param _ i1 fun R => (kinds R).2.2.1).trans square,
    param _ i2 fun R => (kinds R).2.2.2.1,
    single _ fun R => (kinds R).2.2.2.2.1,
    (param _ i12 fun R => (kinds R).2.2.2.2.2.1).trans square,
    param _ i13 fun R => (kinds R).2.2.2.2.2.2.1,
    single _ fun R => (kinds R).2.2.2.2.2.2.2⟩

/-- Step 3, part (b): the count, as the sum of the sizes of the seven kinds. -/
theorem count (K : Type*) [Field K] [Finite K] :
    Nat.card {R : Mat K // Reduced R} = 2 * Nat.card K ^ 2 + 2 * Nat.card K + 3 := by
  classical
  have := Fintype.ofFinite K
  have total : Nat.card {R : Mat K // Reduced R} = ∑ S ∈ seven, size K S := by
    simp only [size, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.card_eq_sum_card_fiberwise (f := pivotColumns) (t := seven)
      fun R h => (kinds R).1 (Finset.mem_filter.mp h).2]
    exact Finset.sum_congr rfl fun S _ => by rw [Finset.filter_filter]
  obtain ⟨a, b, c, d, e, f, g⟩ := sizes K
  rw [total, seven]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, a, b, c, d, e, f, g]
  ring

/-- Two matrices belong together when row operations turn one into the other. -/
def classes (K : Type*) [Field K] : Setoid (Mat K) where
  r := Moves
  iseqv := ⟨.refl, .reverse, .trans⟩

/-- Every class contains exactly one reduced matrix, so there are as many classes as those. -/
lemma asMany (K : Type*) [Field K] :
    Nat.card (Quotient (classes K)) = Nat.card {R : Mat K // Reduced R} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun R => Quotient.mk (classes K) R.1) ⟨?_, ?_⟩)
  · intro R S h
    have moves : Moves R.1 S.1 := Quotient.exact (s := classes K) h
    exact Subtype.ext ((representatives R.1).unique
      ⟨equivalence.refl _, R.2⟩ ⟨(elementary _ _).mp moves, S.2⟩)
  · intro c
    induction c using Quotient.inductionOn with
    | h A =>
      obtain ⟨B, ⟨rel, red⟩, _⟩ := representatives A
      exact ⟨⟨B, red⟩, Quotient.sound (s := classes K) ((elementary A B).mpr rel).reverse⟩

/-- Step 4, part (c): the 64 matrices over a field with two elements form 15 classes. -/
theorem fifteen (K : Type*) [Field K] (h : Nat.card K = 2) :
    Nat.card (Mat K) = 64 ∧ Nat.card (Quotient (classes K)) = 15 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  constructor
  · change Nat.card (Fin 2 → Fin 3 → K) = 64
    rw [Nat.card_fun, Nat.card_fun, h]
    simp
  · rw [asMany, count, h]
    norm_num

/-- **`x.lin.pivot.reduced-forms.solution`.** Parts (a), (b) and (c): the seven kinds with their
free entries over any field, the count over a finite field, the classes over two elements. -/
theorem solution (K : Type*) [Field K] :
    (seven.card = 7 ∧ (∀ S ∈ seven, ∃ R : Mat K, Reduced R ∧ pivotColumns R = S) ∧
      ∀ R : Mat K,
        (Reduced R → pivotColumns R ∈ seven) ∧
        (Reduced R ∧ pivotColumns R = ∅ ↔ R = !![0, 0, 0; 0, 0, 0]) ∧
        (Reduced R ∧ pivotColumns R = {0} ↔ ∃! p : K × K, R = !![1, p.1, p.2; 0, 0, 0]) ∧
        (Reduced R ∧ pivotColumns R = {1} ↔ ∃! s, R = !![0, 1, s; 0, 0, 0]) ∧
        (Reduced R ∧ pivotColumns R = {2} ↔ R = !![0, 0, 1; 0, 0, 0]) ∧
        (Reduced R ∧ pivotColumns R = {0, 1} ↔ ∃! p : K × K, R = !![1, 0, p.1; 0, 1, p.2]) ∧
        (Reduced R ∧ pivotColumns R = {0, 2} ↔ ∃! s, R = !![1, s, 0; 0, 0, 1]) ∧
        (Reduced R ∧ pivotColumns R = {1, 2} ↔ R = !![0, 1, 0; 0, 0, 1])) ∧
    (Finite K →
      Nat.card {R : Mat K // Reduced R} = 2 * Nat.card K ^ 2 + 2 * Nat.card K + 3) ∧
    (Nat.card K = 2 → Nat.card (Mat K) = 64 ∧ Nat.card (Quotient (classes K)) = 15) := by
  have unique {T : Type _} (f : T → Mat K) (inj : Function.Injective f) (R : Mat K) :
      (∃ t, R = f t) ↔ ∃! t, R = f t :=
    ⟨fun ⟨t, h⟩ => ⟨t, h, fun u g => inj (g.symm.trans h)⟩, fun h => h.exists⟩
  obtain ⟨i1, i2, i12, i13⟩ := free (K := K)
  refine ⟨⟨by decide, ?_, fun R => ?_⟩, fun _ => count K, fifteen K⟩
  · intro S hS
    simp only [seven, Finset.mem_insert, Finset.mem_singleton] at hS
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := hS
    exacts [⟨_, none_kind⟩, ⟨_, one_kind 0⟩, ⟨_, two_kind 0⟩, ⟨_, three_kind⟩,
      ⟨_, oneTwo_kind 0⟩, ⟨_, oneThree_kind 0⟩, ⟨_, twoThree_kind⟩]
  · obtain ⟨a, b, c, d, e, f, g, h⟩ := kinds R
    exact ⟨a, b, c.trans (unique _ i1 R), d.trans (unique _ i2 R), e,
      f.trans (unique _ i12 R), g.trans (unique _ i13 R), h⟩

end Arche.Lessons.Linear.ReducedForms
