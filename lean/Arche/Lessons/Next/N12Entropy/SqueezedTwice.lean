import Arche.Lessons.Next.N12Entropy.Excess
import Arche.Lessons.Next.N12Averages.ManyFromOne
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Squeeze it twice

The letters `X 0, X 1, …` are independent variables on a probability space, and the code word of the
letter `i` is `w i`. Prefix codes are those of `Arche.Lessons.FiniteChance.SourceCoding`, and
`cost l = 2 ^ (-l)`. The digits are numbered from `0`; the digit `1` is `true`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Entropy.SqueezedTwice
open _root_.MeasureTheory ProbabilityTheory Finset
open FiniteChance.Space (Law)
open FiniteChance.SourceCoding (Word code cost kraft)
open Excess (cost_pos average entropy excess logb_cost)
open Arche.Lessons.Next.N12Chance (Endless.C Endless.cyl Endless.toss)
open scoped Classical ENNReal
variable {I : Type}

/-! ## The row of digits -/

/-- The words of the first `k` letters of `x`, written one after the other. -/
def written (w : I → Word) (x : ℕ → I) (k : ℕ) : Word :=
  ((List.range k).map fun j => w (x j)).flatten

/-- The endless row of digits. If no word is empty, the first `m + 1` words contain the digit at the
place `m`. -/
def digit (w : I → Word) (x : ℕ → I) (m : ℕ) : Bool := (written w x (m + 1)).getD m false

/-- The row begins with `v`: the digits at the first places are those of `v`. -/
def Begins (w : I → Word) (x : ℕ → I) (v : Word) : Prop :=
  ∀ j (h : j < v.length), digit w x j = v[j]

variable {w : I → Word} {x : ℕ → I}

lemma written_zero : written w x 0 = [] := rfl

lemma written_succ (k : ℕ) :
    written w x (k + 1) = w (x 0) ++ written w (fun j => x (j + 1)) k := by
  simp [written, List.range_succ_eq_map, Function.comp_def]

lemma written_mono {k n : ℕ} (h : k ≤ n) : written w x k <+: written w x n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    exact ih.trans ⟨w (x n), by simp [written, List.range_succ]⟩

lemma le_length (hw : ∀ i, 1 ≤ (w i).length) (x : ℕ → I) (k : ℕ) :
    k ≤ (written w x k).length := by
  induction k generalizing x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [written_succ, List.length_append]
    have := hw (x 0)
    have := ih fun j => x (j + 1)
    omega

lemma getElem_of_prefix {u v : Word} (h : u <+: v) {j : ℕ} (hj : j < u.length) :
    v[j]'(hj.trans_le h.length_le) = u[j] := (h.getElem hj).symm

/-- The digits are those of the written words, as far as one has written. -/
lemma digit_eq (hw : ∀ i, 1 ≤ (w i).length) (x : ℕ → I) (k m : ℕ)
    (h : m < (written w x k).length) : digit w x m = (written w x k)[m] := by
  have a : m < (written w x (m + 1)).length := le_length hw x (m + 1)
  rw [digit, List.getD_eq_getElem _ _ a]
  rcases le_total k (m + 1) with c | c
  · exact getElem_of_prefix (written_mono c) h
  · exact (getElem_of_prefix (written_mono c) a).symm

/-- The row begins with `v` if and only if `v` is a beginning of enough written words. -/
lemma begins_iff (hw : ∀ i, 1 ≤ (w i).length) (x : ℕ → I) (v : Word) {k : ℕ}
    (hk : v.length ≤ k) : Begins w x v ↔ v <+: written w x k := by
  have len := hk.trans (le_length hw x k)
  rw [List.prefix_iff_eq_take]
  constructor
  · intro h
    refine List.ext_getElem (by simp [len]) fun j h1 h2 => ?_
    rw [List.getElem_take, ← digit_eq hw x k j (h1.trans_le len), h j h1]
  · intro h j hj
    rw [digit_eq hw x k j (hj.trans_le len)]
    conv_rhs => rw [List.getElem_of_eq h hj]
    rw [List.getElem_take]

/-- Step 1. If no word of the code is a proper beginning of `v`, only the first word counts. -/
lemma begins_first (hw : ∀ i, 1 ≤ (w i).length) (v : Word) (no : ∀ i, w i <+: v → w i = v)
    (x : ℕ → I) : Begins w x v ↔ v <+: w (x 0) := by
  rw [begins_iff hw x v (Nat.le_succ v.length), written_succ]
  refine ⟨fun h => ?_, fun h => h.trans (List.prefix_append _ _)⟩
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append _ _) with c | c
  · exact c
  · rw [no _ c]

/-- Step 2. The word `w i` at the beginning is the word of the first letter. -/
lemma begins_later [Fintype I] {l : I → ℕ} (c : code univ l w) (hw : ∀ i, 1 ≤ (w i).length)
    (i : I) (v : Word) (x : ℕ → I) :
    Begins w x (w i ++ v) ↔ x 0 = i ∧ Begins w (fun j => x (j + 1)) v := by
  rw [begins_iff hw x _ (Nat.le_succ _), written_succ,
    begins_iff hw (fun j => x (j + 1)) v (k := (w i ++ v).length) (by simp)]
  constructor
  · intro h
    have e : x 0 = i := by
      rcases List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans h)
        (List.prefix_append _ _) with d | d
      · exact (c.2 _ (mem_univ _) _ (mem_univ _) d).symm
      · exact c.2 _ (mem_univ _) _ (mem_univ _) d
    rw [e, List.prefix_append_right_inj] at h
    exact ⟨e, h⟩
  · rintro ⟨e, h⟩
    rw [e, List.prefix_append_right_inj]
    exact h

/-! ## Step 1: the words of the code fill the whole tree -/

lemma cost_add (a b : ℕ) : cost (a + b) = cost a * cost b := by
  unfold cost; rw [pow_add, mul_inv]

variable [Fintype I] {l : I → ℕ}

/-- The rooms of the words that begin with `v` have the sum `2 ^ (-|v|)`. -/
lemma fill (c : code univ l w) (full : ∑ i, cost (l i) = 1) (v : Word)
    (no : ∀ i, w i <+: v → w i = v) :
    ∑ i ∈ univ.filter (fun i => v <+: w i), cost (l i) = cost v.length := by
  have len (i : I) : (w i).length = l i := c.1 i (mem_univ _)
  apply le_antisymm
  · -- leave out `v` at the beginning of each word
    have k := (kraft fun i : {i // v <+: w i} => l i - v.length).mp
      ⟨fun i => (w i).drop v.length, fun i _ => by simp [len], fun i _ j _ h => by
        obtain ⟨a, ha⟩ := i.2
        obtain ⟨b, hb⟩ := j.2
        apply Subtype.ext
        refine c.2 _ (mem_univ _) _ (mem_univ _) ?_
        simp only [← ha, ← hb, List.drop_left] at h ⊢
        exact (List.prefix_append_right_inj v).mpr h⟩
    have e : ∑ i ∈ univ.filter (fun i => v <+: w i), cost (l i) =
        cost v.length * ∑ i : {i // v <+: w i}, cost (l i - v.length) := by
      rw [mul_sum, sum_subtype (p := fun i => v <+: w i) _ (by simp) fun i => cost (l i)]
      refine sum_congr rfl fun i _ => ?_
      have := i.2.length_le
      rw [len] at this
      rw [← cost_add, Nat.add_sub_cancel' this]
    rw [e]
    exact mul_le_of_le_one_right (cost_pos _).le k
  · -- replace all these words by the one word `v`
    have k := (kraft fun o : Option {i // ¬ v <+: w i} => o.elim v.length fun i => l i).mp
      ⟨fun o => o.elim v fun i => w i, by rintro (_ | i) _ <;> simp [len], by
        rintro (_ | i) _ (_ | j) _ h
        · rfl
        · exact absurd h j.2
        · exact absurd (show v <+: w i by rw [no i h]) i.2
        · exact congrArg some (Subtype.ext (c.2 _ (mem_univ _) _ (mem_univ _) h))⟩
    rw [Fintype.sum_option] at k
    simp only [Option.elim] at k
    have e : ∑ i : {i // ¬ v <+: w i}, cost (l i) =
        ∑ i ∈ univ.filter (fun i => ¬ v <+: w i), cost (l i) :=
      (sum_subtype _ (by simp) fun i => cost (l i)).symm
    have s := sum_filter_add_sum_filter_not univ (fun i => v <+: w i) fun i => cost (l i)
    rw [full] at s
    rw [e] at k
    linarith

/-! ## Step 2: all beginnings -/

variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma written_congr {x y : ℕ → I} {k : ℕ} (h : ∀ j < k, x j = y j) :
    written w x k = written w y k := by
  unfold written
  congr 1
  exact List.map_congr_left fun j hj => by rw [h j (List.mem_range.mp hj)]

lemma measurable_begins (hw : ∀ i, 1 ≤ (w i).length) {X : ℕ → Ω → I} (hX : ∀ k, Measurable (X k))
    (v : Word) : MeasurableSet {ω | Begins w (fun k => X k ω) v} := by
  let T (ω : Ω) (j : Fin v.length) : I := X j ω
  have m : Measurable T := measurable_pi_iff.mpr fun j => hX j
  by_cases ne : Nonempty I
  · have i := ne.some
    let A : Set (Fin v.length → I) :=
      {y | v <+: written w (fun j => if h : j < v.length then y ⟨j, h⟩ else i) v.length}
    have e : {ω | Begins w (fun k => X k ω) v} = T ⁻¹' A := by
      ext ω
      simp only [Set.mem_ofPred_eq, begins_iff hw _ v le_rfl, Set.mem_preimage, A]
      rw [written_congr fun j hj => ?_]
      simp [T, hj]
    rw [e]
    exact m A.toFinite.measurableSet
  · have : {ω | Begins w (fun k => X k ω) v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω => (ne ⟨X 0 ω⟩).elim
    rw [this]
    exact MeasurableSet.empty

omit [IsProbabilityMeasure P] in
/-- The first letter is independent of the later ones, as far as finitely many of these count. -/
lemma first_and_later (hw : ∀ i, 1 ≤ (w i).length) {X : ℕ → Ω → I} (hX : ∀ k, Measurable (X k))
    (ind : iIndepFun X P) (i : I) (v : Word) :
    P.real {ω | X 0 ω = i ∧ Begins w (fun k => X (k + 1) ω) v} =
      P.real (X 0 ⁻¹' {i}) * P.real {ω | Begins w (fun k => X (k + 1) ω) v} := by
  let S : Finset ℕ := (range v.length).image Nat.succ
  have mS {j : ℕ} (hj : j < v.length) : j + 1 ∈ S := mem_image_of_mem _ (mem_range.mpr hj)
  have h := ind.indepFun_finset {0} S (by simp [S]) hX
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h
  let A : Set (({0} : Finset ℕ) → I) := {y | y ⟨0, by simp⟩ = i}
  let B : Set (S → I) :=
    {y | v <+: written w (fun j => if h : j + 1 ∈ S then y ⟨j + 1, h⟩ else i) v.length}
  have eA : (fun ω (j : ({0} : Finset ℕ)) => X j ω) ⁻¹' A = X 0 ⁻¹' {i} := rfl
  have eB : (fun ω (j : S) => X j ω) ⁻¹' B = {ω | Begins w (fun k => X (k + 1) ω) v} := by
    ext ω
    simp only [Set.mem_ofPred_eq, begins_iff hw _ v le_rfl, Set.mem_preimage, B]
    rw [written_congr fun j hj => ?_]
    simp [mS hj]
  have := h A B A.toFinite.measurableSet B.toFinite.measurableSet
  rw [eA, eB] at this
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul, ← this]
  rfl

/-- The chance that the row begins with `v` is `2 ^ (-|v|)`, by induction on the length of `v`. -/
lemma all_beginnings (c : code univ l w) (hl : ∀ i, 1 ≤ l i) (full : ∑ i, cost (l i) = 1) :
    ∀ (n : ℕ) (v : Word), v.length = n → ∀ X : ℕ → Ω → I, (∀ k, Measurable (X k)) →
      iIndepFun X P → (∀ k i, P.real (X k ⁻¹' {i}) = cost (l i)) →
      P.real {ω | Begins w (fun k => X k ω) v} = cost v.length := by
  have hw (i : I) : 1 ≤ (w i).length := (hl i).trans_eq (c.1 i (mem_univ _)).symm
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv X hX ind law
    by_cases no : ∀ i, w i <+: v → w i = v
    · have e : {ω | Begins w (fun k => X k ω) v} =
          X 0 ⁻¹' (univ.filter fun i => v <+: w i : Finset I) := by
        ext ω
        simp [begins_first hw v no]
      rw [e, ← sum_measureReal_preimage_singleton _ fun i _ => hX 0 (measurableSet_singleton i),
        sum_congr rfl fun i _ => law 0 i, fill c full v no]
    · push Not at no
      obtain ⟨i, ⟨v', rfl⟩, -⟩ := no
      have e : {ω | Begins w (fun k => X k ω) (w i ++ v')} =
          {ω | X 0 ω = i ∧ Begins w (fun k => X (k + 1) ω) v'} := by
        ext ω
        exact begins_later c hw i v' _
      have short : v'.length < n := by
        rw [← hv, List.length_append]
        have := hw i
        omega
      rw [e, first_and_later hw hX ind, law, ih _ short v' rfl (fun k => X (k + 1))
        (fun k => hX _) (ind.precomp (Nat.succ_injective)) (fun k => law _),
        List.length_append, cost_add, c.1 i (mem_univ _)]

/-! ## The digits are the tosses of a fair coin -/

/-- The first `m` digits. -/
def first (w : I → Word) (X : ℕ → Ω → I) (m : ℕ) (ω : Ω) : Fin m → Bool :=
  fun j => digit w (fun k => X k ω) j

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace Ω] in
lemma first_iff (X : ℕ → Ω → I) {m : ℕ} (u : Fin m → Bool) (ω : Ω) :
    first w X m ω = u ↔ Begins w (fun k => X k ω) (List.ofFn u) := by
  simp only [Begins, List.length_ofFn, List.getElem_ofFn, funext_iff, first, Fin.forall_iff]

/-- If all beginnings have the right chance, the digits are independent and fair. The certificate for
endless tossing is used: a probability on the endless rows is known from the beginnings. -/
lemma digits_fair {Y : ℕ → Ω → Bool} (hm : ∀ m (u : Fin m → Bool),
      MeasurableSet {ω | (fun j : Fin m => Y j ω) = u})
    (h : ∀ m (u : Fin m → Bool), P {ω | (fun j : Fin m => Y j ω) = u} = 2⁻¹ ^ m) :
    iIndepFun Y P ∧ ∀ m b, P (Y m ⁻¹' {b}) = 2⁻¹ := by
  let F : Ω → Endless.C := fun ω m => Y m ω
  have cyl {m : ℕ} (u : Fin m → Bool) :
      F ⁻¹' Endless.cyl u = {ω | (fun j : Fin m => Y j ω) = u} := by
    ext ω; exact funext_iff.symm
  have mF : Measurable F := by
    refine measurable_generateFrom ?_
    rintro _ ⟨m, u, rfl⟩
    rw [cyl]; exact hm m u
  have prob : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).2 inferInstance
  have e : P.map F = Endless.toss := N12Chance.Endless.eq_of_agree fun m u => by
    rw [Measure.map_apply mF (N12Chance.Endless.measurableSet_cyl u), cyl, h,
      N12Chance.Endless.toss_cyl]
  have inv : N12Chance.Endless.Invariant (P.map F) := e ▸ N12Chance.Endless.toss_invariant
  have ind := N12Averages.ManyFromOne.tosses_indep inv
  have mt := N12Averages.ManyFromOne.measurable_toss
  have pre (m : ℕ) (A : Set Bool) :
      P.map F ((fun x : Endless.C => x m) ⁻¹' A) = P (Y m ⁻¹' A) :=
    Measure.map_apply mF (mt m A.toFinite.measurableSet)
  constructor
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at ind ⊢
    intro S A hA
    have := ind S hA
    simp only [pre] at this
    rw [← this, Measure.map_apply mF
      (Finset.measurableSet_biInter S fun m hm => mt m (hA m hm))]
    simp only [Set.preimage_iInter]
    rfl
  · intro m b
    rw [← pre]
    have := N12Averages.ManyFromOne.some_tosses inv {m} fun _ => {b}
    simpa [Set.preimage] using this

/-- Certifies `x.prob.codes.squeezed-twice.solution`. The endless row `digit` continues all rows of
written words. Each finite word `v` is its beginning with the chance `2 ^ (-|v|)`. (a) The digits are
independent, and each is `0` or `1` with the chance `1/2`. (b) The first `m` digits have the entropy
`m`, and each prefix code for them has an average length of at least `m`. -/
theorem squeezed_twice (_hn : 2 ≤ Fintype.card I) (hl : ∀ i, 1 ≤ l i)
    (full : ∑ i, ((2 : ℝ) ^ l i)⁻¹ = 1) (c : code univ l w) (X : ℕ → Ω → I)
    (hX : ∀ k, Measurable (X k)) (ind : iIndepFun X P)
    (law : ∀ k i, P.real (X k ⁻¹' {i}) = ((2 : ℝ) ^ l i)⁻¹) :
    (∀ ω k m, ∀ h : m < (written w (fun k => X k ω) k).length,
      digit w (fun k => X k ω) m = (written w (fun k => X k ω) k)[m]) ∧
    (∀ v : Word, P.real {ω | Begins w (fun k => X k ω) v} = ((2 : ℝ) ^ v.length)⁻¹) ∧
    (iIndepFun (fun m ω => digit w (fun k => X k ω) m) P ∧
      ∀ m b, P.real {ω | digit w (fun k => X k ω) m = b} = 1 / 2) ∧
    ∀ m : ℕ, ∃ q : Law (Fin m → Bool), (∀ u, q.w u = P.real {ω | first w X m ω = u}) ∧
      entropy q = m ∧
      ∀ (k : (Fin m → Bool) → ℕ) (z : (Fin m → Bool) → Word), code univ k z →
        (m : ℝ) ≤ ∫ ω, (k (first w X m ω) : ℝ) ∂P := by
  have hw (i : I) : 1 ≤ (w i).length := (hl i).trans_eq (c.1 i (mem_univ _)).symm
  have all (v : Word) : P.real {ω | Begins w (fun k => X k ω) v} = cost v.length :=
    all_beginnings c hl full _ v rfl X hX ind law
  have rows (m : ℕ) (u : Fin m → Bool) : P.real {ω | first w X m ω = u} = cost m := by
    simp only [first_iff, all, List.length_ofFn]
  have mrows (m : ℕ) (u : Fin m → Bool) : MeasurableSet {ω | first w X m ω = u} := by
    simp only [first_iff]
    exact measurable_begins hw hX _
  have fair := digits_fair (P := P) (Y := fun m ω => digit w (fun k => X k ω) m) mrows
    fun m u => by
      have := rows m u
      rw [measureReal_def] at this
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      change ENNReal.ofReal (P {ω | first w X m ω = u}).toReal = _
      rw [this, cost, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le,
        ENNReal.inv_pow, ENNReal.ofReal_ofNat]
  refine ⟨fun ω k m h => digit_eq hw _ k m h, all, ⟨fair.1, fun m b => ?_⟩, fun m => ?_⟩
  · have := fair.2 m b
    rw [measureReal_def]
    change (P ((fun ω => digit w (fun k => X k ω) m) ⁻¹' {b})).toReal = _
    rw [this]; simp
  -- Step 3
  have mf : Measurable (first w X m) := measurable_to_countable' fun u => mrows m u
  let q : Law (Fin m → Bool) := ⟨fun u => P.real {ω | first w X m ω = u},
    fun _ => measureReal_nonneg, by simp [rows, cost]⟩
  have qw (u : Fin m → Bool) : q.w u = cost m := rows m u
  have H : entropy q = m := by
    unfold entropy
    rw [sum_congr rfl fun u _ => by rw [show Real.logb 2 (1 / q.w u) = m by rw [qw, logb_cost]],
      ← sum_mul, q.total, one_mul]
  refine ⟨q, fun _ => rfl, H, fun k z d => ?_⟩
  have pos (u) : 0 < q.w u := by rw [qw]; exact cost_pos m
  obtain ⟨-, e, nn, -⟩ := (excess q pos).2.1 k z d
  have int : ∫ ω, (k (first w X m ω) : ℝ) ∂P = average q k := by
    have : IsProbabilityMeasure (P.map (first w X m)) :=
      (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
    rw [← integral_map (φ := first w X m) (f := fun u => (k u : ℝ)) mf.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, integral_fintype .of_finite]
    refine sum_congr rfl fun u _ => ?_
    rw [map_measureReal_apply mf (measurableSet_singleton u), smul_eq_mul]
    rfl
  rw [int, ← H]
  linarith

end Arche.Lessons.Next.N12Entropy.SqueezedTwice
