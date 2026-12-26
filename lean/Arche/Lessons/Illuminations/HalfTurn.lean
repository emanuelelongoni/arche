import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Half a turn in the plane of the affine relations
(comb.topological.linear-van-kampen-flores and comb.ramsey.happy-ending.proof-turn-a-relation).

The points are `v i` with `i : Fin (2 * k + 3)`, in a real vector space of dimension `2 * k`.
Sets of points are given by their sets of indices.

Departure from the atom: the relations `cos t • a + sin t • b` are not used as a continuous family.
For `0 < t < π` such a relation is a positive multiple of `b - y • a` with `y = -cot t`, and `y`
increases with `t` through all real numbers. The coefficient `i` vanishes at `y = x i := b i / a i`,
so the order of the zeros `t i` is the order of the numbers `x i`. We sort them; `g j` in
`odd_balanced` is the number `s(t)` of the atom after `j` of the zeros. -/

open Finset
open scoped Classical

namespace Arche.Lessons.Illuminations.HalfTurn

noncomputable section

/-! ### Counting the sign changes (Step 5) -/

/-- Odd numbers that change by `2` pass between `1` and `-1` an odd number of times exactly if the
first and the last have different signs. -/
lemma odd_changes (g : ℕ → ℤ) (odd : ∀ j, Odd (g j))
    (step : ∀ j, g (j + 1) = g j + 2 ∨ g (j + 1) = g j - 2) (n : ℕ) :
    Odd #{j ∈ range n | g j + g (j + 1) = 0} ↔ (0 < g 0 ↔ g n < 0) := by
  induction n with
  | zero =>
    obtain ⟨r, hr⟩ := odd 0
    simp only [range_zero, filter_empty, card_empty, Nat.not_odd_zero, false_iff]
    omega
  | succ n ih =>
    obtain ⟨r, hr⟩ := odd n
    obtain ⟨q, hq⟩ := odd 0
    have s := step n
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), Nat.odd_add_one, ih]
      omega
    · rw [ih]
      omega

/-- comb.topological.linear-van-kampen-flores.proof, Step 5. If no `a j` is `0` and the `x j` are
different, then the number of `i` for which `a j * (x j - x i)` is as often positive as negative
is odd. -/
theorem odd_balanced {m : ℕ} (hm : Odd m) (a x : Fin m → ℝ) (ha : ∀ j, a j ≠ 0)
    (hx : Function.Injective x) :
    Odd #{i | ∑ j, ((SignType.sign (a j * (x j - x i)) : SignType) : ℤ) = 0} := by
  let σ := Tuple.sort x
  have mono : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
  let e (j : ℕ) : ℤ := if h : j < m then (SignType.sign (a (σ ⟨j, h⟩)) : ℤ) else 1
  have he (j) : e j = 1 ∨ e j = -1 := by
    by_cases h : j < m
    · rcases lt_or_gt_of_ne (ha (σ ⟨j, h⟩)) with l | l <;> simp [e, h, l]
    · simp [e, h]
  let g (j : ℕ) : ℤ := ∑ l ∈ range m, e l - 2 * ∑ l ∈ range j, e l
  have parity (n : ℕ) : Even (∑ l ∈ range n, e l - n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨r, hr⟩ := ih
      rw [sum_range_succ]
      rcases he n with h | h
      · exact ⟨r, by push_cast; omega⟩
      · exact ⟨r - 1, by push_cast; omega⟩
  have total : Odd (∑ l ∈ range m, e l) := by
    obtain ⟨r, hr⟩ := parity m
    obtain ⟨q, hq⟩ := hm
    exact ⟨r + q, by omega⟩
  have key := odd_changes g (fun j => total.sub_even (even_two_mul _))
    (fun j => by
      simp only [g, sum_range_succ]
      rcases he j with h | h <;> rw [h] <;> omega) m
  have ends : 0 < g 0 ↔ g m < 0 := by
    simp only [g, range_zero, sum_empty]
    omega
  have val (i : Fin m) :
      2 * ∑ j, ((SignType.sign (a j * (x j - x (σ i))) : SignType) : ℤ) = g i + g (i + 1) := by
    have cut (n : ℕ) (hn : n ≤ m) :
        ∑ l ∈ range n, e l = ∑ l : Fin m, if (l : ℕ) < n then e l else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun l => if l < n then e l else 0), ← sum_filter]
      congr 1
      ext l
      simp only [mem_range, mem_filter]
      omega
    have all : ∑ l ∈ range m, e l = ∑ l : Fin m, e l := (Fin.sum_univ_eq_sum_range e m).symm
    simp only [g]
    rw [cut i i.2.le, cut (i + 1) i.2, all, ← Equiv.sum_comp σ]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have ej : e j = (SignType.sign (a (σ j)) : ℤ) := by simp [e]
    rw [sign_mul, SignType.coe_mul, ← ej]
    rcases lt_trichotomy j i with h | h | h
    · have : x (σ j) < x (σ i) := mono h
      rw [sign_neg (sub_neg.mpr this), ite_eq_left (show (j : ℕ) < i from h),
        ite_eq_left (show (j : ℕ) < i + 1 by have : (j : ℕ) < i := h; omega)]
      simp only [SignType.coe_neg_one]
      ring
    · subst h
      simp only [sub_self, sign_zero, SignType.coe_zero, mul_zero, lt_irrefl, ite_false,
        Nat.lt_succ_self, ite_true]
      ring
    · have : x (σ i) < x (σ j) := mono h
      have h' : (i : ℕ) < j := h
      rw [sign_pos (sub_pos.mpr this), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [SignType.coe_one]
      ring
  convert key.mpr ends using 1
  symm
  refine card_bij (fun j hj => σ ⟨j, mem_range.mp (mem_filter.mp hj).1⟩) ?_ ?_ ?_
  · intro j hj
    have := val ⟨j, mem_range.mp (mem_filter.mp hj).1⟩
    have := (mem_filter.mp hj).2
    simp only [mem_filter, mem_univ, true_and]
    simp only at *
    omega
  · intro j hj l hl h
    simpa using h
  · intro i hi
    have hi := (mem_filter.mp hi).2
    have := val (σ.symm i)
    rw [Equiv.apply_symm_apply, hi] at this
    exact ⟨σ.symm i, mem_filter.mpr ⟨mem_range.mpr (σ.symm i).2, by omega⟩, by simp⟩

/-! ### Hulls and relations -/

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The convex hull of the points with index in `A`. -/
def hull (v : ι → V) (A : Finset ι) : Set V := convexHull ℝ (v '' A)

lemma mem_hull {v : ι → V} {A : Finset ι} {z : V} :
    z ∈ hull v A ↔
      ∃ w : ι → ℝ, (∀ i ∈ A, 0 ≤ w i) ∧ ∑ i ∈ A, w i = 1 ∧ ∑ i ∈ A, w i • v i = z := by
  constructor
  · intro hz
    refine convexHull_min (t := {z | ∃ w : ι → ℝ, (∀ i ∈ A, 0 ≤ w i) ∧ ∑ i ∈ A, w i = 1 ∧
      ∑ i ∈ A, w i • v i = z}) ?_ ?_ hz
    · rintro _ ⟨i, hi, rfl⟩
      have hi : i ∈ A := hi
      refine ⟨Pi.single i 1, fun j _ => ?_, ?_, ?_⟩
      · by_cases h : j = i
        · subst h; simp
        · simp [h]
      · simp [Pi.single_apply, hi]
      · simp [Pi.single_apply, hi]
    · rintro _ ⟨w, hw, sw, rfl⟩ _ ⟨u, hu, su, rfl⟩ p q hp hq pq
      refine ⟨fun i => p * w i + q * u i, fun i hi => ?_, ?_, ?_⟩
      · have := hw i hi
        have := hu i hi
        positivity
      · rw [sum_add_distrib, ← mul_sum, ← mul_sum, sw, su]
        linarith
      · simp only [add_smul, mul_smul, sum_add_distrib, smul_sum]
  · rintro ⟨w, hw, sw, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem hw sw
      fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩

variable [Fintype ι]

/-- The space `L` of the affine relations between the points. -/
def relations (v : ι → V) : Submodule ℝ (ι → ℝ) :=
  LinearMap.ker ((Fintype.linearCombination ℝ v).prod
    (Fintype.linearCombination ℝ fun _ => (1 : ℝ)))

lemma mem_relations {v : ι → V} {c : ι → ℝ} :
    c ∈ relations v ↔ ∑ i, c i • v i = 0 ∧ ∑ i, c i = 0 := by
  simp [relations, Fintype.linearCombination_apply]

/-- A common point of two hulls gives a relation with the corresponding signs. -/
lemma relation_of_common {v : ι → V} {A B : Finset ι} (dis : Disjoint A B) {s t : ι → ℝ}
    (ss : ∑ i ∈ A, s i = 1) (st : ∑ i ∈ B, t i = 1)
    (eq : ∑ i ∈ A, s i • v i = ∑ i ∈ B, t i • v i) :
    ∃ c ∈ relations v, (∀ i ∈ A, c i = s i) ∧ (∀ i ∈ B, c i = -t i) ∧
      ∀ i, i ∉ A → i ∉ B → c i = 0 := by
  refine ⟨fun i => (if i ∈ A then s i else 0) - if i ∈ B then t i else 0, ?_, ?_, ?_, ?_⟩
  · rw [mem_relations]
    simp [sub_smul, ite_smul, sum_sub_distrib, ss, st, eq]
  · intro i hi
    simp [hi, disjoint_left.mp dis hi]
  · intro i hi
    simp [hi, disjoint_right.mp dis hi]
  · intro i ha hb
    simp [ha, hb]

/-! ### General position -/

/-- Any `2 * k + 1` of the points are affinely independent. If `V` has dimension `2 * k`, this says
that no `2 * k + 1` of them lie in a hyperplane: see `general_iff`. -/
def General {k : ℕ} (v : Fin (2 * k + 3) → V) : Prop :=
  ∀ s : Finset (Fin (2 * k + 3)), #s = 2 * k + 1 → AffineIndependent ℝ fun i : s => v i

variable {k : ℕ} {v : Fin (2 * k + 3) → V}

/-- `General` is the hypothesis of comb.topological.linear-van-kampen-flores: no hyperplane
`f = r`, with `f ≠ 0` linear, contains `2 * k + 1` of the points. -/
theorem general_iff [FiniteDimensional ℝ V] (dim : Module.finrank ℝ V = 2 * k) :
    General v ↔ ∀ s : Finset (Fin (2 * k + 3)), #s = 2 * k + 1 →
      ¬∃ (f : V →ₗ[ℝ] ℝ) (r : ℝ), f ≠ 0 ∧ ∀ i ∈ s, f (v i) = r := by
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  have card : Fintype.card s = 2 * k + 1 := by simpa using hs
  constructor
  · rintro ind ⟨f, r, hf, h⟩
    have top := ind.vectorSpan_eq_top_of_card_eq_finrank_add_one (by rw [card, dim])
    have le : vectorSpan ℝ (Set.range fun i : s => v i) ≤ LinearMap.ker f := by
      rw [vectorSpan, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      simp [h i i.2, h j j.2]
    rw [top, top_le_iff, LinearMap.ker_eq_top] at le
    exact hf le
  · intro no
    by_contra ind
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ card] at ind
    have lt : vectorSpan ℝ (Set.range fun i : s => v i) < ⊤ :=
      lt_top_iff_ne_top.mpr fun h => ind (by rw [h, finrank_top, dim])
    obtain ⟨f, f0, le⟩ := Submodule.exists_le_ker_of_lt_top _ lt
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < #s by omega)
    refine no ⟨f, f (v j), f0, fun i hi => ?_⟩
    have := le (vsub_mem_vectorSpan ℝ (Set.mem_range_self (⟨i, hi⟩ : s))
      (Set.mem_range_self (⟨j, hj⟩ : s)))
    simpa [sub_eq_zero] using this

/-- For `k ≥ 1` the points are different, so sets of indices are sets of points. -/
lemma General.injective (gen : General v) (hk : 1 ≤ k) : Function.Injective v := by
  intro i j h
  by_contra ne
  obtain ⟨s, hs, -, cs⟩ := exists_subsuperset_card_eq (subset_univ ({i, j} : Finset _))
    (n := 2 * k + 1) (by rw [card_pair ne]; omega) (by simp)
  have := (gen s cs).injective (a₁ := ⟨i, hs (by simp)⟩) (a₂ := ⟨j, hs (by simp)⟩) h
  exact ne (congrArg Subtype.val this)

/-- comb.topological.linear-van-kampen-flores.proof, Step 1: a relation with two coefficients `0`
is `0`. -/
lemma General.eq_zero (gen : General v) {c : Fin (2 * k + 3) → ℝ} (hc : c ∈ relations v)
    {i j : Fin (2 * k + 3)} (ne : i ≠ j) (hi : c i = 0) (hj : c j = 0) : c = 0 := by
  let s : Finset (Fin (2 * k + 3)) := univ \ {i, j}
  have cs : #s = 2 * k + 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_pair ne]
    simp
  have out (l) (hl : l ∉ s) : c l = 0 := by
    simp only [s, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_not] at hl
    rcases hl with rfl | rfl <;> assumption
  obtain ⟨h1, h2⟩ := mem_relations.mp hc
  have := affineIndependent_iff.mp (gen s cs) univ (fun l => c l)
    (by
      rw [sum_coe_sort s c, ← h2]
      exact sum_subset (subset_univ _) fun l _ hl => out l hl)
    (by
      rw [sum_coe_sort s fun l => c l • v l, ← h1]
      exact sum_subset (subset_univ _) fun l _ hl => by rw [out l hl, zero_smul])
  ext l
  by_cases hl : l ∈ s
  · exact this ⟨l, hl⟩ (mem_univ _)
  · exact out l hl

/-- Step 6: two relations that vanish at `i` are multiples of each other. -/
lemma General.multiple (gen : General v) {c d : Fin (2 * k + 3) → ℝ} (hc : c ∈ relations v)
    (hd : d ∈ relations v) (c0 : c ≠ 0) {i : Fin (2 * k + 3)} (ci : c i = 0) (di : d i = 0) :
    ∃ r : ℝ, d = r • c := by
  obtain ⟨j, ji⟩ := exists_ne i
  have cj : c j ≠ 0 := fun h => c0 (gen.eq_zero hc ji h ci)
  refine ⟨d j / c j, sub_eq_zero.mp (gen.eq_zero
    (Submodule.sub_mem _ hd (Submodule.smul_mem _ _ hc)) ji ?_ ?_)⟩
  · simp [cj]
  · simp [ci, di]

/-- Step 1: the relations have dimension at least `2`, so for each `j` there is one, not `0`, whose
coefficient `j` is `0`. -/
lemma exists_relation [FiniteDimensional ℝ V] (dim : Module.finrank ℝ V = 2 * k)
    (v : Fin (2 * k + 3) → V) (j : Fin (2 * k + 3)) : ∃ c ∈ relations v, c ≠ 0 ∧ c j = 0 := by
  let F := ((Fintype.linearCombination ℝ v).prod
    (Fintype.linearCombination ℝ fun _ => (1 : ℝ))).prod
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * k + 3) => ℝ) j)
  have : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [dim])
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  have hc : (Fintype.linearCombination ℝ v).prod
      (Fintype.linearCombination ℝ fun _ => (1 : ℝ)) c = 0 ∧ c j = 0 := by
    simpa [F, Prod.ext_iff] using hc
  exact ⟨c, hc.1, c0, hc.2⟩

/-- Steps 2 and 3: relations `a`, `b` such that no coefficient of `a` is `0` and the zeros of the
coefficients on the half turn from `a` to `-a` through `b` are different. -/
lemma General.exists_turn [FiniteDimensional ℝ V] (dim : Module.finrank ℝ V = 2 * k)
    (gen : General v) : ∃ a ∈ relations v, ∃ b ∈ relations v, (∀ i, a i ≠ 0) ∧
      Function.Injective fun i => b i / a i := by
  obtain ⟨a, ha, a0⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (relations v)
    (fun i => LinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * k + 3) => ℝ) i) (by
      intro i
      obtain ⟨j, ji⟩ := exists_ne i
      obtain ⟨c, hc, c0, cj⟩ := exists_relation dim v j
      exact ⟨c, hc, fun h => c0 (gen.eq_zero hc ji cj h)⟩)
  have a0 (i) : a i ≠ 0 := a0 i
  obtain ⟨b, hb, b0, hb0⟩ := exists_relation dim v 0
  refine ⟨a, ha, b, hb, a0, fun i j h => ?_⟩
  by_contra ne
  have h : b i / a i = b j / a j := h
  have z := gen.eq_zero (Submodule.sub_mem _ hb (Submodule.smul_mem _ (b i / a i) ha)) ne
    (by simp [a0 i]) (by simp [h, a0 j])
  have at0 := congrFun z 0
  simp only [Pi.sub_apply, hb0, Pi.smul_apply, smul_eq_mul, zero_sub, Pi.zero_apply, neg_eq_zero,
    mul_eq_zero, a0 0, or_false] at at0
  rw [at0, zero_smul, sub_zero] at z
  exact b0 z

/-! ### The theorem -/

/-- comb.topological.linear-van-kampen-flores (b). If the hulls of two disjoint sets of `k + 1`
points meet, they have a common point with positive coefficients only. -/
theorem common_point_pos (gen : General v) {A B : Finset (Fin (2 * k + 3))} (dis : Disjoint A B)
    (cA : #A = k + 1) (cB : #B = k + 1) (meet : (hull v A ∩ hull v B).Nonempty) :
    ∃ s t : Fin (2 * k + 3) → ℝ, (∀ i ∈ A, 0 < s i) ∧ (∀ i ∈ B, 0 < t i) ∧
      ∑ i ∈ A, s i = 1 ∧ ∑ i ∈ B, t i = 1 ∧ ∑ i ∈ A, s i • v i = ∑ i ∈ B, t i • v i := by
  obtain ⟨z, hA, hB⟩ := meet
  obtain ⟨s, s0, ss, sz⟩ := mem_hull.mp hA
  obtain ⟨t, t0, st, tz⟩ := mem_hull.mp hB
  obtain ⟨c, hc, cs, ct, out⟩ := relation_of_common dis ss st (sz.trans tz.symm)
  obtain ⟨i, hi⟩ : ∃ i, i ∉ A ∪ B := by
    by_contra! h
    have := card_union_of_disjoint dis
    rw [eq_univ_of_forall h, card_univ, Fintype.card_fin] at this
    omega
  rw [mem_union, not_or] at hi
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [sum_congr rfl fun i hi => (cs i hi).symm] at ss
    simp at ss
  have ne (j) (hj : j ≠ i) : c j ≠ 0 := fun h => c0 (gen.eq_zero hc hj h (out i hi.1 hi.2))
  refine ⟨s, t, fun j hj => (s0 j hj).lt_of_ne' ?_, fun j hj => (t0 j hj).lt_of_ne' ?_, ss, st,
    sz.trans tz.symm⟩
  · rw [← cs j hj]
    exact ne j (by rintro rfl; exact hi.1 hj)
  · intro h
    exact ne j (by rintro rfl; exact hi.2 hj) (by rw [ct j hj, h, neg_zero])

/-- The unordered pairs `{A, B}` of disjoint sets of `k + 1` indices whose hulls meet. -/
def pairs (v : Fin (2 * k + 3) → V) : Finset (Finset (Finset (Fin (2 * k + 3)))) :=
  {P | ∃ A B, P = {A, B} ∧ Disjoint A B ∧ #A = k + 1 ∧ #B = k + 1 ∧
    (hull v A ∩ hull v B).Nonempty}

/-- The indices with positive coefficients. -/
def pos (c : ι → ℝ) : Finset ι := {j | 0 < c j}

/-- The indices with negative coefficients. -/
def neg (c : ι → ℝ) : Finset ι := {j | c j < 0}

lemma disjoint_pos_neg (c : ι → ℝ) : Disjoint (pos c) (neg c) := by
  rw [disjoint_left]
  intro j h h'
  simp only [pos, neg, mem_filter, mem_univ, true_and] at h h'
  exact h.not_gt h'

lemma sum_sign (c : ι → ℝ) :
    ∑ j, ((SignType.sign (c j) : SignType) : ℤ) = #(pos c) - #(neg c) := by
  rw [pos, neg, card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy (c j) 0 with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

lemma sum_split {M : Type*} [AddCommMonoid M] (c : ι → ℝ) (f : ι → M)
    (hf : ∀ j, c j = 0 → f j = 0) :
    ∑ j, f j = ∑ j ∈ pos c, f j + ∑ j ∈ neg c, f j := by
  rw [← sum_union (disjoint_pos_neg c)]
  refine (sum_subset (subset_univ _) fun j _ hj => hf j ?_).symm
  simp only [pos, neg, mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hj
  exact le_antisymm hj.1 hj.2

/-- A relation, not `0`, gives a common point of the hulls of its two sides (Step 6). -/
lemma hulls_meet {v : ι → V} {c : ι → ℝ} (hc : c ∈ relations v) (c0 : c ≠ 0) :
    (hull v (pos c) ∩ hull v (neg c)).Nonempty := by
  obtain ⟨h1, h2⟩ := mem_relations.mp hc
  rw [sum_split c _ fun j h => by rw [h, zero_smul]] at h1
  rw [sum_split c _ fun j h => h] at h2
  set S := ∑ j ∈ pos c, c j with hS
  have p (j) (hj : j ∈ pos c) : 0 < c j := (mem_filter.mp hj).2
  have n (j) (hj : j ∈ neg c) : c j < 0 := (mem_filter.mp hj).2
  have S0 : 0 < S := by
    refine (sum_nonneg fun j hj => (p j hj).le).lt_of_ne' fun h => c0 ?_
    have z1 := (sum_eq_zero_iff_of_nonneg fun j hj => (p j hj).le).mp h
    rw [hS, h, zero_add] at h2
    have z2 := (sum_eq_zero_iff_of_nonpos fun j hj => (n j hj).le).mp h2
    ext j
    rcases lt_trichotomy (c j) 0 with l | l | l
    · exact z2 j (by simp [neg, l])
    · exact l
    · exact z1 j (by simp [pos, l])
  refine ⟨∑ j ∈ pos c, (c j / S) • v j, mem_hull.mpr ⟨fun j => c j / S, fun j hj =>
    (div_pos (p j hj) S0).le, by rw [← sum_div, div_self S0.ne'], rfl⟩, mem_hull.mpr
    ⟨fun j => -c j / S, fun j hj => (div_pos (neg_pos.mpr (n j hj)) S0).le, ?_, ?_⟩⟩
  · rw [← sum_div, sum_neg_distrib, ← eq_neg_of_add_eq_zero_left h2, div_self S0.ne']
  · have e1 : ∑ j ∈ neg c, (-c j / S) • v j = (-S⁻¹) • ∑ j ∈ neg c, c j • v j := by
      rw [smul_sum]
      exact sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring
    have e2 : ∑ j ∈ pos c, (c j / S) • v j = S⁻¹ • ∑ j ∈ pos c, c j • v j := by
      rw [smul_sum]
      exact sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring
    rw [e1, e2, eq_neg_of_add_eq_zero_left h1, smul_neg, neg_smul]

lemma pos_neg_smul (c : ι → ℝ) {r : ℝ} (hr : r ≠ 0) :
    pos (r • c) = pos c ∧ neg (r • c) = neg c ∨ pos (r • c) = neg c ∧ neg (r • c) = pos c := by
  rcases lt_or_gt_of_ne hr with h | h
  · right
    constructor <;> ext j
    · simp [pos, neg, mul_pos_iff, h, h.not_gt]
    · simp [pos, neg, mul_neg_iff, h, h.not_gt]
  · left
    constructor <;> ext j
    · simp [pos, h]
    · simp [neg, mul_neg_iff, h, h.not_gt]

/-- comb.topological.linear-van-kampen-flores (a). The number of unordered pairs of disjoint sets of
`k + 1` of the `2 * k + 3` points whose hulls meet is odd. (It also holds for `k = 0`.) -/
theorem odd_pairs [FiniteDimensional ℝ V] (dim : Module.finrank ℝ V = 2 * k) (gen : General v) :
    Odd #(pairs v) := by
  obtain ⟨a, ha, b, hb, a0, inj⟩ := gen.exists_turn dim
  set x : Fin (2 * k + 3) → ℝ := fun i => b i / a i with hx
  let c (i : Fin (2 * k + 3)) : Fin (2 * k + 3) → ℝ := b - x i • a
  have hc (i) : c i ∈ relations v := Submodule.sub_mem _ hb (Submodule.smul_mem _ _ ha)
  have cv (i j) : c i j = a j * (x j - x i) := by
    simp only [c, hx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [a0 j]
  have ci (i) : c i i = 0 := by simp [cv]
  have cne (i j) (h : j ≠ i) : c i j ≠ 0 := by
    rw [cv]
    exact mul_ne_zero (a0 j) (sub_ne_zero.mpr fun e => h (inj e))
  have c0 (i) : c i ≠ 0 := by
    obtain ⟨j, ji⟩ := exists_ne i
    exact fun h => cne i j ji (congrFun h j)
  have un (i) : pos (c i) ∪ neg (c i) = univ.erase i := by
    ext j
    simp only [pos, neg, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro h rfl
      simp [ci] at h
    · exact fun h => (lt_or_gt_of_ne (cne i j h)).symm
  have size (i) : #(pos (c i)) + #(neg (c i)) = 2 * k + 2 := by
    rw [← card_union_of_disjoint (disjoint_pos_neg _), un, card_erase_of_mem (mem_univ _)]
    simp
  have count := odd_balanced (m := 2 * k + 3) ⟨k + 1, by ring⟩ a x a0 inj
  simp only [← cv, sum_sign] at count
  convert count using 1
  symm
  refine card_bij (fun i _ => {pos (c i), neg (c i)}) ?_ ?_ ?_
  · intro i hi
    have := size i
    have := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, _, _, rfl, disjoint_pos_neg _, by omega, by omega,
      hulls_meet (hc i) (c0 i)⟩
  · intro i _ j _ h
    have h := congrArg (fun P : Finset (Finset (Fin (2 * k + 3))) => P.sup id) h
    simp only [sup_insert, sup_singleton, id, un] at h
    by_contra ne
    have : i ∈ univ.erase j := by simp [ne]
    rw [← h] at this
    simp at this
  · intro P hP
    obtain ⟨-, A, B, rfl, dis, cA, cB, meet⟩ := mem_filter.mp hP
    obtain ⟨s, t, s0, t0, ss, st, eq⟩ := common_point_pos gen dis cA cB meet
    obtain ⟨d, hd, ds, dt, out⟩ := relation_of_common dis ss st eq
    obtain ⟨i, hi⟩ : ∃ i, i ∉ A ∪ B := by
      by_contra! h
      have := card_union_of_disjoint dis
      rw [eq_univ_of_forall h, card_univ, Fintype.card_fin] at this
      omega
    have hi' := hi
    rw [mem_union, not_or] at hi'
    have pA : pos d = A := by
      ext j
      simp only [pos, mem_filter, mem_univ, true_and]
      refine ⟨fun h => ?_, fun h => by rw [ds j h]; exact s0 j h⟩
      by_contra hA
      by_cases hB : j ∈ B
      · rw [dt j hB] at h
        linarith [t0 j hB]
      · rw [out j hA hB] at h
        exact h.false
    have nB : neg d = B := by
      ext j
      simp only [neg, mem_filter, mem_univ, true_and]
      refine ⟨fun h => ?_, fun h => by rw [dt j h]; exact neg_neg_of_pos (t0 j h)⟩
      by_contra hB
      by_cases hA : j ∈ A
      · rw [ds j hA] at h
        linarith [s0 j hA]
      · rw [out j hA hB] at h
        exact h.false
    obtain ⟨r, hr⟩ := gen.multiple (hc i) hd (c0 i) (ci i) (out i hi'.1 hi'.2)
    have r0 : r ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hr
      have : A = ∅ := by rw [← pA, hr]; simp [pos]
      simp [this] at cA
    have sides := pos_neg_smul (c i) r0
    rw [← hr, pA, nB] at sides
    rcases sides with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, by rw [e1, e2]⟩
      rw [← e1, ← e2, cA, cB, sub_self]
    · refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, by rw [e1, e2, pair_comm]⟩
      rw [← e1, ← e2, cA, cB, sub_self]

/-- comb.topological.linear-van-kampen-flores, both parts, with the hypothesis as in the atom: no
`2 * k + 1` of the points lie in a hyperplane `f = r`. -/
theorem linear_van_kampen_flores [FiniteDimensional ℝ V] (dim : Module.finrank ℝ V = 2 * k)
    (gen : ∀ s : Finset (Fin (2 * k + 3)), #s = 2 * k + 1 →
      ¬∃ (f : V →ₗ[ℝ] ℝ) (r : ℝ), f ≠ 0 ∧ ∀ i ∈ s, f (v i) = r) :
    Odd #(pairs v) ∧ ∀ A B : Finset (Fin (2 * k + 3)), Disjoint A B → #A = k + 1 → #B = k + 1 →
      (hull v A ∩ hull v B).Nonempty →
      ∃ s t : Fin (2 * k + 3) → ℝ, (∀ i ∈ A, 0 < s i) ∧ (∀ i ∈ B, 0 < t i) ∧
        ∑ i ∈ A, s i = 1 ∧ ∑ i ∈ B, t i = 1 ∧ ∑ i ∈ A, s i • v i = ∑ i ∈ B, t i • v i :=
  have gen := (general_iff dim).mpr gen
  ⟨odd_pairs dim gen, fun _ _ => common_point_pos gen⟩

/-! ### Five points in the plane -/

/-- Step 1 of comb.ramsey.happy-ending.proof-turn-a-relation: two crossing segments between four of
five points have their ends in convex position. -/
theorem convexIndependent_of_crossing {v : Fin (2 * 1 + 3) → V} (gen : General v)
    {A B : Finset (Fin (2 * 1 + 3))} (dis : Disjoint A B) (cA : #A = 1 + 1) (cB : #B = 1 + 1)
    (meet : (hull v A ∩ hull v B).Nonempty) :
    ConvexIndependent ℝ fun i : (A ∪ B : Finset (Fin (2 * 1 + 3))) => v i := by
  obtain ⟨s, t, s0, t0, ss, st, eq⟩ := common_point_pos gen dis cA cB meet
  obtain ⟨c, hc, cs, ct, out⟩ := relation_of_common dis ss st eq
  have cU : #(A ∪ B) = 4 := by rw [card_union_of_disjoint dis, cA, cB]
  obtain ⟨i, hi⟩ : ∃ i, i ∉ A ∪ B := by
    by_contra! h
    rw [eq_univ_of_forall h] at cU
    simp at cU
  have hi' := hi
  rw [mem_union, not_or] at hi'
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [sum_congr rfl fun i hi => (cs i hi).symm] at ss
    simp at ss
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  rintro ⟨p, hp⟩ T bad
  have bad : v p ∈ hull v ((A ∪ B).erase p) := by
    refine convexHull_mono ?_ bad
    rintro _ ⟨⟨q, hq⟩, ⟨-, hqp⟩, rfl⟩
    exact ⟨q, mem_coe.mpr (mem_erase.mpr ⟨fun h => hqp (Subtype.ext h), hq⟩), rfl⟩
  obtain ⟨w, w0, sw, ew⟩ := mem_hull.mp bad
  obtain ⟨d, hd, d1, d2, d3⟩ := relation_of_common (v := v) (A := (A ∪ B).erase p) (B := {p})
    (t := fun _ => 1) (by simp) sw (by simp) (by simpa using ew)
  have dp : d p = -1 := d2 p (by simp)
  have dq (q) (hq : q ∈ A ∪ B) (h : q ≠ p) : 0 ≤ d q := by
    have m : q ∈ (A ∪ B).erase p := mem_erase.mpr ⟨h, hq⟩
    rw [d1 q m]
    exact w0 q m
  have di : d i = 0 := d3 i (fun h => hi (mem_of_mem_erase h))
    (by rw [mem_singleton]; rintro rfl; exact hi hp)
  obtain ⟨r, hr⟩ := gen.multiple hc hd c0 (out i hi'.1 hi'.2) di
  have val (q) : d q = r * c q := by rw [hr]; rfl
  obtain ⟨q, hq, qp⟩ := exists_mem_ne (show 1 < #A by omega) p
  obtain ⟨u, hu, up⟩ := exists_mem_ne (show 1 < #B by omega) p
  have h1 := dq q (mem_union_left _ hq) qp
  have h2 := dq u (mem_union_right _ hu) up
  rw [val, cs q hq] at h1
  rw [val, ct u hu] at h2
  have r1 : 0 ≤ r := nonneg_of_mul_nonneg_left h1 (s0 q hq)
  have r2 : r ≤ 0 := by nlinarith [t0 u hu]
  rw [val, le_antisymm r2 r1, zero_mul] at dp
  norm_num at dp

/-- comb.ramsey.happy-ending.proof-turn-a-relation, Step 1, which is part (a) of
comb.ramsey.happy-ending: among five points in the plane, no three on a line, there are four in
convex position. -/
theorem five_points (v : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (gen : ∀ i j l : Fin 5, i ≠ j → i ≠ l → j ≠ l → ¬Collinear ℝ {v i, v j, v l}) :
    ∃ s : Finset (Fin 5), #s = 4 ∧ ConvexIndependent ℝ fun i : s => v i := by
  have gen' : General (k := 1) v := by
    intro s hs
    obtain ⟨i, j, l, ij, il, jl, rfl⟩ := card_eq_three.mp hs
    have card : Fintype.card ({i, j, l} : Finset (Fin (2 * 1 + 3))) = 1 + 2 := by
      rw [Fintype.card_coe, hs]
    rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ _ card, ← collinear_iff_finrank_le_one]
    convert gen i j l ij il jl
    ext z
    simp [eq_comm]
  have odd := odd_pairs (k := 1) (v := v) (by simp) gen'
  obtain ⟨P, hP⟩ := card_pos.mp odd.pos
  obtain ⟨-, A, B, -, dis, cA, cB, meet⟩ := mem_filter.mp hP
  exact ⟨A ∪ B, by rw [card_union_of_disjoint dis, cA, cB],
    convexIndependent_of_crossing gen' dis cA cB meet⟩

end

end Arche.Lessons.Illuminations.HalfTurn
