import Arche.Lessons.SineCurve
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

set_option autoImplicit false

open Topology Filter Set

namespace Arche.Drills.Items.ConnectedSpaces

/-!
Certificates for the drills of `library/drills/top.trace.connected.yaml`.

"Connected" on that page includes the empty space. So it is Mathlib's `PreconnectedSpace` for spaces
and `IsPreconnected` for subsets. The theorem `connected_iff_parts` shows that this is the definition
of the page, and `connected_iff_colours` that it is the test with two colours. The plane is `ℝ × ℝ`.
-/

/-- A space is connected exactly when it is not made of two parts that are both open, both not empty,
and have no point in common. -/
theorem connected_iff_parts (X : Type*) [TopologicalSpace X] :
    PreconnectedSpace X ↔ ¬ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      U ∩ V = ∅ ∧ U ∪ V = univ := by
  rw [preconnectedSpace_iff_clopen]
  constructor
  · rintro h ⟨U, V, hU, hV, hUn, hVn, hd, hc⟩
    have hUV : Uᶜ = V := (isCompl_iff.2 ⟨disjoint_iff_inter_eq_empty.2 hd,
      codisjoint_iff.2 hc⟩).compl_eq
    rcases h U ⟨⟨hUV ▸ hV⟩, hU⟩ with h1 | h1
    · exact hUn.ne_empty h1
    · rw [h1, compl_univ] at hUV
      exact hVn.ne_empty hUV.symm
  · intro h s hs
    by_contra! h1
    exact h ⟨s, sᶜ, hs.isOpen, hs.compl.isOpen, h1.1, nonempty_compl.2 h1.2,
      inter_compl_self s, union_compl_self s⟩

/-- A subset is connected exactly when each colouring of it with two colours that does not change
near any point has one colour only. -/
theorem connected_iff_colours {X : Type*} [TopologicalSpace X] (A : Set X) :
    IsPreconnected A ↔ ∀ c : X → Bool, ContinuousOn c A → ∀ x ∈ A, ∀ y ∈ A, c x = c y :=
  ⟨fun h _ hc _ hx _ hy => h.constant hc hx hy, isPreconnected_of_forall_constant⟩

/-- If a function is continuous and nowhere zero on a set and has both signs there, then the set is
not connected. -/
theorem two_signs {X : Type*} [TopologicalSpace X] {A : Set X} {f : X → ℝ} (hf : ContinuousOn f A)
    (h0 : ∀ x ∈ A, f x ≠ 0) {a b : X} (ha : a ∈ A) (hb : b ∈ A) (hfa : f a < 0) (hfb : 0 < f b) :
    ¬ IsPreconnected A := fun h => by
  obtain ⟨x, hx, hx0⟩ := h.intermediate_value ha hb hf ⟨hfa.le, hfb.le⟩
  exact h0 x hx hx0

/-! ### How many pieces? -/

/-- The two axes of the plane are the points with `x y = 0`. From each of them one can walk to the
origin without leaving them. -/
theorem axes_walk (p : ℝ × ℝ) (hp : p.1 * p.2 = 0) :
    JoinedIn {q : ℝ × ℝ | q.1 * q.2 = 0} p (0, 0) := by
  refine JoinedIn.of_segment_subset ?_
  rintro _ ⟨a, b, -, -, -, rfl⟩
  change (a • p + b • (0, 0)).1 * (a • p + b • (0, 0)).2 = 0
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
    add_zero]
  linear_combination a * a * hp

/-- **Which spaces are connected?** The line without `0` is not: the positive and the negative
numbers are two open parts. The plane without any one of its points is: one can walk from every point
to every other one. The points with `x y = 0` are: one can walk from each to the origin. The points
with `x y > 0` are not: the parts are the points with both coordinates positive and those with both
negative. In the two disconnected spaces the number `x` is nowhere zero and has both signs. -/
theorem which_connected :
    (¬ IsPreconnected {x : ℝ | x ≠ 0} ∧
      {x : ℝ | x ≠ 0} = {x | 0 < x} ∪ {x | x < 0} ∧
      IsOpen {x : ℝ | 0 < x} ∧ IsOpen {x : ℝ | x < 0}) ∧
    (∀ o : ℝ × ℝ, IsPreconnected {p : ℝ × ℝ | p ≠ o} ∧
      ∀ p q : ℝ × ℝ, p ≠ o → q ≠ o → JoinedIn {p : ℝ × ℝ | p ≠ o} p q) ∧
    (IsPreconnected {p : ℝ × ℝ | p.1 * p.2 = 0} ∧
      ∀ p : ℝ × ℝ, p.1 * p.2 = 0 → JoinedIn {q : ℝ × ℝ | q.1 * q.2 = 0} p (0, 0)) ∧
    (¬ IsPreconnected {p : ℝ × ℝ | 0 < p.1 * p.2} ∧
      {p : ℝ × ℝ | 0 < p.1 * p.2} = {p | 0 < p.1 ∧ 0 < p.2} ∪ {p | p.1 < 0 ∧ p.2 < 0} ∧
      IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ∧ IsOpen {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} ∧
      (∀ p : ℝ × ℝ, 0 < p.1 * p.2 → p.1 ≠ 0) ∧
      (∃ p : ℝ × ℝ, 0 < p.1 * p.2 ∧ 0 < p.1) ∧ ∃ p : ℝ × ℝ, 0 < p.1 * p.2 ∧ p.1 < 0) := by
  refine ⟨⟨?_, ?_, isOpen_Ioi, isOpen_Iio⟩, fun o => ?_, ⟨?_, axes_walk⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact two_signs (f := id) continuousOn_id (fun x hx => hx) (a := -1) (b := 1)
      (by simp) (by simp) (by simp) (by simp)
  · ext x
    simp only [mem_ofPred_eq, mem_union, ne_iff_lt_or_gt]
    tauto
  · have h : IsPathConnected {p : ℝ × ℝ | p ≠ o} :=
      isPathConnected_compl_singleton_of_one_lt_rank (by simp [one_add_one_eq_two]) o
    exact ⟨h.isConnected.isPreconnected, fun p q hp hq => h.joinedIn p hp q hq⟩
  · have h : IsPathConnected {p : ℝ × ℝ | p.1 * p.2 = 0} :=
      ⟨(0, 0), by simp, fun {p} hp => (axes_walk p hp).symm⟩
    exact h.isConnected.isPreconnected
  · exact two_signs (f := Prod.fst) continuousOn_fst (fun p hp h => by simp [h] at hp)
      (a := (-1, -1)) (b := (1, 1)) (by simp) (by simp) (by simp) (by simp)
  · ext p
    exact mul_pos_iff (a := p.1) (b := p.2)
  · exact (isOpen_lt continuous_const continuous_fst).and (isOpen_lt continuous_const continuous_snd)
  · exact (isOpen_lt continuous_fst continuous_const).and (isOpen_lt continuous_snd continuous_const)
  · intro p hp h
    simp [h] at hp
  · exact ⟨(1, 1), by simp, by simp⟩
  · exact ⟨(-1, -1), by simp, by simp⟩

/-- A largest connected part of `S`: a connected subset of `S` that lies in no larger one. -/
def IsPiece {X : Type*} [TopologicalSpace X] (S C : Set X) : Prop :=
  Maximal (fun D => D ⊆ S ∧ IsPreconnected D) C

/-- If `S` is made of `n ≥ 1` open sets without common points, and in each of them one can walk from
every point to every other one, then these sets are exactly the largest connected parts of `S`, and
there are `n` of them. -/
theorem pieces {X : Type*} [TopologicalSpace X] {S : Set X} {n : ℕ} (hn : 0 < n) (P : Fin n → Set X)
    (ho : ∀ i, IsOpen (P i)) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hS : S = ⋃ i, P i)
    (hc : ∀ i, IsPathConnected (P i)) :
    {C | IsPiece S C} = range P ∧ {C | IsPiece S C}.ncard = n := by
  have hsub : ∀ i, P i ⊆ S := fun i => hS ▸ subset_iUnion P i
  have hpre : ∀ i, IsPreconnected (P i) := fun i => (hc i).isConnected.isPreconnected
  have key : ∀ D ⊆ S, IsPreconnected D → ∀ i, (D ∩ P i).Nonempty → D ⊆ P i := by
    intro D hD hDc i hi
    refine hDc.subset_left_of_subset_union (ho i)
      (isOpen_iUnion fun j : {j // j ≠ i} => ho j) ?_ ?_ hi
    · exact disjoint_iUnion_right.2 fun j => hd _ _ j.2.symm
    · intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hS ▸ hD hx)
      by_cases hji : j = i
      · exact .inl (hji ▸ hj)
      · exact .inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  have h1 : {C | IsPiece S C} = range P := by
    ext C
    constructor
    · intro hC
      have hne : C.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        have := hC.2 ⟨hsub ⟨0, hn⟩, hpre _⟩ (by simp [h])
        obtain ⟨x, hx⟩ := (hc ⟨0, hn⟩).nonempty
        simpa [h] using this hx
      obtain ⟨x, hx⟩ := hne
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hS ▸ hC.1.1 hx)
      have h2 := key C hC.1.1 hC.1.2 i ⟨x, hx, hi⟩
      exact ⟨i, (hC.2 ⟨hsub i, hpre i⟩ h2).antisymm h2⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨hsub i, hpre i⟩, fun D hD hle => ?_⟩
      obtain ⟨x, hx⟩ := (hc i).nonempty
      exact key D hD.1 hD.2 i ⟨x, hle hx, hx⟩
  refine ⟨h1, ?_⟩
  have hinj : Function.Injective P := fun i j hij => by
    by_contra h
    have := hd i j h
    rw [hij, disjoint_self] at this
    exact (hc j).nonempty.ne_empty this
  rw [h1, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]

/-- The four intervals that remain when `-1`, `0` and `1` are taken from the line. -/
def fourIntervals : Fin 4 → Set ℝ := ![Iio (-1), Ioo (-1) 0, Ioo 0 1, Ioi 1]

/-- The four open quarters of the plane. -/
def fourQuarters : Fin 4 → Set (ℝ × ℝ) :=
  ![Ioi 0 ×ˢ Ioi 0, Iio 0 ×ˢ Ioi 0, Iio 0 ×ˢ Iio 0, Ioi 0 ×ˢ Iio 0]

/-- The inside and the outside of the circle. -/
def twoSides : Fin 2 → Set (ℝ × ℝ) := ![{p | p.1 ^ 2 + p.2 ^ 2 < 1}, {p | 1 < p.1 ^ 2 + p.2 ^ 2}]

/-- The points of the plane whose distance from the origin lies in a given interval of numbers
`≥ 0` can be joined inside this set. -/
theorem ring_walk (I : Set ℝ) (hI : IsPathConnected I) (h0 : ∀ r ∈ I, 0 ≤ r) :
    IsPathConnected {p : ℝ × ℝ | √(p.1 ^ 2 + p.2 ^ 2) ∈ I} := by
  have h : {p : ℝ × ℝ | √(p.1 ^ 2 + p.2 ^ 2) ∈ I} =
      (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) '' (I ×ˢ univ) := by
    ext ⟨x, y⟩
    constructor
    · intro hp
      have hn : ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_mk, sq, sq]
      refine ⟨(√(x ^ 2 + y ^ 2), Complex.arg ⟨x, y⟩), ⟨hp, trivial⟩, ?_⟩
      simp only [← hn, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, he⟩
      simp only [Prod.mk.injEq] at he
      have h2 : x ^ 2 + y ^ 2 = r ^ 2 := by
        rw [← he.1, ← he.2]
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
      simpa only [mem_ofPred_eq, h2, Real.sqrt_sq (h0 r hr)] using hr
  rw [h]
  exact (hI.prod isPathConnected_univ).image (by fun_prop)

/-- **How many largest connected parts?** The numbers with `x³ ≠ x` have four, the four intervals
beside `-1`, `0` and `1`. The points with `x y ≠ 0` have four, the open quarters. The points with
`x² + y² ≠ 1` have two, the inside and the outside. On each part one can walk from every point to
every other one. -/
theorem count_pieces :
    ({C | IsPiece {x : ℝ | x ^ 3 ≠ x} C}.ncard = 4 ∧
      {C | IsPiece {x : ℝ | x ^ 3 ≠ x} C} = range fourIntervals ∧
      (∀ x : ℝ, x ^ 3 = x ↔ x = -1 ∨ x = 0 ∨ x = 1) ∧
      ∀ i, IsPathConnected (fourIntervals i)) ∧
    ({C | IsPiece {p : ℝ × ℝ | p.1 * p.2 ≠ 0} C}.ncard = 4 ∧
      {C | IsPiece {p : ℝ × ℝ | p.1 * p.2 ≠ 0} C} = range fourQuarters ∧
      ∀ i, IsPathConnected (fourQuarters i)) ∧
    ({C | IsPiece {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≠ 1} C}.ncard = 2 ∧
      {C | IsPiece {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≠ 1} C} = range twoSides ∧
      ∀ i, IsPathConnected (twoSides i)) := by
  have cube : ∀ x : ℝ, x ^ 3 = x ↔ x = -1 ∨ x = 0 ∨ x = 1 := by
    intro x
    constructor
    · intro h
      have h1 : (x + 1) * (x * (x - 1)) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h1 with h | h
      · exact .inl (by linarith)
      · rcases mul_eq_zero.1 h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (by linarith))
    · rintro (rfl | rfl | rfl) <;> norm_num
  have c1 : ∀ i, IsPathConnected (fourIntervals i) := by
    intro i
    fin_cases i
    · exact (convex_Iio _).isPathConnected nonempty_Iio
    · exact (convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by norm_num))
    · exact (convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by norm_num))
    · exact (convex_Ioi _).isPathConnected nonempty_Ioi
  have pos : IsPathConnected (Ioi (0 : ℝ)) := (convex_Ioi _).isPathConnected nonempty_Ioi
  have neg : IsPathConnected (Iio (0 : ℝ)) := (convex_Iio _).isPathConnected nonempty_Iio
  have c2 : ∀ i, IsPathConnected (fourQuarters i) := by
    intro i
    fin_cases i
    · exact pos.prod pos
    · exact neg.prod pos
    · exact neg.prod neg
    · exact pos.prod neg
  have c3 : ∀ i, IsPathConnected (twoSides i) := by
    intro i
    fin_cases i
    · have h := ring_walk (Ico 0 1) ((convex_Ico _ _).isPathConnected (nonempty_Ico.2 one_pos))
        fun r hr => hr.1
      convert h using 1
      ext p
      simp [twoSides, Real.sqrt_lt' one_pos]
    · have h := ring_walk (Ioi 1) ((convex_Ioi _).isPathConnected nonempty_Ioi)
        fun r hr => zero_le_one.trans (le_of_lt hr)
      convert h using 1
      ext p
      simp [twoSides, Real.lt_sqrt]
  have r1 := pieces (S := {x : ℝ | x ^ 3 ≠ x}) (by norm_num) fourIntervals
    (by intro i; fin_cases i
        exacts [isOpen_Iio, isOpen_Ioo, isOpen_Ioo, isOpen_Ioi])
    (by
      intro i j hij
      rw [Set.disjoint_left]
      fin_cases i <;> fin_cases j <;> simp [fourIntervals] at hij ⊢ <;> intros <;> linarith)
    (by
      ext x
      simp only [mem_ofPred_eq, ne_eq, cube, mem_iUnion, Fin.exists_fin_succ, fourIntervals]
      simp
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases lt_or_gt_of_ne h1 with h | h
        · exact .inl h
        rcases lt_or_gt_of_ne h2 with h' | h'
        · exact .inr (.inl ⟨h, h'⟩)
        rcases lt_or_gt_of_ne h3 with h'' | h''
        · exact .inr (.inr (.inl ⟨h', h''⟩))
        · exact .inr (.inr (.inr h''))
      · rintro (h | h | h | h) <;> refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at h) c1
  have r2 := pieces (S := {p : ℝ × ℝ | p.1 * p.2 ≠ 0}) (by norm_num) fourQuarters
    (by intro i; fin_cases i
        exacts [isOpen_Ioi.prod isOpen_Ioi, isOpen_Iio.prod isOpen_Ioi, isOpen_Iio.prod isOpen_Iio,
          isOpen_Ioi.prod isOpen_Iio])
    (by
      intro i j hij
      rw [Set.disjoint_left]
      fin_cases i <;> fin_cases j <;> simp [fourQuarters] at hij ⊢ <;> intros <;> linarith)
    (by
      ext p
      simp only [mem_ofPred_eq, ne_eq, mul_eq_zero, not_or, mem_iUnion, Fin.exists_fin_succ,
        fourQuarters]
      simp
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne h1 with h | h <;> rcases lt_or_gt_of_ne h2 with h' | h' <;> tauto
      · rintro (h | h | h | h)
        exacts [⟨h.1.ne', h.2.ne'⟩, ⟨h.1.ne, h.2.ne'⟩, ⟨h.1.ne, h.2.ne⟩, ⟨h.1.ne', h.2.ne⟩]) c2
  have r3 := pieces (S := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≠ 1}) (by norm_num) twoSides
    (by intro i; fin_cases i
        exacts [isOpen_lt (by fun_prop) (by fun_prop), isOpen_lt (by fun_prop) (by fun_prop)])
    (by
      intro i j hij
      rw [Set.disjoint_left]
      fin_cases i <;> fin_cases j <;> simp [twoSides] at hij ⊢ <;> intros <;> linarith)
    (by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion, Fin.exists_fin_two, twoSides]
      exact ne_iff_lt_or_gt) c3
  exact ⟨⟨r1.2, r1.1, cube, c1⟩, ⟨r2.2, r2.1, c2⟩, r3.2, r3.1, c3⟩

/-- **Few open sets.** If only the empty set and `X` itself are open, then `X` is connected: two open
parts that are both not empty are both `X`, and they have a common point. Every set `X` has such a
topology. -/
theorem few_open_sets :
    (∀ (X : Type*) [TopologicalSpace X], (∀ U : Set X, IsOpen U → U = ∅ ∨ U = univ) →
      PreconnectedSpace X ∧
      ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
        U = univ ∧ V = univ ∧ (U ∩ V).Nonempty) ∧
    ∀ X : Type*, ∃ _ : TopologicalSpace X, ∀ U : Set X, IsOpen U → U = ∅ ∨ U = univ := by
  refine ⟨fun X _ h => ?_, fun X => ⟨⊤, fun U hU => TopologicalSpace.isOpen_top_iff U |>.1 hU⟩⟩
  refine ⟨preconnectedSpace_iff_clopen.2 fun s hs => h s hs.isOpen, fun U V hU hV hUn hVn => ?_⟩
  have h1 := (h U hU).resolve_left hUn.ne_empty
  have h2 := (h V hV).resolve_left hVn.ne_empty
  exact ⟨h1, h2, by rwa [h1, univ_inter]⟩

/-! ### Here, nearby, everywhere -/

/-- **Whole values.** A continuous real function on a connected space whose values are all whole
numbers is constant. For a whole number `n`, the points with `f x = n` are those with
`n - 1/2 < f x < n + 1/2`, the points with another value are those with `f x < n - 1/2` or
`f x > n + 1/2`, and both sets are open. -/
theorem whole_values (X : Type*) [TopologicalSpace X] (f : X → ℝ) (hf : Continuous f)
    (hZ : ∀ x, ∃ n : ℤ, f x = n) :
    (PreconnectedSpace X → ∀ x y, f x = f y) ∧
    ∀ n : ℤ, {x | f x = n} = {x | n - 1 / 2 < f x ∧ f x < n + 1 / 2} ∧
      {x | f x ≠ n} = {x | f x < n - 1 / 2 ∨ n + 1 / 2 < f x} ∧
      IsOpen {x | f x = n} ∧ IsOpen {x | f x ≠ n} := by
  have key : ∀ n : ℤ, {x | f x = n} = {x | n - 1 / 2 < f x ∧ f x < n + 1 / 2} ∧
      {x | f x ≠ n} = {x | f x < n - 1 / 2 ∨ n + 1 / 2 < f x} := by
    intro n
    have far : ∀ x, f x ≠ n → f x < n - 1 / 2 ∨ n + 1 / 2 < f x := by
      intro x hx
      obtain ⟨m, hm⟩ := hZ x
      rw [hm] at hx ⊢
      rcases lt_or_gt_of_ne (fun h : m = n => hx (by rw [h])) with h | h
      · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
        left; linarith
      · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
        right; linarith
    constructor <;> ext x <;> simp only [mem_ofPred_eq]
    · constructor
      · intro h
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        by_contra h
        rcases far x h with h | h <;> linarith
    · refine ⟨far x, ?_⟩
      rintro (h | h) h' <;> linarith
  have op : ∀ n : ℤ, IsOpen {x | f x = n} ∧ IsOpen {x | f x ≠ n} := by
    intro n
    rw [(key n).1, (key n).2]
    have h1 : IsOpen {x | f x < n - 1 / 2} := isOpen_lt hf continuous_const
    have h2 : IsOpen {x | n + 1 / 2 < f x} := isOpen_lt continuous_const hf
    exact ⟨(isOpen_lt continuous_const hf).and (isOpen_lt hf continuous_const), h1.union h2⟩
  refine ⟨fun _ x y => ?_, fun n => ⟨(key n).1, (key n).2, op n⟩⟩
  obtain ⟨n, hn⟩ := hZ x
  have h : {x | f x = n} = univ := IsClopen.eq_univ ⟨⟨(op n).2⟩, (op n).1⟩ ⟨x, hn⟩
  have hy : y ∈ {x | f x = n} := h ▸ mem_univ y
  exact hn.trans hy.symm

/-- **All of it.** In a connected space a set that is open, closed and not empty is the whole space:
it and its complement are two open parts, so the complement is empty. On the real line, which is
connected, the other conditions are not enough: the numbers `x > 0` form an open set, a single point
is closed, and the fractions meet every open set that is not empty. -/
theorem all_of_it :
    (∀ (X : Type*) [TopologicalSpace X] [PreconnectedSpace X] (A : Set X), A.Nonempty →
      IsOpen A → IsClosed A → IsOpen Aᶜ ∧ Aᶜ = ∅ ∧ A = univ) ∧
    PreconnectedSpace ℝ ∧
    (IsOpen {x : ℝ | 0 < x} ∧ {x : ℝ | 0 < x}.Nonempty ∧ {x : ℝ | 0 < x} ≠ univ) ∧
    (∀ a : ℝ, IsClosed {a} ∧ ({a} : Set ℝ).Nonempty ∧ ({a} : Set ℝ) ≠ univ) ∧
    ((∀ U : Set ℝ, IsOpen U → U.Nonempty → (range ((↑) : ℚ → ℝ) ∩ U).Nonempty) ∧
      (range ((↑) : ℚ → ℝ)).Nonempty ∧ range ((↑) : ℚ → ℝ) ≠ univ) := by
  refine ⟨fun X _ _ A hA ho hc => ?_, inferInstance, ⟨isOpen_Ioi, ⟨1, one_pos (α := ℝ)⟩, fun h => ?_⟩,
    fun a => ⟨isClosed_singleton, singleton_nonempty a, fun h => ?_⟩, fun U hU hUn => ?_,
    range_nonempty _, fun h => ?_⟩
  · have h : A = univ := IsClopen.eq_univ ⟨hc, ho⟩ hA
    exact ⟨hc.isOpen_compl, by rw [h, compl_univ], h⟩
  · have : (0 : ℝ) ∈ {x : ℝ | 0 < x} := h ▸ mem_univ _
    exact lt_irrefl (0 : ℝ) this
  · have : a + 1 ∈ ({a} : Set ℝ) := h ▸ mem_univ _
    simp at this
  · rw [inter_comm]
    exact Rat.denseRange_cast.inter_open_nonempty U hU hUn
  · have : √2 ∈ range ((↑) : ℚ → ℝ) := h ▸ mem_univ _
    exact irrational_sqrt_two this

/-- Three things to check. Let `X` be a connected subset of a space. If something holds at one point
of `X`, if where it holds it holds at all points of `X` nearby, and where it fails it fails at all
points of `X` nearby, then it holds on all of `X`. -/
theorem everywhere {Y : Type*} [TopologicalSpace Y] {X : Set Y} (hX : IsPreconnected X)
    (P : Y → Prop) {p : Y} (hp : p ∈ X) (h0 : P p)
    (h1 : ∀ q ∈ X, P q → ∀ᶠ z in 𝓝[X] q, P z) (h2 : ∀ q ∈ X, ¬ P q → ∀ᶠ z in 𝓝[X] q, ¬ P z) :
    ∀ q ∈ X, P q := by
  have := isPreconnected_iff_preconnectedSpace.1 hX
  have o1 : IsOpen {x : X | P x} := isOpen_iff_eventually.2 fun q hq =>
    (eventually_nhds_subtype_iff X q P).2 (h1 q q.2 hq)
  have o2 : IsOpen {x : X | P x}ᶜ := isOpen_iff_eventually.2 fun q hq =>
    (eventually_nhds_subtype_iff X q fun z => ¬ P z).2 (h2 q q.2 hq)
  have h := IsClopen.eq_univ ⟨⟨o2⟩, o1⟩ ⟨⟨p, hp⟩, h0⟩
  intro q hq
  have : (⟨q, hq⟩ : X) ∈ {x : X | P x} := h ▸ mem_univ _
  exact this

/-- The curve `y = sin (1/x)` for `0 < x ≤ 1`, together with all points `(0, y)` with
`-1 ≤ y ≤ 1`. -/
def curveAndWall : Set (ℝ × ℝ) :=
  {p | (0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = Real.sin (1 / p.1)) ∨ (p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1)}

theorem curveAndWall_eq : curveAndWall = Arche.SineCurve.curve := by
  ext ⟨x, y⟩
  simp only [curveAndWall, Arche.SineCurve.curve, Arche.SineCurve.trace, mem_ofPred_eq, mem_union,
    mem_image, mem_prod, mem_singleton_iff, mem_Icc, mem_Ioc, Prod.mk.injEq, one_div]
  constructor
  · rintro (⟨h1, h2, h3⟩ | h)
    · exact .inl ⟨x, ⟨h1, h2⟩, rfl, h3.symm⟩
    · exact .inr h
  · rintro (⟨u, ⟨h1, h2⟩, rfl, h3⟩ | h)
    · exact .inl ⟨h1, h2, h3.symm⟩
    · exact .inr h

/-- No walk inside the set leads from the point `(0, 0)` of the wall to a point of the curve. -/
theorem no_walk {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    ¬ JoinedIn curveAndWall (0, 0) (x, Real.sin (1 / x)) := by
  intro h
  have hc : IsPathConnected ((fun u : ℝ => (u, Real.sin (1 / u))) '' Ioc 0 1) := by
    refine ((convex_Ioc _ _).isPathConnected (nonempty_Ioc.2 one_pos)).image' ?_
    refine continuousOn_id.prodMk (Real.continuous_sin.comp_continuousOn ?_)
    exact continuousOn_const.div continuousOn_id fun u hu => hu.1.ne'
  have h2 := hc.joinedIn _ ⟨x, ⟨h0, h1⟩, rfl⟩ _ ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩
  have h3 : JoinedIn curveAndWall (x, Real.sin (1 / x)) (1, Real.sin (1 / 1)) := h2.mono (by
    rintro _ ⟨u, hu, rfl⟩
    exact .inl ⟨hu.1, hu.2, rfl⟩)
  have h4 := h.trans h3
  rw [curveAndWall_eq, div_one] at h4
  exact Arche.SineCurve.noCrossing h4

/-- **Walks in a set.** Let `X` be a subset of the plane and `p` a point of it.

Line 1 follows: one can walk from `p` to `p`. Line 2 does not follow. The curve `y = sin (1/x)` with
its wall is connected, one can walk in it from `(0, 0)` to `(0, 0)`, and still every disc around
`(0, 0)` contains points of the set that cannot be reached; the straight way to them leaves the set,
and the disc does not lie in the set. So the claim is false for this set. If `X` is open, lines 2 and
3 are right. If `X` is connected and lines 2 and 3 hold, then line 4 follows. -/
theorem walks_in_a_set :
    (∀ X : Set (ℝ × ℝ), ∀ p ∈ X, JoinedIn X p p) ∧
    (IsPreconnected curveAndWall ∧ (0, 0) ∈ curveAndWall ∧
      (∀ r > 0, ∃ z ∈ curveAndWall, dist z (0, 0) < r ∧ ¬ JoinedIn curveAndWall (0, 0) z ∧
        ¬ segment ℝ (0, 0) z ⊆ curveAndWall) ∧
      (∀ r > 0, ¬ Metric.ball (0, 0) r ⊆ curveAndWall) ∧
      ¬ ∀ q ∈ curveAndWall, JoinedIn curveAndWall (0, 0) q) ∧
    (∀ X : Set (ℝ × ℝ), IsOpen X → ∀ p ∈ X,
      (∀ q ∈ X, JoinedIn X p q → ∀ᶠ z in 𝓝[X] q, JoinedIn X p z) ∧
      ∀ q ∈ X, ¬ JoinedIn X p q → ∀ᶠ z in 𝓝[X] q, ¬ JoinedIn X p z) ∧
    (∀ X : Set (ℝ × ℝ), IsPreconnected X → ∀ p ∈ X,
      (∀ q ∈ X, JoinedIn X p q → ∀ᶠ z in 𝓝[X] q, JoinedIn X p z) →
      (∀ q ∈ X, ¬ JoinedIn X p q → ∀ᶠ z in 𝓝[X] q, ¬ JoinedIn X p z) →
      ∀ q ∈ X, JoinedIn X p q) := by
  have bad : ∀ r > 0, ∃ z ∈ curveAndWall, dist z (0, 0) < r ∧ ¬ JoinedIn curveAndWall (0, 0) z ∧
      ¬ segment ℝ (0, 0) z ⊆ curveAndWall := by
    intro r hr
    obtain ⟨u, hu, hs⟩ := Arche.SineCurve.nearWall (y := 0) (by simp) (lt_min hr one_pos)
    have hs' : Real.sin (1 / u) = 0 := by rw [one_div]; exact hs
    have hw := no_walk hu.1 (hu.2.le.trans (min_le_right _ _))
    rw [hs'] at hw
    refine ⟨(u, 0), .inl ⟨hu.1, hu.2.le.trans (min_le_right _ _), hs'.symm⟩, ?_, hw,
      fun h => hw (JoinedIn.of_segment_subset h)⟩
    rw [Prod.dist_eq]
    simpa [Real.dist_eq, abs_of_pos hu.1, hr] using hu.2.trans_le (min_le_left _ _)
  have straight : ∀ X : Set (ℝ × ℝ), IsOpen X → ∀ q ∈ X, ∀ᶠ z in 𝓝[X] q, JoinedIn X q z := by
    intro X hX q hq
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hX q hq
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds q hr)] with z hz
    exact JoinedIn.of_segment_subset
      (((convex_ball q r).segment_subset (Metric.mem_ball_self hr) hz).trans hb)
  refine ⟨fun X p hp => JoinedIn.refl hp, ⟨?_, ?_, bad, fun r hr h => ?_, fun h => ?_⟩,
    fun X hX p _ => ⟨fun q hq h => ?_, fun q hq h => ?_⟩,
    fun X hX p hp h1 h2 => everywhere hX (JoinedIn X p) hp (JoinedIn.refl hp) h1 h2⟩
  · rw [curveAndWall_eq]
    exact Arche.SineCurve.curveConnected.isPreconnected
  · exact .inr ⟨rfl, by norm_num, by norm_num⟩
  · obtain ⟨z, -, hz, -, hs⟩ := bad r hr
    exact hs (((convex_ball _ r).segment_subset (Metric.mem_ball_self hr) hz).trans h)
  · obtain ⟨z, hz, -, hn, -⟩ := bad 1 one_pos
    exact hn (h z hz)
  · filter_upwards [straight X hX q hq] with z hz using h.trans hz
  · filter_upwards [straight X hX q hq] with z hz using fun h' => h (h'.trans hz.symm)

/-! ### What stays in one piece? -/

theorem sq_one (x : ℝ) : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, one_pow]

/-- The two points `(1, 0)` and `(-1, 0)` together are not connected. -/
theorem two_points : ¬ IsPreconnected ({(1, 0), (-1, 0)} : Set (ℝ × ℝ)) :=
  two_signs (f := Prod.fst) continuousOn_fst (by simp) (a := (-1, 0)) (b := (1, 0))
    (by simp) (by simp) (by simp) (by simp)

/-- The upper half of the circle, with its ends. -/
def upperHalf : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2}

/-- The lower half of the circle, with its ends. -/
def lowerHalf : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1 ∧ p.2 ≤ 0}

theorem upperHalf_connected : IsPreconnected upperHalf := by
  have h : upperHalf = (fun x : ℝ => (x, √(1 - x ^ 2))) '' Icc (-1) 1 := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨h1, h2⟩
      dsimp only at h1 h2
      refine ⟨x, ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩, Prod.ext rfl ?_⟩
      change √(1 - x ^ 2) = y
      rw [← h1, add_sub_cancel_left, Real.sqrt_sq h2]
    · rintro ⟨u, ⟨h1, h2⟩, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨?_, Real.sqrt_nonneg _⟩
      change u ^ 2 + √(1 - u ^ 2) ^ 2 = 1
      rw [Real.sq_sqrt (by nlinarith)]
      ring
  rw [h]
  exact isPreconnected_Icc.image _ (by fun_prop)

theorem lowerHalf_connected : IsPreconnected lowerHalf := by
  have h : lowerHalf = (fun p : ℝ × ℝ => (p.1, -p.2)) '' upperHalf := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(x, -y), ⟨by simpa using h1, by simpa using h2⟩, by simp⟩
    · rintro ⟨⟨u, v⟩, ⟨h1, h2⟩, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨by simpa using h1, by simpa using h2⟩
  rw [h]
  exact upperHalf_connected.image _ (by fun_prop)

/-- **What is kept.** Let `A` and `B` be connected subsets of the plane and `f` a continuous map from
the plane to itself. Then `f(A)` is connected, and so is `A ∪ B` if there is a common point; in every
colouring of `A ∪ B` that does not change nearby, all points have the colour of the common point.
The points that `f` sends into `A` need not form a connected set: `(x, y) ↦ (x², y)` sends exactly
`(1, 0)` and `(-1, 0)` to `(1, 0)`. And `A ∩ B` need not be connected: the two halves of a circle
have exactly these two points in common. -/
theorem what_is_kept :
    (∀ (A : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ × ℝ), IsPreconnected A → Continuous f →
      IsPreconnected (f '' A) ∧
      ∀ c : ℝ × ℝ → Bool, ContinuousOn c (f '' A) → ContinuousOn (c ∘ f) A) ∧
    (∀ A B : Set (ℝ × ℝ), IsPreconnected A → IsPreconnected B → ∀ z ∈ A ∩ B,
      IsPreconnected (A ∪ B) ∧
      ∀ c : ℝ × ℝ → Bool, ContinuousOn c (A ∪ B) → ∀ x ∈ A ∪ B, c x = c z) ∧
    (Continuous (fun p : ℝ × ℝ => (p.1 ^ 2, p.2)) ∧ IsPreconnected ({(1, 0)} : Set (ℝ × ℝ)) ∧
      (fun p : ℝ × ℝ => (p.1 ^ 2, p.2)) ⁻¹' {(1, 0)} = {(1, 0), (-1, 0)} ∧
      ¬ IsPreconnected ((fun p : ℝ × ℝ => (p.1 ^ 2, p.2)) ⁻¹' {(1, 0)})) ∧
    (IsPreconnected upperHalf ∧ IsPreconnected lowerHalf ∧
      upperHalf ∩ lowerHalf = {(1, 0), (-1, 0)} ∧ ¬ IsPreconnected (upperHalf ∩ lowerHalf)) := by
  have e1 : (fun p : ℝ × ℝ => (p.1 ^ 2, p.2)) ⁻¹' {(1, 0)} = {(1, 0), (-1, 0)} := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff,
      Prod.mk.injEq, sq_one]
    tauto
  have e2 : upperHalf ∩ lowerHalf = {(1, 0), (-1, 0)} := by
    ext ⟨x, y⟩
    simp only [upperHalf, lowerHalf, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, mem_insert_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h3⟩
      obtain rfl := le_antisymm h3 h2
      have h4 : x ^ 2 = 1 := by linarith
      rcases (sq_one x).1 h4 with h | h <;> simp [h]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  refine ⟨fun A f hA hf => ⟨hA.image f hf.continuousOn, fun c hc =>
      hc.comp hf.continuousOn (mapsTo_image f A)⟩, fun A B hA hB z hz => ?_,
    ⟨by fun_prop, isPreconnected_singleton, e1, e1 ▸ two_points⟩,
    upperHalf_connected, lowerHalf_connected, e2, e2 ▸ two_points⟩
  have h : IsPreconnected (A ∪ B) := hA.union z hz.1 hz.2 hB
  exact ⟨h, fun c hc x hx => h.constant hc hx (.inl hz.1)⟩

/-- **Add the border.** Let `A` be a connected subset of a space `X`, and let `B` contain `A` such
that each open set that contains a point of `B` also contains a point of `A`. Then `B` is connected.
In a colouring of `B` that does not change nearby, each point of `B` has the colour of some points of
`A`, and these all have one colour. -/
theorem add_the_border (X : Type*) [TopologicalSpace X] (A B : Set X) (hA : IsPreconnected A)
    (hAB : A ⊆ B) (hB : ∀ U : Set X, IsOpen U → (U ∩ B).Nonempty → (U ∩ A).Nonempty) :
    IsPreconnected B ∧
    ∀ c : X → Bool, ContinuousOn c B →
      (∀ x ∈ A, ∀ y ∈ A, c x = c y) ∧ ∀ b ∈ B, ∃ a ∈ A, c b = c a := by
  have hcl : B ⊆ closure A := fun b hb =>
    mem_closure_iff.2 fun U hU hbU => hB U hU ⟨b, hbU, hb⟩
  have h := hA.subset_closure hAB hcl
  refine ⟨h, fun c hc => ⟨fun x hx y hy => hA.constant (hc.mono hAB) hx hy, fun b hb => ?_⟩⟩
  obtain ⟨a, -, ha⟩ := hB univ isOpen_univ ⟨b, trivial, hb⟩
  exact ⟨a, ha, h.constant hc hb (hAB ha)⟩

end Arche.Drills.Items.ConnectedSpaces
