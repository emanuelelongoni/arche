import Arche.Lessons.RealClosed.Elimination
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue

/-! # Sets of one variable that are given by a formula (logic.real.semialgebraic.proof) -/

open FirstOrder FirstOrder.Language Polynomial
namespace Arche.Lessons.RealClosed.Semialgebraic
open Formulas Conditions Elimination

/-- A point or an open interval. The interval may be unbounded, its ends lie in `R`. -/
def IsPiece {R : Type*} [LinearOrder R] (s : Set R) : Prop :=
  (∃ a, s = {a}) ∨ (∃ a b, a < b ∧ s = Set.Ioo a b) ∨ (∃ a, s = Set.Ioi a) ∨
    (∃ b, s = Set.Iio b) ∨ s = Set.univ

/-! ### Step 1: finitely many polynomials -/

section StepOne
variable {β : Type*}

/-- The polynomials that occur in the condition. -/
def polys : Comb β → List (Poly β)
  | .tt | .ff => []
  | .zero p | .pos p => [p]
  | .and c d | .or c d => polys c ++ polys d

/-- The truth depends only on the signs of these polynomials. -/
lemma holds_congr {R : Type*} [CommRing R] [LinearOrder R] {v w : β → R} (c : Comb β)
    (h : ∀ p ∈ polys c, SignType.sign (p.eval v) = SignType.sign (p.eval w)) :
    c.Holds v ↔ c.Holds w := by
  induction c with
  | tt => exact Iff.rfl
  | ff => exact Iff.rfl
  | zero p =>
    have := h p (by simp [polys])
    rw [Comb.Holds, Comb.Holds, ← sign_eq_zero_iff, this, sign_eq_zero_iff]
  | pos p =>
    have := h p (by simp [polys])
    rw [Comb.Holds, Comb.Holds, ← sign_eq_one_iff, this, sign_eq_one_iff]
  | and c d hc hd =>
    simp only [polys, List.mem_append] at h
    exact and_congr (hc fun p hp => h p (.inl hp)) (hd fun p hp => h p (.inr hp))
  | or c d hc hd =>
    simp only [polys, List.mem_append] at h
    exact or_congr (hc fun p hp => h p (.inl hp)) (hd fun p hp => h p (.inr hp))

variable {m : ℕ} {R : Type*} [CommRing R] (c : Fin m → R)

/-- The polynomial `p(x, c)` in `x`. -/
noncomputable def subst (p : Poly (Fin (m + 1))) : R[X] :=
  p.eval (Fin.cons X fun i => C (c i) : Fin (m + 1) → R[X])

lemma eval_subst (p : Poly (Fin (m + 1))) (x : R) :
    (subst c p).eval x = p.eval (Fin.cons x c : Fin (m + 1) → R) := by
  refine (Poly.map_eval _ (evalRingHom x) p).trans (congrArg p.eval (funext fun i => ?_))
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The degree of `p(x, c)` is at most the degree of `p` in `x`. -/
lemma natDegree_subst (p : Poly (Fin (m + 1))) :
    (subst c p).natDegree ≤ p.toMv.degreeOf 0 := by
  rw [subst, Poly.eval_eq_aeval, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine le_trans ?_ (MvPolynomial.monomial_le_degreeOf 0 hd)
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← C_pow, ← map_prod, eq_intCast, ← C_eq_intCast]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_C_le _ _).trans (natDegree_X_pow_le _))

end StepOne

/-! ### Step 2: the points and the intervals between them -/

section Cut
variable {R : Type*} [LinearOrder R] (Z : Finset R)

/-- The numbers outside of `Z` that are larger than exactly `k` elements of `Z`. -/
def between (k : ℕ) : Set R := {x | x ∉ Z ∧ (Z.filter (· < x)).card = k}

variable {Z}

lemma notMem_Icc {k : ℕ} {x y : R} (hx : x ∈ between Z k) (hy : y ∈ between Z k) :
    ∀ z ∈ Z, ¬ (x ≤ z ∧ z ≤ y) := by
  rintro z hz ⟨h1, h2⟩
  have hxz : x < z := lt_of_le_of_ne h1 fun h => hx.1 (h ▸ hz)
  have hzy : z < y := lt_of_le_of_ne h2 fun h => hy.1 (h ▸ hz)
  have : Z.filter (· < x) ⊂ Z.filter (· < y) := by
    refine Finset.ssubset_iff_of_subset (fun w hw => ?_) |>.2 ⟨z, by simp [hz, hzy], by simp [h1]⟩
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans (hxz.trans hzy)⟩
  have := Finset.card_lt_card this
  rw [hx.2, hy.2] at this
  exact lt_irrefl _ this

/-- If this set is not empty, it is an open interval. Its ends lie in `Z`. -/
lemma isPiece_between {k : ℕ} {x : R} (hx : x ∈ between Z k) : IsPiece (between Z k) := by
  have key : between Z k =
      {y | (∀ z ∈ Z.filter (· < x), z < y) ∧ ∀ z ∈ Z.filter (x < ·), y < z} := by
    ext y
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, and_imp]
    constructor
    · intro hy
      exact ⟨fun z hz h => not_le.1 fun h' => notMem_Icc hy hx z hz ⟨h', h.le⟩,
        fun z hz h => not_le.1 fun h' => notMem_Icc hx hy z hz ⟨h.le, h'⟩⟩
    · rintro ⟨h1, h2⟩
      have hlt : ∀ z ∈ Z, z < y ↔ z < x := fun z hz => by
        refine ⟨fun h => ?_, h1 z hz⟩
        rcases lt_trichotomy z x with h' | rfl | h'
        · exact h'
        · exact absurd hz hx.1
        · exact absurd h (h2 z hz h').asymm
      refine ⟨fun hy => ?_, ?_⟩
      · rcases lt_trichotomy y x with h' | rfl | h'
        · exact lt_irrefl _ (h1 y hy h')
        · exact hx.1 hy
        · exact lt_irrefl _ (h2 y hy h')
      · rw [Finset.filter_congr hlt, hx.2]
  have hL : (∀ y, ∀ z ∈ Z.filter (· < x), z < y) ∨
      ∃ a, a < x ∧ ∀ y, (∀ z ∈ Z.filter (· < x), z < y) ↔ a < y := by
    rcases (Z.filter (· < x)).eq_empty_or_nonempty with h | h
    · exact .inl (by simp [h])
    · exact .inr ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ h)).2, fun y =>
        (Finset.max'_lt_iff _ h).symm⟩
  have hU : (∀ y, ∀ z ∈ Z.filter (x < ·), y < z) ∨
      ∃ b, x < b ∧ ∀ y, (∀ z ∈ Z.filter (x < ·), y < z) ↔ y < b := by
    rcases (Z.filter (x < ·)).eq_empty_or_nonempty with h | h
    · exact .inl (by simp [h])
    · exact .inr ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ h)).2, fun y =>
        (Finset.lt_min'_iff _ h).symm⟩
  rw [key]
  rcases hL with hL | ⟨a, ha, hL⟩ <;> rcases hU with hU | ⟨b, hb, hU⟩
  · exact .inr (.inr (.inr (.inr (Set.eq_univ_of_forall fun y => ⟨hL y, hU y⟩))))
  · exact .inr (.inr (.inr (.inl ⟨b, Set.ext fun y => ⟨fun h => (hU y).1 h.2,
      fun h => ⟨hL y, (hU y).2 h⟩⟩⟩)))
  · exact .inr (.inr (.inl ⟨a, Set.ext fun y => ⟨fun h => (hL y).1 h.1,
      fun h => ⟨(hL y).2 h, hU y⟩⟩⟩))
  · exact .inr (.inl ⟨a, b, ha.trans hb, Set.ext fun y => and_congr (hL y) (hU y)⟩)

/-- A set that changes only at the points of `Z` is a union of at most `|Z|` points and `|Z| + 1`
open intervals. -/
lemma exists_pieces (A : Set R)
    (h : ∀ x y, x ≤ y → (∀ z ∈ Z, ¬ (x ≤ z ∧ z ≤ y)) → (x ∈ A ↔ y ∈ A)) :
    ∃ S : Finset (Set R), S.card ≤ 2 * Z.card + 1 ∧ (∀ s ∈ S, IsPiece s) ∧ A = ⋃ s ∈ S, s := by
  classical
  let S₁ : Finset (Set R) := (Z.filter (· ∈ A)).image fun z => {z}
  let S₂ : Finset (Set R) :=
    ((Finset.range (Z.card + 1)).filter fun k => (between Z k ∩ A).Nonempty).image (between Z)
  refine ⟨S₁ ∪ S₂, ?_, ?_, ?_⟩
  · have h1 : S₁.card ≤ Z.card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
    have h2 : S₂.card ≤ Z.card + 1 := Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
    have := Finset.card_union_le S₁ S₂
    omega
  · intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hs
      exact .inl ⟨z, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨x, hx, -⟩ := (Finset.mem_filter.1 hk).2
      exact isPiece_between hx
  · ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      by_cases hz : x ∈ Z
      · exact ⟨{x}, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [hz, hx])), rfl⟩
      · refine ⟨between Z (Z.filter (· < x)).card, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨?_, x, ⟨hz, rfl⟩, hx⟩)), hz, rfl⟩
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
    · rintro ⟨s, hs, hx⟩
      rcases Finset.mem_union.1 hs with hs | hs
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
        rw [Set.mem_singleton_iff.1 hx]
        exact (Finset.mem_filter.1 hz).2
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
        obtain ⟨y, hy, hyA⟩ := (Finset.mem_filter.1 hk).2
        rcases le_total x y with h' | h'
        · exact (h x y h' (notMem_Icc hx hy)).2 hyA
        · exact (h y x h' (notMem_Icc hy hx)).1 hyA

end Cut

section Main
variable {m : ℕ} (φ : L.Formula (Fin (m + 1)))

/-- The number `D`, the sum of the degrees in `x`. -/
noncomputable def degreeSum : ℕ := ((polys (eliminate φ)).map fun p => p.toMv.degreeOf 0).sum

/-- The roots of a list of polynomials, without the polynomials that are `0`. -/
lemma card_roots_le {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R] (l : List R[X]) :
    ∃ Z : Finset R, Z.card ≤ (l.map natDegree).sum ∧
      ∀ f ∈ l, f ≠ 0 → ∀ x, f.eval x = 0 → x ∈ Z := by
  induction l with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons f l ih =>
    obtain ⟨Z, h1, h2⟩ := ih
    refine ⟨f.roots.toFinset ∪ Z, ?_, ?_⟩
    · have := f.roots.toFinset_card_le.trans f.card_roots'
      have := Finset.card_union_le f.roots.toFinset Z
      simp only [List.map_cons, List.sum_cons]
      omega
    · intro g hg h0 x hx
      rcases List.mem_cons.1 hg with rfl | hg
      · exact Finset.mem_union_left _ (by simp [h0, hx])
      · exact Finset.mem_union_right _ (h2 g hg h0 x hx)

lemma pieces (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (c : Fin m → R) : ∃ S : Finset (Set R), S.card ≤ 2 * degreeSum φ + 1 ∧ (∀ s ∈ S, IsPiece s) ∧
      {x | φ.Realize (Fin.cons x c : Fin (m + 1) → R)} = ⋃ s ∈ S, s := by
  obtain ⟨Z, hZ, hroot⟩ := card_roots_le ((polys (eliminate φ)).map (subst c))
  have hD : Z.card ≤ degreeSum φ := by
    refine hZ.trans ?_
    rw [List.map_map]
    exact List.sum_le_sum fun p _ => natDegree_subst c p
  obtain ⟨S, h1, h2, h3⟩ := exists_pieces (Z := Z)
    {x | φ.Realize (Fin.cons x c : Fin (m + 1) → R)} (fun x y hxy hno => by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← holds_eliminate, ← holds_eliminate]
      refine holds_congr _ fun p hp => ?_
      rw [← eval_subst, ← eval_subst]
      by_cases h0 : subst c p = 0
      · simp [h0]
      · exact Closed.sign_eq_of_no_root hxy fun z hxz hzy hz =>
          hno z (hroot _ (List.mem_map_of_mem hp) h0 z hz) ⟨hxz, hzy⟩)
  exact ⟨S, h1.trans (by omega), h2, h3⟩

/-- In `ℝ` points and intervals are connected. -/
lemma isConnected_of_isPiece {s : Set ℝ} (h : IsPiece s) : IsConnected s := by
  rcases h with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl
  · exact isConnected_singleton
  · exact isConnected_Ioo hab
  · exact isConnected_Ioi
  · exact isConnected_Iio
  · exact isConnected_univ

/-- A union of finitely many connected sets has at most as many components as there are sets. -/
lemma components {X : Type*} [TopologicalSpace X] {A : Set X} (S : Finset (Set X))
    (hS : ∀ s ∈ S, IsConnected s) (hA : A = ⋃ s ∈ S, s) :
    Finite (ConnectedComponents A) ∧ Nat.card (ConnectedComponents A) ≤ S.card := by
  have hsub : ∀ s ∈ S, s ⊆ A := fun s hs => hA ▸ Set.subset_biUnion_of_mem (u := id) hs
  choose g hg using fun s : S => (hS s s.2).nonempty
  let F : S → ConnectedComponents A := fun s => ConnectedComponents.mk ⟨g s, hsub s s.2 (hg s)⟩
  have hF : Function.Surjective F := by
    intro a
    obtain ⟨⟨a, ha⟩, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨s, hs, has⟩ : ∃ s ∈ S, a ∈ s := by
      have h := ha
      rw [hA] at h
      simpa using h
    refine ⟨⟨s, hs⟩, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    have hc : IsPreconnected ((↑) ⁻¹' s : Set A) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        Set.inter_eq_right.2 (hsub s hs)]
      exact (hS s hs).isPreconnected
    have hm : (⟨g ⟨s, hs⟩, hsub s hs (hg ⟨s, hs⟩)⟩ : A) ∈ ((↑) ⁻¹' s : Set A) := hg ⟨s, hs⟩
    exact hc.subset_connectedComponent (x := ⟨a, ha⟩) has hm
  have := Finite.of_surjective F hF
  exact ⟨this, (Nat.card_le_card_of_surjective F hF).trans (by simp)⟩

/-- logic.real.semialgebraic.proof. Let `φ(x, y₁, …, y_m)` be a formula in the language of ordered
rings, with `x` as the variable `0`. There is a number `N` such that for every real closed field `R`
and every `c ∈ R^m` the set `{x ∈ R : φ(x, c)}` is a union of at most `N` points and open intervals
with ends in `R` or without ends. For `R = ℝ` the set has at most `N` connected components. -/
theorem semialgebraic {m : ℕ} (φ : L.Formula (Fin (m + 1))) : ∃ N : ℕ,
    (∀ (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (c : Fin m → R), ∃ S : Finset (Set R), S.card ≤ N ∧
        (∀ s ∈ S, (∃ a, s = {a}) ∨ (∃ a b, a < b ∧ s = Set.Ioo a b) ∨ (∃ a, s = Set.Ioi a) ∨
          (∃ b, s = Set.Iio b) ∨ s = Set.univ) ∧
        {x | φ.Realize (Fin.cons x c : Fin (m + 1) → R)} = ⋃ s ∈ S, s) ∧
    ∀ c : Fin m → ℝ,
      Finite (ConnectedComponents {x | φ.Realize (Fin.cons x c : Fin (m + 1) → ℝ)}) ∧
      Nat.card (ConnectedComponents {x | φ.Realize (Fin.cons x c : Fin (m + 1) → ℝ)}) ≤ N := by
  refine ⟨2 * degreeSum φ + 1, fun R _ _ _ _ c => pieces φ R c, fun c => ?_⟩
  obtain ⟨S, h1, h2, h3⟩ := pieces φ ℝ c
  have h := components S (fun s hs => isConnected_of_isPiece (h2 s hs)) h3
  exact ⟨h.1, h.2.trans h1⟩

end Main

end Arche.Lessons.RealClosed.Semialgebraic
