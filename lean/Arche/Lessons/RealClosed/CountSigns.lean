import Arche.Lessons.RealClosed.Sturm

/-! # The number of good roots (step 2 of logic.real.elimination.proof) -/

open Polynomial
namespace Arche.Lessons.RealClosed.CountSigns
open Shared Closed SturmChain Sturm

/-- The list of the products `g₁^{e₁} ⋯ g_k^{e_k}` for all `e` with entries in `{1, 2}`. -/
def products {A : Type*} [One A] [Mul A] : List A → List A
  | [] => [1]
  | g :: l => (products l).flatMap fun h => [g * h, g * g * h]

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The sum of the signs of `g` over the roots of `f` is `Q(f, g)`. -/
lemma Q_eq_sum [IsRealClosed R] {f : R[X]} (hf : f ≠ 0) (g : R[X]) :
    Q f g = ∑ c ∈ f.roots.toFinset, (SignType.sign (g.eval c) : ℤ) := by
  have hroots : ∀ c, c ∈ f.roots.toFinset ↔ f.eval c = 0 := fun c => by
    rw [Multiset.mem_toFinset, mem_roots hf, IsRoot]
  have e1 : {c | f.eval c = 0 ∧ 0 < g.eval c} =
      ((f.roots.toFinset.filter fun c => 0 < g.eval c : Finset R) : Set R) := by
    ext c; simp only [Finset.coe_filter, hroots]
  have e2 : {c | f.eval c = 0 ∧ g.eval c < 0} =
      ((f.roots.toFinset.filter fun c => g.eval c < 0 : Finset R) : Set R) := by
    ext c; simp only [Finset.coe_filter, hroots]
  rw [count_all g hf, e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_filter,
    Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases lt_trichotomy (g.eval c) 0 with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

/-- The product of the `s + s²` for the signs `s` of the `gⱼ(c)`, multiplied out, is `2^k` if all
`gⱼ(c)` are positive, and `0` otherwise. -/
lemma sum_products (gs : List R[X]) (c : R) :
    ((products gs).map fun h => (SignType.sign (h.eval c) : ℤ)).sum =
      if ∀ g ∈ gs, 0 < g.eval c then 2 ^ gs.length else 0 := by
  induction gs with
  | nil => simp [products]
  | cons g l ih =>
    set s : ℤ := (SignType.sign (g.eval c) : ℤ) with hs
    have key : ∀ m : List R[X], ((m.flatMap fun h => [g * h, g * g * h]).map
        fun h => (SignType.sign (h.eval c) : ℤ)).sum =
        (s + s ^ 2) * (m.map fun h => (SignType.sign (h.eval c) : ℤ)).sum := by
      intro m
      induction m with
      | nil => simp
      | cons h m ihm =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ihm]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_mul, sign_mul,
          SignType.coe_mul, ← hs]
        ring
    rw [products, key, ih]
    rcases lt_trichotomy (g.eval c) 0 with h | h | h
    · simp [hs, h, h.not_gt]
    · simp [hs, h]
    · simp [hs, h, pow_succ']

/-- Step 2: the number of the roots `c` of `f ≠ 0` with all `gⱼ(c) > 0` is
`2^{-k} ∑ Q(f, g₁^{e₁} ⋯ g_k^{e_k})`. -/
theorem count_signs [IsRealClosed R] {f : R[X]} (hf : f ≠ 0) (gs : List R[X]) :
    2 ^ gs.length * ({c | f.eval c = 0 ∧ ∀ g ∈ gs, 0 < g.eval c}.ncard : ℤ) =
      ((products gs).map (Q f)).sum := by
  have hroots : ∀ c, c ∈ f.roots.toFinset ↔ f.eval c = 0 := fun c => by
    rw [Multiset.mem_toFinset, mem_roots hf, IsRoot]
  have e : {c | f.eval c = 0 ∧ ∀ g ∈ gs, 0 < g.eval c} =
      ((f.roots.toFinset.filter fun c => ∀ g ∈ gs, 0 < g.eval c : Finset R) : Set R) := by
    ext c; simp only [Finset.coe_filter, hroots]
  have swap : ∀ m : List R[X], (m.map (Q f)).sum =
      ∑ c ∈ f.roots.toFinset, (m.map fun h => (SignType.sign (h.eval c) : ℤ)).sum := by
    intro m
    induction m with
    | nil => simp
    | cons h m ih => simp only [List.map_cons, List.sum_cons, ih, Q_eq_sum hf, Finset.sum_add_distrib]
  rw [swap, e, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_products]
  split_ifs <;> simp

/-- There is a good root if and only if the sum of the numbers `Q` is positive. -/
theorem exists_iff [IsRealClosed R] {f : R[X]} (hf : f ≠ 0) (gs : List R[X]) :
    (∃ c, f.eval c = 0 ∧ ∀ g ∈ gs, 0 < g.eval c) ↔ 0 < ((products gs).map (Q f)).sum := by
  have hfin : {c | f.eval c = 0 ∧ ∀ g ∈ gs, 0 < g.eval c}.Finite :=
    f.roots.toFinset.finite_toSet.subset fun c hc => by
      simpa [hf] using hc.1
  rw [← count_signs hf, mul_pos_iff_of_pos_left (by positivity), Nat.cast_pos, Set.ncard_pos hfin]
  exact Iff.rfl

end Arche.Lessons.RealClosed.CountSigns
