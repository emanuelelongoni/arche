import Arche.Lessons.Symmetric.JucysMurphy

/-!
# The characters of `S₄` at a transposition

Certificate of `x.grp.symmetric.s-four.solution`.
-/
namespace Arche.Lessons.Symmetric.SFour
open Arche.Lessons.Symmetric.Standard Arche.Lessons.Symmetric.Rational Arche.Lessons.Symmetric.Restriction
open Arche.Lessons.Symmetric.Submodule Arche.Lessons.Symmetric.Shared
open Arche.Lessons.Symmetric.Classification Arche.Lessons.Symmetric.JucysMurphy
open Finset Module Equiv
open Arche.Lessons.TableauxAndPaths.Tableaux (Y Shape f)
noncomputable section
variable {n : ℕ}

/-! ### Step 1: the trace of the sum of all transpositions -/

open Classical in
lemma card_swaps (n : ℕ) : #(univ.filter (Perm.IsSwap (α := Fin n))) = n.choose 2 := by
  have h := sum_swaps (n := n) (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one, Fin.card_Iio] at h
  rw [h, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]

/-- `x.grp.symmetric.s-four.solution`, step 1, for all `n`. -/
theorem two_ways (K : Type) [Field K] [CharZero K] (a : Shape n) {i j : Fin n} (ne : i ≠ j) :
    (n.choose 2 : K) * (srep K a).character (swap i j) = f a * (total a.val : K) := by
  classical
  have all (τ : G n) (h : τ ∈ univ.filter Perm.IsSwap) :
      (srep K a).character τ = (srep K a).character (swap i j) := by
    obtain ⟨x, y, hxy, rfl⟩ := (mem_filter.mp h).2
    obtain ⟨g, hg⟩ := isConj_iff.mp (Perm.isConj_swap ne hxy)
    rw [← hg, Representation.char_conj]
  have left : LinearMap.trace K _ (Z K a) =
      (n.choose 2 : K) * (srep K a).character (swap i j) := by
    rw [← card_swaps, ← nsmul_eq_mul, ← sum_const, Z, map_sum]
    exact sum_congr (by congr!) fun τ hτ => all τ (by convert hτ)
  have right : LinearMap.trace K _ (Z K a) = f a * (total a.val : K) := by
    rw [show Z K a = (total a.val : K) • LinearMap.id from LinearMap.ext (part_a K a), map_smul,
      LinearMap.trace_id, dim, smul_eq_mul, mul_comm]
  exact left.symm.trans right

/-! ### Step 2: the five diagrams -/

/-- The diagram with the given lengths of rows. -/
def diagram (w : List ℕ) (sorted : w.SortedGE) (four : (YoungDiagram.ofRowLens w sorted).card = 4) :
    Shape 4 := ⟨YoungDiagram.ofRowLens w sorted, four⟩

def d4 : Shape 4 := diagram [4] (by decide) (by decide)
def d31 : Shape 4 := diagram [3, 1] (by decide) (by decide)
def d22 : Shape 4 := diagram [2, 2] (by decide) (by decide)
def d211 : Shape 4 := diagram [2, 1, 1] (by decide) (by decide)
def d1111 : Shape 4 := diagram [1, 1, 1, 1] (by decide) (by decide)

/-- The order in which the numbers are put into the boxes makes the tableau standard. -/
def Good (c : Fin 4 → ℕ × ℕ) (p : G 4) : Prop :=
  (∀ x y, (c (p x)).1 = (c (p y)).1 → (c (p x)).2 < (c (p y)).2 → x < y) ∧
  (∀ x y, (c (p x)).2 = (c (p y)).2 → (c (p x)).1 < (c (p y)).1 → x < y)

instance (c : Fin 4 → ℕ × ℕ) : DecidablePred (Good c) := fun p => by unfold Good; infer_instance

/-- With a list of the four boxes the standard tableaux are certain orders of the boxes. -/
lemma count (a : Shape 4) (c : Fin 4 → ℕ × ℕ) (inj : Function.Injective c)
    (boxes : a.val.cells = univ.image c) : f a = Fintype.card {p : G 4 // Good c p} := by
  rw [← card_std]
  symm
  have mem (q : ℕ × ℕ) : q ∈ a.val ↔ ∃ i, c i = q := by
    rw [← YoungDiagram.mem_cells, boxes]
    simp
  let t (p : G 4) : Submodule.Numbering 4 :=
    ⟨fun x => (c (p x)).1, fun x => (c (p x)).2,
      fun x y h g => p.injective (inj (Prod.ext h g)), fun x i j hi hj => by
        obtain ⟨k, hk⟩ := (mem (i, j)).mp (a.val.up_left_mem hi hj ((mem _).mpr ⟨p x, rfl⟩))
        exact ⟨p.symm k, by simp [hk], by simp [hk]⟩⟩
  have fills (p : G 4) : Fills (t p) a := fun q => by
    rw [mem q]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨p.symm i, by simp [cell, t]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨p x, rfl⟩
  refine Fintype.card_of_bijective (f := fun p : {p : G 4 // Good c p} =>
    (⟨t p.val, fills p.val, p.property⟩ : StdTab a)) ⟨?_, ?_⟩
  · intro p q h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have e := congrArg (fun s : StdTab a => cell s.val x) h
    exact inj e
  · rintro ⟨s, hs, std⟩
    have ex (x : Fin 4) : ∃ i, c i = cell s x := (mem _).mp ((hs _).mpr ⟨x, rfl⟩)
    choose q hq using ex
    have qi : Function.Injective q := fun x y e => cell_inj s (by rw [← hq, ← hq, e])
    let p := Equiv.ofBijective q (Finite.injective_iff_bijective.mp qi)
    have e : t p = s := ext_num (funext hq)
    have good : Std (t p) := by rw [e]; exact std
    exact ⟨⟨p, good⟩, Subtype.ext e⟩

lemma f4 : f d4 = 1 := by
  rw [count d4 ![(0, 0), (0, 1), (0, 2), (0, 3)] (by decide) (by decide)]
  decide
lemma f31 : f d31 = 3 := by
  rw [count d31 ![(0, 0), (0, 1), (0, 2), (1, 0)] (by decide) (by decide)]
  decide
lemma f22 : f d22 = 2 := by
  rw [count d22 ![(0, 0), (0, 1), (1, 0), (1, 1)] (by decide) (by decide)]
  decide
lemma f211 : f d211 = 3 := by
  rw [count d211 ![(0, 0), (0, 1), (1, 0), (2, 0)] (by decide) (by decide)]
  decide
lemma f1111 : f d1111 = 1 := by
  rw [count d1111 ![(0, 0), (1, 0), (2, 0), (3, 0)] (by decide) (by decide)]
  decide

lemma contents : total d4.val = 6 ∧ total d31.val = 2 ∧ total d22.val = 0 ∧
    total d211.val = -2 ∧ total d1111.val = -6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- These are all partitions of `4`: the squares of the numbers already add up to `4!`. -/
lemma all_shapes (a : Shape 4) : a = d4 ∨ a = d31 ∨ a = d22 ∨ a = d211 ∨ a = d1111 := by
  classical
  have ne {a b : Shape 4} (h : total a.val ≠ total b.val) : a ≠ b := fun e => h (by rw [e])
  obtain ⟨c1, c2, c3, c4, c5⟩ := contents
  by_contra! no
  have le := sum_le_sum_of_subset (f := fun a : Shape 4 => f a ^ 2)
    (subset_univ {a, d4, d31, d22, d211, d1111})
  rw [Arche.Lessons.TableauxAndPaths.SquareSumGrowth.squareSum] at le
  have pos : 0 < f a := by
    rw [← card_std]
    exact Fintype.card_pos_iff.mpr (stdTab_ex a)
  have n2 : d4 ∉ ({d31, d22, d211, d1111} : Finset (Shape 4)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact ne (by omega)
  have n3 : d31 ∉ ({d22, d211, d1111} : Finset (Shape 4)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> exact ne (by omega)
  have n4 : d22 ∉ ({d211, d1111} : Finset (Shape 4)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_⟩ <;> exact ne (by omega)
  have n5 : d211 ∉ ({d1111} : Finset (Shape 4)) := by
    rw [mem_singleton]
    exact ne (by omega)
  rw [sum_insert (by simp [no.1, no.2.1, no.2.2.1, no.2.2.2.1, no.2.2.2.2]), sum_insert n2,
    sum_insert n3, sum_insert n4, sum_insert n5, sum_singleton,
    f4, f31, f22, f211, f1111] at le
  have : 0 < f a ^ 2 := by positivity
  simp [Nat.factorial] at le
  omega

/-- **`x.grp.symmetric.s-four.solution`.** For the partitions `(4), (3,1), (2,2), (2,1,1),
(1,1,1,1)`, which are all partitions of `4`, the numbers of standard tableaux are `1, 3, 2, 3, 1`
and the values of the irreducible characters at `(1 2)` are `1, 1, 0, -1, -1`. -/
theorem s_four (K : Type) [Field K] [CharZero K] :
    (∀ a : Shape 4, a = d4 ∨ a = d31 ∨ a = d22 ∨ a = d211 ∨ a = d1111) ∧
    [d4, d31, d22, d211, d1111].map (fun a => Fintype.card (StdTab a)) = [1, 3, 2, 3, 1] ∧
    [d4, d31, d22, d211, d1111].map (fun a => (srep K a).character (swap 0 1)) =
      [1, 1, 0, -1, -1] := by
  refine ⟨all_shapes, by simp [card_std, f4, f31, f22, f211, f1111], ?_⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := contents
  have h (a : Shape 4) : (6 : K) * (srep K a).character (swap 0 1) = f a * (total a.val : K) := by
    have := two_ways K a (i := 0) (j := 1) (by decide)
    simpa [Nat.choose] using this
  have six : (6 : K) ≠ 0 := by norm_num
  have h1 := h d4
  have h2 := h d31
  have h3 := h d22
  have h4 := h d211
  have h5 := h d1111
  rw [f4, c1] at h1
  rw [f31, c2] at h2
  rw [f22, c3] at h3
  rw [f211, c4] at h4
  rw [f1111, c5] at h5
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ six
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]; norm_num
  · rw [h4]; norm_num
  · rw [h5]; norm_num

end
end Arche.Lessons.Symmetric.SFour
