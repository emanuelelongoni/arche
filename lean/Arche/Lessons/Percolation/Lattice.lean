import Mathlib
import Arche.Lessons.Percolation.Symmetry

/-! The grid `ℤ^d`: translations, boxes and their borders. -/

noncomputable section
open MeasureTheory unitInterval Set
open scoped Classical
namespace Arche.Lessons.Percolation.Lattice
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Symmetry

variable {d : ℕ}

/-- The points of `ℤ^d`. -/
abbrev Point (d : ℕ) := Fin d → ℤ

/-- The grid `ℤ^d`: edges join points of distance `1`. -/
def lattice (d : ℕ) : SimpleGraph (Point d) where
  Adj u v := ∑ i, |u i - v i| = 1
  symm := ⟨fun u v h => by simpa only [abs_sub_comm] using h⟩
  loopless := ⟨fun u h => by simp at h⟩

/-- The translation by `t`. -/
def shift (t : Point d) : lattice d ≃g lattice d where
  toEquiv := Equiv.addRight t
  map_rel_iff' := fun {u v} => by simp [lattice]

@[simp] lemma shift_apply (t v : Point d) : shift t v = v + t := rfl

lemma adj_le {u v : Point d} (h : (lattice d).Adj u v) (i : Fin d) : |u i - v i| ≤ 1 := by
  have h : ∑ i, |u i - v i| = 1 := h
  rw [← h]
  exact Finset.single_le_sum (f := fun i => |u i - v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- The box of the points whose coordinates differ from those of `z` by at most `r`. -/
def box (r : ℤ) (z : Point d) : Set (Point d) := {v | ∀ i, |v i - z i| ≤ r}

lemma box_eq (r : ℤ) (z : Point d) : box r z =
    (Fintype.piFinset fun i => Finset.Icc (z i - r) (z i + r) : Finset (Point d)) := by
  ext v
  simp only [box, mem_ofPred_eq, Fintype.coe_piFinset, Set.mem_pi, mem_univ, forall_const,
    Finset.coe_Icc, mem_Icc, abs_le]
  exact forall_congr' fun i => by omega

lemma box_finite (r : ℤ) (z : Point d) : (box r z).Finite := by
  rw [box_eq]; exact Finset.finite_toSet _

lemma mem_box_self {r : ℤ} (hr : 0 ≤ r) (z : Point d) : z ∈ box r z := fun i => by simpa using hr

lemma shift_mem {r : ℤ} (z t v : Point d) : shift t v ∈ box r (z + t) ↔ v ∈ box r z := by
  simp only [box, mem_ofPred_eq, shift_apply, Pi.add_apply, add_sub_add_right_eq_sub]

lemma neighbours_finite (v : Point d) : ((lattice d).neighborSet v).Finite :=
  (box_finite 1 v).subset fun w h i => by rw [abs_sub_comm]; exact adj_le h i

/-- Each finite set lies in a box around `0`. -/
lemma exists_box {T : Set (Point d)} (hT : T.Finite) : ∃ r : ℕ, T ⊆ box r 0 := by
  obtain ⟨M, hM⟩ := (hT.image fun v => ∑ i, |v i|).bddAbove
  refine ⟨M.toNat, fun v hv i => ?_⟩
  have h1 := hM ⟨v, hv, rfl⟩
  have h2 := Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  simp only [Pi.zero_apply, sub_zero] at h1 h2 ⊢
  omega

lemma box_mono {r s : ℤ} (h : r ≤ s) (z : Point d) : box r z ⊆ box s z :=
  fun _ hv i => (hv i).trans h

/-- A step in the direction `i`. -/
lemma adj_step (v : Point d) (i : Fin d) (x : ℤ) :
    (lattice d).Adj (Function.update v i x) (Function.update v i (x + 1)) := by
  change ∑ j, |Function.update v i x j - Function.update v i (x + 1) j| = 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

/-- A property of the integers that holds at `a` and does not change by a step between two numbers in
an interval around `a` holds in this interval. -/
lemma interval {a r : ℤ} {f : ℤ → Prop} (h0 : f a)
    (h : ∀ k, |k - a| ≤ r → |k + 1 - a| ≤ r → (f k ↔ f (k + 1))) (k : ℤ) (hk : |k - a| ≤ r) : f k := by
  replace hk := abs_le.mp hk
  have m : ∀ j, a - r ≤ j → j ≤ a + r → |j - a| ≤ r := fun j a b => abs_le.mpr ⟨by omega, by omega⟩
  have r0 : 0 ≤ r := by omega
  rcases le_total a k with le | le
  · induction k, le using Int.leInduction with
    | base => exact h0
    | succ k le ih =>
      exact (h k (m _ (by omega) (by omega)) (m _ (by omega) (by omega))).mp
        (ih ⟨by omega, by omega⟩)
  · induction k, le using Int.leInductionDown with
    | base => exact h0
    | pred k le ih =>
      refine (h (k - 1) (m _ (by omega) (by omega)) (m _ (by omega) (by omega))).mpr ?_
      rw [sub_add_cancel]; exact ih ⟨by omega, by omega⟩

/-- If a graph contains all edges of the grid between points of a box, the box is connected in it. -/
lemma box_connected {H : SimpleGraph (Point d)} {r : ℤ} {z : Point d}
    (h : ∀ u ∈ box r z, ∀ v ∈ box r z, (lattice d).Adj u v → H.Adj u v) {v : Point d}
    (hv : v ∈ box r z) : H.Reachable z v := by
  -- change one coordinate after the other
  have main : ∀ T : Finset (Fin d), H.Reachable z (T.piecewise v z) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
      have r0 : 0 ≤ r := (abs_nonneg _).trans (hv i)
      have mem : ∀ x, |x - z i| ≤ r → Function.update (T.piecewise v z) i x ∈ box r z :=
        fun x hx j => by
          by_cases e : j = i
          · subst e; simpa using hx
          · rw [Function.update_of_ne e]
            by_cases t : j ∈ T
            · simpa [t] using hv j
            · simpa [t] using r0
      rw [Finset.piecewise_insert]
      refine interval (a := z i) (r := r) (f := fun x => H.Reachable z
        (Function.update (T.piecewise v z) i x)) ?_ (fun k a b => ?_) (v i) (hv i)
      · convert ih using 1
        refine Function.update_eq_iff.mpr ⟨by simp [hi], fun _ _ => rfl⟩
      · have := h _ (mem k a) _ (mem _ b) (adj_step _ i k)
        exact ⟨fun r => r.trans this.reachable, fun r => r.trans this.reachable.symm⟩
  have := main Finset.univ
  rwa [Finset.piecewise_univ] at this

lemma connected (d : ℕ) : (lattice d).Connected := by
  have r : ∀ v, (lattice d).Reachable 0 v := fun v => by
    obtain ⟨r, hr⟩ := exists_box (Set.finite_singleton v)
    exact box_connected (fun _ _ _ _ h => h) (hr rfl)
  exact { preconnected := fun u v => (r u).symm.trans (r v), nonempty := ⟨0⟩ }

/-! ### The border -/

/-- The border points of the box of the radius `R` around `0`. -/
def border (d : ℕ) (R : ℕ) : Finset (Point d) :=
  Finset.univ.biUnion fun i : Fin d => ({(R : ℤ), -(R : ℤ)} : Finset ℤ).biUnion fun x =>
    Fintype.piFinset fun j => if j = i then {x} else Finset.Icc (-(R : ℤ)) R

lemma mem_border {R : ℕ} {v : Point d} : v ∈ border d R ↔ v ∈ box R 0 ∧ ∃ i, |v i| = R := by
  simp only [border, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fintype.mem_piFinset, box, mem_ofPred_eq, Pi.zero_apply, sub_zero]
  constructor
  · rintro ⟨i, x, hx, h⟩
    have hi : v i = x := by simpa using h i
    have e : |v i| = R := by
      rw [hi]; rcases hx with rfl | rfl <;> simp
    refine ⟨fun j => ?_, i, e⟩
    by_cases hj : j = i
    · rw [hj, e]
    · have := h j
      simp only [hj, ite_false, Finset.mem_Icc] at this
      exact abs_le.mpr this
  · rintro ⟨h, i, hi⟩
    refine ⟨i, v i, eq_or_eq_neg_of_abs_eq hi, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp
    · simp only [hj, ite_false, Finset.mem_Icc]; exact abs_le.mp (h j)

/-- The border has at most `2d (2R + 1) ^ (d - 1)` points. -/
lemma card_border (d R : ℕ) : (border d R).card ≤ 2 * d * (2 * R + 1) ^ (d - 1) := by
  have one : ∀ (i : Fin d) (x : ℤ), (Fintype.piFinset fun j =>
      if j = i then {x} else Finset.Icc (-(R : ℤ)) R).card = (2 * R + 1) ^ (d - 1) := by
    intro i x
    rw [Fintype.card_piFinset]
    have : ∀ j, (if j = i then {x} else Finset.Icc (-(R : ℤ)) R).card =
        if j = i then 1 else 2 * R + 1 := fun j => by
      split_ifs
      · rfl
      · rw [Int.card_Icc]; omega
    simp only [this]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ =>
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => (one i x).le)).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have : ({(R : ℤ), -(R : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
  calc d * (({(R : ℤ), -(R : ℤ)} : Finset ℤ).card * (2 * R + 1) ^ (d - 1))
      ≤ d * (2 * (2 * R + 1) ^ (d - 1)) := by gcongr
    _ = _ := by ring

/-- One leaves the box only through a border point. -/
lemma mem_border_of_adj {R : ℕ} {u v : Point d} (h : (lattice d).Adj u v) (hu : u ∈ box R 0)
    (hv : v ∉ box R 0) : u ∈ border d R := by
  refine mem_border.mpr ⟨hu, ?_⟩
  simp only [box, mem_ofPred_eq, Pi.zero_apply, sub_zero, not_forall, not_le] at hu hv
  obtain ⟨i, hi⟩ := hv
  refine ⟨i, le_antisymm (hu i) ?_⟩
  have a := adj_le h i
  have b := abs_sub_abs_le_abs_sub (v i) (u i)
  rw [abs_sub_comm] at b
  omega

end Arche.Lessons.Percolation.Lattice
