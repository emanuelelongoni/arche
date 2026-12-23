import Arche.Lessons.LatticePolytopes.Reciprocity
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Sort

/-! Lattice points in the octahedron `|x₁| + ⋯ + |xₙ| ≤ 1` and in its multiples. -/

open Set Polynomial Module
open scoped Pointwise Nat

noncomputable section
namespace Arche.Lessons.LatticePolytopes.Octahedron
open Shared Reciprocity

/-- The octahedron in dimension `n`. -/
def Oct (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, |x i| ≤ 1}

/-! ### Step 1: places, signs and partial sums -/

/-- The tuples `y₁, …, y_k ≥ 1` with the sum at most `t`. -/
def tuples (k t : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (t + 1)).filter fun y =>
    (∀ i, 1 ≤ y i) ∧ ∑ i, y i ≤ t

lemma mem_tuples {k t : ℕ} (y : Fin k → ℕ) :
    y ∈ tuples k t ↔ (∀ i, 1 ≤ y i) ∧ ∑ i, y i ≤ t := by
  simp only [tuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro h i
  have := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The sum of the first `m` entries. -/
def part {k : ℕ} (y : Fin k → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, if h : i < k then y ⟨i, h⟩ else 0

lemma part_succ {k : ℕ} (y : Fin k → ℕ) (i : Fin k) : part y (i + 1) = part y i + y i := by
  rw [part, Finset.sum_range_succ, dite_eq_left i.2]; rfl

lemma part_mono {k : ℕ} (y : Fin k → ℕ) : Monotone (part y) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma part_full {k : ℕ} (y : Fin k → ℕ) : part y k = ∑ i, y i := by
  rw [part, ← Fin.sum_univ_eq_sum_range (fun i => if h : i < k then y ⟨i, h⟩ else 0)]
  simp

lemma part_strict {k : ℕ} (y : Fin k → ℕ) (hy : ∀ i, 1 ≤ y i) :
    StrictMono fun i : Fin k => part y (i + 1) := by
  intro i j ij
  have h1 : part y (i + 1) ≤ part y j := part_mono y ij
  have h2 := part_succ y j
  have := hy j
  change part y (i + 1) < part y (j + 1)
  omega

/-- The partial sums form a set of `k` numbers in `{1, …, t}`, and each such set comes from
exactly one tuple. -/
lemma card_tuples' (k t : ℕ) : (tuples k t).card = t.choose k := by
  have target : ((Finset.Icc 1 t).powersetCard k).card = t.choose k := by simp
  rw [← target]
  refine Finset.card_nbij (fun y => Finset.univ.image fun i : Fin k => part y (i + 1)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨h1, h2⟩ := (mem_tuples y).mp hy
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro m hm
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
      have a := part_succ y i
      have b := h1 i
      have c : part y (i + 1) ≤ part y k := part_mono y i.2
      rw [part_full] at c
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.card_image_of_injective _ (part_strict y h1).injective]; simp
  · intro y hy y' hy' e
    have h1 := ((mem_tuples y).mp hy).1
    have h1' := ((mem_tuples y').mp hy').1
    have r : range (fun i : Fin k => part y (i + 1)) = range fun i : Fin k => part y' (i + 1) := by
      have := congrArg (fun s : Finset ℕ => (s : Set ℕ)) e
      simpa using this
    have f := ((part_strict y h1).range_inj_of_wellFoundedLT (part_strict y' h1')).mp r
    have all (m : ℕ) (hm : m ≤ k) : part y m = part y' m := by
      cases m with
      | zero => simp [part]
      | succ m => exact congrFun f ⟨m, hm⟩
    funext i
    have a := part_succ y i
    have b := part_succ y' i
    rw [all (i + 1) i.2, all i i.2.le] at a
    omega
  · intro s hs
    obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hs
    let g := s.orderEmbOfFin card
    have gmem (i) : g i ∈ Finset.Icc 1 t := sub (Finset.orderEmbOfFin_mem s card i)
    -- the differences of neighbours
    let G : ℕ → ℕ := fun m => if h : m - 1 < k ∧ m ≠ 0 then g ⟨m - 1, h.1⟩ else 0
    have G1 (i : Fin k) : G (i + 1) = g i := by simp [G]
    let y : Fin k → ℕ := fun i => G (i + 1) - G i
    have lt (i : Fin k) : G i < G (i + 1) := by
      rw [G1]
      obtain ⟨i, hi⟩ := i
      cases i with
      | zero => have := (Finset.mem_Icc.mp (gmem ⟨0, hi⟩)).1; simp [G]; omega
      | succ i =>
        have : G (i + 1) = g ⟨i, by omega⟩ := G1 ⟨i, by omega⟩
        change G (i + 1) < _
        rw [this]
        exact g.strictMono (by simp [Fin.lt_def])
    have py (m : ℕ) (hm : m ≤ k) : part y m = G m := by
      induction m with
      | zero => simp [part, G]
      | succ m ih =>
        have a := part_succ y ⟨m, hm⟩
        have b := lt ⟨m, hm⟩
        simp only [y] at a b
        rw [a, ih (by omega)]; omega
    refine ⟨y, (mem_tuples y).mpr ⟨fun i => ?_, ?_⟩, ?_⟩
    · have := lt i; simp only [y]; omega
    · rw [← part_full, py k le_rfl]
      rcases Nat.eq_zero_or_pos k with rfl | k0
      · simp [G]
      · have := G1 ⟨k - 1, by omega⟩
        simp only [Nat.sub_add_cancel k0] at this
        rw [this]
        exact (Finset.mem_Icc.mp (gmem _)).2
    · have : (fun i : Fin k => part y (i + 1)) = g := by
        funext i; rw [py _ i.2, G1]
      apply Finset.coe_injective
      change ((Finset.univ.image fun i : Fin k => part y (i + 1) : Finset ℕ) : Set ℕ) = s
      rw [this, Finset.coe_image, Finset.coe_univ, image_univ]
      exact Finset.range_orderEmbOfFin s card

/-- The absolute values of the points whose coordinates that are not 0 have the places `S`. -/
def absolutes {n : ℕ} (S : Finset (Fin n)) (t : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (t + 1)).filter fun y =>
    (∀ i, y i ≠ 0 ↔ i ∈ S) ∧ ∑ i, y i ≤ t

lemma mem_absolutes {n t : ℕ} (S : Finset (Fin n)) (y : Fin n → ℕ) :
    y ∈ absolutes S t ↔ (∀ i, y i ≠ 0 ↔ i ∈ S) ∧ ∑ i, y i ≤ t := by
  simp only [absolutes, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma card_absolutes {n t : ℕ} (S : Finset (Fin n)) : (absolutes S t).card = t.choose S.card := by
  rw [← card_tuples']
  let e := S.equivFin
  have total (y : Fin n → ℕ) (h : ∀ i, i ∉ S → y i = 0) :
      ∑ i, y i = ∑ j, y (e.symm j) := by
    rw [Equiv.sum_comp e.symm fun i : S => y i, Finset.sum_coe_sort S y]
    exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => h i hi).symm
  refine Finset.card_nbij' (fun y j => y (e.symm j))
    (fun y i => if h : i ∈ S then y (e ⟨i, h⟩) else 0) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨h1, h2⟩ := (mem_absolutes S y).mp hy
    refine (mem_tuples _).mpr ⟨fun j => Nat.pos_of_ne_zero ((h1 _).mpr (e.symm j).2), ?_⟩
    rw [← total y fun i hi => not_not.mp (mt (h1 i).mp hi)]; exact h2
  · intro y hy
    obtain ⟨h1, h2⟩ := (mem_tuples y).mp hy
    refine (mem_absolutes S _).mpr ⟨fun i => ?_, ?_⟩
    · by_cases h : i ∈ S
      · have := h1 (e ⟨i, h⟩); simp [h]; omega
      · simp [h]
    · rw [total _ fun i hi => by simp [hi]]
      simpa using h2
  · intro y hy
    have h1 := ((mem_absolutes S y).mp hy).1
    funext i
    by_cases h : i ∈ S
    · simp [h]
    · simp [h, not_not.mp (mt (h1 i).mp h)]
  · intro y _; funext j; simp

/-- The integer tuples with `∑ |z i| ≤ t`. -/
def points (n t : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-t : ℤ) t).filter fun z => ∑ i, (z i).natAbs ≤ t

lemma mem_points {n t : ℕ} (z : Fin n → ℤ) : z ∈ points n t ↔ ∑ i, (z i).natAbs ≤ t := by
  simp only [points, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h i
  have := Finset.single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  change (z i).natAbs ≤ _ at this
  omega

/-- Choose the places `S` of the coordinates that are not 0, the places `N ⊆ S` of the negative
ones, and the absolute values. -/
lemma card_points (n t : ℕ) :
    (points n t).card = ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * t.choose k := by
  classical
  have sorted : (points n t).card = ((Finset.univ : Finset (Finset (Fin n))).sigma
      fun S => S.powerset ×ˢ absolutes S t).card := by
    refine Finset.card_nbij'
      (fun z => ⟨Finset.univ.filter fun i => z i ≠ 0, Finset.univ.filter fun i => z i < 0,
        fun i => (z i).natAbs⟩)
      (fun x i => if i ∈ x.2.1 then -(x.2.2 i : ℤ) else x.2.2 i) ?_ ?_ ?_ ?_
    · intro z hz
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr fun i hi => ?_, (mem_absolutes _ _).mpr ⟨fun i => ?_, ?_⟩⟩⟩
      · have := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, this.ne⟩
      · simp
      · exact (mem_points z).mp hz
    · rintro ⟨S, N, y⟩ hx
      obtain ⟨h1, h2⟩ := (mem_absolutes _ _).mp
        (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).2
      refine (mem_points _).mpr ?_
      have e (i) : (if i ∈ N then -(y i : ℤ) else y i).natAbs = y i := by split_ifs <;> simp
      simpa only [e] using h2
    · intro z _
      funext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    · rintro ⟨S, N, y⟩ hx
      have hx := Finset.mem_product.mp (Finset.mem_sigma.mp hx).2
      have hN := Finset.mem_powerset.mp hx.1
      obtain ⟨h1, h2⟩ := (mem_absolutes _ _).mp hx.2
      simp only at hN h1
      have e1 : (Finset.univ.filter fun i => (if i ∈ N then -(y i : ℤ) else y i) ≠ 0) = S := by
        ext i
        rw [Finset.mem_filter, ← h1 i]
        split_ifs <;> simp
      have e2 : (Finset.univ.filter fun i => (if i ∈ N then -(y i : ℤ) else y i) < 0) = N := by
        ext i
        rw [Finset.mem_filter]
        by_cases h : i ∈ N
        · have := (h1 i).mpr (hN h)
          simp [h]; omega
        · simp [h]
      have e3 : (fun i => (if i ∈ N then -(y i : ℤ) else y i).natAbs) = y := by
        funext i; split_ifs <;> simp
      simp only [e1, e2, e3]
  rw [sorted, Finset.card_sigma]
  simp only [Finset.card_product, Finset.card_powerset, card_absolutes]
  have := Finset.sum_powerset_apply_card (fun k => 2 ^ k * t.choose k)
    (x := (Finset.univ : Finset (Fin n)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
  rw [this]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul]; ring

/-! ### The octahedron is a lattice polytope -/

lemma abs_convex (n : ℕ) (r : ℝ) : Convex ℝ {x : Fin n → ℝ | ∑ i, |x i| ≤ r} := by
  intro x hx y hy a b ha hb hab
  calc ∑ i, |(a • x + b • y) i| ≤ ∑ i, (a * |x i| + b * |y i|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := abs_add_le (a * x i) (b * y i)
        rwa [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at this
    _ = a * ∑ i, |x i| + b * ∑ i, |y i| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- The points `e i` and `-e i`. -/
def corner (n : ℕ) : Fin n ⊕ Fin n → Fin n → ℝ :=
  Sum.elim (fun i => Pi.single i 1) fun i => -Pi.single i 1

lemma oct_hull (n : ℕ) (hn : 1 ≤ n) : Oct n = convexHull ℝ (range (corner n)) := by
  apply subset_antisymm
  · intro x hx
    have n0 : (n : ℝ) ≠ 0 := by positivity
    let δ := (1 - ∑ i, |x i|) / (2 * n)
    have δ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hx) (by positivity)
    let w : Fin n ⊕ Fin n → ℝ :=
      Sum.elim (fun i => (|x i| + x i) / 2 + δ) fun i => (|x i| - x i) / 2 + δ
    have w0 : ∀ j, 0 ≤ w j := by
      rintro (i | i)
      · have := neg_abs_le (x i); simp only [w, Sum.elim_inl]; linarith
      · have := le_abs_self (x i); simp only [w, Sum.elim_inr]; linarith
    have w1 : ∑ j, w j = 1 := by
      simp only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
      have e (i) : (|x i| + x i) / 2 + δ + ((|x i| - x i) / 2 + δ) = |x i| + 2 * δ := by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, δ]
      field_simp; ring
    have wx : ∑ j, w j • corner n j = x := by
      funext k
      simp only [Fintype.sum_sum_type, w, corner, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul]
      simp; ring
    rw [← wx]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => w0 j) w1
      fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩
  · refine convexHull_min ?_ (abs_convex n 1)
    rintro _ ⟨j, rfl⟩
    change ∑ k, |corner n j k| ≤ 1
    cases j <;> simp [corner, Pi.single_apply, apply_ite abs]

lemma oct_lattice (n : ℕ) (hn : 1 ≤ n) : IsLatticePolytope (Oct n) := by
  classical
  refine ⟨Finset.univ.image (corner n), ⟨_, Finset.mem_image_of_mem _
    (Finset.mem_univ (.inl ⟨0, hn⟩))⟩, ?_, by rw [oct_hull n hn]; simp⟩
  intro v hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
  have single (i : Fin n) : (Pi.single i 1 : Fin n → ℝ) ∈ lat n := fun k =>
    ⟨if k = i then 1 else 0, by simp [Pi.single_apply]⟩
  cases j with
  | inl i => exact single i
  | inr i => exact (lat n).neg_mem (single i)

/-! ### Multiples and their interiors -/

lemma mem_mult {n : ℕ} (t : ℕ) (x : Fin n → ℝ) :
    x ∈ (t : ℝ) • Oct n ↔ ∑ i, |x i| ≤ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have ne : (Oct n).Nonempty := ⟨0, by simp [Oct]⟩
    rw [Nat.cast_zero, zero_smul_set ne, mem_zero]
    constructor
    · rintro rfl; simp
    · intro h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (x i)).mp
        (le_antisymm h (Finset.sum_nonneg fun i _ => abs_nonneg (x i)))
      funext i; exact abs_eq_zero.mp (this i (Finset.mem_univ i))
  · have t0 : (0 : ℝ) < t := by exact_mod_cast ht
    rw [mem_smul_set_iff_inv_smul_mem₀ t0.ne']
    simp only [Oct, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum,
      abs_of_pos (inv_pos.mpr t0)]
    rw [inv_mul_le_iff₀ t0, mul_one]

lemma abs_continuous (n : ℕ) : Continuous fun x : Fin n → ℝ => ∑ i, |x i| := by fun_prop

/-- The interior is given by the strict inequality. -/
lemma interior_mult {n t : ℕ} (ht : 1 ≤ t) :
    interior ((t : ℝ) • Oct n) = {x : Fin n → ℝ | ∑ i, |x i| < t} := by
  have t0 : (0 : ℝ) < t := by exact_mod_cast ht
  apply subset_antisymm
  · intro x hx
    -- a point with the sum `t` could be moved outwards
    have cont : Filter.Tendsto (fun s : ℝ => s • x) (nhds 1) (nhds x) := by
      have : Continuous fun s : ℝ => s • x := by fun_prop
      simpa using this.tendsto 1
    obtain ⟨ε, h0, hε⟩ := Metric.eventually_nhds_iff.mp
      (cont.eventually (isOpen_interior.mem_nhds hx))
    have h := interior_subset (hε (y := 1 + ε / 2)
      (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith))
    rw [mem_mult] at h
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum] at h
    rw [abs_of_pos (by positivity)] at h
    change ∑ i, |x i| < t
    by_contra! big
    nlinarith
  · refine interior_maximal (fun x hx => (mem_mult t x).mpr (le_of_lt hx)) ?_
    exact isOpen_lt (abs_continuous n) continuous_const

/-- The affine span is everything, so the relative interior is the interior. -/
lemma span_top {n t : ℕ} (ht : 1 ≤ t) : affineSpan ℝ ((t : ℝ) • Oct n) = ⊤ := by
  apply affineSpan_eq_top_of_nonempty_interior
  refine (?_ : (interior ((t : ℝ) • Oct n)).Nonempty).mono
    (interior_mono (subset_convexHull ℝ _))
  rw [interior_mult ht]
  exact ⟨0, by simp; omega⟩

lemma intrinsic {n : ℕ} {S : Set (Fin n → ℝ)} (h : affineSpan ℝ S = ⊤) :
    intrinsicInterior ℝ S = interior S := by
  refine subset_antisymm ?_ interior_subset_intrinsicInterior
  have op : IsOpen (affineSpan ℝ S : Set (Fin n → ℝ)) := by rw [h]; exact isOpen_univ
  refine (op.isOpenMap_subtypeVal.image_interior_subset _).trans (interior_mono ?_)
  exact image_preimage_subset _ _

lemma dimension (n : ℕ) : pdim (Oct n) = n := by
  have := span_top (n := n) (t := 1) le_rfl
  rw [Nat.cast_one, one_smul] at this
  rw [pdim, this, AffineSubspace.direction_top, finrank_top, finrank_fin_fun]

/-! ### Counting -/

lemma pts_points {n t : ℕ} {X : Set (Fin n → ℝ)}
    (h : ∀ z : Fin n → ℤ, (fun i => (z i : ℝ)) ∈ X ↔ ∑ i, (z i).natAbs ≤ t) :
    pts X = (points n t).card := by
  have e : X ∩ lat n = (fun (z : Fin n → ℤ) i => (z i : ℝ)) '' (points n t) := by
    ext x
    constructor
    · rintro ⟨hx, hl⟩
      choose z hz using hl
      obtain rfl : (fun i => (z i : ℝ)) = x := funext hz
      exact ⟨z, (mem_points z).mpr ((h z).mp hx), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(h z).mpr ((mem_points z).mp hz), fun i => ⟨z i, rfl⟩⟩
  have inj : Function.Injective fun (z : Fin n → ℤ) i => (z i : ℝ) := fun z z' e => by
    funext i; exact Int.cast_injective (congrFun e i)
  rw [pts, e, ncard_image_of_injective _ inj, ncard_coe_finset]

lemma cast_sum {n : ℕ} (z : Fin n → ℤ) :
    ∑ i, |(z i : ℝ)| = ((∑ i, (z i).natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_natAbs, Int.cast_abs]

/-- Part (a) of the solution. -/
theorem count (n t : ℕ) :
    L (Oct n) t = ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * t.choose k := by
  rw [← card_points]
  exact pts_points fun z => by rw [mem_mult, cast_sum, Nat.cast_le]

/-- The same formula with binomial coefficients as polynomials: the Ehrhart polynomial. -/
theorem polynomial (n : ℕ) (x : ℚ) :
    (ehr (Oct n)).eval x = ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * bin x k := by
  have : ehr (Oct n) = ∑ k ∈ Finset.range (n + 1), C (2 ^ k * n.choose k : ℚ) * binPoly k 0 := by
    refine ehr_eq fun t => ?_
    simp only [count, eval_finsetSum, eval_mul, eval_C, eval_binPoly, add_zero, bin_nat]
    push_cast; rfl
  simp only [this, eval_finsetSum, eval_mul, eval_C, eval_binPoly, add_zero]

/-- Step 2: dimension three. -/
theorem three : ehr (Oct 3) = C (4 / 3 : ℚ) * X ^ 3 + C 2 * X ^ 2 + C (8 / 3) * X + 1 := by
  refine Polynomial.funext fun x => ?_
  rw [polynomial]
  simp [Finset.sum_range_succ, bin, Finset.prod_range_succ, Nat.factorial, Nat.choose]
  ring

/-- Step 3: the interior of `tP` contains as many lattice points as `(t-1)P`. -/
theorem inside (n t : ℕ) (ht : 1 ≤ t) : pts (interior ((t : ℝ) • Oct n)) = L (Oct n) (t - 1) := by
  rw [count, ← card_points, interior_mult ht]
  refine pts_points fun z => ?_
  rw [mem_ofPred_eq, cast_sum, Nat.cast_lt]
  omega

/-- `x.geo.lattice-polytopes.octahedron.solution`: for `n ≥ 1` the formula (a), the polynomial for
`n = 3`, the number of interior lattice points, and the equation that follows from the reciprocity
theorem, for whole numbers `t ≥ 1` and as an equation between polynomials. -/
theorem octahedron (n : ℕ) (hn : 1 ≤ n) :
    (IsLatticePolytope (Oct n) ∧ Oct n = convexHull ℝ (range (corner n)) ∧ pdim (Oct n) = n) ∧
    (∀ t : ℕ, L (Oct n) t = ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * t.choose k) ∧
    (∀ x : ℚ, (ehr (Oct n)).eval x =
      ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * bin x k) ∧
    ehr (Oct 3) = C (4 / 3 : ℚ) * X ^ 3 + C 2 * X ^ 2 + C (8 / 3) * X + 1 ∧
    (∀ t : ℕ, 1 ≤ t → pts (interior ((t : ℝ) • Oct n)) = L (Oct n) (t - 1)) ∧
    (∀ t : ℕ, 1 ≤ t → (ehr (Oct n)).eval (-(t : ℚ)) = (-1) ^ n * L (Oct n) (t - 1)) ∧
    ∀ x : ℚ, (ehr (Oct n)).eval (-x) = (-1) ^ n * (ehr (Oct n)).eval (x - 1) := by
  have value (t : ℕ) : (L (Oct n) t : ℚ) = (ehr (Oct n)).eval (t : ℚ) := by
    rw [count, polynomial]
    simp only [bin_nat]
    push_cast; rfl
  have recip (t : ℕ) (ht : 1 ≤ t) :
      (ehr (Oct n)).eval (-(t : ℚ)) = (-1) ^ n * L (Oct n) (t - 1) := by
    have r := reciprocity (oct_lattice n hn) t ht
    rw [Linner, intrinsic (span_top ht), inside n t ht, dimension] at r
    rw [r, ← mul_assoc, ← mul_pow]; simp
  refine ⟨⟨oct_lattice n hn, oct_hull n hn, dimension n⟩, count n, polynomial n, three, inside n, recip, fun x => ?_⟩
  -- the two polynomials agree at infinitely many places
  have same : (ehr (Oct n)).comp (-(X + 1)) = C ((-1) ^ n) * ehr (Oct n) := by
    refine eq_of_nat_values fun t => ?_
    have := recip (t + 1) (by omega)
    rw [Nat.add_sub_cancel, value] at this
    simpa using this
  have at_x := congrArg (Polynomial.eval (x - 1)) same
  have e : -1 + (1 - x) = -x := by ring
  simpa [e] using at_x

end Arche.Lessons.LatticePolytopes.Octahedron
