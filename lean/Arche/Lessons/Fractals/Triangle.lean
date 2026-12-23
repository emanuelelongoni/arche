import Arche.Lessons.Fractals.Rules
import Arche.Lessons.Fractals.SelfSimilar
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal NNReal Topology
open Arche.Lessons.Fractals.Words
open Arche.Lessons.Fractals.SelfSimilar (copies wmap attractor selfSimilar)
namespace Arche.Lessons.Fractals.Triangle
noncomputable section

/-- The equation `n k⁻ˢ = 1`. -/
lemma equation {I : Type*} [Fintype I] {n k : ℝ} (hn : 0 < n) (hk : 1 < k)
    (h : (Fintype.card I : ℝ) = n) : ∑ _i : I, k⁻¹ ^ (Real.log n / Real.log k) = 1 := by
  have hl : Real.log k ≠ 0 := (Real.log_pos hk).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h, Real.inv_rpow (by linarith),
    Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hl, Real.exp_log hn,
    mul_inv_cancel₀ hn.ne']

/-! ### Step 1: the triangle -/

abbrev Plane := EuclideanSpace ℝ (Fin 2)

section triangle
variable (b : AffineBasis (Fin 3) ℝ Plane)

/-- The closed triangle with the corners `b i`. -/
def full : Set Plane := convexHull ℝ (range b)

/-- The similarity with the ratio `1/2` that fixes the corner `b i`. -/
def half (i : Fin 3) (x : Plane) : Plane := AffineMap.lineMap (b i) x (1/2 : ℝ)

/-- The open middle triangle; its corners are the midpoints of the sides. -/
def middle : Set Plane :=
  interior (convexHull ℝ (range fun j : Fin 3 => midpoint ℝ (b (j+1)) (b (j+2))))

/-- What is left after `n` steps: each triangle of the step before is divided into four, and the
open middle one is removed. -/
def stage : ℕ → Set Plane
  | 0 => full b
  | n + 1 => ⋃ w ∈ words (Fin 3) n, wmap (half b) w '' (full b \ middle b)

def sierpinski : Set Plane := ⋂ n, stage b n

lemma coord_half (i j : Fin 3) (x : Plane) :
    b.coord j (half b i x) = ((if j = i then 1 else 0) + b.coord j x) / 2 := by
  rw [half, AffineMap.apply_lineMap, b.coord_apply, AffineMap.lineMap_apply_module]
  simp only [smul_eq_mul]; ring

lemma half_dist (i : Fin 3) (x y : Plane) :
    dist (half b i x) (half b i y) = 2⁻¹ * dist x y := by
  simp only [half, AffineMap.lineMap_apply_module]
  rw [dist_add_left, dist_smul₀]; norm_num

lemma mem_full {x : Plane} : x ∈ full b ↔ ∀ j, 0 ≤ b.coord j x := by
  rw [full, b.convexHull_eq_nonneg_coord]; rfl

lemma mem_open {x : Plane} : x ∈ interior (full b) ↔ ∀ j, 0 < b.coord j x := by
  rw [full, b.interior_convexHull]; rfl

lemma coord_sum (x : Plane) : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by
  have := b.sum_coord_apply_eq_one x
  rwa [Fin.sum_univ_three] at this

/-- The middle triangle is the image of the triangle under `x ↦ (b₀ + b₁ + b₂ - x)/2`. -/
def turn : Plane ≃ₜ Plane :=
  (Homeomorph.smulOfNeZero (-(1/2) : ℝ) (by norm_num)).trans
    (Homeomorph.addLeft ((1/2 : ℝ) • (b 0 + b 1 + b 2)))

lemma turn_apply (x : Plane) :
    turn b x = (1/2 : ℝ) • (b 0 + b 1 + b 2) + (-(1/2) : ℝ) • x := rfl

lemma middle_eq : middle b = turn b '' interior (full b) := by
  rw [(turn b).image_interior, middle, full]
  let φ : Plane →ᵃ[ℝ] Plane := (-(1/2) : ℝ) • AffineMap.id ℝ Plane +
    AffineMap.const ℝ Plane ((1/2 : ℝ) • (b 0 + b 1 + b 2))
  have e : (turn b : Plane → Plane) = φ := by
    funext x; simp [turn_apply, φ, add_comm]
  rw [e, AffineMap.image_convexHull, ← range_comp]
  congr 3
  funext j
  simp only [Function.comp_apply, ← e, turn_apply, midpoint_eq_smul_add]
  fin_cases j <;> simp <;> module

lemma mem_middle {x : Plane} : x ∈ middle b ↔ ∀ j, b.coord j x < 1/2 := by
  have key (y : Plane) (j : Fin 3) : b.coord j (turn b y) = (1 - b.coord j y) / 2 := by
    have h : turn b y = AffineMap.lineMap y (Finset.univ.centroid ℝ b) (3/2 : ℝ) := by
      rw [turn_apply, AffineMap.lineMap_apply_module,
        Finset.centroid_eq_centerMass _ Finset.univ_nonempty]
      simp [Finset.centerMass, Fin.sum_univ_three]
      module
    rw [h, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
      b.coord_apply_centroid (Finset.mem_univ j)]
    simp; ring
  rw [middle_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    rw [key]; linarith [(mem_open b).mp hy j]
  · intro h
    refine ⟨(turn b).symm x, (mem_open b).mpr fun j => ?_, (turn b).apply_symm_apply x⟩
    have := key ((turn b).symm x) j
    rw [(turn b).apply_symm_apply] at this
    linarith [h j]

/-- Without the open middle triangle, the three smaller triangles are left. -/
lemma remove_middle : full b \ middle b = copies (half b) (full b) := by
  ext x
  rw [Set.mem_sdiff, mem_full, mem_middle]
  constructor
  · rintro ⟨h0, h⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine mem_iUnion.mpr ⟨i, AffineMap.lineMap (b i) x (2 : ℝ), (mem_full b).mpr fun j => ?_, ?_⟩
    · rw [AffineMap.apply_lineMap, b.coord_apply, AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul]
      split_ifs with hj
      · subst hj; linarith
      · linarith [h0 j]
    · simp only [half, AffineMap.lineMap_apply_module]; module
  · intro h
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp h
    have hy := (mem_full b).mp hy
    refine ⟨fun j => ?_, fun h => ?_⟩
    · rw [coord_half]; split_ifs <;> linarith [hy j]
    · have := h i
      rw [coord_half, if_pos rfl] at this
      linarith [hy i]

lemma iterate_copies (A : Set Plane) (n : ℕ) :
    (copies (half b))^[n] A = ⋃ w ∈ words (Fin 3) n, wmap (half b) w '' A := by
  induction n generalizing A with
  | zero => simp [words, wmap]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    ext x
    simp only [mem_iUnion, copies, mem_words, exists_prop]
    constructor
    · rintro ⟨w, hw, y, hy, rfl⟩
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hy
      exact ⟨i :: w, by simp [hw], z, hz, rfl⟩
    · rintro ⟨w, hw, z, hz, rfl⟩
      cases w with
      | nil => simp at hw
      | cons i w => exact ⟨w, by simpa using hw, half b i z, mem_iUnion.mpr ⟨i, z, hz, rfl⟩, rfl⟩

lemma stage_eq (n : ℕ) : stage b n = (copies (half b))^[n] (full b) := by
  cases n with
  | zero => rfl
  | succ n => rw [stage, remove_middle, ← iterate_copies, ← Function.iterate_succ_apply]

theorem sierpinski_dim :
    dimH (sierpinski b) = ENNReal.ofReal (Real.log 3 / Real.log 2) := by
  have half_pos : ∀ _i : Fin 3, (0 : ℝ) < 2⁻¹ := fun _ => by norm_num
  have half_lt : ∀ _i : Fin 3, (2⁻¹ : ℝ) < 1 := fun _ => by norm_num
  have cT : IsCompact (full b) := (finite_range b).isCompact_convexHull (𝕜 := ℝ)
  have nT : (full b).Nonempty := ⟨b 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  have inT (i) : MapsTo (half b i) (full b) (full b) := fun x hx => (mem_full b).mpr fun j => by
    have := (mem_full b).mp hx j
    rw [coord_half]; split_ifs <;> linarith
  -- the triangle is the compact set of the three similarities
  obtain ⟨K, eq, _, cK, nK, fix, _⟩ := attractor (half b) (fun _ => 2⁻¹) half_pos half_lt
    (half_dist b) (full b) nT cT.isBounded inT
  have eK : sierpinski b = K := by
    rw [eq, cT.isClosed.closure_eq, sierpinski]
    exact iInter_congr (stage_eq b)
  rw [eK]
  -- the open triangle
  refine ((selfSimilar half_pos half_lt (half_dist b) (interior (full b)) isOpen_interior ?_
    (cT.isBounded.subset interior_subset) ?_ ?_).2.2 K cK nK fix _
    (equation (by norm_num) (by norm_num) (by simp))).2.2
  · exact ⟨Finset.univ.centroid ℝ b, (mem_open b).mpr fun j => by
      rw [b.coord_apply_centroid (Finset.mem_univ j)]; norm_num⟩
  · intro i x hx
    refine (mem_open b).mpr fun j => ?_
    have := (mem_open b).mp hx j
    rw [coord_half]; split_ifs <;> linarith
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have hx := (mem_open b).mp hx
    have hy := (mem_open b).mp hy
    have h := congrArg (b.coord i) e
    rw [coord_half, coord_half, if_neg hij, if_pos rfl] at h
    have s := coord_sum b y
    have : b.coord i y < 1 := by
      have h0 := hy 0; have h1 := hy 1; have h2 := hy 2
      fin_cases i <;> simp <;> linarith
    linarith [hx i]

end triangle

/-! ### Step 2: decimal expansions without the digit 9 -/

/-- The numbers `0.d₁d₂…` without the digit 9. -/
def noNine : Set ℝ := Real.ofDigits '' {d : ℕ → Fin 10 | ∀ n, d n ≠ 9}

/-- The numbers in `[0,1]` with a decimal expansion without the digit 9. The expansion may also have
an integer part: `1 = 1.000…`. -/
def noNineAll : Set ℝ := {x ∈ Icc 0 1 | ∃ m : ℕ, 9 ∉ Nat.digits 10 m ∧ ∃ y ∈ noNine, x = m + y}

def shift (i : Fin 9) (x : ℝ) : ℝ := (x + i) / 10

lemma noNine_fix : noNine = copies shift noNine := by
  apply Subset.antisymm
  · rintro _ ⟨d, hd, rfl⟩
    have h0 : (d 0 : ℕ) < 9 := by
      have := (d 0).2
      have h : (d 0 : ℕ) ≠ 9 := fun h => hd 0 (Fin.ext h)
      omega
    refine mem_iUnion.mpr ⟨⟨d 0, h0⟩, _, ⟨fun n => d (n+1), fun n => hd _, rfl⟩, ?_⟩
    rw [shift, Real.ofDigits_eq_sum_add_ofDigits d 1]
    simp [Real.ofDigitsTerm]; ring
  · refine iUnion_subset fun i => ?_
    rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    let e : ℕ → Fin 10 := fun n => Nat.casesOn n i.castSucc d
    refine ⟨e, fun n => ?_, ?_⟩
    · cases n with
      | zero => exact fun h => by have := congrArg Fin.val h; have := i.2; simp [e] at *; omega
      | succ n => exact hd n
    · rw [shift, Real.ofDigits_eq_sum_add_ofDigits e 1]
      simp [Real.ofDigitsTerm, e]; ring

lemma noNine_dim : dimH noNine = ENNReal.ofReal (Real.log 9 / Real.log 10) := by
  have cl : IsClosed {d : ℕ → Fin 10 | ∀ n, d n ≠ 9} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun n => IsClosed.preimage (t := {x : Fin 10 | x ≠ 9})
      (continuous_apply (A := fun _ : ℕ => Fin 10) n) (isClosed_discrete _)
  have cK : IsCompact noNine := cl.isCompact.image Real.continuous_ofDigits
  have nK : noNine.Nonempty := ⟨_, fun _ => 0, fun _ => (by decide : (0 : Fin 10) ≠ 9), rfl⟩
  refine ((selfSimilar (S := shift) (r := fun _ => 10⁻¹) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun i x y => ?_) (Ioo (0 : ℝ) 1) isOpen_Ioo ⟨1/2, by norm_num⟩
    (isBounded_Ioo 0 1) (fun i x hx => ?_) (fun i j hij => ?_)).2.2 noNine cK nK noNine_fix _
    (equation (by norm_num) (by norm_num) (by simp))).2.2
  · rw [shift, shift, Real.dist_eq, Real.dist_eq, ← abs_of_pos (show (0 : ℝ) < 10⁻¹ by norm_num),
      ← abs_mul]
    congr 1; ring
  · have : (i : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ i.2
    have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    constructor <;> simp only [shift] <;> linarith [hx.1, hx.2]
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have e : y + j = x + i := by simp only [shift] at e; linarith
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [hx.1, hx.2, hy.1, hy.2]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [hx.1, hx.2, hy.1, hy.2]

lemma noNine_unit : noNine ⊆ Icc 0 1 := by
  rintro _ ⟨d, _, rfl⟩; exact ⟨Real.ofDigits_nonneg d, Real.ofDigits_le_one d⟩

/-- The point 1 does not change the dimension. -/
theorem noNineAll_dim : dimH noNineAll = ENNReal.ofReal (Real.log 9 / Real.log 10) := by
  rw [← noNine_dim]
  apply le_antisymm
  · have : noNineAll ⊆ noNine ∪ {1} := by
      rintro x ⟨hx, m, _, y, hy, rfl⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · left; simpa using hy
      · right
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        exact le_antisymm hx.2 (by linarith [(noNine_unit hy).1])
    refine (dimH_mono this).trans ?_
    rw [dimH_union, dimH_singleton]; simp
  · exact dimH_mono fun x hx => ⟨noNine_unit hx, 0, by simp, x, hx, by simp⟩

/-! ### Step 3: the product of two Cantor sets -/

def square : Set Plane := {x | ∀ j, x j ∈ cantorSet}

/-- The corner `t` of the unit square. -/
def corner (t : Fin 2 → Bool) : Plane := WithLp.toLp 2 fun j => cond (t j) 1 0

def third (t : Fin 2 → Bool) (x : Plane) : Plane := (3⁻¹ : ℝ) • x + (2/3 : ℝ) • corner t

lemma third_apply (t : Fin 2 → Bool) (x : Plane) (j : Fin 2) :
    third t x j = (x j + cond (t j) 2 0) / 3 := by
  cases h : t j <;> simp [third, corner, h] <;> ring

lemma square_fix : square = copies third square := by
  have cantor (u : ℝ) : u ∈ cantorSet ↔ ∃ c : Bool, ∃ v ∈ cantorSet, u = (v + cond c 2 0) / 3 := by
    conv_lhs => rw [cantorSet_eq_union_halves]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨false, v, hv, by simp⟩
      · exact ⟨true, v, hv, by simp [add_comm]⟩
    · rintro ⟨c, v, hv, rfl⟩
      cases c
      · left; exact ⟨v, hv, by simp⟩
      · right; exact ⟨v, hv, by simp [add_comm]⟩
  apply Subset.antisymm
  · intro x hx
    choose t v hv e using fun j => (cantor (x j)).mp (hx j)
    refine mem_iUnion.mpr ⟨t, WithLp.toLp 2 v, hv, ?_⟩
    ext j
    rw [third_apply, e j]
  · refine iUnion_subset fun t => ?_
    rintro _ ⟨x, hx, rfl⟩ j
    exact (cantor _).mpr ⟨t j, x j, hx j, third_apply t x j⟩

theorem square_dim : dimH square = ENNReal.ofReal (Real.log 4 / Real.log 3) := by
  have unit : square ⊆ Rules.cube 0 1 := fun x hx j => by
    simpa using cantorSet_subset_unitInterval (hx j)
  have bd : Bornology.IsBounded (Rules.cube (0 : Fin 2 → ℝ) 1) := by
    rw [isBounded_iff_ediam_ne_top]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Rules.diam_cube 0 zero_le_one)
  have cK : IsCompact square := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ (bd.subset unit)
    simp only [square, ofPred_forall]
    exact isClosed_iInter fun j => isClosed_cantorSet.preimage (by fun_prop)
  have nK : square.Nonempty := ⟨0, fun j => by simpa using zero_mem_cantorSet⟩
  let V : Set Plane := {x | ∀ j, x j ∈ Ioo (0 : ℝ) 1}
  refine ((selfSimilar (S := third) (r := fun _ => 3⁻¹) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun t x y => ?_) V ?_ ⟨WithLp.toLp 2 fun _ => 1/2, fun j => ?_⟩
    (bd.subset fun x hx j => ?_) (fun t x hx j => ?_) (fun t u htu => ?_)).2.2 square cK nK
    square_fix _ (equation (by norm_num) (by norm_num) (by simp))).2.2
  · rw [third, third, dist_add_right, dist_smul₀]; norm_num
  · simp only [V, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (by fun_prop)
  · norm_num
  · have := Ioo_subset_Icc_self (hx j); simpa using this
  · rw [third_apply]
    have := hx j
    cases t j <;> constructor <;> simp <;> linarith [this.1, this.2]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp htu
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have e := congrArg (fun z : Plane => z j) e
    simp only [third_apply] at e
    have hx := hx j
    have hy := hy j
    cases h1 : t j <;> cases h2 : u j <;> simp [h1, h2] at e hj <;>
      linarith [hx.1, hx.2, hy.1, hy.2]

/-- x.ana.fractals.triangle.solution. -/
theorem triangle :
    (∀ b : AffineBasis (Fin 3) ℝ Plane,
      dimH (sierpinski b) = ENNReal.ofReal (Real.log 3 / Real.log 2)) ∧
    dimH noNineAll = ENNReal.ofReal (Real.log 9 / Real.log 10) ∧
    dimH square = ENNReal.ofReal (Real.log 4 / Real.log 3) :=
  ⟨sierpinski_dim, noNineAll_dim, square_dim⟩

end
end Arche.Lessons.Fractals.Triangle
