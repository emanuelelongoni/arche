import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Szemerédi's regularity lemma

The parts of the division need not have equal sizes. The proof is the energy increment: the energy
of a division is a mean square of densities, a finer division changes it by a sum of variances, and
irregular pairs give a finer division for which these variances are large.
-/

open Finset

namespace Arche.Lessons.Extremal.Regularity

universe u

section Definitions

variable {V : Type u} (G : SimpleGraph V)

open Classical in
/-- `d(X, Y)`: the number of the pairs `(x, y) ∈ X × Y` that are neighbours, divided by
`|X||Y|`. -/
noncomputable def dens (X Y : Finset V) : ℝ :=
  #{q ∈ X ×ˢ Y | G.Adj q.1 q.2} / ((#X : ℝ) * #Y)

/-- The pair `(X, Y)` is `ε`-regular. -/
def Regular (ε : ℝ) (X Y : Finset V) : Prop :=
  ∀ X' ⊆ X, ∀ Y' ⊆ Y, ε * #X ≤ #X' → ε * #Y ≤ #Y' → |dens G X' Y' - dens G X Y| ≤ ε

variable [Fintype V] [DecidableEq V]

open Classical in
/-- The sum of `|Vᵢ||Vⱼ|` over all pairs `(i, j)` for which `(Vᵢ, Vⱼ)` is not `ε`-regular. -/
noncomputable def irregularWeight (ε : ℝ) (P : Finpartition (univ : Finset V)) : ℝ :=
  ∑ q ∈ P.parts ×ˢ P.parts with ¬ Regular G ε q.1 q.2, (#q.1 : ℝ) * #q.2

/-- The energy of a division. -/
noncomputable def energy (P : Finpartition (univ : Finset V)) : ℝ :=
  ∑ i ∈ P.parts, ∑ j ∈ P.parts, (#i : ℝ) * #j / (Fintype.card V : ℝ) ^ 2 * dens G i j ^ 2

/-- The random variable `Z`: the density of the pair of parts in which `x` and `y` lie. -/
noncomputable def Z (Q : Finpartition (univ : Finset V)) (x y : V) : ℝ :=
  dens G (Q.part x) (Q.part y)

/-- The variance of `Z` on `X × Y` about `d(X, Y)`, which is its mean by `mean_Z`. -/
noncomputable def variance (Q : Finpartition (univ : Finset V)) (X Y : Finset V) : ℝ :=
  (∑ x ∈ X, ∑ y ∈ Y, (Z G Q x y - dens G X Y) ^ 2) / ((#X : ℝ) * #Y)

/-- `X` is a union of parts of `Q`. -/
def IsUnion (Q : Finpartition (univ : Finset V)) (X : Finset V) : Prop :=
  ∀ B ∈ Q.parts, ∀ x ∈ B, x ∈ X → B ⊆ X

end Definitions

section Densities

variable {V : Type u} (G : SimpleGraph V)

open Classical in
/-- The number of the adjacent pairs as a sum. -/
lemma mul_dens (X Y : Finset V) :
    (#X : ℝ) * #Y * dens G X Y = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then (1 : ℝ) else 0 := by
  have h : (#{q ∈ X ×ˢ Y | G.Adj q.1 q.2} : ℝ) =
      ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then (1 : ℝ) else 0 := by
    rw [← sum_product', card_filter]
    push_cast
    rfl
  rw [← h, dens]
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  have hx : (#X : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
  have hy : (#Y : ℝ) ≠ 0 := by exact_mod_cast hY.card_pos.ne'
  field_simp

lemma dens_nonneg (X Y : Finset V) : 0 ≤ dens G X Y := by
  unfold dens; positivity

lemma dens_le_one (X Y : Finset V) : dens G X Y ≤ 1 := by
  classical
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast (card_filter_le _ _).trans (card_product X Y).le

lemma dens_comm (X Y : Finset V) : dens G X Y = dens G Y X := by
  classical
  unfold dens
  rw [mul_comm (#X : ℝ)]
  congr 2
  refine card_bij' (fun q _ => q.swap) (fun q _ => q.swap) ?_ ?_ ?_ ?_ <;>
    simp +contextual [G.adj_comm]

end Densities

section StepOne

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  {P Q : Finpartition (univ : Finset V)}

/-- A sum over a union of parts is a sum over the parts. -/
lemma sum_union {X : Finset V} (hX : IsUnion Q X) (g : V → ℝ) :
    ∑ x ∈ X, g x = ∑ B ∈ Q.parts with B ⊆ X, ∑ x ∈ B, g x := by
  have h : X = ({B ∈ Q.parts | B ⊆ X} : Finset (Finset V)).biUnion id := by
    ext x
    simp only [mem_biUnion, mem_filter, id]
    refine ⟨fun hx => ?_, fun ⟨B, hB, hx⟩ => hB.2 hx⟩
    obtain ⟨B, hB, hxB⟩ := Q.exists_mem (mem_univ x)
    exact ⟨B, ⟨hB, hX B hB x hxB hx⟩, hxB⟩
  conv_lhs => rw [h]
  exact sum_biUnion fun B hB C hC hne =>
    Q.disjoint (mem_filter.mp hB).1 (mem_filter.mp hC).1 hne

/-- A sum over all pairs of vertices is a sum over all pairs of parts. -/
lemma sum_split (P : Finpartition (univ : Finset V)) (g : V → V → ℝ) :
    ∑ x, ∑ y, g x y = ∑ i ∈ P.parts, ∑ j ∈ P.parts, ∑ x ∈ i, ∑ y ∈ j, g x y := by
  have hu : IsUnion P univ := fun _ _ _ _ _ => subset_univ _
  rw [sum_union hu]
  simp only [subset_univ, filter_true]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [sum_union hu (g _)]
  simp only [subset_univ, filter_true]
  exact sum_comm

/-- The sum of a function of `Z` over `B × C` for two parts `B`, `C`. -/
lemma sum_parts (f : ℝ → ℝ) {B C : Finset V} (hB : B ∈ Q.parts) (hC : C ∈ Q.parts) :
    ∑ x ∈ B, ∑ y ∈ C, f (Z G Q x y) = (#B : ℝ) * #C * f (dens G B C) := by
  have : ∀ x ∈ B, ∀ y ∈ C, f (Z G Q x y) = f (dens G B C) := fun x hx y hy => by
    rw [Z, Q.part_eq_of_mem hB hx, Q.part_eq_of_mem hC hy]
  rw [sum_congr rfl fun x hx => sum_congr rfl (this x hx)]
  simp [mul_assoc]

/-- The sum of a function of `Z` over a product of two unions of parts. -/
lemma sum_Z (f : ℝ → ℝ) {X Y : Finset V} (hX : IsUnion Q X) (hY : IsUnion Q Y) :
    ∑ x ∈ X, ∑ y ∈ Y, f (Z G Q x y) =
      ∑ B ∈ Q.parts with B ⊆ X, ∑ C ∈ Q.parts with C ⊆ Y, (#B : ℝ) * #C * f (dens G B C) := by
  rw [sum_union hX]
  refine sum_congr rfl fun B hB => ?_
  simp_rw [sum_union hY]
  rw [sum_comm]
  exact sum_congr rfl fun C hC => sum_parts G f (mem_filter.mp hB).1 (mem_filter.mp hC).1

/-- The mean of `Z` over `X × Y` is `d(X, Y)` if `X` and `Y` are unions of parts. -/
lemma mean_Z {X Y : Finset V} (hX : IsUnion Q X) (hY : IsUnion Q Y) :
    ∑ x ∈ X, ∑ y ∈ Y, Z G Q x y = (#X : ℝ) * #Y * dens G X Y := by
  classical
  have h := sum_Z G id hX hY
  simp only [id] at h
  rw [h, mul_dens, sum_union hX]
  refine sum_congr rfl fun B _ => ?_
  simp_rw [sum_union hY]
  rw [sum_comm]
  exact sum_congr rfl fun C _ => mul_dens G B C

/-- The energy is the mean of `Z²` over all pairs of vertices. -/
lemma mul_energy [Nonempty V] (Q : Finpartition (univ : Finset V)) :
    (Fintype.card V : ℝ) ^ 2 * energy G Q = ∑ x, ∑ y, Z G Q x y ^ 2 := by
  have hu : IsUnion Q univ := fun _ _ _ _ _ => subset_univ _
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_Z G (· ^ 2) hu hu, energy, mul_sum]
  simp only [subset_univ, filter_true]
  refine sum_congr rfl fun B _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun C _ => ?_
  field_simp

lemma energy_nonneg (Q : Finpartition (univ : Finset V)) : 0 ≤ energy G Q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

lemma energy_le_one [Nonempty V] (Q : Finpartition (univ : Finset V)) : energy G Q ≤ 1 := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ (pow_pos hn 2)
  rw [mul_energy]
  calc ∑ x, ∑ y, Z G Q x y ^ 2 ≤ ∑ _x : V, ∑ _y : V, (1 : ℝ) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ =>
          pow_le_one₀ (dens_nonneg G _ _) (dens_le_one G _ _)
    _ = _ := by simp [sq]

/-- Each part of `P` is a union of parts of a finer division. -/
lemma isUnion_of_le (h : Q ≤ P) {X : Finset V} (hX : X ∈ P.parts) : IsUnion Q X := by
  intro B hB x hxB hxX
  obtain ⟨C, hC, hBC⟩ := h hB
  rwa [P.eq_of_mem_parts hX hC hxX (hBC hxB)]

lemma variance_nonneg (X Y : Finset V) : 0 ≤ variance G Q X Y :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

lemma mul_variance (X Y : Finset V) :
    (#X : ℝ) * #Y * variance G Q X Y = ∑ x ∈ X, ∑ y ∈ Y, (Z G Q x y - dens G X Y) ^ 2 := by
  unfold variance
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  have hx : (#X : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
  have hy : (#Y : ℝ) ≠ 0 := by exact_mod_cast hY.card_pos.ne'
  field_simp

/-- The variance is the mean of the square minus the square of the mean. -/
lemma mul_variance_eq {X Y : Finset V} (hX : IsUnion Q X) (hY : IsUnion Q Y) :
    (#X : ℝ) * #Y * variance G Q X Y =
      ∑ x ∈ X, ∑ y ∈ Y, Z G Q x y ^ 2 - (#X : ℝ) * #Y * dens G X Y ^ 2 := by
  have h : ∀ x y, (Z G Q x y - dens G X Y) ^ 2 =
      Z G Q x y ^ 2 - 2 * dens G X Y * Z G Q x y + dens G X Y ^ 2 := fun x y => by ring
  simp_rw [mul_variance, h, sum_add_distrib, sum_sub_distrib, ← mul_sum, mean_Z G hX hY]
  simp only [sum_const, nsmul_eq_mul]
  ring

/-- Step 1: the energy grows by the weighted sum of the variances if the division gets finer. -/
lemma step_one [Nonempty V] (h : Q ≤ P) :
    energy G Q - energy G P = ∑ i ∈ P.parts, ∑ j ∈ P.parts,
      (#i : ℝ) * #j / (Fintype.card V : ℝ) ^ 2 * variance G Q i j := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hQ : energy G Q = (∑ x, ∑ y, Z G Q x y ^ 2) / (Fintype.card V : ℝ) ^ 2 := by
    rw [← mul_energy]; field_simp
  rw [hQ, sum_split P, energy, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have := mul_variance_eq G (isUnion_of_le h hi) (isUnion_of_le h hj)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, this]
  ring

end StepOne

section StepTwo

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  {P Q : Finpartition (univ : Finset V)}

/-- Step 2, the variance: a large difference of densities on `X × Y ⊆ U × W` gives a large
variance on `U × W`. -/
lemma variance_of_irregular {ε : ℝ} (hε : 0 < ε) {U W X Y : Finset V} (hU : U.Nonempty)
    (hW : W.Nonempty) (hX : X ⊆ U) (hY : Y ⊆ W) (hXQ : IsUnion Q X) (hYQ : IsUnion Q Y)
    (cX : ε * #U ≤ #X) (cY : ε * #W ≤ #Y) (hd : ε < |dens G X Y - dens G U W|) :
    ε ^ 4 < variance G Q U W := by
  have u0 : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  have w0 : (0 : ℝ) < #W := by exact_mod_cast hW.card_pos
  have x0 : (0 : ℝ) < #X := (mul_pos hε u0).trans_le cX
  have y0 : (0 : ℝ) < #Y := (mul_pos hε w0).trans_le cY
  set d := dens G U W
  have hmean : ∑ q ∈ X ×ˢ Y, (Z G Q q.1 q.2 - d) = (#X : ℝ) * #Y * (dens G X Y - d) := by
    rw [sum_product]
    simp_rw [sum_sub_distrib]
    rw [mean_Z G hXQ hYQ]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := X ×ˢ Y) (f := fun q => Z G Q q.1 q.2 - d)
  rw [hmean, card_product, Nat.cast_mul] at hcs
  have hxy : (#X : ℝ) * #Y * (dens G X Y - d) ^ 2 ≤
      ∑ q ∈ X ×ˢ Y, (Z G Q q.1 q.2 - d) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (mul_pos x0 y0)
    calc _ = ((#X : ℝ) * #Y * (dens G X Y - d)) ^ 2 := by ring
      _ ≤ _ := hcs
  have hle : ∑ q ∈ X ×ˢ Y, (Z G Q q.1 q.2 - d) ^ 2 ≤ (#U : ℝ) * #W * variance G Q U W := by
    rw [mul_variance, ← sum_product']
    exact sum_le_sum_of_subset_of_nonneg (product_subset_product hX hY)
      fun _ _ _ => sq_nonneg _
  have hsq : ε ^ 2 < (dens G X Y - d) ^ 2 := by
    rw [← sq_abs (dens G X Y - d)]
    exact pow_lt_pow_left₀ hd hε.le two_ne_zero
  have hprod : ε ^ 2 * ((#U : ℝ) * #W) ≤ #X * #Y := by
    calc _ = (ε * #U) * (ε * #W) := by ring
      _ ≤ _ := mul_le_mul cX cY (by positivity) x0.le
  refine lt_of_mul_lt_mul_left ?_ (mul_pos u0 w0).le
  calc (#U : ℝ) * #W * ε ^ 4 = ε ^ 2 * (#U * #W) * ε ^ 2 := by ring
    _ ≤ #X * #Y * ε ^ 2 := by gcongr
    _ < #X * #Y * (dens G X Y - d) ^ 2 := mul_lt_mul_of_pos_left hsq (mul_pos x0 y0)
    _ ≤ _ := hxy.trans hle

/-- Step 2, the construction: if each part `Vᵢ` is cut by the sets `X i j` and `Y j i`, then a
division with `k` parts becomes a finer one with at most `k 4ᵏ` parts, for which all these sets are
unions of parts. -/
lemma exists_refinement (P : Finpartition (univ : Finset V)) (X Y : Finset V → Finset V → Finset V)
    (hX : ∀ i j, X i j ⊆ i) (hY : ∀ i j, Y i j ⊆ j) :
    ∃ Q ≤ P, #Q.parts ≤ #P.parts * 4 ^ #P.parts ∧
      ∀ i ∈ P.parts, ∀ j ∈ P.parts, IsUnion Q (X i j) ∧ IsUnion Q (Y i j) := by
  let cuts : Finset V → Finset (Finset V) := fun i =>
    P.parts.image (fun j => X i j) ∪ P.parts.image (fun j => Y j i)
  have hcut : ∀ i, ∀ t ∈ cuts i, t ⊆ i := by
    intro i t ht
    rcases mem_union.mp ht with h | h <;> obtain ⟨j, _, rfl⟩ := mem_image.mp h
    exacts [hX i j, hY j i]
  have hcard : ∀ i, #(cuts i) ≤ 2 * #P.parts := fun i => by
    have := card_union_le (P.parts.image (fun j => X i j)) (P.parts.image (fun j => Y j i))
    have h1 := card_image_le (s := P.parts) (f := fun j => X i j)
    have h2 := card_image_le (s := P.parts) (f := fun j => Y j i)
    change #(_ ∪ _) ≤ _
    omega
  let Q := P.bind fun i _ => Finpartition.atomise i (cuts i)
  have hmem : ∀ B ∈ Q.parts, ∃ i ∈ P.parts, B ∈ (Finpartition.atomise i (cuts i)).parts :=
    fun B hB => by
      obtain ⟨i, hi, h⟩ := Finpartition.mem_bind.mp hB
      exact ⟨i, hi, h⟩
  have hunion : ∀ i ∈ P.parts, ∀ t ∈ cuts i, IsUnion Q t := by
    intro i hi t ht B hB x hxB hxt
    obtain ⟨i', hi', hB'⟩ := hmem B hB
    have hx : x ∈ i' := (Finpartition.atomise i' (cuts i')).le hB' hxB
    obtain rfl := P.eq_of_mem_parts hi hi' (hcut i t ht hxt) hx
    obtain ⟨_, R, _, rfl⟩ := Finpartition.mem_atomise.mp hB'
    intro y hy
    simp only [mem_filter] at hy hxB
    exact (hy.2 t ht).mp ((hxB.2 t ht).mpr hxt)
  refine ⟨Q, fun B hB => ?_, ?_, fun i hi j hj => ⟨?_, ?_⟩⟩
  · obtain ⟨i, hi, h⟩ := hmem B hB
    exact ⟨i, hi, (Finpartition.atomise i (cuts i)).le h⟩
  · rw [Finpartition.card_bind]
    calc _ ≤ ∑ _i ∈ P.parts.attach, 4 ^ #P.parts := sum_le_sum fun i _ => by
          calc _ ≤ 2 ^ #(cuts i) := Finpartition.card_atomise_le
            _ ≤ 2 ^ (2 * #P.parts) := Nat.pow_le_pow_right (by norm_num) (hcard i)
            _ = 4 ^ #P.parts := by rw [pow_mul]; norm_num
      _ = _ := by simp
  · exact hunion i hi _ (mem_union_left _ (mem_image_of_mem _ hj))
  · exact hunion j hj _ (mem_union_right _ (mem_image_of_mem (fun i => Y i j) hi))

/-- Step 2: if the irregular pairs of a division with `k` parts have a weight above `ε n²`, there
is a finer division with at most `k 4ᵏ` parts whose energy is larger by more than `ε⁵`. -/
lemma step_two [Nonempty V] {ε : ℝ} (hε : 0 < ε) (P : Finpartition (univ : Finset V))
    (h : ε * (Fintype.card V : ℝ) ^ 2 < irregularWeight G ε P) :
    ∃ Q ≤ P, #Q.parts ≤ #P.parts * 4 ^ #P.parts ∧ energy G P + ε ^ 5 < energy G Q := by
  classical
  have hw : ∀ i j : Finset V, ∃ X Y : Finset V, X ⊆ i ∧ Y ⊆ j ∧ (¬ Regular G ε i j →
      ε * #i ≤ #X ∧ ε * #j ≤ #Y ∧ ε < |dens G X Y - dens G i j|) := by
    intro i j
    by_cases hr : Regular G ε i j
    · exact ⟨∅, ∅, empty_subset _, empty_subset _, fun h => absurd hr h⟩
    · simp only [Regular, not_forall, not_le] at hr
      obtain ⟨X, hX, Y, hY, cX, cY, hd⟩ := hr
      exact ⟨X, Y, hX, hY, fun _ => ⟨cX, cY, hd⟩⟩
  choose X Y hX hY hirr using hw
  obtain ⟨Q, hQP, hcard, hun⟩ := exists_refinement P X Y hX hY
  refine ⟨Q, hQP, hcard, ?_⟩
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 := step_one G hQP
  have h2 : irregularWeight G ε P * ε ^ 4 / (Fintype.card V : ℝ) ^ 2 ≤
      energy G Q - energy G P := by
    rw [h1, irregularWeight, ← sum_product', sum_mul, sum_div, sum_filter]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hi, hj⟩ := mem_product.mp hq
    by_cases hr : ¬ Regular G ε q.1 q.2
    · rw [ite_eq_left hr]
      obtain ⟨cX, cY, hd⟩ := hirr _ _ hr
      have := variance_of_irregular G hε (P.nonempty_of_mem_parts hi) (P.nonempty_of_mem_parts hj)
        (hX _ _) (hY _ _) (hun _ hi _ hj).1 (hun _ hi _ hj).2 cX cY hd
      calc _ = (#q.1 : ℝ) * #q.2 / (Fintype.card V : ℝ) ^ 2 * ε ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this.le (by positivity)
    · rw [ite_eq_right hr]
      exact mul_nonneg (by positivity) (variance_nonneg G _ _)
  have h3 : ε ^ 5 < irregularWeight G ε P * ε ^ 4 / (Fintype.card V : ℝ) ^ 2 := by
    rw [lt_div_iff₀ (pow_pos hn 2)]
    calc ε ^ 5 * (Fintype.card V : ℝ) ^ 2 = ε * (Fintype.card V : ℝ) ^ 2 * ε ^ 4 := by ring
      _ < _ := mul_lt_mul_of_pos_right h (pow_pos hε 4)
  linarith

end StepTwo

/-- The number obtained from `1` by applying `k ↦ k 4ᵏ` at most `ε⁻⁵` times. -/
noncomputable def bound (ε : ℝ) : ℕ := (fun k => k * 4 ^ k)^[⌊(ε ^ 5)⁻¹⌋₊] 1

lemma iterate_mono : Monotone fun t : ℕ => (fun k => k * 4 ^ k)^[t] 1 :=
  monotone_nat_of_le_succ fun t => by
    rw [Function.iterate_succ_apply']
    exact Nat.le_mul_of_pos_right _ (by positivity)

/-- Step 3 with an explicit bound: the process stops after at most `ε⁻⁵` steps. -/
theorem step_three {ε : ℝ} (hε : 0 < ε) {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : ∃ P : Finpartition (univ : Finset V),
      #P.parts ≤ bound ε ∧ irregularWeight G ε P ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  by_contra! hcon
  have he : 0 < ε ^ 5 := pow_pos hε 5
  have key : ∀ t : ℕ, t ≤ ⌊(ε ^ 5)⁻¹⌋₊ + 1 → ∃ P : Finpartition (univ : Finset V),
      (t ≤ ⌊(ε ^ 5)⁻¹⌋₊ → #P.parts ≤ (fun k => k * 4 ^ k)^[t] 1) ∧ t * ε ^ 5 ≤ energy G P := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Finpartition.indiscrete univ_nonempty.ne_empty, fun _ => by simp, ?_⟩
      simpa using energy_nonneg G _
    | succ t ih =>
      intro ht
      obtain ⟨P, hP, hE⟩ := ih (by omega)
      have hP := hP (by omega)
      obtain ⟨Q, _, hQ, hEQ⟩ := step_two G hε P
        (hcon P (hP.trans (iterate_mono (by omega : t ≤ ⌊(ε ^ 5)⁻¹⌋₊))))
      refine ⟨Q, fun _ => ?_, by push_cast; linarith⟩
      rw [Function.iterate_succ_apply']
      exact hQ.trans (Nat.mul_le_mul hP (Nat.pow_le_pow_right (by norm_num) hP))
  obtain ⟨P, _, hE⟩ := key _ le_rfl
  have h1 := energy_le_one G P
  have h2 := Nat.lt_floor_add_one (ε ^ 5)⁻¹
  have h3 : 1 < (⌊(ε ^ 5)⁻¹⌋₊ + 1 : ℝ) * ε ^ 5 := by
    rwa [inv_eq_one_div, div_lt_iff₀ he, ← inv_eq_one_div] at h2
  push_cast at hE
  linarith

/-- Certifies `comb.extremal.regularity.proof`: Szemerédi's regularity lemma. The number `M`
depends only on `ε`. A `Finpartition` of the set of all vertices is a division into nonempty
disjoint parts. -/
theorem regularity (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V), ∃ P : Finpartition (univ : Finset V),
      #P.parts ≤ M ∧ irregularWeight G ε P ≤ ε * (Fintype.card V : ℝ) ^ 2 :=
  ⟨bound ε, fun _ _ _ _ G => step_three hε G⟩

end Arche.Lessons.Extremal.Regularity
