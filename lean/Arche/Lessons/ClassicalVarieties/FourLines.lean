import Arche.Lessons.ClassicalVarieties.Secant
import Arche.Lessons.ClassicalVarieties.ThreeLines

/-!
# The lines that meet four given lines

Vectors of `K⁶` have the coordinates `p₁₂, p₁₃, p₁₄, p₂₃, p₂₄, p₃₄` in this order.
-/

namespace Arche.Lessons.ClassicalVarieties.FourLines

open Module Shared Quadric ThreeLines Secant

variable {K : Type*} [Field K]

abbrev Six (K : Type*) := Fin 6 → K

/-- The 2 by 2 minors of the rows `x` and `y`. -/
def wedge (x y : Fin 4 → K) : Six K :=
  ![x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0, x 0 * y 3 - x 3 * y 0,
    x 1 * y 2 - x 2 * y 1, x 1 * y 3 - x 3 * y 1, x 2 * y 3 - x 3 * y 2]

/-- `p` consists of the Plücker coordinates of `L`, computed from some basis of `L`. -/
def IsPlucker (p : Six K) (L : Submodule K (Fin 4 → K)) : Prop :=
  ∃ x y, LinearIndependent K ![x, y] ∧ L = Submodule.span K {x, y} ∧ p = wedge x y

/-- The symmetric bilinear form `⟨p,p'⟩`. -/
def pair (p p' : Six K) : K :=
  p 0 * p' 5 - p 1 * p' 4 + p 2 * p' 3 + p 3 * p' 2 - p 4 * p' 1 + p 5 * p' 0

/-- The matrix with the entries `⟨pᵢ,pⱼ⟩`. -/
def gram (p : Fin 4 → Six K) : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j => pair (p i) (p j)

/-! ### The Plücker coordinates of the lines in space -/

/-- The antisymmetric matrix of `p`. -/
def anti (p : Six K) : Fin 4 → Fin 4 → K :=
  ![![0, p 0, p 1, p 2], ![-p 0, 0, p 3, p 4], ![-p 1, -p 3, 0, p 5], ![-p 2, -p 4, -p 5, 0]]

lemma anti_wedge (x y : Fin 4 → K) (i j : Fin 4) : anti (wedge x y) i j = x i * y j - x j * y i := by
  fin_cases i <;> fin_cases j <;> simp [anti, wedge]

lemma anti_injective {p q : Six K} (h : anti p = anti q) : p = q := by
  ext i
  fin_cases i
  exacts [congrFun (congrFun h 0) 1, congrFun (congrFun h 0) 2, congrFun (congrFun h 0) 3,
    congrFun (congrFun h 1) 2, congrFun (congrFun h 1) 3, congrFun (congrFun h 2) 3]

lemma anti_ne_zero {p : Six K} (h : p ≠ 0) : ∃ i j, anti p i j ≠ 0 := by
  by_contra! z
  refine h (anti_injective (funext fun i => funext fun j => ?_))
  rw [z]; fin_cases i <;> fin_cases j <;> simp [anti]

lemma anti_smul (c : K) (p : Six K) (i j : Fin 4) : anti (c • p) i j = c * anti p i j := by
  fin_cases i <;> fin_cases j <;> simp [anti]

/-- The quadratic Plücker relation, for all indices. -/
lemma relation [CharZero K] {p : Six K} (h : pair p p = 0) (i j k l : Fin 4) :
    anti p i j * anti p k l - anti p i k * anti p j l + anti p i l * anti p j k = 0 := by
  have two : (2 : K) ≠ 0 := two_ne_zero
  have r : p 0 * p 5 - p 1 * p 4 + p 2 * p 3 = 0 := by
    unfold pair at h; linear_combination h / 2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [anti] <;>
    first | ring1 | linear_combination r | linear_combination -r

lemma independent_of_wedge {x y : Fin 4 → K} (h : wedge x y ≠ 0) : LinearIndependent K ![x, y] := by
  obtain ⟨i, j, n⟩ := anti_ne_zero h
  rw [anti_wedge] at n
  rw [LinearIndependent.pair_iff]
  intro a b e
  have ei : a * x i + b * y i = 0 := congrFun e i
  have ej : a * x j + b * y j = 0 := congrFun e j
  constructor <;> apply (mul_eq_zero.mp _).resolve_right n
  · linear_combination y j * ei - y i * ej
  · linear_combination x i * ej - x j * ei

lemma wedge_ne_zero {x y : Fin 4 → K} (h : LinearIndependent K ![x, y]) : wedge x y ≠ 0 := by
  intro z
  have m (i j) : x i * y j - x j * y i = 0 := by
    rw [← anti_wedge, z]; fin_cases i <;> fin_cases j <;> simp [anti]
  have nx : x ≠ 0 := h.ne_zero 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nx
  refine (LinearIndependent.pair_iff' nx).mp h (y i / x i) ?_
  ext j
  change y i / x i * x j = y j
  change x i ≠ 0 at hi
  field_simp
  linear_combination -m i j

lemma IsPlucker.isLine {p : Six K} {L : Submodule K (Fin 4 → K)} (h : IsPlucker p L) :
    IsLine L := by
  obtain ⟨x, y, i, rfl, -⟩ := h
  exact span_isLine i

lemma IsPlucker.ne_zero {p : Six K} {L : Submodule K (Fin 4 → K)} (h : IsPlucker p L) :
    p ≠ 0 := by
  obtain ⟨x, y, i, -, rfl⟩ := h
  exact wedge_ne_zero i

lemma exists_plucker {L : Submodule K (Fin 4 → K)} (h : IsLine L) : ∃ p, IsPlucker p L := by
  obtain ⟨x, y, i, e⟩ := two_points h
  exact ⟨_, x, y, i, e, rfl⟩

/-- `⟨p,p⟩ = 0` for the Plücker coordinates of a line. -/
lemma IsPlucker.isotropic {p : Six K} {L : Submodule K (Fin 4 → K)} (h : IsPlucker p L) :
    pair p p = 0 := by
  obtain ⟨x, y, -, -, rfl⟩ := h
  simp [pair, wedge]; ring

/-- The line is given by linear equations whose coefficients are the coordinates `p`. -/
lemma IsPlucker.mem {p : Six K} {L : Submodule K (Fin 4 → K)} (h : IsPlucker p L)
    (z : Fin 4 → K) : z ∈ L ↔
      ∀ i j k, z i * anti p j k - z j * anti p i k + z k * anti p i j = 0 := by
  have np := h.ne_zero
  obtain ⟨x, y, -, rfl, rfl⟩ := h
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩ i j k
    simp only [anti_wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · intro e
    obtain ⟨i, j, n⟩ := anti_ne_zero np
    refine ⟨(z i * y j - z j * y i) / anti (wedge x y) i j,
      (z j * x i - z i * x j) / anti (wedge x y) i j, ?_⟩
    ext k
    have := e i j k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    rw [anti_wedge] at this ⊢
    rw [anti_wedge, anti_wedge] at this
    linear_combination -this

/-- Two bases of one plane give proportional Plücker coordinates. -/
lemma IsPlucker.proportional {p p' : Six K} {L : Submodule K (Fin 4 → K)} (h : IsPlucker p L)
    (h' : IsPlucker p' L) : ∃ c : K, c ≠ 0 ∧ p' = c • p := by
  have np' := h'.ne_zero
  obtain ⟨x, y, -, rfl, rfl⟩ := h
  obtain ⟨x', y', -, e, rfl⟩ := h'
  have mx : x' ∈ Submodule.span K {x, y} := e ▸ Submodule.subset_span (by simp)
  have my : y' ∈ Submodule.span K {x, y} := e ▸ Submodule.subset_span (by simp)
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp mx
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp my
  have k : wedge (a • x + b • y) (c • x + d • y) = (a * d - b * c) • wedge x y := by
    ext i; fin_cases i <;> simp [wedge] <;> ring
  exact ⟨_, fun z => np' (by rw [k, z, zero_smul]), k⟩

/-- Proportional coordinates belong to one line only. -/
lemma IsPlucker.unique {p : Six K} {c : K} {L L' : Submodule K (Fin 4 → K)} (hc : c ≠ 0)
    (h : IsPlucker p L) (h' : IsPlucker (c • p) L') : L = L' := by
  ext z
  rw [h.mem, h'.mem]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun k => ?_
  simp only [anti_smul]
  rw [← mul_eq_zero_iff_left hc
    (b := z i * anti p j k - z j * anti p i k + z k * anti p i j)]
  ring_nf

lemma IsPlucker.smul {p : Six K} {c : K} {L : Submodule K (Fin 4 → K)} (hc : c ≠ 0)
    (h : IsPlucker p L) : IsPlucker (c • p) L := by
  obtain ⟨x, y, i, rfl, rfl⟩ := h
  have e : c • wedge x y = wedge (c • x) y := by
    ext i; fin_cases i <;> simp [wedge] <;> ring
  have n : wedge (c • x) y ≠ 0 := e ▸ smul_ne_zero hc (wedge_ne_zero i)
  have j := independent_of_wedge n
  refine ⟨c • x, y, j, (line_eq (span_isLine j) (span_isLine i) (Submodule.span_le.mpr ?_)).symm, e⟩
  rintro _ (rfl | rfl)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)

/-- Every vector that is not 0 and satisfies the quadratic relation belongs to a line. -/
theorem line_of_isotropic [CharZero K] {p : Six K} (np : p ≠ 0) (h : pair p p = 0) :
    ∃ L, IsPlucker p L := by
  obtain ⟨i, j, n⟩ := anti_ne_zero np
  let x : Fin 4 → K := fun k => -anti p j k / anti p i j
  let y : Fin 4 → K := fun k => anti p i k
  have e : p = wedge x y := by
    refine anti_injective (funext fun k => funext fun l => ?_)
    rw [anti_wedge]
    simp only [x, y]
    field_simp
    linear_combination relation h i j k l
  exact ⟨_, x, y, independent_of_wedge (e ▸ np), rfl, e⟩

/-! ### Two lines meet exactly if `⟨p,p'⟩ = 0` -/

/-- `⟨p,p'⟩` is the determinant of the four vectors. -/
lemma pair_wedge (x y x' y' : Fin 4 → K) :
    pair (wedge x y) (wedge x' y') = Matrix.det (Matrix.of ![x, y, x', y']) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, pair, wedge, Fin.succAbove]
  ring

theorem meets_iff_pair {p p' : Six K} {L L' : Submodule K (Fin 4 → K)} (h : IsPlucker p L)
    (h' : IsPlucker p' L') : Meets L L' ↔ pair p p' = 0 := by
  obtain ⟨x, y, i, rfl, rfl⟩ := h
  obtain ⟨x', y', i', rfl, rfl⟩ := h'
  have comb (g : Fin 4 → K) : Matrix.vecMul g (Matrix.of ![x, y, x', y']) =
      (g 0 • x + g 1 • y) + (g 2 • x' + g 3 • y') := by
    ext k
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]; ring
  rw [pair_wedge, ← Matrix.exists_vecMul_eq_zero_iff, meets_iff]
  constructor
  · rintro ⟨z, nz, m, m'⟩
    obtain ⟨a, b, e⟩ := Submodule.mem_span_pair.mp m
    obtain ⟨c, d, e'⟩ := Submodule.mem_span_pair.mp m'
    refine ⟨![a, b, -c, -d], fun s => nz ?_, ?_⟩
    · rw [← e, show a = 0 from congrFun s 0, show b = 0 from congrFun s 1]; simp
    · rw [comb]
      simp only [Matrix.cons_val, neg_smul]
      rw [e, ← neg_add, e', add_neg_cancel]
  · rintro ⟨g, ng, e⟩
    rw [comb] at e
    refine ⟨g 0 • x + g 1 • y, fun z => ng ?_, Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩,
      Submodule.mem_span_pair.mpr ⟨-g 2, -g 3, ?_⟩⟩
    · rw [z, zero_add] at e
      obtain ⟨a, b⟩ := LinearIndependent.pair_iff.mp i _ _ z
      obtain ⟨c, d⟩ := LinearIndependent.pair_iff.mp i' _ _ e
      ext k; fin_cases k <;> assumption
    · rw [eq_neg_of_add_eq_zero_left e, neg_smul, neg_smul, ← neg_add]

/-! ### Step 1: translation -/

/-- `⟨p,p'⟩` as a bilinear form. -/
def beta (K : Type*) [Field K] : LinearMap.BilinForm K (Six K) :=
  LinearMap.mk₂ K pair (by intros; simp [pair]; ring) (by intros; simp [pair]; ring)
    (by intros; simp [pair]; ring) (by intros; simp [pair]; ring)

lemma beta_apply (p q : Six K) : beta K p q = pair p q := rfl

lemma pair_comm (p q : Six K) : pair p q = pair q p := by unfold pair; ring

lemma beta_zero {q : Six K} (h : ∀ p, beta K p q = 0) : q = 0 := by
  ext i
  fin_cases i
  · simpa [beta_apply, pair] using h (Pi.single 5 1)
  · simpa [beta_apply, pair] using h (Pi.single 4 1)
  · simpa [beta_apply, pair] using h (Pi.single 3 1)
  · simpa [beta_apply, pair] using h (Pi.single 2 1)
  · simpa [beta_apply, pair] using h (Pi.single 1 1)
  · simpa [beta_apply, pair] using h (Pi.single 0 1)

/-- The form is not degenerate. -/
lemma beta_nondegenerate : (beta K).Nondegenerate :=
  ⟨fun p h => beta_zero fun q => (pair_comm q p).trans (h q), fun _ h => beta_zero h⟩

/-- The span `W` of the four coordinate vectors. -/
def spanW (p : Fin 4 → Six K) : Submodule K (Six K) := Submodule.span K (Set.range p)

/-- The space `U` of the vectors orthogonal to all `pᵢ`. -/
def orthU (p : Fin 4 → Six K) : Submodule K (Six K) := (beta K).orthogonal (spanW p)

lemma mem_orthU {p : Fin 4 → Six K} {v : Six K} : v ∈ orthU p ↔ ∀ i, pair v (p i) = 0 := by
  constructor
  · exact fun h i => (pair_comm _ _).trans (h (p i) (Submodule.subset_span ⟨i, rfl⟩))
  · intro h w hw
    change beta K w v = 0
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨i, rfl⟩ := hw; exact (pair_comm _ _).trans (h i)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]

lemma finrank_orthU (p : Fin 4 → Six K) : finrank K (orthU p) = 6 - finrank K (spanW p) := by
  rw [orthU, LinearMap.BilinForm.finrank_orthogonal beta_nondegenerate]; simp

variable {L : Fin 4 → Submodule K (Fin 4 → K)} {p : Fin 4 → Six K}

/-- Step 1: the lines that meet all `Lᵢ` are the lines of the isotropic vectors in `U`. -/
theorem mem_common (h : ∀ i, IsPlucker (p i) (L i)) {M : Submodule K (Fin 4 → K)} {v : Six K}
    (hv : IsPlucker v M) : M ∈ common L ↔ v ∈ orthU p := by
  rw [mem_orthU]
  exact ⟨fun m i => (meets_iff_pair hv (h i)).mp (m.2 i),
    fun m => ⟨hv.isLine, fun i => (meets_iff_pair hv (h i)).mpr (m i)⟩⟩

lemma isotropic_mem [CharZero K] (h : ∀ i, IsPlucker (p i) (L i)) {v : Six K} (hv : v ∈ orthU p)
    (nv : v ≠ 0) (z : pair v v = 0) : ∃ M ∈ common L, IsPlucker v M := by
  obtain ⟨M, hM⟩ := line_of_isotropic nv z
  exact ⟨M, (mem_common h hM).mpr hv, hM⟩

/-! ### Step 2: the determinant is not zero -/

lemma pair_sum (c : Fin 4 → K) (i : Fin 4) :
    pair (∑ j, c j • p j) (p i) = Matrix.mulVec (gram p) c i := by
  rw [← beta_apply, map_sum, LinearMap.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, beta_apply, gram, Matrix.of_apply, smul_eq_mul, mul_comm,
    pair_comm]

/-- If `Σ cᵢpᵢ` lies in `U`, then `Gc = 0`. -/
lemma mulVec_zero {c : Fin 4 → K} : ∑ j, c j • p j ∈ orthU p ↔ Matrix.mulVec (gram p) c = 0 := by
  rw [mem_orthU]
  constructor
  · exact fun h => funext fun i => (pair_sum c i).symm.trans (h i)
  · exact fun h i => (pair_sum c i).trans (congrFun h i)

lemma mem_spanW {v : Six K} : v ∈ spanW p ↔ ∃ c : Fin 4 → K, ∑ i, c i • p i = v :=
  Submodule.mem_span_range_iff_exists_fun K

lemma finrank_spanW (i : LinearIndependent K p) : finrank K (spanW p) = 4 := by
  rw [spanW, finrank_span_eq_card i, Fintype.card_fin]

theorem part_a [IsAlgClosed K] [CharZero K] (h : ∀ i, IsPlucker (p i) (L i))
    (d : (gram p).det ≠ 0) : (common L).encard = 2 := by
  have only {c : Fin 4 → K} (m : ∑ j, c j • p j ∈ orthU p) : c = 0 := by
    by_contra n
    exact d (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, n, mulVec_zero.mp m⟩)
  have ind : LinearIndependent K p := by
    rw [Fintype.linearIndependent_iff]
    intro c e
    exact congrFun (only (by rw [e]; exact zero_mem _))
  have inf : spanW p ⊓ orthU p = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨m, u⟩
    obtain ⟨c, rfl⟩ := mem_spanW.mp m
    rw [only u]; simp
  have dimU : finrank K (orthU p) = 2 := by rw [finrank_orthU, finrank_spanW ind]
  have top : spanW p ⊔ orthU p = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_sup_add_finrank_inf_eq (spanW p) (orthU p)
    rw [inf, finrank_bot, finrank_spanW ind, dimU] at this
    simpa using this
  -- the form is not degenerate on `U`
  have nondeg {v : Six K} (hv : v ∈ orthU p) (z : ∀ u ∈ orthU p, pair u v = 0) : v = 0 := by
    apply beta_zero
    intro w
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (top ▸ Submodule.mem_top : w ∈ _ ⊔ _)
    have e : beta K a v = 0 := hv a ha
    rw [map_add, LinearMap.add_apply, e, beta_apply, z b hb, add_zero]
  -- a basis of `U` in which the form is `c₁u² + c₂v²`
  obtain ⟨a', off', sum'⟩ := Forms.Diagonal.orthogonal (two_ne_zero : (2 : K) ≠ 0)
    ((beta K).restrict (orthU p)) (fun x y => pair_comm _ _)
  let a := a'.reindex (finCongr dimU)
  have off (i j) (ne : i ≠ j) : pair (a i : Six K) (a j) = 0 := by
    have := off' _ _ ((finCongr dimU).symm.injective.ne ne)
    change ((beta K).restrict (orthU p)) (a i) (a j) = 0
    simpa only [a, Basis.reindex_apply] using this
  let c (i : Fin 2) : K := pair (a i : Six K) (a i)
  have val (s t : K) : pair (s • (a 0 : Six K) + t • (a 1 : Six K))
      (s • (a 0 : Six K) + t • (a 1 : Six K)) = c 0 * s ^ 2 + c 1 * t ^ 2 := by
    have e := off 0 1 (by decide)
    have e' := off 1 0 (by decide)
    simp only [← beta_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, c] at e e' ⊢
    linear_combination s * t * e + s * t * e'
  have rep (v : Six K) (hv : v ∈ orthU p) : ∃ s t : K, v = s • (a 0 : Six K) + t • (a 1 : Six K) := by
    have := congrArg Subtype.val (a.sum_repr ⟨v, hv⟩)
    rw [Fin.sum_univ_two] at this
    exact ⟨_, _, this.symm⟩
  have coef {s t : K} (e : s • (a 0 : Six K) + t • (a 1 : Six K) = 0) : s = 0 ∧ t = 0 := by
    have := Fintype.linearIndependent_iff.mp a.linearIndependent ![s, t]
      (by rw [Fin.sum_univ_two]; exact Subtype.ext e)
    exact ⟨this 0, this 1⟩
  have nc (i) : c i ≠ 0 := by
    intro z
    apply a.ne_zero i
    refine Subtype.ext (nondeg (a i).2 fun u hu => ?_)
    obtain ⟨s, t, rfl⟩ := rep u hu
    rw [← beta_apply, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, beta_apply, beta_apply]
    fin_cases i
    · change s • c 0 + t • pair (a 1 : Six K) (a 0) = 0
      rw [show c 0 = 0 from z, off 1 0 (by decide)]; simp
    · change s • pair (a 0 : Six K) (a 1) + t • c 1 = 0
      rw [show c 1 = 0 from z, off 0 1 (by decide)]; simp
  -- the zeros are `u / v = ± r`
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-(c 1) / c 0) (n := 2) (by norm_num)
  have hr' : c 0 * r ^ 2 = -c 1 := by rw [hr]; field_simp [nc 0]
  have nr : r ≠ 0 := by
    rintro rfl
    apply nc 1
    linear_combination hr'
  let z (s : K) : Six K := s • (a 0 : Six K) + (1 : K) • (a 1 : Six K)
  have mz (s) : z s ∈ orthU p :=
    add_mem (Submodule.smul_mem _ _ (a 0).2) (Submodule.smul_mem _ _ (a 1).2)
  have nz (s) : z s ≠ 0 := fun e => one_ne_zero (coef e).2
  obtain ⟨M₁, h₁, P₁⟩ := isotropic_mem h (mz r) (nz r) (by rw [val]; linear_combination hr')
  obtain ⟨M₂, h₂, P₂⟩ := isotropic_mem h (mz (-r)) (nz (-r)) (by rw [val]; linear_combination hr')
  have ne : M₁ ≠ M₂ := by
    rintro rfl
    obtain ⟨k, -, e⟩ := P₁.proportional P₂
    obtain ⟨e0, e1⟩ := coef (s := -r - k * r) (t := 1 - k) (by
      rw [← sub_eq_zero] at e; rw [← e]; simp only [z]; module)
    have : (2 : K) * r = 0 := by linear_combination -e0 + r * e1
    simp [nr] at this
  have set : common L = {M₁, M₂} := by
    ext M
    constructor
    · intro m
      obtain ⟨v, hv⟩ := exists_plucker m.1
      obtain ⟨s, t, e⟩ := rep v ((mem_common h hv).mp m)
      have q := hv.isotropic
      rw [e, val] at q
      have nt : t ≠ 0 := by
        rintro rfl
        have : s = 0 := by simpa [nc 0] using q
        exact hv.ne_zero (by rw [e, this]; simp)
      have f : (s - r * t) * (s + r * t) = 0 := by
        apply mul_left_cancel₀ (nc 0)
        linear_combination q - t ^ 2 * hr'
      rcases mul_eq_zero.mp f with f | f
      · left
        refine (P₁.unique nt ?_).symm
        rwa [show t • z r = v by rw [e, sub_eq_zero.mp f]; simp only [z]; module]
      · right
        refine (P₂.unique nt ?_).symm
        rwa [show t • z (-r) = v by rw [e, eq_neg_of_add_eq_zero_left f]; simp only [z]; module]
    · rintro (rfl | rfl) <;> assumption
  rw [set, Set.encard_pair ne]

/-! ### Step 3: the determinant is zero -/

/-- In every plane there is an isotropic vector that is not 0. -/
lemma plane_isotropic [IsAlgClosed K] [CharZero K] {E : Submodule K (Six K)}
    (h : 2 ≤ finrank K E) : ∃ v ∈ E, v ≠ 0 ∧ pair v v = 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h
  let x : Six K := f 0
  let y : Six K := f 1
  have coef {s t : K} (e : s • x + t • y = 0) : s = 0 ∧ t = 0 := by
    have := Fintype.linearIndependent_iff.mp hf ![s, t]
      (by rw [Fin.sum_univ_two]; exact Subtype.ext e)
    exact ⟨this 0, this 1⟩
  have pt (s t : K) : s • x + t • y ∈ E :=
    add_mem (E.smul_mem _ (f 0).2) (E.smul_mem _ (f 1).2)
  by_cases hx : pair x x = 0
  · exact ⟨x, (f 0).2, fun z => one_ne_zero (coef (s := 1) (t := 0) (by rw [z]; simp)).1, hx⟩
  · obtain ⟨r, hr⟩ := exists_quadratic_eq_zero (a := pair x x) (b := 2 * pair x y)
      (c := pair y y) hx (by
        obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
          (discrim (pair x x) (2 * pair x y) (pair y y)) (n := 2) (by norm_num)
        exact ⟨s, by rw [← hs, sq]⟩)
    refine ⟨r • x + (1 : K) • y, pt _ _, fun z => one_ne_zero (coef z).2, ?_⟩
    simp only [← beta_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] at hr ⊢
    have c : beta K y x = beta K x y := pair_comm _ _
    linear_combination hr + r * c

/-- The first case: the `pᵢ` are dependent, `dim U ≥ 3`. -/
theorem part_b_dependent [IsAlgClosed K] [CharZero K] (h : ∀ i, IsPlucker (p i) (L i))
    (dep : ¬ LinearIndependent K p) : (common L).Infinite := by
  have dimU : 3 ≤ finrank K (orthU p) := by
    have le := finrank_range_le_card (R := K) p
    have ne : finrank K (spanW p) ≠ 4 := fun e => dep
      (linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Fintype.card_fin]; exact e.symm))
    have le' : finrank K (spanW p) ≤ 4 := by
      rw [Fintype.card_fin] at le; exact le
    rw [finrank_orthU]; omega
  intro fin
  have : Finite (common L) := fin
  -- the finitely many points, and a plane in `U` that contains none of them
  choose v hv using fun M : common L => exists_plucker M.2.1
  have mv (M : common L) : v M ∈ orthU p := (mem_common h (hv M)).mp M.2
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := K)
    (fun M : common L => (⟨v M, mv M⟩ : orthU p))
    (fun M e => (hv M).ne_zero (congrArg Subtype.val e))
  let E : Submodule K (Six K) := (LinearMap.ker f).map (orthU p).subtype
  have dimE : 2 ≤ finrank K E := by
    have r := f.finrank_range_add_finrank_ker
    have s := (LinearMap.range f).finrank_le
    rw [finrank_self] at s
    rw [show finrank K E = finrank K (LinearMap.ker f) from
      Submodule.finrank_map_subtype_eq _ _]
    omega
  obtain ⟨w, hw, nw, z⟩ := plane_isotropic dimE
  obtain ⟨⟨w, uw⟩, kw, rfl⟩ := hw
  obtain ⟨M, m, hM⟩ := isotropic_mem h uw nw z
  obtain ⟨c, -, e⟩ := hM.proportional (hv ⟨M, m⟩)
  apply hf ⟨M, m⟩
  have : (⟨v ⟨M, m⟩, mv ⟨M, m⟩⟩ : orthU p) = c • ⟨w, uw⟩ := Subtype.ext e
  rw [this, map_smul, show f ⟨w, uw⟩ = 0 from kw, smul_zero]

/-- The second case: the `pᵢ` are independent and `Gc = 0` with `c ≠ 0`. -/
theorem part_b_independent [IsAlgClosed K] [CharZero K] (h : ∀ i, IsPlucker (p i) (L i))
    (ind : LinearIndependent K p) (d : (gram p).det = 0) :
    (common L).encard = 1 ∨ (common L).Infinite := by
  have dimU : finrank K (orthU p) = 2 := by rw [finrank_orthU, finrank_spanW ind]
  obtain ⟨c, nc, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
  let w := ∑ i, c i • p i
  have uw : w ∈ orthU p := mulVec_zero.mpr hc
  have nw : w ≠ 0 := fun e => nc (funext (Fintype.linearIndependent_iff.mp ind c e))
  have ow (u : Six K) (hu : u ∈ orthU p) : pair w u = 0 := hu w (mem_spanW.mpr ⟨c, rfl⟩)
  -- complete `w` to a basis
  obtain ⟨w', uw', n⟩ : ∃ w' ∈ orthU p, w' ∉ Submodule.span K {w} := by
    by_contra! le
    have := Submodule.finrank_mono (show orthU p ≤ Submodule.span K {w} from le)
    rw [finrank_span_singleton nw, dimU] at this
    omega
  have ind' : LinearIndependent K ![w, w'] := by
    rw [LinearIndependent.pair_iff' nw]
    exact fun a e => n (Submodule.mem_span_singleton.mpr ⟨a, e⟩)
  have rep (v : Six K) (hv : v ∈ orthU p) : ∃ r s : K, r • w + s • w' = v := by
    have e : Submodule.span K (Set.range ![w, w']) = orthU p := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
      · rw [finrank_span_eq_card ind', dimU, Fintype.card_fin]
    rw [← e, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Submodule.mem_span_pair] at hv
    exact hv
  have val (r s : K) : pair (r • w + s • w') (r • w + s • w') = s ^ 2 * pair w' w' := by
    have a := ow w uw
    have b := ow w' uw'
    have b' := (pair_comm w' w).trans b
    simp only [← beta_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] at a b b' ⊢
    linear_combination r ^ 2 * a + r * s * b + r * s * b'
  by_cases z : pair w' w' = 0
  · right
    -- all vectors are isotropic
    have m (t : K) : t • w + (1 : K) • w' ∈ orthU p :=
      add_mem (Submodule.smul_mem _ _ uw) (Submodule.smul_mem _ _ uw')
    have nz (t : K) : t • w + (1 : K) • w' ≠ 0 := fun e =>
      one_ne_zero (LinearIndependent.pair_iff.mp ind' _ _ e).2
    choose M hM PM using fun t : K => isotropic_mem h (m t) (nz t) (by rw [val, z, mul_zero])
    refine Set.infinite_of_injective_forall_mem (f := M) ?_ hM
    intro s t e
    obtain ⟨k, -, ek⟩ := (PM s).proportional (e ▸ PM t)
    obtain ⟨e0, e1⟩ := LinearIndependent.pair_iff.mp ind' (t - k * s) (1 - k) (by
      rw [← sub_eq_zero] at ek; rw [← ek]; module)
    linear_combination -e0 + s * e1
  · left
    obtain ⟨M, hM, PM⟩ := isotropic_mem h uw nw (ow w uw)
    rw [Set.encard_eq_one]
    refine ⟨M, Set.eq_singleton_iff_unique_mem.mpr ⟨hM, fun N hN => ?_⟩⟩
    obtain ⟨v, hv⟩ := exists_plucker hN.1
    obtain ⟨r, s, rfl⟩ := rep v ((mem_common h hv).mp hN)
    have q := hv.isotropic
    rw [val] at q
    have s0 : s = 0 := by simpa [z] using q
    subst s0
    rw [zero_smul, add_zero] at hv
    have nr : r ≠ 0 := by rintro rfl; exact hv.ne_zero (zero_smul _ _)
    exact (PM.unique nr hv).symm

theorem part_b [IsAlgClosed K] [CharZero K] (h : ∀ i, IsPlucker (p i) (L i))
    (d : (gram p).det = 0) : (common L).encard = 1 ∨ (common L).Infinite := by
  by_cases ind : LinearIndependent K p
  · exact part_b_independent h ind d
  · exact .inr (part_b_dependent h ind)

/-! ### Step 4: the formula and the example -/

/-- The permutations without fixed points give `a² + b² + c² - 2ab - 2bc - 2ca`. -/
theorem det_formula (h : ∀ i, IsPlucker (p i) (L i)) :
    let G := gram p
    let a := G 0 1 * G 2 3
    let b := G 0 2 * G 1 3
    let c := G 0 3 * G 1 2
    G.det = a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * b * c - 2 * c * a := by
  intro G a b c
  have diag (i) : G i i = 0 := (h i).isotropic
  have symm (i j) : G i j = G j i := pair_comm _ _
  have expand : G.det = Matrix.det !![0, G 0 1, G 0 2, G 0 3; G 0 1, 0, G 1 2, G 1 3;
      G 0 2, G 1 2, 0, G 2 3; G 0 3, G 1 3, G 2 3, 0] := by
    congr 1
    ext i j
    fin_cases i <;> fin_cases j
    exacts [diag 0, rfl, rfl, rfl, symm 1 0, diag 1, rfl, rfl, symm 2 0, symm 2 1, diag 2, rfl,
      symm 3 0, symm 3 1, symm 3 2, diag 3]
  rw [expand]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, a, b, c]
  ring

/-- `(r,s) ↦ (r, s, 2s, 2r)`. -/
def exampleMap : (Fin 2 → K) →ₗ[K] (Fin 4 → K) where
  toFun w := ![w 0, w 1, 2 * w 1, 2 * w 0]
  map_add' v w := by ext j; fin_cases j <;> simp <;> ring
  map_smul' c v := by ext j; fin_cases j <;> simp <;> ring

/-- The lines `{(v,0)}`, `{(0,v)}`, `{(v,v)}` and `{(r,s,2s,2r)}`. -/
def exampleLines : Fin 4 → Submodule K (Fin 4 → K) :=
  ![R ![1, 0], R ![0, 1], R ![1, 1], LinearMap.range exampleMap]

/-- Their Plücker coordinates. -/
def exampleCoordinates : Fin 4 → Six K :=
  ![![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 1, -1, 0, 1], ![1, 2, 0, 0, -2, -4]]

lemma plucker_range (f : (Fin 2 → K) →ₗ[K] (Fin 4 → K)) {q : Six K} (nq : q ≠ 0)
    (e : q = wedge (f ![1, 0]) (f ![0, 1])) : IsPlucker q (LinearMap.range f) := by
  refine ⟨_, _, independent_of_wedge (e ▸ nq), ?_, e⟩
  ext x
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w 0, w 1, ?_⟩
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i; fin_cases i <;> simp
  · rintro ⟨a, b, rfl⟩
    exact add_mem (Submodule.smul_mem _ _ ⟨_, rfl⟩) (Submodule.smul_mem _ _ ⟨_, rfl⟩)

theorem example_plucker (i : Fin 4) :
    IsPlucker (exampleCoordinates (K := K) i) (exampleLines i) := by
  fin_cases i
  · refine plucker_range (rowMap ![1, 0]) (fun h => one_ne_zero (congrFun h 0)) ?_
    ext j; fin_cases j <;> simp [wedge, rowMap, pt, exampleCoordinates]
  · refine plucker_range (rowMap ![0, 1]) (fun h => one_ne_zero (congrFun h 5)) ?_
    ext j; fin_cases j <;> simp [wedge, rowMap, pt, exampleCoordinates]
  · refine plucker_range (rowMap ![1, 1]) (fun h => one_ne_zero (congrFun h 0)) ?_
    ext j; fin_cases j <;> simp [wedge, rowMap, pt, exampleCoordinates]
  · refine plucker_range exampleMap (fun h => one_ne_zero (congrFun h 0)) ?_
    ext j; fin_cases j <;> simp [wedge, exampleMap, exampleCoordinates]; norm_num

theorem example_det : (gram (exampleCoordinates (K := K))).det = 16 := by
  rw [det_formula example_plucker]
  simp [gram, pair, exampleCoordinates]
  norm_num

/-- `geo.classical-varieties.four-lines.proof`. The Plücker coordinates of a line are defined
from any basis; they exist, are unique up to a factor, and every `p ≠ 0` with `⟨p,p⟩ = 0`
belongs to exactly one line. Two lines meet if and only if `⟨p,p'⟩ = 0`. For any four lines:
(a) `det G ≠ 0` gives exactly two transversals, (b) `det G = 0` gives one or infinitely many,
and the formula for `det G` holds. In the example `det G = 16`, so two lines meet all four. -/
theorem four_lines [IsAlgClosed K] [CharZero K] :
    -- the Plücker coordinates
    ((∀ L : Submodule K (Fin 4 → K), IsLine L → ∃ p, IsPlucker p L) ∧
      (∀ (p : Six K) (L : Submodule K (Fin 4 → K)), IsPlucker p L → IsLine L ∧ p ≠ 0 ∧
        pair p p = 0 ∧ ∀ p', IsPlucker p' L ↔ ∃ c : K, c ≠ 0 ∧ p' = c • p) ∧
      ∀ p : Six K, p ≠ 0 → pair p p = 0 → ∃! L, IsPlucker p L) ∧
    -- two lines
    (∀ (p p' : Six K) (L L' : Submodule K (Fin 4 → K)), IsPlucker p L → IsPlucker p' L' →
      (Meets L L' ↔ pair p p' = 0)) ∧
    -- four lines
    (∀ (p : Fin 4 → Six K) (L : Fin 4 → Submodule K (Fin 4 → K)), (∀ i, IsPlucker (p i) (L i)) →
      ((gram p).det ≠ 0 → (common L).encard = 2) ∧
      ((gram p).det = 0 → (common L).encard = 1 ∨ (common L).Infinite) ∧
      let G := gram p
      let a := G 0 1 * G 2 3
      let b := G 0 2 * G 1 3
      let c := G 0 3 * G 1 2
      G.det = a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * b * c - 2 * c * a) ∧
    -- the example
    (∀ i, IsPlucker (exampleCoordinates (K := K) i) (exampleLines i)) ∧
    (gram (exampleCoordinates (K := K))).det = 16 ∧
    (common (exampleLines (K := K))).encard = 2 := by
  refine ⟨⟨fun L => exists_plucker, fun p L h => ⟨h.isLine, h.ne_zero, h.isotropic, fun p' =>
      ⟨h.proportional, ?_⟩⟩, fun p np z => ?_⟩, fun p p' L L' => meets_iff_pair,
    fun p L h => ⟨part_a h, part_b h, det_formula h⟩, example_plucker, example_det,
    part_a example_plucker (by rw [example_det]; norm_num)⟩
  · rintro ⟨c, hc, rfl⟩; exact h.smul hc
  · obtain ⟨L, h⟩ := line_of_isotropic np z
    refine ⟨L, h, fun M hM => ?_⟩
    exact (h.unique one_ne_zero (by rwa [one_smul])).symm

end Arche.Lessons.ClassicalVarieties.FourLines
