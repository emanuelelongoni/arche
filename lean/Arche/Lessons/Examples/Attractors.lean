import Arche.Lessons.Dynamics.Hutchinson
import Arche.Lessons.Fractals.Triangle

open Set Filter Topology Metric
open Arche.Lessons.Dynamics.Hutchinson (word headWord Fixed attractor)
open Arche.Lessons.Fractals.Triangle (Plane full middle half mem_full mem_open mem_middle coord_sum
  coord_half half_dist)
namespace Arche.Lessons.Examples.Attractors
noncomputable section

/-- A nonempty compact set that solves the equation is the attractor, and its points are the values
of the addresses. -/
lemma recognise {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {k : ℕ} (hk : 0 < k)
    {f : Fin k → X → X} {q : ℝ} (hq : q < 1) (lip : ∀ i x y, dist (f i x) (f i y) ≤ q * dist x y)
    {K : Set X} (hK : Fixed f K) {p : (ℕ → Fin k) → X}
    (hp : ∀ a, ∃ x, Tendsto (fun n => word f a n x) atTop (𝓝 (p a))) :
    (∀ L, Fixed f L → L = K) ∧ (∀ a x, Tendsto (fun n => word f a n x) atTop (𝓝 (p a))) ∧
      range p = K := by
  obtain ⟨K', _, uni, π, _, ran, conv⟩ := attractor hk f q hq lip
  have e : π = p := funext fun a => by
    obtain ⟨x, hx⟩ := hp a
    exact tendsto_nhds_unique (conv a x) hx
  subst e
  exact ⟨fun L hL => (uni L hL).trans (uni K hK).symm, conv, ran.trans (uni K hK).symm⟩

/-! ### Two maps on the line -/

/-- The maps `x ↦ (x + dᵢ)/b` with digits `dᵢ` in base `b`. -/
def line {b : ℕ} (d : Fin 2 → Fin b) (i : Fin 2) (x : ℝ) : ℝ := (x + (d i : ℕ)) / b

/-- After `n` maps the point is the sum of the first `n` digits and `x / bⁿ`. -/
lemma word_line {b : ℕ} (d : Fin 2 → Fin b) (a : ℕ → Fin 2) (n : ℕ) (x : ℝ) :
    word (line d) a n x =
      ∑ j ∈ Finset.range n, Real.ofDigitsTerm (fun j => d (a j)) j + x * ((b : ℝ)^n)⁻¹ := by
  induction n generalizing x with
  | zero => simp [word]
  | succ n ih =>
    change word (line d) a n (line d (a n) x) = _
    rw [ih, Finset.sum_range_succ, Real.ofDigitsTerm, line, pow_succ, mul_inv]
    ring

lemma address_line {b : ℕ} (d : Fin 2 → Fin b) (a : ℕ → Fin 2) :
    Tendsto (fun n => word (line d) a n 0) atTop (𝓝 (Real.ofDigits fun j => d (a j))) := by
  simp only [word_line, zero_mul, add_zero]
  exact Real.summable_ofDigitsTerm.hasSum.tendsto_sum_nat

lemma line_lip {b : ℕ} (d : Fin 2 → Fin b) (i : Fin 2) (x y : ℝ) :
    dist (line d i x) (line d i y) ≤ (b : ℝ)⁻¹ * dist x y := by
  rw [Real.dist_eq, Real.dist_eq, line, line, ← sub_div, add_sub_add_right_eq_sub, abs_div,
    Nat.abs_cast, div_eq_inv_mul]

/-- `x/3` and `(x+2)/3`. -/
def cantorMap (i : Fin 2) (x : ℝ) : ℝ := if i = 0 then x/3 else (x+2)/3
/-- `x/2` and `(x+1)/2`. -/
def halfMap (i : Fin 2) (x : ℝ) : ℝ := if i = 0 then x/2 else (x+1)/2

def ternary (i : Fin 2) : Fin 3 := if i = 0 then 0 else 2

lemma cantorMap_eq : cantorMap = line ternary := by
  funext i x; fin_cases i <;> simp [cantorMap, line, ternary]

lemma halfMap_eq : halfMap = line (id : Fin 2 → Fin 2) := by
  funext i x; fin_cases i <;> simp [halfMap, line]

lemma cantor_fixed : Fixed cantorMap cantorSet := by
  refine ⟨⟨0, zero_mem_cantorSet⟩, isCompact_cantorSet, ?_⟩
  conv_lhs => rw [cantorSet_eq_union_halves]
  ext x
  simp [Fin.exists_fin_two, cantorMap, add_comm]

/-- `[0,1] = [0,1/2] ∪ [1/2,1]`. -/
lemma interval_fixed : Fixed halfMap (Icc 0 1) := by
  refine ⟨⟨0, by simp⟩, isCompact_Icc, ?_⟩
  have h0 : halfMap 0 '' Icc 0 1 = Icc 0 (1/2) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simp only [halfMap, ite_true]; constructor <;> linarith [hy.1, hy.2]
    · intro hx; exact ⟨2*x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp [halfMap]⟩
  have h1 : halfMap 1 '' Icc 0 1 = Icc (1/2) 1 := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [halfMap, one_ne_zero, ite_false]; constructor <;> linarith [hy.1, hy.2]
    · intro hx; exact ⟨2*x-1, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp [halfMap]⟩
  have : ⋃ i, halfMap i '' Icc 0 1 = halfMap 0 '' Icc 0 1 ∪ halfMap 1 '' Icc 0 1 := by
    ext x; simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
  rw [this, h0, h1, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]

/-- `0.0111… = 0.1000… = 1/2` in base 2. -/
lemma two_addresses : ∃ a b : ℕ → Fin 2, a ≠ b ∧
    Real.ofDigits a = 1/2 ∧ Real.ofDigits b = 1/2 := by
  have value (i : Fin 2) (c : Fin 2) (y : ℝ) (fix : halfMap c y = y) (e : halfMap i y = 1/2) :
      Real.ofDigits (fun n => Nat.casesOn n i fun _ => c : ℕ → Fin 2) = 1/2 := by
    obtain ⟨-, conv, -⟩ := recognise (by norm_num) (f := halfMap) (q := ((2:ℕ):ℝ)⁻¹) (by norm_num)
      (by rw [halfMap_eq]; exact line_lip _) interval_fixed
      (fun a => ⟨0, by rw [halfMap_eq]; exact address_line id a⟩)
    refine tendsto_nhds_unique ((conv _ y).comp (tendsto_add_atTop_nat 1))
      (tendsto_const_nhds.congr fun n => ?_)
    have stay (n : ℕ) : word halfMap (fun _ => c) n y = y := by
      induction n with
      | zero => rfl
      | succ n ih => change word halfMap (fun _ => c) n (halfMap c y) = y; rw [fix, ih]
    simp only [Function.comp_apply, headWord]
    exact ((congrArg (halfMap i) (stay n)).trans e).symm
  refine ⟨_, _, ?_, value 0 1 1 (by norm_num [halfMap]) (by norm_num [halfMap]),
    value 1 0 0 (by norm_num [halfMap]) (by norm_num [halfMap])⟩
  intro h
  have := congrFun h 0
  simp at this

/-! ### The triangle -/

section triangle
variable (b : AffineBasis (Fin 3) ℝ Plane)

lemma half_full (i : Fin 3) : MapsTo (half b i) (full b) (full b) := fun x hx =>
  (mem_full b).mpr fun j => by
    have := (mem_full b).mp hx j
    rw [coord_half]; split_ifs <;> linarith

lemma half_open (i : Fin 3) : MapsTo (half b i) (interior (full b)) (interior (full b)) :=
  fun x hx => (mem_open b).mpr fun j => by
    have := (mem_open b).mp hx j
    rw [coord_half]; split_ifs <;> linarith

/-- The attractor lies in the triangle, which the three maps send to itself. -/
lemma inside {K : Set Plane} {p : (ℕ → Fin 3) → Plane} (ran : range p = K)
    (conv : ∀ a x, Tendsto (fun n => word (half b) a n x) atTop (𝓝 (p a))) : K ⊆ full b := by
  have cl : IsClosed (full b) := ((finite_range b).isCompact_convexHull (𝕜 := ℝ)).isClosed
  rw [← ran]
  rintro _ ⟨a, rfl⟩
  have stay (n : ℕ) (x : Plane) (hx : x ∈ full b) : word (half b) a n x ∈ full b := by
    induction n generalizing x with
    | zero => exact hx
    | succ n ih => exact ih _ (half_full b _ hx)
  exact cl.mem_of_tendsto (conv a (b 0))
    (.of_forall fun n => stay n _ (subset_convexHull ℝ _ ⟨0, rfl⟩))

/-- In the part with the number `j` the `j`-th coordinate is at least `1/2`. In the open middle
triangle all coordinates are smaller. -/
lemma misses_middle {K : Set Plane} (fix : K = ⋃ i, half b i '' K) (sub : K ⊆ full b) :
    Disjoint K (middle b) := by
  rw [Set.disjoint_left]
  intro x hx hm
  rw [fix] at hx
  obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hx
  have := (mem_middle b).mp hm j
  rw [coord_half, ite_eq_left rfl] at this
  linarith [(mem_full b).mp (sub hz) j]

/-- The holes in the parts. A point of the open triangle in the part `i` lies in no other part. -/
lemma misses_all {K : Set Plane} (fix : K = ⋃ i, half b i '' K) (sub : K ⊆ full b)
    (a : ℕ → Fin 3) (n : ℕ) : Disjoint K (word (half b) a n '' middle b) := by
  have small {x : Plane} (hx : x ∈ middle b) : x ∈ interior (full b) := by
    refine (mem_open b).mpr fun j => ?_
    have h := (mem_middle b).mp hx
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have s := coord_sum b x
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  rw [Set.disjoint_left]
  rintro _ hK ⟨x, hx, rfl⟩
  suffices word (half b) a n x ∈ interior (full b) ∧ word (half b) a n x ∉ K from this.2 hK
  clear hK
  induction n generalizing a with
  | zero => exact ⟨small hx, fun h => Set.disjoint_left.mp (misses_middle b fix sub) h hx⟩
  | succ n ih =>
    obtain ⟨io, no⟩ := ih fun m => a (m+1)
    rw [headWord]
    refine ⟨half_open b _ io, fun h => ?_⟩
    rw [fix] at h
    obtain ⟨j, z, hz, e⟩ := mem_iUnion.mp h
    rcases eq_or_ne (a 0) j with rfl | ne
    · have d := half_dist b (a 0) z (word (half b) (fun m => a (m+1)) n x)
      rw [e, dist_self] at d
      have : z = word (half b) (fun m => a (m+1)) n x := dist_eq_zero.mp (by linarith)
      exact no (this ▸ hz)
    · have c := congrArg (b.coord (a 0)) e
      rw [coord_half, coord_half, ite_eq_right ne, ite_eq_left rfl] at c
      have p := (mem_open b).mp io (a 0)
      have q := (mem_full b).mp (sub hz)
      have q0 := q 0; have q1 := q 1; have q2 := q 2
      have s := coord_sum b z
      have : b.coord (a 0) z ≤ 1 := by
        generalize a 0 = i
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
      linarith

end triangle

/-- The statement for Sierpiński's triangle with the corners `P i`. -/
lemma triangle (P : Fin 3 → Plane) (hP : AffineIndependent ℝ P) :
    ∃ K, Fixed (fun i x => (1/2 : ℝ) • (x + P i)) K ∧
      (∀ L, Fixed (fun i x => (1/2 : ℝ) • (x + P i)) L → L = K) ∧
      K ⊆ convexHull ℝ (range P) ∧
      Disjoint K (interior (convexHull ℝ (range fun j => midpoint ℝ (P (j+1)) (P (j+2))))) ∧
      (∀ (a : ℕ → Fin 3) (n : ℕ), Disjoint K (word (fun i x => (1/2 : ℝ) • (x + P i)) a n ''
        interior (convexHull ℝ (range fun j => midpoint ℝ (P (j+1)) (P (j+2)))))) ∧
      ∀ i x y, dist ((1/2 : ℝ) • (x + P i)) ((1/2 : ℝ) • (y + P i)) = 1/2 * dist x y := by
  let b : AffineBasis (Fin 3) ℝ Plane := ⟨P, hP, by
    rw [hP.affineSpan_eq_top_iff_card_eq_finrank_add_one]; simp⟩
  have e : (fun i x => (1/2 : ℝ) • (x + P i)) = half b := by
    funext i x
    rw [half, AffineMap.lineMap_apply_module, show b i = P i from rfl]
    module
  have d (i x y) : dist ((1/2 : ℝ) • (x + P i)) ((1/2 : ℝ) • (y + P i)) = 1/2 * dist x y := by
    rw [dist_smul₀, dist_add_right]; norm_num
  obtain ⟨K, fix, uni, p, _, ran, conv⟩ := attractor (by norm_num : 0 < 3)
    (fun i x => (1/2 : ℝ) • (x + P i)) (1/2) (by norm_num) fun i x y => (d i x y).le
  rw [e] at conv
  have fix' := fix.2.2
  rw [e] at fix'
  have sub := inside b ran conv
  refine ⟨K, fix, uni, sub, misses_middle b fix' sub, fun a n => ?_, d⟩
  rw [e]
  exact misses_all b fix' sub a n

/-- top.dynamics.eg-attractors. The Cantor set, the interval and Sierpiński's triangle. An address is
a sequence with values in `Fin 2`, so `a j` here is `a_{j+1} - 1` in the text. -/
theorem attractors :
    -- the Cantor set
    (Fixed cantorMap cantorSet ∧ (∀ L, Fixed cantorMap L → L = cantorSet) ∧
      (∀ (a : ℕ → Fin 2) (x : ℝ), Tendsto (fun n => word cantorMap a n x) atTop
        (𝓝 (∑' j, 2 * ((a j : ℕ) : ℝ) / 3^(j+1)))) ∧
      (∀ a : ℕ → Fin 2, ∑' j, 2 * ((a j : ℕ) : ℝ) / 3^(j+1) =
        Real.ofDigits fun j => (if a j = 0 then 0 else 2 : Fin 3)) ∧
      range (fun a : ℕ → Fin 2 => ∑' j, 2 * ((a j : ℕ) : ℝ) / 3^(j+1)) = cantorSet) ∧
    -- the interval
    (Fixed halfMap (Icc 0 1) ∧ (∀ L, Fixed halfMap L → L = Icc 0 1) ∧
      (∀ (a : ℕ → Fin 2) (x : ℝ), Tendsto (fun n => word halfMap a n x) atTop
        (𝓝 (∑' j, ((a j : ℕ) : ℝ) / 2^(j+1)))) ∧
      range (fun a : ℕ → Fin 2 => ∑' j, ((a j : ℕ) : ℝ) / 2^(j+1)) = Icc 0 1 ∧
      ∃ a b : ℕ → Fin 2, a ≠ b ∧ ∑' j, ((a j : ℕ) : ℝ) / 2^(j+1) = 1/2 ∧
        ∑' j, ((b j : ℕ) : ℝ) / 2^(j+1) = 1/2) ∧
    -- the triangle
    (∀ P : Fin 3 → Plane, AffineIndependent ℝ P →
      ∃ K, Fixed (fun i x => (1/2 : ℝ) • (x + P i)) K ∧
        (∀ L, Fixed (fun i x => (1/2 : ℝ) • (x + P i)) L → L = K) ∧
        K ⊆ convexHull ℝ (range P) ∧
        Disjoint K (interior (convexHull ℝ (range fun j => midpoint ℝ (P (j+1)) (P (j+2))))) ∧
        (∀ (a : ℕ → Fin 3) (n : ℕ), Disjoint K (word (fun i x => (1/2 : ℝ) • (x + P i)) a n ''
          interior (convexHull ℝ (range fun j => midpoint ℝ (P (j+1)) (P (j+2)))))) ∧
        ∀ i x y, dist ((1/2 : ℝ) • (x + P i)) ((1/2 : ℝ) • (y + P i)) = 1/2 * dist x y) := by
  have t3 (a : ℕ → Fin 2) : ∑' j, 2 * ((a j : ℕ) : ℝ) / 3^(j+1) =
      Real.ofDigits fun j => ternary (a j) := by
    refine tsum_congr fun j => ?_
    have : ((ternary (a j) : ℕ) : ℝ) = 2 * ((a j : ℕ) : ℝ) := by
      generalize a j = i; fin_cases i <;> simp [ternary]
    rw [Real.ofDigitsTerm, this, div_eq_mul_inv]; norm_num
  have t2 (a : ℕ → Fin 2) : ∑' j, ((a j : ℕ) : ℝ) / 2^(j+1) = Real.ofDigits a :=
    tsum_congr fun j => by rw [Real.ofDigitsTerm, div_eq_mul_inv]; norm_num
  obtain ⟨u3, c3, r3⟩ := recognise (by norm_num) (f := cantorMap) (q := ((3:ℕ):ℝ)⁻¹) (by norm_num)
    (by rw [cantorMap_eq]; exact line_lip _) cantor_fixed
    (fun a => ⟨0, by rw [cantorMap_eq]; exact address_line ternary a⟩)
  obtain ⟨u2, c2, r2⟩ := recognise (by norm_num) (f := halfMap) (q := ((2:ℕ):ℝ)⁻¹) (by norm_num)
    (by rw [halfMap_eq]; exact line_lip _) interval_fixed
    (fun a => ⟨0, by rw [halfMap_eq]; exact address_line id a⟩)
  simp only [t3, t2]
  exact ⟨⟨cantor_fixed, u3, c3, fun a => rfl, r3⟩, ⟨interval_fixed, u2, c2, r2, two_addresses⟩,
    triangle⟩

end
end Arche.Lessons.Examples.Attractors
