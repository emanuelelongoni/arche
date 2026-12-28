import Mathlib

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Pole

open Finset Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι]

def τ : ℝ := 1 / √2

private lemma tauSq : τ ^ 2 = 1/2 := by
  rw [τ, div_pow, sq_sqrt (by norm_num)]
  norm_num

private lemma tauBounds : 2/3 ≤ τ ∧ τ ≤ 1 := by
  have pos : 0 < τ := by unfold τ; positivity
  constructor <;> nlinarith [tauSq]

/-- Step 1. A dependence would have coefficients of both signs. The projections
orthogonal to p have strictly negative mutual inner products. Thus the positive
and negative parts of the projected dependence cannot cancel. -/
theorem few [FiniteDimensional ℝ E] (p : E) (y : ι → E) (hp : ‖p‖ = 1)
    (_hy : ∀ i, ‖y i‖ = 1) (sep : ∀ i j, i ≠ j → ⟪y i,y j⟫ ≤ 1/2)
    (dim : Module.finrank ℝ E ≤ 3) (strict : ∀ i, 1 / √2 < ⟪p,y i⟫) :
    Fintype.card ι ≤ 3 := by
  classical
  let a (i : ι) := ⟪p,y i⟫
  let z (i : ι) := y i - a i • p
  have high (i : ι) : τ < a i := strict i
  have pos (i : ι) : 0 < a i := by linarith [high i, tauBounds.1]
  have angle (i j : ι) (h : i ≠ j) : ⟪z i,z j⟫ < 0 := by
    have prod : 1/2 < a i * a j := by
      rw [← tauSq, sq]
      exact mul_lt_mul (high i) (high j).le (by linarith [tauBounds.1]) (pos i).le
    simp only [z, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hp, real_inner_comm p (y i)]
    unfold a at *
    nlinarith [sep i j h]
  suffices ind : LinearIndependent ℝ y from ind.fintype_card_le_finrank.trans dim
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have eq : ∑ j, c j * a j = 0 := by
    simpa [inner_sum, real_inner_smul_right, a] using congrArg (fun v => ⟪p,v⟫) hc
  by_contra ne
  have plus : ∃ j, 0 < c j := by
    by_contra! h
    have bad : 0 < ∑ j, -(c j * a j) := by
      refine sum_pos' (fun j _ => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (h j) (pos j).le)) ⟨i, mem_univ _, ?_⟩
      exact neg_pos.mpr (mul_neg_of_neg_of_pos (lt_of_le_of_ne (h i) ne) (pos i))
    rw [sum_neg_distrib, eq, neg_zero] at bad
    exact lt_irrefl _ bad
  obtain ⟨u, hu⟩ := plus
  have minus : ∃ j, c j < 0 := by
    by_contra! h
    have bad : 0 < ∑ j, c j * a j :=
      sum_pos' (fun j _ => mul_nonneg (h j) (pos j).le)
        ⟨u, mem_univ _, mul_pos hu (pos u)⟩
    exact bad.ne' eq
  obtain ⟨v,hv⟩ := minus
  let s := univ.filter (fun j => 0 < c j)
  let t := univ.filter (fun j => ¬ 0 < c j)
  let A := ∑ j ∈ s, c j • z j
  let B := ∑ j ∈ t, c j • z j
  have cancel : A + B = 0 := by
    unfold A B s t
    rw [sum_filter_add_sum_filter_not]
    simp only [z, smul_sub, smul_smul, sum_sub_distrib, ← sum_smul, hc, eq, zero_smul, sub_zero]
  have cross : 0 < ⟪A,B⟫ := by
    unfold A B
    rw [sum_inner]
    simp only [inner_sum, real_inner_smul_left]
    simp only [real_inner_smul_right]
    have nonneg (j : ι) (hj : j ∈ s) (k : ι) (hk : k ∈ t) :
        0 ≤ c j * (c k * ⟪z j,z k⟫) := by
      have h := (mem_filter.mp hj).2
      have l := le_of_not_gt (mem_filter.mp hk).2
      exact mul_nonneg h.le (mul_nonneg_of_nonpos_of_nonpos l
        (angle j k (fun e => by subst k; linarith)).le)
    refine sum_pos' (fun j hj => sum_nonneg (nonneg j hj))
      ⟨u, mem_filter.mpr ⟨mem_univ _,hu⟩, ?_⟩
    refine sum_pos' (nonneg u (mem_filter.mpr ⟨mem_univ _,hu⟩))
      ⟨v, mem_filter.mpr ⟨mem_univ _,not_lt.mpr hv.le⟩, ?_⟩
    exact mul_pos hu (mul_pos_of_neg_of_neg hv (angle u v (fun e => by subst v; linarith)))
  rw [show A = -B from eq_neg_of_add_eq_zero_left cancel, inner_neg_left,
    real_inner_self_eq_norm_sq] at cross
  nlinarith [sq_nonneg ‖B‖]

/-- Step 2. Bound the length of the chosen nonnegative combination by
taking the inner product with one summand at a time. -/
theorem bounds (p : E) (y : ι → E) (hp : ‖p‖ = 1)
    (hy : ∀ i, ‖y i‖ = 1) (sep : ∀ i j, i ≠ j → ⟪y i,y j⟫ ≤ 1/2)
    (near : ∀ i, 1 / √2 ≤ ⟪p,y i⟫) (size : Fintype.card ι ≤ 3) :
    let m : ℝ := Fintype.card ι
    let S := ∑ i, ⟪p,y i⟫
    (∑ i, ⟪p,y i⟫ ^ 2) ≤ 1/2 + S^2/(m+1) ∧ S^2 ≤ m*(m+1)/2 := by
  classical
  intro m S
  let a (i : ι) := ⟪p,y i⟫
  let t := S / (m+1)
  let c (i : ι) := a i - t
  let v := ∑ i, c i • y i
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have small : m ≤ 3 := by unfold m; exact_mod_cast size
  have ht : 0 < m + 1 := by linarith
  have good (i : ι) : 0 ≤ c i := by
    have low : 2/3 ≤ a i := tauBounds.1.trans (near i)
    have hS : S ≤ m - (1 - a i) := by
      calc
        S ≤ ∑ j, ((1 : ℝ) - if i = j then 1 - a i else 0) := by
          refine sum_le_sum fun j _ => ?_
          by_cases h : i = j
          · subst j; simp [a]
          · simpa [h] using real_inner_le_one_of_norm_eq_one hp (hy j)
        _ = _ := by simp [sum_sub_distrib,m]
    exact sub_nonneg.mpr ((div_le_iff₀ ht).mpr (by nlinarith))
  have total : ∑ i, c i = t := by
    rw [show (∑ i, c i) = S - m * t by simp [c, a, S, m, sum_sub_distrib]]
    unfold t
    field_simp
    ring
  have projection (i : ι) : ⟪y i,v⟫ ≤ a i / 2 := by
    simp only [v, inner_sum, real_inner_smul_right]
    calc
      _ ≤ ∑ j, ((c j + if i = j then c i else 0)/2) := by
        refine sum_le_sum fun j _ => ?_
        by_cases h : i = j
        · subst j; rw [real_inner_self_eq_norm_sq, hy, ite_eq_left rfl]; ring_nf; exact le_rfl
        · rw [ite_eq_right h]
          linarith [mul_le_mul_of_nonneg_left (sep i j h) (good j)]
      _ = _ := by rw [← sum_div, sum_add_distrib, total]; simp [c]
  have short : ‖v‖^2 ≤ ⟪p,v⟫/2 := by
    rw [← real_inner_self_eq_norm_sq]
    calc
      _ = ∑ i, c i * ⟪y i,v⟫ := by
        simpa only [real_inner_smul_left] using (sum_inner (𝕜 := ℝ) univ (fun i => c i • y i) v)
      _ ≤ ∑ i, c i * (a i / 2) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (projection i) (good i)
      _ = _ := by simp only [v,inner_sum,real_inner_smul_right,a,← mul_div_assoc, sum_div]
  have B : ⟪p,v⟫ = (∑ i, a i^2) - S^2/(m+1) := by
    simp only [v,inner_sum,real_inner_smul_right, c, a,sub_mul, sum_sub_distrib, ← mul_sum]
    simp only [sq,t,S]
    ring
  have upper : ⟪p,v⟫ ≤ 1/2 := by
    have h := real_inner_le_norm p v
    rw [hp,one_mul] at h
    nlinarith
  have first : (∑ i, a i^2) ≤ 1/2 + S^2/(m+1) := by linarith
  have cs : S^2 ≤ m * ∑ i, a i^2 := by
    simpa [m, a, S] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := a))
  have plus := (le_div_iff₀ ht).mp (show (∑ i, a i^2) - 1/2 ≤ S^2/(m+1) by linarith)
  refine ⟨first, ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left plus hm, mul_le_mul_of_nonneg_right cs ht.le]

/-- Step 3. Concentrate the excess over the threshold in a single position. -/
private lemma excess (a : ι → ℝ) (near : ∀ i, τ ≤ a i) :
    let m : ℝ := Fintype.card ι
    let S := ∑ i, a i
    m * τ ≤ S ∧ (∑ i, a i ^ 2) ≤ (S - (m-1)*τ)^2 + (m-1)*τ^2 := by
  intro m S
  have sm : ∑ _i : ι, τ = m * τ := by simp [m]
  refine ⟨sm ▸ sum_le_sum (s := univ) (fun i _ => near i), ?_⟩
  have h := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i => a i - τ)
    (fun i _ => sub_nonneg.mpr (near i))
  have h2 : ∑ _i : ι, τ^2 = m * τ^2 := by simp [m]
  simp only [sub_sq, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sm, h2] at h
  unfold S
  linarith

/-- Step 4. A convex quadratic does not exceed both endpoint values.
The slope of the chord from l to s is at most that from s to r. -/
private lemma endpoints (A b B C l s r : ℝ) (ha : 0 ≤ A) (hl : l ≤ s) (hr : s ≤ r) :
    A*(s-b)^2 + B*s + C ≤ max (A*(l-b)^2 + B*l + C) (A*(r-b)^2 + B*r + C) := by
  rcases le_total (A*(l+s-2*b)+B) 0 with h|h
  · apply le_max_of_le_left
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) h]
  · have h' : 0 ≤ A*(s+r-2*b)+B := by nlinarith [mul_nonneg ha (sub_nonneg.mpr (hl.trans hr))]
    apply le_max_of_le_right
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) h']

/-- The two bounds meet at the sum x+(m-1)τ. The largest possible sum
is m*y. On each side of the meeting point only the endpoints are needed. -/
private lemma corners (p : E) (y : ι → E) (hp : ‖p‖ = 1)
    (hy : ∀ i, ‖y i‖ = 1) (sep : ∀ i j, i ≠ j → ⟪y i,y j⟫ ≤ 1/2)
    (near : ∀ i, 1 / √2 ≤ ⟪p,y i⟫) (size : Fintype.card ι ≤ 3)
    (q : ℝ → ℝ) (α β γ : ℝ) (hq : ∀ x, q x = α*x^2 + β*x + γ) (ha : 0 ≤ α)
    (m x r : ℝ) (hm : (Fintype.card ι : ℝ) = m)
    (middle : x^2 + (m-1)*τ^2 = 1/2 + (x+(m-1)*τ)^2/(m+1))
    (top : m*r^2 = (m+1)/2) (pos : 0 ≤ r) :
    ∑ i, q ⟪p,y i⟫ ≤ max (max (m*q τ) (q x + (m-1)*q τ)) (m*q r) := by
  let a (i : ι) := ⟪p,y i⟫
  let S := ∑ i, a i
  let T := ∑ i, (a i)^2
  have hm0 : 0 ≤ m := hm ▸ Nat.cast_nonneg _
  have hm1 : 0 < m+1 := by linarith
  have low : m * τ ≤ S ∧ T ≤ (S - (m-1)*τ)^2 + (m-1)*τ^2 := by
    rw [← hm]
    exact excess a near
  have high : T ≤ 1/2 + S^2/(m+1) ∧ S^2 ≤ m*(m+1)/2 := by
    rw [← hm]
    exact bounds p y hp hy sep near size
  have right : S ≤ m*r := by
    have e : (m*r)^2 = m*(m+1)/2 := by linear_combination m * top
    nlinarith only [high.2, e, mul_nonneg hm0 pos]
  have sumq : ∑ i, q ⟪p,y i⟫ = α*T + β*S + m*γ := by
    simp only [hq, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hm]
    rfl
  rw [sumq]
  rcases le_total S (x+(m-1)*τ) with l | h
  · apply le_max_of_le_left
    have e := endpoints α ((m-1)*τ) β (α*((m-1)*τ^2)+m*γ) _ _ _ ha low.1 l
    refine le_trans ?_ (e.trans ?_)
    · linarith only [mul_le_mul_of_nonneg_left low.2 ha]
    · apply max_le_max
      · rw [hq]; exact le_of_eq (by ring)
      · rw [hq,hq]; exact le_of_eq (by ring)
  · have e := endpoints (α/(m+1)) 0 β (α/2+m*γ) _ _ _ (div_nonneg ha hm1.le) h right
    refine le_trans ?_ (e.trans ?_)
    · linear_combination α * high.1
    · apply max_le_max
      · apply le_max_of_le_right
        rw [hq,hq]
        exact le_of_eq (by linear_combination -α * middle)
      · rw [hq]
        apply le_of_eq
        field_simp
        linear_combination -2*α * top

private lemma tauHalf : τ = √2/2 := by
  rw [τ, div_eq_div_iff (by positivity) (by norm_num)]
  rw [mul_self_sqrt (by norm_num),one_mul]

theorem pair (p : E) (y : ι → E) (hp : ‖p‖ = 1)
    (hy : ∀ i, ‖y i‖ = 1) (sep : ∀ i j, i ≠ j → ⟪y i,y j⟫ ≤ 1/2)
    (near : ∀ i, 1 / √2 ≤ ⟪p,y i⟫) (size : Fintype.card ι = 2)
    (q : ℝ → ℝ) (α β γ : ℝ) (hq : ∀ x, q x = α*x^2 + β*x + γ) (ha : 0 ≤ α) :
    ∑ i, q ⟪p,y i⟫ ≤ max (max (q (1/√2) + q (1/√2))
      (q ((√6 + √2)/4) + q (1/√2))) (q (√3/2) + q (√3/2)) := by
  have h := corners p y hp hy sep near (by omega) q α β γ hq ha
    2 ((√6 + √2)/4) (√3/2) (by exact_mod_cast size)
    (by rw [tauHalf]; nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)])
    (by rw [div_pow, sq_sqrt (by norm_num)]; norm_num) (by positivity)
  refine h.trans (max_le_max (max_le_max ?_ ?_) ?_) <;> (try unfold τ) <;> exact le_of_eq (by ring)

theorem triple (p : E) (y : ι → E) (hp : ‖p‖ = 1)
    (hy : ∀ i, ‖y i‖ = 1) (sep : ∀ i j, i ≠ j → ⟪y i,y j⟫ ≤ 1/2)
    (near : ∀ i, 1 / √2 ≤ ⟪p,y i⟫) (size : Fintype.card ι = 3)
    (q : ℝ → ℝ) (α β γ : ℝ) (hq : ∀ x, q x = α*x^2 + β*x + γ) (ha : 0 ≤ α) :
    ∑ i, q ⟪p,y i⟫ ≤ max (max (q (1/√2) + q (1/√2) + q (1/√2))
      (q (2*√2/3) + q (1/√2) + q (1/√2))) (q (√(2/3)) + q (√(2/3)) + q (√(2/3))) := by
  have h := corners p y hp hy sep near size.le q α β γ hq ha
    3 (2*√2/3) (√(2/3)) (by exact_mod_cast size)
    (by rw [tauHalf]; nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
    (by rw [sq_sqrt (by norm_num)]; norm_num) (by positivity)
  refine h.trans (max_le_max (max_le_max ?_ ?_) ?_) <;> (try unfold τ) <;> exact le_of_eq (by ring)

open InnerProductGeometry

/-- All claims, including the angular interpretation. The estimates also
hold in dimensions less than two whenever the hypotheses are met. -/
theorem certificate [FiniteDimensional ℝ E] (p : E) (y : ι → E) (hp : ‖p‖ = 1)
    (hy : ∀ i, ‖y i‖ = 1) (sep : ∀ i j, i ≠ j → ⟪y i,y j⟫ ≤ 1/2)
    (near : ∀ i, 1 / √2 ≤ ⟪p,y i⟫) :
    let m := Fintype.card ι
    let a (i : ι) := ⟪p,y i⟫
    let S := ∑ i, a i
    (Module.finrank ℝ E ≤ 3 → (∀ i, 1 / √2 < a i) → m ≤ 3) ∧
    (1 ≤ m → m ≤ 3 → (∑ i, a i ^ 2) ≤ 1/2 + S^2/((m:ℝ)+1) ∧
      S^2 ≤ (m:ℝ)*(m+1)/2) ∧
    (∀ (q : ℝ → ℝ) (α β γ : ℝ), (∀ x, q x = α*x^2 + β*x + γ) → 0 ≤ α →
      (m = 2 → ∑ i, q (a i) ≤ max (max (q (1/√2) + q (1/√2))
        (q ((√6 + √2)/4) + q (1/√2))) (q (√3/2) + q (√3/2))) ∧
      (m = 3 → ∑ i, q (a i) ≤ max (max (q (1/√2) + q (1/√2) + q (1/√2))
        (q (2*√2/3) + q (1/√2) + q (1/√2))) (q (√(2/3)) + q (√(2/3)) + q (√(2/3))))) ∧
    (∀ i, angle p (y i) ≤ π/4) ∧ (∀ i j, i ≠ j → π/3 ≤ angle (y i) (y j)) ∧
    cos (π/12) = (√6 + √2)/4 ∧ cos (π/4) = 1/√2 ∧ cos (π/6) = √3/2 := by
  intro m a S
  have quarter : cos (π/4) = 1/√2 := cos_pi_div_four.trans tauHalf.symm
  refine ⟨few p y hp hy sep, fun _ => bounds p y hp hy sep near,
    fun q α β γ hq ha => ⟨fun h => pair p y hp hy sep near h q α β γ hq ha,
      fun h => triple p y hp hy sep near h q α β γ hq ha⟩,
    ?_, ?_, ?_, quarter, cos_pi_div_six⟩
  · intro i
    by_contra! h
    have hh := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (angle_le_pi _ _) h
    rw [cos_angle, hp, hy, one_mul, div_one, quarter] at hh
    exact (near i).not_gt hh
  · intro i j h
    by_contra! k
    have hh := cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (by linarith [pi_pos]) k
    rw [cos_angle, hy, hy, one_mul, div_one, cos_pi_div_three] at hh
    exact (sep i j h).not_gt hh
  · rw [show π/12 = π/4 - π/6 by ring, cos_sub, cos_pi_div_four, cos_pi_div_six,
      sin_pi_div_four, sin_pi_div_six, show (6:ℝ) = 2*3 by norm_num,
      sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring

end Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Pole
