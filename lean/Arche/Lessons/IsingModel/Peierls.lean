import Arche.Lessons.IsingModel.Border
import Arche.Lessons.IsingModel.Cycles
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds

/-! `prob.ising.peierls.proof`: remove a contour and count. -/

noncomputable section
namespace Arche.Lessons.IsingModel.Peierls
open Finset Filter Topology Contours Border Cycles Arche.Lessons.IsingModel.Monotone

section
variable (Λ : Finset (Fin 2 → ℤ)) (β : ℝ)

/-- The probability of a set of configurations for plus boundary conditions. -/
def P (A : Finset (Λ → Bool)) : ℝ := (∑ σ ∈ A, weight (bc Λ β plus) σ) / part (bc Λ β plus)

/-- The configurations for which the ends of each edge crossed by `γ` have different spins. -/
def split (γ : Finset D) : Finset (Λ → Bool) :=
  univ.filter fun σ => ∀ e ∈ γ, ext Λ σ (e1 e) ≠ ext Λ σ (e2 e)

lemma P_mono {A B : Finset (Λ → Bool)} (h : A ⊆ B) : P Λ β A ≤ P Λ β B :=
  div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg h fun σ _ _ => (weight_pos _ σ).le)
    (part_pos _).le

lemma P_biUnion {ι : Type*} [DecidableEq ι] (S : Finset ι) (A : ι → Finset (Λ → Bool)) :
    P Λ β (S.biUnion A) ≤ ∑ i ∈ S, P Λ β (A i) := by
  induction S using Finset.induction_on with
  | empty => simp [P]
  | insert i S hi ih =>
    rw [biUnion_insert, sum_insert hi]
    refine le_trans ?_ (add_le_add_right ih _)
    rw [P, P, P, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (part_pos _).le
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun σ _ => (weight_pos _ σ).le)

/-- The mean spin and the probability of the spin -1. -/
lemma mean_P (x : Λ) : avg (bc Λ β plus) (fun σ => sp (σ x)) =
    1 - 2 * P Λ β (univ.filter fun σ => σ x = false) := by
  have Z := (part_pos (bc Λ β plus)).ne'
  have (σ : Λ → Bool) : sp (σ x) * weight (bc Λ β plus) σ = weight (bc Λ β plus) σ -
      2 * if σ x = false then weight (bc Λ β plus) σ else 0 := by
    cases h : σ x <;> simp; ring
  rw [avg, P, sum_filter]
  simp_rw [this]
  rw [sum_sub_distrib, ← mul_sum, sub_div, mul_div_assoc]
  congr 1
  exact div_self Z

end

variable {lo hi : Fin 2 → ℤ}

/-- Turn the spins inside `γ` over. -/
def flip (Λ : Finset (Fin 2 → ℤ)) (γ : Finset D) (σ : Λ → Bool) : Λ → Bool :=
  fun y => if inn γ y.1 = 1 then !σ y else σ y

lemma flip_flip (Λ : Finset (Fin 2 → ℤ)) (γ : Finset D) (σ : Λ → Bool) :
    flip Λ γ (flip Λ γ σ) = σ := by
  funext y; by_cases h : inn γ y.1 = 1 <;> simp [flip, h]

/-- The change of the sum of the products of the spins: each edge of `γ` gains 2. -/
lemma gain {γ : Finset D} (ev : Ev γ) {σ : ↥(Icc lo hi) → Bool} (hσ : σ ∈ split (Icc lo hi) γ) :
    ∑ e ∈ touching (Icc lo hi), pr (ext _ (flip _ γ σ)) e =
      ∑ e ∈ touching (Icc lo hi), pr (ext _ σ) e + 2 * #γ := by
  have dif := (mem_filter.mp hσ).2
  -- each crossed edge has an end in the box
  have sub : γ ⊆ touching (Icc lo hi) := by
    intro e he
    by_contra no
    rw [mem_touching, not_or] at no
    exact dif e he (by rw [ext_out σ no.1, ext_out σ no.2])
  have out {x : Fin 2 → ℤ} (hx : x ∉ Icc lo hi) : inn γ x = 0 :=
    inn_out ev (fun e he => mem_touching.mp (sub he)) hx
  have val (x : Fin 2 → ℤ) : sp (ext _ (flip _ γ σ) x) =
      if inn γ x = 1 then -sp (ext _ σ x) else sp (ext _ σ x) := by
    by_cases hx : x ∈ Icc lo hi
    · simp only [Monotone.ext, hx, dite_true, flip]; split_ifs <;> simp
    · rw [ext_out _ hx, ext_out _ hx, out hx]; simp
  have each (e : D) : pr (ext _ (flip _ γ σ)) e = pr (ext _ σ) e + if e ∈ γ then 2 else 0 := by
    have ch := inn_change ev e
    rw [pr, val, val, pr]
    by_cases he : e ∈ γ
    · have d := dif e he
      have m : sp (ext _ σ (e1 e)) * sp (ext _ σ (e2 e)) = -1 := by
        cases h1 : ext _ σ (e1 e) <;> cases h2 : ext _ σ (e2 e) <;> simp_all
      have : (inn γ (e1 e) = 1 ∧ ¬ inn γ (e2 e) = 1) ∨ (¬ inn γ (e1 e) = 1 ∧ inn γ (e2 e) = 1) := by
        rw [chi, ite_eq_left he] at ch
        generalize inn γ (e1 e) = a at *
        generalize inn γ (e2 e) = b at *
        clear * - ch
        revert a b; decide
      rw [ite_eq_left (c := e ∈ γ) he]
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, ite_true, ite_false] <;> linarith
    · have : inn γ (e1 e) = inn γ (e2 e) := by
        rw [chi, ite_eq_right he] at ch; exact (CharTwo.add_eq_zero).mp ch
      rw [this, ite_eq_right (c := e ∈ γ) he]
      split_ifs <;> ring
  rw [sum_congr rfl fun e _ => each e, sum_add_distrib, ← sum_filter,
    filter_mem_eq_inter, inter_eq_right.mpr sub, sum_const, nsmul_eq_mul]
  ring

/-- Step 1. -/
lemma unlikely (β : ℝ) {γ : Finset D} (h : IsContour γ) :
    P (Icc lo hi) β (split (Icc lo hi) γ) ≤ Real.exp (-2 * β * #γ) := by
  set Λ := Icc lo hi
  have ev := contour_ev h
  have w (σ) (hσ : σ ∈ split Λ γ) : weight (bc Λ β plus) σ =
      Real.exp (-2 * β * #γ) * weight (bc Λ β plus) (flip Λ γ σ) := by
    rw [weight_plus, weight_plus, gain ev hσ, ← Real.exp_add]
    congr 1; ring
  rw [P, div_le_iff₀ (part_pos _), sum_congr rfl w, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have inj : Function.Injective (flip Λ γ) := Function.LeftInverse.injective (flip_flip Λ γ)
  rw [← sum_image (f := weight (bc Λ β plus)) fun a _ b _ h => inj h, part]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ => (weight_pos _ σ).le

/-- Step 2. A spin -1 at `x` has a contour around it. -/
lemma has_contour {Λ : Finset (Fin 2 → ℤ)} (x : Λ) {σ : Λ → Bool} (h : σ x = false) :
    ∃ γ ⊆ touching Λ, (IsContour γ ∧ inn γ x = 1) ∧ σ ∈ split Λ γ := by
  have hs : ∀ y ∉ Λ, ext Λ σ y = true := fun y hy => ext_out σ hy
  have hx : inn (border Λ (ext Λ σ)) x = 1 := by
    rw [border_inn hs]; simp [neg, Monotone.ext, h]
  obtain ⟨γ, sub, con, hγ⟩ := contour_around (border_ev hs) x hx
  exact ⟨γ, sub.trans (filter_subset _ _), ⟨con, hγ⟩,
    mem_filter.mpr ⟨mem_univ _, fun e he => (mem_filter.mp (sub he)).2⟩⟩

/-- The sum in step 4. -/
lemma series {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n : ℕ => ((n + 4 : ℕ) : ℝ) * q ^ (n + 4)) (q ^ 4 * (4 - 3 * q) / (1 - q) ^ 2) := by
  have n1 : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have a := (hasSum_coe_mul_geometric_of_norm_lt_one n1).add
    ((hasSum_geometric_of_lt_one h0 h1).mul_left 4)
  have ne : 1 - q ≠ 0 := by linarith
  convert a.mul_left (q ^ 4) using 1
  · funext n; push_cast; ring
  · field_simp; ring

/-- The contours of length `ℓ` around `x` together, by step 3. -/
lemma level (β : ℝ) {q : ℝ} (hqd : q = 3 * Real.exp (-2 * β)) (x : Fin 2 → ℤ)
    (S : Finset (Finset D)) (hS : ∀ γ ∈ S, IsContour γ ∧ inn γ x = 1) (ℓ : ℕ) :
    ∑ γ ∈ S with #γ = ℓ, Real.exp (-2 * β * #γ) ≤ 1 / 6 * if 4 ≤ ℓ then (ℓ : ℝ) * q ^ ℓ else 0 := by
  split_ifs with h
  · rw [sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2], sum_const, nsmul_eq_mul]
    have n := number x ℓ (S.filter fun γ => #γ = ℓ) fun γ hγ =>
      ⟨(hS γ (mem_filter.mp hγ).1).1, (hS γ (mem_filter.mp hγ).1).2, (mem_filter.mp hγ).2⟩
    generalize #{γ ∈ S | #γ = ℓ} = c at n ⊢
    have c' : (c : ℝ) ≤ ℓ / 2 * 3 ^ (ℓ - 1) := by
      refine (Nat.cast_le.mpr n).trans ?_
      rw [Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
    refine (mul_le_mul_of_nonneg_right c' (Real.exp_pos _).le).trans (le_of_eq ?_)
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    rw [hqd, mul_pow, ← Real.exp_natCast_mul, Nat.add_sub_cancel, pow_succ,
      mul_comm (-2 * β) ((m + 1 : ℕ) : ℝ)]
    ring
  · rw [sum_eq_zero, mul_zero]
    intro γ hγ
    have := four_le (hS γ (mem_filter.mp hγ).1).1
    exact absurd ((mem_filter.mp hγ).2 ▸ this) h

/-- Add over all lengths. -/
lemma total (β : ℝ) {q : ℝ} (hqd : q = 3 * Real.exp (-2 * β)) (hq : q < 1) (x : Fin 2 → ℤ)
    (S : Finset (Finset D)) (hS : ∀ γ ∈ S, IsContour γ ∧ inn γ x = 1) (N : ℕ)
    (hN : ∀ γ ∈ S, #γ < 4 + N) :
    ∑ γ ∈ S, Real.exp (-2 * β * #γ) ≤ q ^ 4 * (4 - 3 * q) / (6 * (1 - q) ^ 2) := by
  have q0 : 0 ≤ q := by rw [hqd]; positivity
  rw [← sum_fiberwise_of_maps_to (t := range (4 + N)) (g := card) fun γ hγ => mem_range.mpr (hN γ hγ)]
  refine (sum_le_sum fun ℓ _ => level β hqd x S hS ℓ).trans ?_
  rw [← mul_sum, sum_range_add, sum_eq_zero fun ℓ hℓ => ite_eq_right (not_le.mpr (mem_range.mp hℓ)),
    zero_add, sum_congr rfl fun n _ => by rw [ite_eq_left (Nat.le_add_right 4 n), add_comm 4 n]]
  have := sum_le_hasSum (range N) (fun n _ => by positivity) (series q0 hq)
  rw [mul_comm 6, ← div_div]
  linarith

/-- Steps 1, 2 and 3 together. -/
lemma minus_le (β : ℝ) {q : ℝ} (hqd : q = 3 * Real.exp (-2 * β)) (hq : q < 1)
    (x : ↥(Icc lo hi)) : P (Icc lo hi) β (univ.filter fun σ => σ x = false) ≤
      q ^ 4 * (4 - 3 * q) / (6 * (1 - q) ^ 2) := by
  classical
  let S := (touching (Icc lo hi)).powerset.filter fun γ => IsContour γ ∧ inn γ x = 1
  have cover : (univ.filter fun σ : ↥(Icc lo hi) → Bool => σ x = false) ⊆
      S.biUnion (split (Icc lo hi)) := by
    intro σ hσ
    obtain ⟨γ, sub, hγ, m⟩ := has_contour x (mem_filter.mp hσ).2
    exact mem_biUnion.mpr ⟨γ, mem_filter.mpr ⟨mem_powerset.mpr sub, hγ⟩, m⟩
  have hS : ∀ γ ∈ S, IsContour γ ∧ inn γ x = 1 := fun γ hγ => (mem_filter.mp hγ).2
  refine (P_mono _ β cover).trans ((P_biUnion _ β S _).trans ?_)
  refine (sum_le_sum fun γ hγ => unlikely β (hS γ hγ).1).trans ?_
  refine total β hqd hq x S hS (#(touching (Icc lo hi)) + 1) fun γ hγ => ?_
  have := card_le_card (mem_powerset.mp (mem_filter.mp hγ).1)
  omega

/-- The bound for `β ≥ 1`. -/
lemma small {q : ℝ} (h0 : 0 ≤ q) (h : q ≤ 0.407) :
    q ^ 4 * (4 - 3 * q) / (6 * (1 - q) ^ 2) < 0.037 := by
  have le : q ^ 4 * (4 - 3 * q) / (1 - q) ^ 2 ≤
      (0.407 : ℝ) ^ 4 * (4 - 3 * 0.407) / (1 - 0.407) ^ 2 :=
    hasSum_le (fun n => by gcongr) (series h0 (by linarith)) (series (by norm_num) (by norm_num))
  rw [mul_comm 6, ← div_div]
  calc _ ≤ (0.407 : ℝ) ^ 4 * (4 - 3 * 0.407) / (1 - 0.407) ^ 2 / 6 := by gcongr
    _ < _ := by norm_num

lemma q_small {β : ℝ} (h : 1 ≤ β) : 3 * Real.exp (-2 * β) ≤ 0.407 := by
  have e : Real.exp (-2 * β) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have g := Real.exp_one_gt_d9
  have g2 : (7.38 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
  nlinarith [Real.exp_pos (-2)]

/-- `prob.ising.peierls.proof`: the bound for each box and each point of it, the limit of the
bound, and the number 9/10. -/
theorem certificate :
    (∀ (lo hi : Fin 2 → ℤ) (x : ↥(Icc lo hi)) (β : ℝ), 0 < β → 3 * Real.exp (-2 * β) < 1 →
      1 - (3 * Real.exp (-2 * β)) ^ 4 * (4 - 3 * (3 * Real.exp (-2 * β))) /
        (3 * (1 - 3 * Real.exp (-2 * β)) ^ 2) ≤
      avg (bc (Icc lo hi) β plus) (fun σ => sp (σ x))) ∧
    Tendsto (fun β : ℝ => 1 - (3 * Real.exp (-2 * β)) ^ 4 * (4 - 3 * (3 * Real.exp (-2 * β))) /
        (3 * (1 - 3 * Real.exp (-2 * β)) ^ 2)) atTop (𝓝 1) ∧
    ∀ (lo hi : Fin 2 → ℤ) (x : ↥(Icc lo hi)) (β : ℝ), 1 ≤ β →
      9 / 10 ≤ avg (bc (Icc lo hi) β plus) (fun σ => sp (σ x)) := by
  refine ⟨fun lo hi x β _ hq => ?_, ?_, fun lo hi x β h => ?_⟩
  · rw [mean_P]
    have := fun q h1 h2 => minus_le β (q := q) h1 h2 x
    have := this _ rfl hq
    generalize 3 * Real.exp (-2 * β) = q at *
    have e : q ^ 4 * (4 - 3 * q) / (3 * (1 - q) ^ 2) =
        2 * (q ^ 4 * (4 - 3 * q) / (6 * (1 - q) ^ 2)) := by
      have : 1 - q ≠ 0 := by linarith
      field_simp; ring
    rw [e]; linarith
  · have q : Tendsto (fun β : ℝ => 3 * Real.exp (-2 * β)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).const_mul 3
      simpa using this
    have num : Tendsto (fun q : ℝ => q ^ 4 * (4 - 3 * q)) (𝓝 0) (𝓝 (0 ^ 4 * (4 - 3 * 0))) :=
      Continuous.tendsto (by fun_prop) 0
    have den : Tendsto (fun q : ℝ => 3 * (1 - q) ^ 2) (𝓝 0) (𝓝 (3 * (1 - 0) ^ 2)) :=
      Continuous.tendsto (by fun_prop) 0
    have := ((num.div den (by norm_num)).const_sub 1).comp q
    rw [show (1 : ℝ) - 0 ^ 4 * (4 - 3 * 0) / (3 * (1 - 0) ^ 2) = 1 by norm_num] at this
    exact this
  · have q := q_small h
    have := minus_le β rfl (by linarith) x
    have := small (by positivity) q
    rw [mean_P]; linarith

end Arche.Lessons.IsingModel.Peierls
