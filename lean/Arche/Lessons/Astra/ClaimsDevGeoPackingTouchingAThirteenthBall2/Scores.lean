import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Scores
set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace
abbrev V := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ}

private lemma linear (x : Fin N → V) :
    (∑ i, ∑ j, ⟪x i, x j⟫) = ‖∑ i, x i‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
  exact sum_comm

private lemma coords (u v : V) : ⟪u, v⟫ = ∑ a, u a * v a := by
  simp [PiLp.inner_apply, mul_comm]

private lemma cubic (x : Fin N → V) :
    (∑ i, ∑ j, ⟪x i,x j⟫^3) =
      ∑ a, ∑ b, ∑ c, (∑ i, x i a * x i b * x i c)^2 := by
  simp only [coords, pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
  conv_lhs =>
    rw [← Fintype.sum_prod_type']
    arg 2
    ext a
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  conv_rhs =>
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    arg 2
    ext a
    rw [← Fintype.sum_prod_type']
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro a _
  ring

def score (f : ℝ → ℝ) (x : Fin N → V) := ∑ i, ∑ j, f ⟪x i,x j⟫

theorem never_negative :
    (∀ n (x : Fin n → V), score id x = ‖∑ i, x i‖^2 ∧ 0 ≤ score id x ∧
      score (fun t => t^3) x =
        ∑ a, ∑ b, ∑ c, (∑ i, x i a * x i b * x i c)^2 ∧
      0 ≤ score (fun t => t^3) x) ∧
    ∃ u : V, ‖u‖ = 1 ∧ u ≠ -u ∧
      score (fun t => t - 1/2) ![u,-u] = -2 ∧
      score (fun t => 1/3 - t^2) (fun _ : Fin 1 => u) = -2/3 := by
  constructor
  · intro n x
    refine ⟨linear x, ?_, cubic x, ?_⟩
    · change 0 ≤ ∑ i, ∑ j, ⟪x i,x j⟫
      rw [linear]
      positivity
    · unfold score
      rw [cubic]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · let u : V := EuclideanSpace.single (0:Fin 3) (1:ℝ)
    have h : ‖u‖ = 1 := by simp [u]
    refine ⟨u,h,fun e => ?_,?_,?_⟩
    · have eq := congrArg (fun v => ⟪u,v⟫) e
      norm_num [h] at eq
    · norm_num [score, Fin.sum_univ_two, h]
    · norm_num [score,h]

private theorem upper (s : ℝ) (hs : 0 < s) (x : Fin N → V) (hu : ∀ i, ‖x i‖ = 1)
    (sep : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ -s) : (N:ℝ) ≤ (1+s)/s := by
  have high : score (fun t => t+s) x ≤ ∑ i : Fin N, ∑ j : Fin N,
      if i = j then 1+s else 0 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · subst j; simp [hu]
    · linarith [sep i j ‹_›]
  simp [score,sum_add_distrib,linear] at high
  rw [le_div_iff₀ hs]
  by_cases hn : N = 0
  · simp [hn]; linarith
  have hn' : 0 < (N:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn'
  nlinarith [sq_nonneg ‖∑ i, x i‖]

def wide (s : ℝ) (A : Set V) : Prop :=
  (∀ x ∈ A, ‖x‖ = 1) ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ⟪x,y⟫ ≤ -s

private lemma all_sets (s : ℝ) (hs : 0 < s) (A : Set V) (h : wide s A) :
    A.Finite ∧ (A.ncard:ℝ) ≤ (1+s)/s := by
  classical
  have bd {m : ℕ} (e : Fin m ↪ A) := upper s hs (fun i => (e i).val)
    (fun i => h.1 _ (e i).property)
    (fun i j ne => h.2 _ (e i).property _ (e j).property (fun eq => ne (e.injective (Subtype.ext eq))))
  have fin : A.Finite := by
    by_contra inf
    obtain ⟨m,hm⟩ := exists_nat_gt ((1+s)/s)
    exact hm.not_ge (bd ((Fin.valEmbedding : Fin m ↪ ℕ).trans (Set.Infinite.natEmbedding A inf)))
  let := fin.fintype
  let e := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard (s := A))).symm
  exact ⟨fin,bd e.toEmbedding⟩

private lemma attain (s : ℝ) (hs : 0 < s) (hN : (1+s)/s = (N:ℝ))
    (x : Fin N → V) (gram : ∀ i j, ⟪x i, x j⟫ = if i = j then 1 else -s) :
    IsGreatest {m : ℕ | ∃ A : Set V, wide s A ∧ A.ncard = m} N := by
  have inj : Function.Injective x := by
    intro i j e
    by_contra h
    have := gram i j
    rw [e, gram j j, ite_eq_left rfl, ite_eq_right h] at this
    linarith
  constructor
  · refine ⟨Set.range x, ⟨?_,?_⟩, by simp [Set.ncard_range_of_injective inj]⟩
    · rintro _ ⟨i,rfl⟩
      have h := gram i i
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
      nlinarith [norm_nonneg (x i)]
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
      exact (gram i j).le.trans (by rw [ite_eq_right (ne ∘ congrArg x)])
  · rintro m ⟨A,h,rfl⟩
    exact_mod_cast (all_sets s hs A h).2.trans_eq hN

private def poles : Fin 2 → V := ![!₂[1,0,0], !₂[-1,0,0]]
private def triangle : Fin 3 → V := ![!₂[1,0,0], !₂[-1/2,√3/2,0], !₂[-1/2,-√3/2,0]]
private def tetra : Fin 4 → V :=
  let a := √3/3
  ![!₂[a,a,a], !₂[a,-a,-a], !₂[-a,a,-a], !₂[-a,-a,a]]

def best (s : ℝ) (m : ℕ) := IsGreatest {n : ℕ | ∃ A : Set V, wide s A ∧ A.ncard = n} m

theorem wide_angles :
    (∀ s : ℝ, 0 < s → ∀ A, wide s A → A.Finite ∧ (A.ncard:ℝ) ≤ (1+s)/s) ∧
    best 1 2 ∧ best (1/2) 3 ∧ best (1/3) 4 := by
  refine ⟨all_sets, attain 1 (by norm_num) (by norm_num) poles ?_,
    attain (1/2) (by norm_num) (by norm_num) triangle ?_,
    attain (1/3) (by norm_num) (by norm_num) tetra ?_⟩
  · intro i j
    rw [coords]
    fin_cases i <;> fin_cases j <;> norm_num [poles,Fin.sum_univ_three]
  · intro i j
    rw [coords]
    fin_cases i <;> fin_cases j <;> norm_num [triangle,Fin.sum_univ_three] <;>
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · intro i j
    rw [coords]
    fin_cases i <;> fin_cases j <;> norm_num [tetra,Fin.sum_univ_three] <;>
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Scores
