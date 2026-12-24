import Mathlib
noncomputable section
namespace Arche.Lessons.FiniteChance.Coupons
open Finset
variable {n : ℕ}

-- The finite distribution after t draws, acting on functions of the missing set.
def draw (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :=
  (∑ i : Fin n, f (S.erase i)) / n

def E (n : ℕ) : ℕ → (Finset (Fin n) → ℝ) → ℝ
  | 0, f => f univ
  | t+1, f => E n t (draw f)

lemma scale (t : ℕ) (c : ℝ) (f : Finset (Fin n) → ℝ) :
    E n t (fun S => c*f S) = c*E n t f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [E,E,← ih]
    congr 1; ext S; simp [draw,mul_sum,← mul_div_assoc]

lemma addE (t : ℕ) (f g : Finset (Fin n) → ℝ) :
    E n t (fun S => f S + g S) = E n t f + E n t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [E,E,E,← ih]
    congr 1; ext S; simp [draw,sum_add_distrib,add_div]

lemma sumE {ι : Type*} (t : ℕ) (s : Finset ι) (f : ι → Finset (Fin n) → ℝ) :
    E n t (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, E n t (f i) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    simp only [E]
    rw [← ih (fun i => draw (f i))]
    congr 1
    ext S
    unfold draw
    rw [sum_comm,sum_div]

lemma order (t : ℕ) (f g : Finset (Fin n) → ℝ) (h : ∀ S, f S ≤ g S) :
    E n t f ≤ E n t g := by
  induction t generalizing f g with
  | zero => exact h _
  | succ t ih =>
    exact ih _ _ fun S => div_le_div_of_nonneg_right
      (sum_le_sum fun i _ => h _) (Nat.cast_nonneg _)

def missing (J S : Finset (Fin n)) : ℝ := if J ⊆ S then 1 else 0
def tail (n t : ℕ) := E n t (fun S => if S = ∅ then 0 else 1)

lemma splitDraw (S : Finset (Fin n)) (a b : ℝ) :
    (∑ i : Fin n, if i ∈ S then a else b) = S.card*a + (n-(S.card:ℝ))*b := by
  simp_rw [show ∀ i, (if i ∈ S then a else b) = (if i ∈ S then a-b else 0)+b by intro i; split <;> ring]
  rw [sum_add_distrib,← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma miss (hn : 0 < n) (J : Finset (Fin n)) (t : ℕ) :
    E n t (missing J) = (1-J.card/(n:ℝ))^t := by
  induction t with
  | zero => simp [E,missing]
  | succ t ih =>
    rw [E,pow_succ',← ih,← scale]
    congr 1
    ext S
    unfold draw
    have e (i) : missing J (S.erase i) = if i ∈ J then 0 else missing J S := by
      unfold missing
      by_cases hi : i ∈ J
      · simp [hi,show ¬J ⊆ S.erase i from fun h => notMem_erase i S (h hi)]
      · simp [hi,show J ⊆ S.erase i ↔ J ⊆ S from
          ⟨fun h => h.trans (erase_subset _ _),fun h j hj =>
            mem_erase.mpr ⟨by rintro rfl; contradiction,h hj⟩⟩]
    simp_rw [e]
    rw [splitDraw]
    field_simp
    ring

def coeff (n j : ℕ) : ℝ := (n.choose (j+1) : ℝ) * (-1)^j

lemma inclusion (hn : 0 < n) (t : ℕ) :
    tail n t = ∑ j ∈ range n, coeff n j * (1-(j+1:ℝ)/n)^t := by
  let f (J S : Finset (Fin n)) := (if J = ∅ then 0 else -(-1:ℝ)^J.card) * missing J S
  have point (S : Finset (Fin n)) :
      (if S = ∅ then 0 else (1:ℝ)) = ∑ J ∈ univ.powerset, f J S := by
    have z : ∑ J ∈ S.powerset, (-1:ℝ)^J.card = if S = ∅ then 1 else 0 := by
      exact_mod_cast (sum_powerset_neg_one_pow_card (x := S))
    have eq (J : Finset (Fin n)) : f J S =
        (if J = ∅ then (1:ℝ) else 0) - (if J ⊆ S then (-1:ℝ)^J.card else 0) := by
      by_cases h : J = ∅ <;> simp [h,f,missing]
      split <;> simp
    simp_rw [eq]
    rw [sum_sub_distrib,← sum_filter,← sum_filter,
      show univ.powerset.filter (fun J : Finset (Fin n) => J ⊆ S) = S.powerset by ext; simp,z]
    rw [show univ.powerset.filter (fun J : Finset (Fin n) => J = ∅) = {∅} by ext; simp]
    split <;> norm_num
  let g (j : ℕ) := (if j = 0 then 0 else -(-1:ℝ)^j)*(1-j/(n:ℝ))^t
  unfold tail
  simp_rw [point]
  rw [sumE]
  have eg (J : Finset (Fin n)) : E n t (f J) = g J.card := by
    unfold f g
    rw [scale,miss hn]; simp only [card_eq_zero]
  simp_rw [eg]
  rw [sum_powerset_apply_card g,card_univ,Fintype.card_fin,sum_range_succ']
  simp [g,coeff,pow_succ,mul_assoc]


lemma polynomial (n : ℕ) (x : ℝ) :
    ∑ j ∈ range n, coeff n j * x^j = ∑ j ∈ range n, (1-x)^j := by
  by_cases hx : x = 0
  · subst x
    cases n with
    | zero => simp
    | succ k =>
      rw [sum_range_succ']
      simp [coeff]
  have e := add_pow (-x) 1 n
  rw [sum_range_succ'] at e
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one,
    show -x+1 = 1-x by ring] at e
  have a : (∑ j ∈ range n, coeff n j * x^j)*x = 1-(1-x)^n := by
    rw [e,show ∀ z : ℝ, 1-(z+1) = -z by intro; ring, sum_mul,← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [coeff,pow_succ,neg_pow]
    ring
  apply mul_right_cancel₀ hx
  rw [a]
  linarith [geom_sum_mul (1-x) n]

def harmonic (n : ℕ) : ℝ := ∑ j ∈ range n, 1/(j+1:ℝ)

lemma integrate (n : ℕ) :
    ∑ j ∈ range n, coeff n j * (1/(j+1:ℝ)) = harmonic n := by
  have e := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
    (fun x : ℝ => ∑ j ∈ range n, x^j) 1
  rw [sub_self,sub_zero] at e
  simp_rw [← polynomial] at e
  rw [intervalIntegral.integral_finsetSum (by intros; exact (by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum (by intros; exact (by fun_prop : Continuous _).intervalIntegrable _ _)] at e
  simpa [intervalIntegral.integral_const_mul,integral_pow,harmonic] using e

lemma geometric (hn : 0 < n) (j : ℕ) (hj : j < n) :
    HasSum (fun t : ℕ => (1-(j+1:ℝ)/n)^t) (n*(1/(j+1:ℝ))) := by
  have h : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  have h₀ : 0 ≤ 1-(j+1:ℝ)/n := sub_nonneg.mpr ((div_le_one (by positivity)).mpr h)
  convert hasSum_geometric_of_lt_one h₀ (sub_lt_self _ (by positivity)) using 1
  rw [sub_sub_cancel,inv_div]
  ring

/-- prob.finite.coupons.proof-by-inclusion-exclusion. Sum geometric tails, then integrate. -/
theorem byInclusion (hn : 0 < n) : HasSum (tail n) (n * harmonic n) := by
  rw [← integrate,mul_sum,show tail n = _ from funext (inclusion hn)]
  apply hasSum_sum
  intro j hj
  rw [mul_left_comm]
  exact (geometric hn j (mem_range.mp hj)).mul_left _


-- j+1 missing kinds means k = n-j-1 kinds have already been collected.
def stage (j : ℕ) (S : Finset (Fin n)) : ℝ := if S.card = j+1 then 1 else 0
def a (n j t : ℕ) := E n t (stage j)

lemma recursion (j t : ℕ) :
    a n j (t+1) = ((n-(j+1:ℝ))/n)*a n j t + ((j+2:ℝ)/n)*a n (j+1) t := by
  unfold a
  rw [E,← scale,← scale,← addE]
  congr 1
  ext S
  unfold draw
  have e (i : Fin n) : stage j (S.erase i) =
      if i ∈ S then stage (j+1) S else stage j S := by
    by_cases h : i ∈ S
    · simp [stage,h,card_erase_of_mem h,show S.card-1 = j+1 ↔ S.card = j+1+1 by omega]
    · simp [h]
  simp_rw [e]
  rw [splitDraw]
  unfold stage
  split_ifs with h k
  · omega
  · rw [h]; push_cast; ring
  · rename_i hk; rw [hk]; push_cast; ring
  · ring

lemma finiteStage (hn : 0 < n) (j : ℕ) : Summable (a n j) := by
  have z (t : ℕ) : E n t (fun _ => 0) = 0 := by
    simpa using scale t 0 (fun _ : Finset (Fin n) => 1)
  apply Summable.of_nonneg_of_le _ _ ((geometric hn 0 hn).mul_left (n:ℝ)).summable
  · intro t
    rw [← z t]
    exact order t _ _ fun S => by unfold stage; split <;> norm_num
  · intro t
    have ub (S : Finset (Fin n)) : stage j S ≤ ∑ i : Fin n, missing {i} S := by
      simp only [missing,singleton_subset_iff,← sum_filter,filter_mem_eq_inter,univ_inter,
        sum_const,nsmul_eq_mul,mul_one,stage]
      split
      · rename_i h
        rw [h]; norm_cast; omega
      · positivity
    refine (order t _ _ ub).trans (le_of_eq ?_)
    rw [sumE (f := fun i => missing {i})]
    simp [miss hn]

lemma duration (hn : 0 < n) (j : ℕ) (hj : j < n) :
    HasSum (a n j) (n*(1/(j+1:ℝ))) := by
  let A (k : ℕ) := ∑' t, a n k t
  let rec total (k : ℕ) (hk : k < n) : ((k:ℝ)+1)*A k = n := by
    by_cases lastBound : k ≥ n
    · omega
    · have ih (l : ℕ) (_ : k < l) (hl : l < n) := total l hl
      have s := finiteStage hn k
      have shift := (hasSum_nat_add_iff' (f := a n k) 1).mpr s.hasSum
      simp only [sum_range_one,recursion] at shift
      have eq := shift.unique (((finiteStage hn k).hasSum.mul_left (((n:ℝ)-(k+1:ℝ))/n)).add
        ((finiteStage hn (k+1)).hasSum.mul_left (((k:ℝ)+2)/n)))
      change A k - a n k 0 = _ * A k + _ * A (k+1) at eq
      field_simp at eq
      by_cases last : n = k+1
      · have init : a n k 0 = 1 := by simp [a,E,stage,last]
        have empty : A (k+1) = 0 := by
          have h : stage (n := n) (k+1) = fun _ => 0 := by
            ext S
            have b : S.card ≤ n := by simpa using card_le_univ S
            simp [stage,show S.card ≠ k+1+1 by omega]
          have z (t) : a n (k+1) t = 0 := by
            unfold a
            rw [h]
            simpa using scale t 0 (fun _ : Finset (Fin n) => 1)
          simp [A,z]
        rw [init,empty] at eq
        linarith
      · have init : a n k 0 = 0 := by simp [a,E,stage,last]
        rw [init] at eq
        have r := ih (k+1) (by omega) (by omega)
        push_cast at r
        linarith
  termination_by n-k
  have e : A j = n*(1/(j+1:ℝ)) := by
    rw [← mul_div_assoc,mul_one,eq_div_iff (by positivity)]
    rw [mul_comm,total j hj]
  rw [← e]
  exact (finiteStage hn j).hasSum


/-- prob.finite.coupons.proof-by-stages. Add the durations for all positive missing counts. -/
theorem byStages (hn : 0 < n) : HasSum (tail n) (n * harmonic n) := by
  have partition (t : ℕ) : tail n t = ∑ j ∈ range n, a n j t := by
    unfold tail a
    rw [← sumE t (range n) (fun j => stage j)]
    congr 1
    ext S
    by_cases h : S = ∅
    · simp [stage,h]
    have pos := card_pos.mpr (ne_empty_iff_nonempty.mp h)
    have b : S.card ≤ n := by simpa using card_le_univ S
    rw [ite_eq_right h,sum_eq_single_of_mem (S.card-1) (mem_range.mpr (by omega))]
    · simp [stage,show S.card-1+1 = S.card by omega]
    · intro j _ hj
      simp [stage,show S.card ≠ j+1 by omega]
  rw [funext partition,harmonic,mul_sum]
  exact hasSum_sum fun j hj => duration hn j (mem_range.mp hj)
