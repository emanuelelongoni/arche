import Arche.Lessons.YesNoFunctions.Shared

/-! The majority of `2m + 1` votes has only small influences. -/
namespace Arche.Lessons.YesNoFunctions.Majority
open Finset hiding inf
open Shared

/-- The majority: `1` if the sum of the signs is positive, and `-1` otherwise. -/
noncomputable def maj {ι : Type*} [Fintype ι] (x : Cube ι) : ℝ :=
  if 0 < ∑ i, sgn (x i) then 1 else -1

lemma maj_yesNo {ι : Type*} [Fintype ι] : YesNo (maj : Cube ι → ℝ) := by
  intro x; unfold maj; split_ifs <;> simp

/-- The sum of the signs as an integer. -/
def total {ι : Type*} [Fintype ι] (x : Cube ι) : ℤ := ∑ i, (x i : ℤ)

lemma maj_eq {ι : Type*} [Fintype ι] (x : Cube ι) : maj x = if 0 < total x then 1 else -1 := by
  have : ∑ i, sgn (x i) = (total x : ℝ) := by simp [total, sgn]
  simp [maj, this]

/-- A sum of signs has the parity of their number. -/
lemma total_parity {k : ℕ} (x : Cube (Fin k)) : (total x - k) % 2 = 0 := by
  have : total x - k = ∑ i, ((x i : ℤ) - 1) := by simp [total]
  rw [this]
  refine Int.emod_eq_zero_of_dvd (dvd_sum fun i _ => ?_)
  rcases Int.units_eq_one_or (x i) with h | h <;> simp [h]

variable {m : ℕ}

/-- `f(-x) = -f(x)`, since the sum is odd. -/
lemma maj_neg (x : Cube (Fin (2 * m + 1))) : maj (-x) = -maj x := by
  have p := total_parity x
  have e : total (-x) = -total x := by simp [total]
  rw [maj_eq, maj_eq, e]
  push_cast at p
  by_cases h : 0 < total x
  · rw [ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_left (by omega), ite_eq_right h]; simp

lemma maj_mean : mean (maj : Cube (Fin (2 * m + 1)) → ℝ) = 0 := by
  have h := mean_equiv (Equiv.neg (Cube (Fin (2 * m + 1)))) maj
  simp only [Equiv.neg_apply, maj_neg, mean_neg] at h
  linarith

/-- The other `2m` signs. -/
def others (i : Fin (2 * m + 1)) (x : Cube (Fin (2 * m + 1))) : Cube (Fin (2 * m)) :=
  fun j => x (i.succAbove j)

lemma total_others (i : Fin (2 * m + 1)) (x : Cube (Fin (2 * m + 1))) :
    total x = x i + total (others i x) := Fin.sum_univ_succAbove _ i

/-- A change of `x_i` changes the majority if and only if the other signs have the sum `0`. -/
lemma decides (i : Fin (2 * m + 1)) (x : Cube (Fin (2 * m + 1))) :
    maj x ≠ maj (Shared.flip i x) ↔ total (others i x) = 0 := by
  have o : others i (Shared.flip i x) = others i x :=
    funext fun j => flip_ne (Fin.succAbove_ne i j) x
  have p := total_parity (others i x)
  rw [maj_eq, maj_eq, total_others i x, total_others i (Shared.flip i x), o, flip_self]
  push_cast at p
  rcases Int.units_eq_one_or (x i) with h | h <;> rw [h] <;> push_cast <;> split_ifs <;>
    norm_num <;> omega

/-- The points of the cube of dimension `2m` with sum `0` correspond to the sets of `m` places. -/
lemma balanced_card :
    (univ.filter fun y : Cube (Fin (2 * m)) => total y = 0).card = (2 * m).choose m := by
  have sum (y : Cube (Fin (2 * m))) :
      total y = 2 * (univ.filter fun j => y j = 1).card - 2 * m := by
    have one (j : Fin (2 * m)) : (y j : ℤ) = 2 * (if y j = 1 then 1 else 0) - 1 := by
      rcases Int.units_eq_one_or (y j) with h | h <;> simp [h]
    simp only [total]
    rw [sum_congr rfl fun j _ => one j, sum_sub_distrib, ← mul_sum]
    simp
  have key : (powersetCard m (univ : Finset (Fin (2 * m)))).card = (2 * m).choose m := by simp
  rw [← key]
  refine card_nbij' (fun y => univ.filter fun j => y j = 1) (fun S j => if j ∈ S then 1 else -1)
    ?_ ?_ ?_ ?_
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, sum] at hy
    simp only [mem_coe, mem_powersetCard, subset_univ,
      true_and]
    omega
  · intro S hS
    simp only [mem_coe, mem_powersetCard, subset_univ, true_and] at hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, sum]
    have : (univ.filter fun j => (if j ∈ S then (1 : ℤˣ) else -1) = 1) = S := by
      ext j; by_cases h : j ∈ S <;> simp [h]
    rw [this, hS]; ring
  · intro y _
    funext j
    rcases Int.units_eq_one_or (y j) with h | h <;> simp [h]
  · intro S _
    ext j; by_cases h : j ∈ S <;> simp [h]

/-- The number `a_m`. -/
noncomputable def a (m : ℕ) : ℝ := (2 * m).choose m / 4 ^ m

/-- All influences of the majority are equal to `a_m`. -/
lemma maj_inf (i : Fin (2 * m + 1)) : inf i (maj : Cube (Fin (2 * m + 1)) → ℝ) = a m := by
  have h (x : Cube (Fin (2 * m + 1))) :
      diff i maj x ^ 2 = if total (others i x) = 0 then 1 else 0 := by
    simp only [← decides]
    unfold diff
    rcases maj_yesNo x with u | u <;> rcases maj_yesNo (Shared.flip i x) with v | v <;> rw [u, v] <;>
      norm_num
  have count : (univ.filter fun x : Cube (Fin (2 * m + 1)) => total (others i x) = 0).card
      = 2 * (2 * m).choose m := by
    have two : (univ : Finset ℤˣ).card = 2 := by decide
    refine Eq.trans ?_ (congrArg₂ (· * ·) two balanced_card)
    rw [← card_product]
    refine card_equiv (Fin.insertNthEquiv (fun _ => ℤˣ) i).symm fun x => ?_
    have e : ((Fin.insertNthEquiv (fun _ => ℤˣ) i).symm x).2 = others i x := rfl
    simp only [mem_filter, mem_univ, true_and, mem_product, e]
  simp only [inf, h, ← prob_eq_mean, prob, count, Fintype.card_fin, a]
  rw [pow_succ, pow_mul]
  push_cast
  norm_num
  field_simp

lemma a_zero : a 0 = 1 := by simp [a]

lemma a_succ (m : ℕ) : a (m + 1) = (2 * (m + 1) - 1) / (2 * (m + 1)) * a m := by
  have h : ((m : ℝ) + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have p : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [a, a, pow_succ]
  field_simp
  linarith

/-- `(2m+1) a_m² ≤ 1`, by induction. -/
lemma a_sq (m : ℕ) : (2 * m + 1) * a m ^ 2 ≤ 1 := by
  induction m with
  | zero => simp [a_zero]
  | succ m ih =>
    push_cast
    have e : (2 * ((m : ℝ) + 1) + 1) * a (m + 1) ^ 2
        = (2 * (m + 1) + 1) * (2 * (m + 1) - 1) / (2 * (m + 1)) ^ 2
          * ((2 * (m + 1) - 1) * a m ^ 2) := by
      rw [a_succ]; field_simp
    have q : (2 * ((m : ℝ) + 1) + 1) * (2 * (m + 1) - 1) / (2 * (m + 1)) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have s : 0 ≤ (2 * ((m : ℝ) + 1) - 1) * a m ^ 2 :=
      mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) m; linarith) (sq_nonneg _)
    calc _ ≤ 1 * ((2 * ((m : ℝ) + 1) - 1) * a m ^ 2) := e ▸ mul_le_mul_of_nonneg_right q s
      _ = (2 * m + 1) * a m ^ 2 := by ring
      _ ≤ 1 := ih

lemma a_le (m : ℕ) : a m ≤ 1 / √(2 * m + 1) := by
  have p : (0 : ℝ) < 2 * m + 1 := by positivity
  rw [le_div_iff₀ (Real.sqrt_pos.mpr p)]
  refine le_of_sq_le_sq ?_ zero_le_one |> fun h => h
  rw [mul_pow, Real.sq_sqrt p.le]
  linarith [a_sq m]

/-- The example: all influences of the majority are less than `c` once `2m + 1 > 1/c²`. -/
theorem example_small {c : ℝ} (hc : 0 < c) (hm : 1 / c ^ 2 < 2 * m + 1) :
    YesNo (maj : Cube (Fin (2 * m + 1)) → ℝ) ∧ mean (maj : Cube (Fin (2 * m + 1)) → ℝ) = 0 ∧
      ∀ i, inf i (maj : Cube (Fin (2 * m + 1)) → ℝ) = (2 * m).choose m / 4 ^ m ∧
        inf i (maj : Cube (Fin (2 * m + 1)) → ℝ) ≤ 1 / √(2 * m + 1) ∧
        inf i (maj : Cube (Fin (2 * m + 1)) → ℝ) < c := by
  refine ⟨maj_yesNo, maj_mean, fun i => ⟨maj_inf i, maj_inf i ▸ a_le m, ?_⟩⟩
  rw [maj_inf]
  refine (a_le m).trans_lt ?_
  have p : (0 : ℝ) < 2 * m + 1 := by positivity
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr p)]
  have : 1 / c < √(2 * m + 1) := Real.lt_sqrt_of_sq_lt (by rwa [div_pow, one_pow])
  rwa [div_lt_iff₀ hc, mul_comm] at this

/-- comb.boolean.false-majority.witness: no number `c > 0` has the property in the claim. -/
theorem refuted : ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ f : Cube (Fin n) → ℝ,
    YesNo f → mean f = 0 → ∃ i, c ≤ inf i f := by
  rintro ⟨c, hc, claim⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c ^ 2)
  obtain ⟨y, e, small⟩ := example_small (m := m) hc (by
    have := Nat.cast_nonneg (α := ℝ) m; linarith)
  obtain ⟨i, hi⟩ := claim (2 * m + 1) (by omega) maj y e
  exact absurd hi (not_le.mpr (small i).2.2)

end Arche.Lessons.YesNoFunctions.Majority
