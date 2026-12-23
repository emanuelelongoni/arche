import Arche.Lessons.YesNoFunctions.CubeEdges
import Arche.Lessons.YesNoFunctions.InfluenceCoefficients

/-! Total influence and the edges of the cube. Steps 1 and 2 are in `InfluenceCoefficients`;
here the border of a set is counted and compared with the edges inside the set. -/
namespace Arche.Lessons.YesNoFunctions.Influence
open Finset hiding inf
open Shared CubeEdges InfluenceCoefficients

variable {n : ℕ}

lemma twoSigns (a b : ℤˣ) : b ≠ a ↔ b = -a := by revert a b; decide

/-- The set `A` of the points with the value `1`. -/
noncomputable def yes (f : Cube (Fin n) → ℝ) : Finset (Cube (Fin n)) := univ.filter fun x => f x = 1

/-- The share `α = 2⁻ⁿ|A|`. -/
noncomputable def share (f : Cube (Fin n) → ℝ) : ℝ := (yes f).card / 2 ^ n

lemma mem_yes {f : Cube (Fin n) → ℝ} {x} : x ∈ yes f ↔ f x = 1 := by simp [yes]

/-- The points at which the coordinate `i` decides. -/
noncomputable def decisive (i : Fin n) (f : Cube (Fin n) → ℝ) : Finset (Cube (Fin n)) :=
  univ.filter fun x => f x ≠ f (Shared.flip i x)

/-- There are `2ⁿ Inf_i(f)` points with `f(x) ≠ f(x^{(i)})`. -/
lemma decisive_card {f : Cube (Fin n) → ℝ} (hf : YesNo f) (i : Fin n) :
    ((decisive i f).card : ℝ) = 2 ^ n * inf i f := by
  have h (x) : diff i f x ^ 2 = if f x ≠ f (Shared.flip i x) then 1 else 0 := by
    unfold diff
    rcases hf x with a | a <;> rcases hf (Shared.flip i x) with b | b <;> rw [a, b] <;> norm_num
  simp only [inf, h, ← prob_eq_mean, prob, Fintype.card_fin, decisive]
  field_simp

/-- They form pairs `{x, x^{(i)}}`, each with exactly one element in `A`. -/
lemma decisive_pairs {f : Cube (Fin n) → ℝ} (hf : YesNo f) (i : Fin n) :
    (decisive i f).card = 2 * ((yes f).filter fun x => Shared.flip i x ∈ (yes f)ᶜ).card := by
  have inA : (decisive i f).filter (fun x => f x = 1)
      = (yes f).filter fun x => Shared.flip i x ∈ (yes f)ᶜ := by
    ext x
    simp only [decisive, mem_filter, mem_univ, true_and, mem_compl, mem_yes]
    constructor
    · rintro ⟨a, b⟩; exact ⟨b, fun c => a (b.trans c.symm)⟩
    · rintro ⟨b, c⟩; exact ⟨fun a => c (a ▸ b), b⟩
  have other : ((decisive i f).filter fun x => ¬f x = 1).card
      = ((decisive i f).filter fun x => f x = 1).card := by
    refine card_nbij' (Shared.flip i) (Shared.flip i) ?_ ?_ (fun x _ => Shared.flip_flip i x) (fun x _ => Shared.flip_flip i x)
    · intro x hx
      simp only [decisive, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        Shared.flip_flip] at hx ⊢
      rcases hf (Shared.flip i x) with b | b
      · exact ⟨hx.1.symm, b⟩
      · exact absurd (((hf x).resolve_left hx.2).trans b.symm) hx.1
    · intro x hx
      simp only [decisive, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        Shared.flip_flip] at hx ⊢
      exact ⟨hx.1.symm, fun c => hx.1 (hx.2.trans c.symm)⟩
  rw [← card_filter_add_card_filter_not (s := decisive i f) (fun x => f x = 1), other, inA]
  ring

/-- Step 3: the number of pairs on the border of `A` is `2ⁿ⁻¹ I(f)`. -/
lemma border (hn : 1 ≤ n) {f : Cube (Fin n) → ℝ} (hf : YesNo f) :
    ((pairs (yes f) (yes f)ᶜ).card : ℝ) = 2 ^ (n - 1) * totalInf f := by
  have count : (pairs (yes f) (yes f)ᶜ).card
      = ∑ i, ((yes f).filter fun x => Shared.flip i x ∈ (yes f)ᶜ).card := by
    rw [pairs_card twoSigns]
    simp only [card_filter]
    exact sum_comm
  have two : (2 : ℝ) * (pairs (yes f) (yes f)ᶜ).card = 2 ^ n * totalInf f := by
    rw [count, totalInf, mul_sum]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← decisive_card hf, decisive_pairs hf]
    push_cast; ring
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ] at two
  simp only [Nat.add_sub_cancel]
  linarith

/-- Each element of `A` has `n` neighbours: `n|A| = 2e + b`. -/
lemma neighbours (A : Finset (Cube (Fin n))) :
    n * A.card = 2 * (edges A).card + (pairs A Aᶜ).card := by
  rw [← two_edges, pairs_card twoSigns, pairs_card twoSigns, ← sum_add_distrib,
    sum_const_nat (m := n), mul_comm]
  intro x _
  simp only [mem_compl]
  rw [card_filter_add_card_filter_not]; simp

/-- `|A| (n - log₂|A|) = 2ⁿ α log₂ (1/α)`. -/
lemma rewrite {f : Cube (Fin n) → ℝ} (hA : (yes f).Nonempty) :
    ((yes f).card : ℝ) * (n - Real.logb 2 (yes f).card)
      = 2 ^ n * (share f * Real.logb 2 (1 / share f)) := by
  have p : ((yes f).card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have l : Real.logb 2 (1 / share f) = n - Real.logb 2 (yes f).card := by
    rw [share, one_div_div, Real.logb_div (by positivity) p, Real.logb_pow]; simp
  rw [l, share]; field_simp

/-- `2ⁿ = 2ⁿ⁻¹·2`: the division at the end of step 4. -/
lemma halve (hn : 1 ≤ n) : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
  rw [← pow_succ]; congr 1; omega

/-- Step 4, the bound. -/
lemma lower (hn : 1 ≤ n) {f : Cube (Fin n) → ℝ} (hf : YesNo f) (hA : (yes f).Nonempty) :
    2 * share f * Real.logb 2 (1 / share f) ≤ totalInf f := by
  have e := bound_letters hn (Fintype.equivOfCardEq (by decide) : ℤˣ ≃ Bool) (yes f)
  have c : (n : ℝ) * (yes f).card = 2 * (edges (yes f)).card + (pairs (yes f) (yes f)ᶜ).card := by
    exact_mod_cast neighbours (yes f)
  have r := rewrite hA
  rw [border hn hf] at c
  rw [halve hn] at r
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 ^ (n - 1) by positivity)
  linarith

/-- Step 4, equality: each element of `A` has exactly `k` neighbours outside `A`. -/
lemma lower_eq (hn : 1 ≤ n) {f : Cube (Fin n) → ℝ} (hf : YesNo f) (K : Finset (Fin n))
    (c : Cube (Fin n)) (h : yes f = face K c) :
    totalInf f = 2 * share f * Real.logb 2 (1 / share f) := by
  have kn : K.card ≤ n := by simpa using card_le_univ K
  have size : (yes f).card = 2 ^ (n - K.card) := by
    rw [h, face_card (by decide), Fintype.card_fin]
  have hA : (yes f).Nonempty := card_pos.mp (by rw [size]; positivity)
  have b : (pairs (yes f) (yes f)ᶜ).card = (yes f).card * K.card := by
    rw [pairs_card twoSigns, h]
    refine sum_const_nat fun x hx => ?_
    simp only [mem_compl, change_face twoSigns hx, not_not, filter_univ_mem]
  have b' : ((pairs (yes f) (yes f)ᶜ).card : ℝ) = (yes f).card * K.card := by exact_mod_cast b
  have r := rewrite hA
  have l : Real.logb 2 (yes f).card = n - K.card := by
    rw [size]; push_cast; rw [Real.logb_pow, Nat.cast_sub kn]; simp
  rw [l, sub_sub_cancel, ← b', border hn hf, halve hn] at r
  refine mul_left_cancel₀ (show (2 : ℝ) ^ (n - 1) ≠ 0 by positivity) ?_
  linarith

/-- comb.boolean.influence.proof: parts (a), (b) and (c). -/
theorem influence (hn : 1 ≤ n) (f : Cube (Fin n) → ℝ) :
    ((∀ i S, coeff (diff i f) S = if i ∈ S then coeff f S else 0) ∧
      (∀ i, inf i f = ∑ S with i ∈ S, coeff f S ^ 2) ∧
      totalInf f = ∑ S : Finset (Fin n), (#S : ℝ) * coeff f S ^ 2) ∧
    (var f ≤ totalInf f ∧
      (var f = totalInf f ↔ ∀ S : Finset (Fin n), 2 ≤ #S → coeff f S = 0)) ∧
    (YesNo f → (yes f).Nonempty →
      ((pairs (yes f) (yes f)ᶜ).card : ℝ) = 2 ^ (n - 1) * totalInf f ∧
      2 * share f * Real.logb 2 (1 / share f) ≤ totalInf f ∧
      ∀ K c, yes f = face K c → totalInf f = 2 * share f * Real.logb 2 (1 / share f)) :=
  ⟨⟨fun i S => coeff_diff i f S, fun i => inf_eq i f, totalInf_eq f⟩,
    ⟨var_le_totalInf f, var_eq_totalInf_iff f⟩,
    fun hf hA => ⟨border hn hf, lower hn hf hA, lower_eq hn hf⟩⟩

end Arche.Lessons.YesNoFunctions.Influence
