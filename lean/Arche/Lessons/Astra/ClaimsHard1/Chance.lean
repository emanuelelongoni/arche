import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two counts of the same satisfaction relation, with different variables fixed. -/
namespace Arche.Lessons.Astra.ClaimsHard1.Chance
open Filter Topology Finset
open scoped Classical

abbrev Invite (n : ℕ) := Fin n → Bool
abbrev Triple (n : ℕ) := Fin 3 ↪ Fin n
abbrev Signs := Fin 3 → Bool

variable {n m : ℕ}

/-- True means an invitation, false means staying at home, both in a wish and in a decision. -/
def Content (x : Invite n) (g : Triple n) (b : Signs) : Prop := ∃ j, x (g j) = b j

def Satisfies (x : Invite n) (g : Fin m → Triple n) (b : Fin m → Signs) : Prop :=
  ∀ i, Content x (g i) (b i)

private theorem unhappy (g : Triple n) (b : Signs) :
    8 * (univ.filter fun x => ¬ Content x g b).card ≤ 2^n := by
  let A := univ.filter fun x => ¬ Content x g b
  let S := univ.map g
  let f : A → (↥(Sᶜ) → Bool) := fun x i => x.val i.val
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      have hx : x.val (g j) ≠ b j := fun e => (mem_filter.mp x.property).2 ⟨j,e⟩
      have hy : y.val (g j) ≠ b j := fun e => (mem_filter.mp y.property).2 ⟨j,e⟩
      cases e : x.val (g j) <;> cases e' : y.val (g j) <;> cases e'' : b j <;>
        simp_all only [ne_eq, not_true_eq_false]
    · exact congrFun h ⟨i,mem_compl.mpr hi⟩
  have hc := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, card_compl, Fintype.card_fin,
    S, card_map, card_univ] at hc
  have hn : 3 ≤ n := by simpa using Fintype.card_le_of_injective g g.injective
  calc
    _ ≤ 2^3 * 2^(n-3) := Nat.mul_le_mul_left 8 hc
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hn]

/-- Each of the at most seven cards excludes at most an eighth of the invitations. -/
theorem seven_cards (g : Fin m → Triple n) (b : Fin m → Signs) (hm : m ≤ 7) :
    ∃ x, Satisfies x g b := by
  classical
  by_contra h
  let bad (i : Fin m) := univ.filter fun x => ¬ Content x (g i) (b i)
  have all : (univ : Finset (Invite n)) ⊆ univ.biUnion bad := by
    intro x _
    by_contra hx
    apply h
    refine ⟨x,fun i => ?_⟩
    by_contra hi
    exact hx (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  have hc : 2^n ≤ ∑ i, (bad i).card := by
    simpa [Invite, Fintype.card_fun] using (card_le_card all).trans card_biUnion_le
  have : 8 * 2^n ≤ 7 * 2^n := calc
    _ ≤ 8 * ∑ i, (bad i).card := Nat.mul_le_mul_left _ hc
    _ = ∑ i, 8 * (bad i).card := mul_sum _ _ _
    _ ≤ ∑ _i : Fin m, 2^n := sum_le_sum fun i _ => unhappy (g i) (b i)
    _ = m * 2^n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hm
  have : 0 < (2 : ℕ)^n := by positivity
  omega

private theorem signs_count (x : Invite n) (g : Fin m → Triple n) :
    (univ.filter fun b => Satisfies x g b).card = 7^m := by
  let fail (i : Fin m) : Signs := fun j => !(x (g i j))
  have eq : (univ.filter fun b => Satisfies x g b) =
      Fintype.piFinset (fun i => univ.erase (fail i)) := by
    ext b
    rw [mem_filter]
    simp [Satisfies, Content, funext_iff]
    refine forall_congr' fun i => exists_congr fun j => ?_
    unfold fail
    cases x (g i j) <;> cases b i j <;> decide
  rw [eq, Fintype.card_piFinset]
  simp [card_erase_of_mem, Signs]

private theorem union_bound (g : Fin m → Triple n) :
    (univ.filter fun b => ∃ x, Satisfies x g b).card ≤ 2^n * 7^m := by
  let good (x : Invite n) := univ.filter fun b => Satisfies x g b
  have eq : (univ.filter fun b => ∃ x, Satisfies x g b) = univ.biUnion good := by
    ext b
    simp [good]
  rw [eq]
  apply card_biUnion_le.trans
  simp [good, signs_count, Invite]

/-- Count the sign arrays with a solution, conditional on all guest triples.
There are eight equally likely sign choices per card, independently. -/
noncomputable def conditional (g : Fin m → Triple n) : ℝ :=
  ((univ.filter fun b => ∃ x, Satisfies x g b).card : ℝ) / (8:ℝ)^m

/-- The number of cards is rounded up. -/
noncomputable def count (n : ℕ) := ⌈(5.2 : ℝ) * n⌉₊

private theorem small (n : ℕ) :
    (2:ℝ)^n * (7/8:ℝ)^(count n) ≤ (999/1000:ℝ)^n := by
  have hn : 26*n ≤ count n * 5 := by
    have h : (5.2:ℝ) * n ≤ count n := Nat.le_ceil _
    exact_mod_cast (show (26:ℝ) * n ≤ count n * 5 by linarith)
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm n 5]
  calc
    _ ≤ (2:ℝ)^(5*n) * (7/8:ℝ)^(26*n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ ≤ _ := by
      rw [pow_mul, pow_mul, ← mul_pow, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

/-- Even an arbitrary joint distribution on the triples works. Given them, all
sign arrays are equiprobable. For n below three there need not be such a law. -/
theorem many_cards (w : ∀ n : ℕ, (Fin (count n) → Triple n) → ℝ)
    (nonneg : ∀ n ≥ 3, ∀ g, 0 ≤ w n g)
    (prob : ∀ n ≥ 3, ∑ g, w n g = 1) :
    Tendsto (fun n => ∑ g, w n g * conditional g) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (999/1000:ℝ) by norm_num) (by norm_num)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    apply sum_nonneg
    intro g _
    exact mul_nonneg (nonneg n hn g) (by unfold conditional; positivity)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    calc
      _ ≤ ∑ g, w n g * ((2:ℝ)^n * (7/8:ℝ)^(count n)) := by
        refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (nonneg n hn g)
        rw [conditional, div_pow, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast union_bound g
      _ ≤ _ := by rw [← sum_mul, prob n hn, one_mul]; exact small n

end Arche.Lessons.Astra.ClaimsHard1.Chance
