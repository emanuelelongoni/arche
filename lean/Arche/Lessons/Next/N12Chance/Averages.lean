import Mathlib
import Arche.Lessons.FiniteChance.Space

/-! Expectations as averages, and the average seen from inside. -/

noncomputable section
namespace Arche.Lessons.Next.N12Chance.Averages
open Finset Arche.Lessons.FiniteChance.Space

variable {Ω : Type} [Fintype Ω]

/-- The function that is `1` on `A` and `0` elsewhere. -/
def ind [DecidableEq Ω] (A : Finset Ω) : Ω → ℝ := fun ω => if ω ∈ A then 1 else 0

/-! ### The functional -/

/-- Step 1: from weights to a rule. -/
theorem functional_a [DecidableEq Ω] (p : Law Ω) :
    IsLinearMap ℝ (E p) ∧ E p (ind univ) = 1 ∧ (∀ X : Ω → ℝ, (∀ ω, 0 ≤ X ω) → 0 ≤ E p X) ∧
      ∀ A : Finset Ω, ∑ ω ∈ A, p.w ω = E p (ind A) := by
  refine ⟨⟨fun X Y => ?_, fun c X => ?_⟩, ?_, fun X h => ?_, fun A => ?_⟩
  · simp [E, add_mul, sum_add_distrib]
  · simp [E, mul_sum, mul_assoc]
  · simp [E, ind, p.total]
  · exact sum_nonneg fun ω _ => mul_nonneg (h ω) (p.pos ω)
  · simp [E, ind]

/-- Every function is a combination of the functions that see one outcome. -/
lemma decompose [DecidableEq Ω] (X : Ω → ℝ) : X = ∑ ω, X ω • ind {ω} := by
  funext i
  simp [ind, Finset.sum_apply]

/-- Step 2: from a rule to weights. -/
theorem functional_b [DecidableEq Ω] (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (one : L (ind univ) = 1)
    (pos : ∀ X : Ω → ℝ, (∀ ω, 0 ≤ X ω) → 0 ≤ L X) :
    (∃! p : Law Ω, ∀ X, E p X = L X) ∧
      ∀ p : Law Ω, (∀ X, E p X = L X) → ∀ ω, p.w ω = L (ind {ω}) := by
  have weights : ∀ p : Law Ω, (∀ X, E p X = L X) → ∀ ω, p.w ω = L (ind {ω}) := by
    intro p h ω
    rw [← h, ← (functional_a p).2.2.2 {ω}, sum_singleton]
  refine ⟨?_, weights⟩
  have nonneg : ∀ ω, 0 ≤ L (ind {ω}) := fun ω => pos _ fun i => by
    unfold ind; split <;> norm_num
  have total : ∑ ω, L (ind {ω}) = 1 := by
    rw [← map_sum, ← one]
    congr 1
    funext i
    simp [ind, Finset.sum_apply]
  refine ⟨⟨fun ω => L (ind {ω}), nonneg, total⟩, fun X => ?_, fun q hq => ?_⟩
  · conv_rhs => rw [decompose X, map_sum]
    simp [E]
  · have := funext (weights q hq)
    cases q
    simp_all

/-- Step 3: the balance, and the bounds by the least and the greatest value. -/
theorem functional_c [Nonempty Ω] (p : Law Ω) (X : Ω → ℝ) :
    (∀ m : ℝ, ∑ ω, (X ω - m) * p.w ω = 0 ↔ m = E p X) ∧
      univ.inf' univ_nonempty X ≤ E p X ∧ E p X ≤ univ.sup' univ_nonempty X := by
  classical
  have shift : ∀ m : ℝ, ∑ ω, (X ω - m) * p.w ω = E p X - m := fun m => by
    simp [E, sub_mul, sum_sub_distrib, ← mul_sum, p.total]
  refine ⟨fun m => ?_, ?_, ?_⟩
  · rw [shift, sub_eq_zero, eq_comm]
  · have h := (functional_a p).2.2.1 (fun ω => X ω - univ.inf' univ_nonempty X)
      fun ω => sub_nonneg.2 (inf'_le _ (mem_univ ω))
    have s := shift (univ.inf' univ_nonempty X)
    unfold E at h
    linarith
  · have h := (functional_a p).2.2.1 (fun ω => univ.sup' univ_nonempty X - X ω)
      fun ω => sub_nonneg.2 (le_sup' _ (mem_univ ω))
    have s := shift (univ.sup' univ_nonempty X)
    have e : ∑ ω, (univ.sup' univ_nonempty X - X ω) * p.w ω =
        -∑ ω, (X ω - univ.sup' univ_nonempty X) * p.w ω := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun ω _ => by ring
    unfold E at h
    linarith

/-- `prob.chance.functional.proof`: all three parts. -/
theorem functional [DecidableEq Ω] [Nonempty Ω] :
    (∀ p : Law Ω, IsLinearMap ℝ (E p) ∧ E p (ind univ) = 1 ∧
      (∀ X : Ω → ℝ, (∀ ω, 0 ≤ X ω) → 0 ≤ E p X) ∧
      ∀ A : Finset Ω, ∑ ω ∈ A, p.w ω = E p (ind A)) ∧
    (∀ L : (Ω → ℝ) →ₗ[ℝ] ℝ, L (ind univ) = 1 → (∀ X : Ω → ℝ, (∀ ω, 0 ≤ X ω) → 0 ≤ L X) →
      (∃! p : Law Ω, ∀ X, E p X = L X) ∧
        ∀ p : Law Ω, (∀ X, E p X = L X) → ∀ ω, p.w ω = L (ind {ω})) ∧
    (∀ (p : Law Ω) (X : Ω → ℝ),
      (∀ m : ℝ, ∑ ω, (X ω - m) * p.w ω = 0 ↔ m = E p X) ∧
        univ.inf' univ_nonempty X ≤ E p X ∧ E p X ≤ univ.sup' univ_nonempty X) :=
  ⟨functional_a, functional_b, functional_c⟩

/-! ### Asking inside -/

/-- Step 1: the new weights `N(ω) P(ω) / E(N)` are at least `0` and have the sum `1`. -/
def inside (p : Law Ω) (N : Ω → ℝ) (h : ∀ ω, 0 ≤ N ω) (pos : 0 < E p N) : Law Ω where
  w ω := N ω * p.w ω / E p N
  pos ω := div_nonneg (mul_nonneg (h ω) (p.pos ω)) pos.le
  total := by
    rw [← sum_div]
    exact div_self pos.ne'

lemma variance_nonneg (p : Law Ω) (N : Ω → ℝ) : 0 ≤ variance p N :=
  sum_nonneg fun ω _ => mul_nonneg (sq_nonneg _) (p.pos ω)

/-- Step 2: the new average. -/
lemma inside_mean (p : Law Ω) (N : Ω → ℝ) (h : ∀ ω, 0 ≤ N ω) (pos : 0 < E p N) :
    E (inside p N h pos) N = E p (fun ω => N ω ^ 2) / E p N ∧
      E p (fun ω => N ω ^ 2) / E p N = E p N + variance p N / E p N := by
  constructor
  · conv_lhs => unfold E
    conv_rhs => enter [1]; unfold E
    rw [sum_div]
    exact sum_congr rfl fun ω _ => by simp only [inside]; ring
  · rw [varIdentity]
    field_simp
    ring

/-- Step 3: the variance is `0` exactly if there is one value on the outcomes of positive weight. -/
lemma variance_zero (p : Law Ω) (N : Ω → ℝ) :
    variance p N = 0 ↔ ∀ ω ω', 0 < p.w ω → 0 < p.w ω' → N ω = N ω' := by
  constructor
  · intro z
    have each := (sum_eq_zero_iff_of_nonneg fun ω _ =>
      mul_nonneg (sq_nonneg (N ω - E p N)) (p.pos ω)).1 z
    have value : ∀ ω, 0 < p.w ω → N ω = E p N := fun ω hω => by
      rcases mul_eq_zero.1 (each ω (mem_univ ω)) with a | a
      · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 a)
      · exact absurd a hω.ne'
    exact fun ω ω' a b => (value ω a).trans (value ω' b).symm
  · intro same
    obtain ⟨o, -, ho⟩ : ∃ o ∈ univ, 0 < p.w o := by
      by_contra! none
      have := sum_nonpos none
      rw [p.total] at this
      linarith
    have term : ∀ ω, N ω * p.w ω = N o * p.w ω := fun ω => by
      rcases (p.pos ω).eq_or_lt with a | a
      · simp [← a]
      · rw [same ω o a ho]
    have mean : E p N = N o := by
      unfold E
      rw [sum_congr rfl fun ω _ => term ω, ← mul_sum, p.total, mul_one]
    refine sum_eq_zero fun ω _ => ?_
    rcases (p.pos ω).eq_or_lt with a | a
    · simp [← a]
    · simp [mean, same ω o a ho]

/-- The four relations of `prob.chance.asking-inside`. -/
theorem inside_average (p : Law Ω) (N : Ω → ℝ) (h : ∀ ω, 0 ≤ N ω) (pos : 0 < E p N) :
    E (inside p N h pos) N = E p (fun ω => N ω ^ 2) / E p N ∧
      E (inside p N h pos) N = E p N + variance p N / E p N ∧
      E p N ≤ E (inside p N h pos) N ∧
      (E (inside p N h pos) N = E p N ↔ ∀ ω ω', 0 < p.w ω → 0 < p.w ω' → N ω = N ω') := by
  obtain ⟨a, b⟩ := inside_mean p N h pos
  refine ⟨a, a.trans b, ?_, ?_⟩
  · rw [a, b]
    exact le_add_of_nonneg_right (div_nonneg (variance_nonneg p N) pos.le)
  · rw [a, b, ← variance_zero, add_eq_left, div_eq_zero_iff, or_iff_left pos.ne']

/-- Step 4: every member `m` belongs to the one group `g m`, and not all groups are empty. -/
theorem choose_member [Nonempty Ω] [DecidableEq Ω] {M : Type} [Fintype M] [Nonempty M] (g : M → Ω) :
    let N : Ω → ℝ := fun ω => #{m | g m = ω}
    ∃ (h : ∀ ω, 0 ≤ N ω) (pos : 0 < E (uniform Ω) N), ∀ ω,
      (inside (uniform Ω) N h pos).w ω = P (uniform M) (fun m => g m = ω) := by
  intro N
  have sum : ∑ ω, N ω = Fintype.card M := by
    have := card_eq_sum_card_fiberwise (f := g) (s := univ) (t := univ) (by simp)
    simp only [N]
    exact_mod_cast this.symm
  have r : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have M0 : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have mean : E (uniform Ω) N = Fintype.card M / Fintype.card Ω := by rw [uniformE, sum]
  refine ⟨fun ω => Nat.cast_nonneg _, by rw [mean]; positivity, fun ω => ?_⟩
  have right : P (uniform M) (fun m => g m = ω) = N ω / Fintype.card M := by
    unfold P
    rw [uniformE]
    congr 1
    simp only [N]
    rw [← sum_boole]
    refine sum_congr rfl fun m _ => ?_
    by_cases e : g m = ω <;> simp [e]
  have left : (inside (uniform Ω) N (fun _ => Nat.cast_nonneg _) (by rw [mean]; positivity)).w ω =
      N ω * (Fintype.card Ω : ℝ)⁻¹ / E (uniform Ω) N := rfl
  rw [right, left, mean]
  field_simp

/-- `prob.chance.asking-inside.proof`: the new weights are a probability (`inside`), the formulas,
the case of equality, and the choice of a member. -/
theorem asking_inside :
    (∀ (p : Law Ω) (N : Ω → ℝ) (_ : ∀ ω, 0 ≤ N ω) (_ : 0 < E p N),
      ∃ q : Law Ω, (∀ ω, q.w ω = N ω * p.w ω / E p N) ∧
        E q N = E p (fun ω => N ω ^ 2) / E p N ∧
        E q N = E p N + variance p N / E p N ∧ E p N ≤ E q N ∧
        (E q N = E p N ↔ ∀ ω ω', 0 < p.w ω → 0 < p.w ω' → N ω = N ω')) ∧
    ∀ [Nonempty Ω] [DecidableEq Ω] (M : Type) [Fintype M] [Nonempty M] (g : M → Ω),
      let N : Ω → ℝ := fun ω => #{m | g m = ω}
      0 < E (uniform Ω) N ∧ ∀ ω,
        N ω * (uniform Ω).w ω / E (uniform Ω) N = P (uniform M) (fun m => g m = ω) := by
  refine ⟨fun p N h pos => ⟨inside p N h pos, fun _ => rfl, inside_average p N h pos⟩, ?_⟩
  intro _ _ M _ _ g N
  obtain ⟨h, pos, eq⟩ := choose_member g
  exact ⟨pos, eq⟩

/-! ### Two buses -/

/-- The numbers of children on the two buses. -/
def load : Fin 2 → ℝ := ![10, 90]

/-- The bus of each of the hundred children. -/
def bus : Fin 10 ⊕ Fin 90 → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)

/-- `prob.chance.eg-two-buses`. -/
theorem two_buses :
    -- the loads, the average of the company and the average answer of the children
    (∀ b, load b = #{c | bus c = b}) ∧ E (uniform (Fin 2)) load = 50 ∧
    E (uniform (Fin 10 ⊕ Fin 90)) (fun c => load (bus c)) = 82 ∧
    -- the two weights of the company, and the two weights of the children
    (∀ b, (uniform (Fin 2)).w b = 1 / 2) ∧
    P (uniform (Fin 10 ⊕ Fin 90)) (fun c => bus c = 0) = 1 / 10 ∧
    P (uniform (Fin 10 ⊕ Fin 90)) (fun c => bus c = 1) = 9 / 10 ∧
    -- the variance and the check of the formula
    variance (uniform (Fin 2)) load = 1600 ∧ (50 : ℝ) + 1600 / 50 = 82 ∧
    -- two buses with 50 children each
    (∀ h pos, E (inside (uniform (Fin 2)) (fun _ => 50) h pos) (fun _ => 50) =
      E (uniform (Fin 2)) (fun _ => 50)) ∧
    -- from the averages 50 and 82 alone one finds the variance and the two loads
    (∀ (N : Fin 2 → ℝ) (h : ∀ b, 0 ≤ N b) (pos : 0 < E (uniform (Fin 2)) N),
      E (uniform (Fin 2)) N = 50 → E (inside (uniform (Fin 2)) N h pos) N = 82 →
      variance (uniform (Fin 2)) N = 1600 ∧ |N 0 - N 1| = 80) := by
  have mean : E (uniform (Fin 2)) load = 50 := by
    rw [uniformE]; norm_num [load]
  refine ⟨?_, mean, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · intro b
    fin_cases b
    · have : #{c | bus c = 0} = 10 := by decide
      simp [load, this]
    · have : #{c | bus c = 1} = 90 := by decide
      simp [load, this]
  · rw [uniformE]; norm_num [load, bus, Fintype.sum_sum_type]
  · intro b; simp [uniform]
  · unfold P; rw [uniformE]; norm_num [bus, Fintype.sum_sum_type]
  · unfold P; rw [uniformE]; norm_num [bus, Fintype.sum_sum_type]
  · unfold variance; rw [mean, uniformE]; norm_num [load]
  · intro h pos
    exact (inside_average _ _ h pos).2.2.2.2 fun _ _ _ _ => rfl
  · intro N h pos m i
    have f := (inside_average _ N h pos).2.1
    rw [m, i] at f
    have v : variance (uniform (Fin 2)) N = 1600 := by linarith
    refine ⟨v, ?_⟩
    unfold variance at v
    rw [m, uniformE] at v
    rw [uniformE] at m
    simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat] at v m
    have e : N 1 = 100 - N 0 := by linarith
    rw [e] at v ⊢
    have s : (N 0 - (100 - N 0)) ^ 2 = 80 ^ 2 := by nlinarith
    simpa using (sq_eq_sq_iff_abs_eq_abs _ _).1 s

end Arche.Lessons.Next.N12Chance.Averages
