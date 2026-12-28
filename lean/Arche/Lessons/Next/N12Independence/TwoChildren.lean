import Arche.Lessons.Next.N12Independence.Shared

/-!
# One of them is a girl
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Independence.TwoChildren
open Shared Finset
open scoped ENNReal

variable {Ω : Type} (p : Space Ω)

/-- If a variable has finitely many values with equal chances `c`, chances are found by counting. -/
theorem count {S : Type} [DecidableEq S] (X : Ω → S) (c : ℝ≥0∞)
    (h : ∀ s, P p {ω | X ω = s} = c) (F : Finset S) : P p {ω | X ω ∈ F} = #F * c := by
  classical
  have := P_preimage p X (F : Set S)
  simp only [Finset.mem_coe] at this
  rw [this, tsum_eq_sum (s := F) fun s hs => by simp [hs],
    sum_congr rfl fun s hs => by rw [Set.indicator_of_mem (Finset.mem_coe.mpr hs), h]]
  simp

/-- A conditional chance is then a quotient of two numbers of outcomes. -/
theorem quotient {S : Type} [DecidableEq S] (X : Ω → S) (c : ℝ≥0∞) (c0 : c ≠ 0) (c1 : c ≠ ∞)
    (h : ∀ s, P p {ω | X ω = s} = c) (F G : Finset S) :
    Shared.cond p {ω | X ω ∈ F} {ω | X ω ∈ G} = (#(F ∩ G) : ℝ≥0∞) / #G := by
  have : {ω | X ω ∈ F} ∩ {ω | X ω ∈ G} = {ω | X ω ∈ F ∩ G} := by ext ω; simp
  rw [Shared.cond, this, count p X c h, count p X c h, ENNReal.mul_div_mul_right _ _ c0 c1]

variable (elder younger : Ω → Bool)

/-- Each child is a girl (`true`) or a boy with the chance 1/2, independently of the other. -/
structure Family : Prop where
  half_elder : ∀ b, P p {ω | elder ω = b} = 2⁻¹
  half_younger : ∀ b, P p {ω | younger ω = b} = 2⁻¹
  indep : Indep p elder younger

/-- The child met, the elder one for `true`: each with the chance 1/2, whatever the two are. -/
def Meets (met : Ω → Bool) : Prop :=
  ∀ e y m, P p {ω | (elder ω = e ∧ younger ω = y) ∧ met ω = m} =
    P p {ω | elder ω = e ∧ younger ω = y} * 2⁻¹

/-- The family has the elder child `e` and the younger child `y`. -/
def Is (e y : Bool) : Set Ω := {ω | elder ω = e ∧ younger ω = y}

/-- The parents say yes: there is at least one girl. -/
def Yes : Set Ω := {ω | elder ω = true ∨ younger ω = true}

/-- The child met is a girl. -/
def SeesGirl (met : Ω → Bool) : Set Ω :=
  {ω | (if met ω = true then elder ω else younger ω) = true}

theorem half_half : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
  rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num

theorem quarter_half : (4⁻¹ : ℝ≥0∞) * 2⁻¹ = 8⁻¹ := by
  rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num

variable {elder younger}

/-- The four outcomes have the chance 1/4 each. -/
theorem quarter (f : Family p elder younger) (e y : Bool) : P p (Is elder younger e y) = 4⁻¹ := by
  rw [Is, f.indep, f.half_elder, f.half_younger, half_half]

theorem quarter' (f : Family p elder younger) (s : Bool × Bool) :
    P p {ω | (elder ω, younger ω) = s} = 4⁻¹ := by
  rw [← quarter p f s.1 s.2]
  exact congrArg _ (Set.ext fun ω => Prod.ext_iff)

/-- Step 1. The elder one is a girl. -/
theorem part_a (f : Family p elder younger) :
    Shared.cond p (Is elder younger true true) {ω | elder ω = true} = 2⁻¹ := by
  have h := quotient p (fun ω => (elder ω, younger ω)) 4⁻¹ (by simp) (by simp) (quarter' p f)
    {(true, true)} {(true, true), (true, false)}
  have a : {ω | (elder ω, younger ω) ∈ ({(true, true)} : Finset (Bool × Bool))} =
      Is elder younger true true := by ext ω; simp [Is]
  have b : {ω | (elder ω, younger ω) ∈ ({(true, true), (true, false)} : Finset (Bool × Bool))} =
      {ω | elder ω = true} := by
    ext ω; cases h1 : elder ω <;> cases h2 : younger ω <;> simp [h1, h2]
  rw [a, b] at h
  rw [h, show #(({(true, true)} : Finset (Bool × Bool)) ∩ {(true, true), (true, false)}) = 1 by decide,
    show #({(true, true), (true, false)} : Finset (Bool × Bool)) = 2 by decide]
  simp

/-- The answer yes: `GG`, `GB`, `BG`. -/
def yes : Finset (Bool × Bool) := {(true, true), (true, false), (false, true)}

theorem yes_eq : {ω | (elder ω, younger ω) ∈ yes} = Yes (elder := elder) (younger := younger) := by
  ext ω; cases h1 : elder ω <;> cases h2 : younger ω <;> simp [h1, h2, yes, Yes]

/-- Step 2. After the answer yes, each of the three families has the chance 1/3. -/
theorem part_b (f : Family p elder younger) (e y : Bool) (h : (e, y) ∈ yes) :
    Shared.cond p (Is elder younger e y) (Yes elder younger) = 3⁻¹ := by
  have q := quotient p (fun ω => (elder ω, younger ω)) 4⁻¹ (by simp) (by simp) (quarter' p f)
    {(e, y)} yes
  have a : {ω | (elder ω, younger ω) ∈ ({(e, y)} : Finset (Bool × Bool))} =
      Is elder younger e y := by ext ω; simp [Is]
  rw [a, yes_eq] at q
  rw [q, singleton_inter_of_mem h, show #yes = 3 by decide]
  simp

variable {met : Ω → Bool}

/-- The eight outcomes have the chance 1/8 each. -/
theorem eighth (f : Family p elder younger) (m : Meets p elder younger met)
    (s : (Bool × Bool) × Bool) : P p {ω | ((elder ω, younger ω), met ω) = s} = 8⁻¹ := by
  have := m s.1.1 s.1.2 s.2
  rw [← Is, quarter p f, quarter_half] at this
  rw [← this]
  exact congrArg _ (Set.ext fun ω => by simp [Prod.ext_iff])

/-- The four outcomes in which a girl is met. -/
def girlMet : Finset ((Bool × Bool) × Bool) :=
  {((true, true), true), ((true, true), false), ((true, false), true), ((false, true), false)}

theorem girlMet_eq :
    {ω | ((elder ω, younger ω), met ω) ∈ girlMet} = SeesGirl elder younger met := by
  ext ω
  cases h1 : elder ω <;> cases h2 : younger ω <;> cases h3 : met ω <;>
    simp [h1, h2, h3, girlMet, SeesGirl]

/-- The two outcomes of one family. -/
def both (e y : Bool) : Finset ((Bool × Bool) × Bool) := {((e, y), true), ((e, y), false)}

theorem both_eq (e y : Bool) :
    {ω | ((elder ω, younger ω), met ω) ∈ both e y} = Is elder younger e y := by
  ext ω; cases h3 : met ω <;> simp [h3, both, Is]

theorem met_counts : (∀ e y, #(both e y) = 2) ∧ ∀ e y, e ≠ y →
    (e, y) ∈ yes ∧ (e = true ∨ y = true) ∧ #(girlMet ∩ both e y) = 1 ∧
    #(both e y ∩ girlMet) = 1 := by decide

theorem met_quotients (f : Family p elder younger) (m : Meets p elder younger met) (e y : Bool) :
    Shared.cond p (Is elder younger e y) (SeesGirl elder younger met) =
      (#(both e y ∩ girlMet) : ℝ≥0∞) / 4 ∧
    Shared.cond p (SeesGirl elder younger met) (Is elder younger e y) =
      (#(girlMet ∩ both e y) : ℝ≥0∞) / 2 := by
  have q := quotient p (fun ω => ((elder ω, younger ω), met ω)) 8⁻¹ (by simp) (by simp)
    (eighth p f m)
  have q1 := q (both e y) girlMet
  have q2 := q girlMet (both e y)
  rw [both_eq, girlMet_eq] at q1 q2
  rw [q1, q2, show #girlMet = 4 by decide, met_counts.1 e y]
  simp

theorem two_quarters : (2 : ℝ≥0∞) / 4 = 2⁻¹ := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- Step 3. A girl is met. -/
theorem part_c (f : Family p elder younger) (m : Meets p elder younger met) :
    Shared.cond p (Is elder younger true true) (SeesGirl elder younger met) = 2⁻¹ := by
  rw [(met_quotients p f m _ _).1, show #(both true true ∩ girlMet) = 2 by decide]
  exact two_quarters

/-- Step 4. In both stories there is at least one girl. A family with one girl answers yes for
sure, and one meets the girl only in half of the cases; with two girls both are sure. So after the
answer the families `GB` and `BG` weigh as much as `GG`, and after the meeting half as much. -/
theorem difference (f : Family p elder younger) (m : Meets p elder younger met) :
    SeesGirl elder younger met ⊆ Yes elder younger ∧
    Shared.cond p (Yes elder younger) (Is elder younger true true) = 1 ∧
    Shared.cond p (SeesGirl elder younger met) (Is elder younger true true) = 1 ∧
    ∀ e y, e ≠ y →
      Shared.cond p (Yes elder younger) (Is elder younger e y) = 1 ∧
      Shared.cond p (SeesGirl elder younger met) (Is elder younger e y) = 2⁻¹ ∧
      Shared.cond p (Is elder younger e y) (Yes elder younger) =
        Shared.cond p (Is elder younger true true) (Yes elder younger) ∧
      Shared.cond p (Is elder younger e y) (SeesGirl elder younger met) =
        Shared.cond p (Is elder younger true true) (SeesGirl elder younger met) * 2⁻¹ := by
  have sure (e y : Bool) (h : e = true ∨ y = true) :
      Shared.cond p (Yes elder younger) (Is elder younger e y) = 1 := by
    have : Yes elder younger ∩ Is elder younger e y = Is elder younger e y := by
      refine Set.inter_eq_right.mpr ?_
      rintro ω ⟨rfl, rfl⟩
      exact h
    rw [Shared.cond, this, quarter p f, ENNReal.div_self (by simp) (by simp)]
  refine ⟨fun ω h => ?_, sure _ _ (.inl rfl), ?_, fun e y h => ⟨sure e y ?_, ?_, ?_, ?_⟩⟩
  · simp only [SeesGirl, Set.mem_ofPred_eq] at h
    split at h
    · exact .inl h
    · exact .inr h
  · rw [(met_quotients p f m _ _).2, show #(girlMet ∩ both true true) = 2 by decide]
    exact ENNReal.div_self (by simp) (by simp)
  · exact (met_counts.2 e y h).2.1
  · rw [(met_quotients p f m _ _).2, (met_counts.2 e y h).2.2.1]
    simp
  · rw [part_b p f e y (met_counts.2 e y h).1, part_b p f true true (by decide)]
  · rw [part_c p f m, (met_quotients p f m _ _).1,
      (met_counts.2 e y h).2.2.2, half_half]
    simp

/-- `x.prob.independence.two-children.solution`: the three answers and their difference. -/
theorem two_children (f : Family p elder younger) (m : Meets p elder younger met) :
    Shared.cond p (Is elder younger true true) {ω | elder ω = true} = 2⁻¹ ∧
    Shared.cond p (Is elder younger true true) (Yes elder younger) = 3⁻¹ ∧
    Shared.cond p (Is elder younger true true) (SeesGirl elder younger met) = 2⁻¹ ∧
    SeesGirl elder younger met ⊆ Yes elder younger ∧
    Shared.cond p (Yes elder younger) (Is elder younger true true) = 1 ∧
    Shared.cond p (SeesGirl elder younger met) (Is elder younger true true) = 1 ∧
    ∀ e y, e ≠ y →
      Shared.cond p (Yes elder younger) (Is elder younger e y) = 1 ∧
      Shared.cond p (SeesGirl elder younger met) (Is elder younger e y) = 2⁻¹ ∧
      Shared.cond p (Is elder younger e y) (Yes elder younger) =
        Shared.cond p (Is elder younger true true) (Yes elder younger) ∧
      Shared.cond p (Is elder younger e y) (SeesGirl elder younger met) =
        Shared.cond p (Is elder younger true true) (SeesGirl elder younger met) * 2⁻¹ :=
  ⟨part_a p f, part_b p f _ _ (by decide), part_c p f m, difference p f m⟩

end Arche.Lessons.Next.N12Independence.TwoChildren
