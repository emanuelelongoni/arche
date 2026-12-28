import Arche.Lessons.Astra.ClaimsWalks1.Meet

noncomputable section
namespace Arche.Lessons.Astra.ClaimsWalks1.Nails

open Arche.Lessons.FiniteChance.Polya Finset Filter Topology
open scoped Classical

abbrev Letter := Bool × Bool

structure Word where
  letters : List Letter
  deriving DecidableEq

instance : Zero Word := ⟨⟨[]⟩⟩

/-- The most recent letter is first. One of the four moves pops the stack. -/
def wind (x : Word) (d : Letter) : Word :=
  match x.letters with
  | [] => ⟨[d]⟩
  | i::w => if d = (i.1,!i.2) then ⟨w⟩ else ⟨d::i::w⟩

def turns (l : List Letter) := l.foldr (fun d x => plane x d) 0

lemma counts (x : Word) (d : Letter) :
    turns (wind x d).letters = plane (turns x.letters) d := by
  rcases x with ⟨(_|⟨i,w⟩)⟩
  · rfl
  · by_cases h : d = (i.1,!i.2)
    · subst d
      rw [show wind ⟨i::w⟩ (i.1,!i.2) = ⟨w⟩ by simp [wind]]
      change turns w = plane (plane (turns w) i) (i.1,!i.2)
      rcases i with ⟨(_|_),(_|_)⟩ <;> simp [plane,line]
    · simp only [wind,ite_eq_right h]
      rfl

def run (l : List Letter) := l.foldr (fun d x => wind x d) 0

/-- On every finite history these two walks encode respectively the reduced word
and its pair of signed turn counts. -/
lemma history (l : List Letter) :
    (run l).letters = FreeGroup.reduce l ∧ turns (run l).letters = turns l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons d l ih =>
    change (wind (run l) d).letters = _ ∧ turns (wind (run l) d).letters = _
    rw [counts,ih.2]
    refine ⟨?_,rfl⟩
    rw [FreeGroup.reduce.cons,← ih.1]
    unfold wind
    cases (run l).letters with
    | nil => rfl
    | cons i w =>
      dsimp only
      simp only [Prod.ext_iff]
      split <;> rfl

/-- Hit the empty stack by time n, including time zero. -/
def byTime (n : ℕ) (x : Word) : ℝ :=
  if x = 0 then 1 else ∑ j ∈ range n, hit wind j x

lemma firstStep (n : ℕ) (x : Word) :
    (∑ j ∈ range (n+1), hit wind j x) = avg fun i => byTime n (wind x i) := by
  rw [sum_range_succ',hit]
  simp only [hit,avg,← sum_div,← add_div]
  rw [sum_comm,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : wind x i = 0 <;> simp [h,u,byTime]

def radial : ℕ → ℕ → ℝ
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,d+1 => (radial n d + 3 * radial n (d+2))/4

lemma radial_eq (n : ℕ) (x : Word) : byTime n x = radial n x.letters.length := by
  induction n generalizing x with
  | zero =>
    rcases x with ⟨(_|⟨i,w⟩)⟩
    · exact (ite_eq_left rfl : byTime 0 0 = 1)
    · simp [byTime,radial,show (⟨i::w⟩ : Word) ≠ 0 by intro h; cases h]
  | succ n ih =>
    rcases x with ⟨(_|⟨i,w⟩)⟩
    · exact (ite_eq_left rfl : byTime (n+1) 0 = 1)
    · rw [byTime,ite_eq_right (show (⟨i::w⟩ : Word) ≠ 0 by intro h; cases h),firstStep]
      simp_rw [ih]
      rcases i with ⟨(_|_),(_|_)⟩ <;>
        simp [wind,avg,Fintype.sum_prod_type,Letter,radial] <;> ring

lemma radial_bound (n d : ℕ) : radial n d ≤ (1/3 : ℝ)^d := by
  induction n generalizing d with
  | zero => cases d <;> simp [radial]
  | succ n ih =>
    cases d with
    | zero => simp [radial]
    | succ d =>
      rw [radial]
      have h := ih (d+2)
      rw [pow_add] at h
      rw [pow_succ]
      linarith [ih d]

def eventual (d : ℕ) : ℝ := ⨆ n, radial n d

lemma approach (d : ℕ) : Tendsto (fun n => radial n d) atTop (𝓝 (eventual d)) := by
  apply tendsto_atTop_ciSup
  · intro n m h
    let x : Word := ⟨List.replicate d (true,true)⟩
    have len : x.letters.length = d := List.length_replicate
    change radial n d ≤ radial m d
    rw [← len,← radial_eq,← radial_eq]
    unfold byTime
    split
    · exact le_rfl
    · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => positive wind _ _)
  · exact ⟨(1/3:ℝ)^d,by rintro _ ⟨n,rfl⟩; exact radial_bound n d⟩

lemma radial_nonneg (n d : ℕ) : 0 ≤ radial n d := by
  induction n generalizing d with
  | zero => cases d <;> simp [radial]
  | succ n ih =>
    cases d with
    | zero => simp [radial]
    | succ d =>
      rw [radial]
      linarith [ih d,ih (d+2)]

lemma decay : Tendsto eventual atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num))
  · exact fun d => ge_of_tendsto (approach d) (Eventually.of_forall fun n => radial_nonneg n d)
  · exact fun d => le_of_tendsto (approach d) (Eventually.of_forall fun n => radial_bound n d)

lemma harmonic (d : ℕ) :
    eventual (d+1) = (eventual d + 3*eventual (d+2))/4 := by
  have t := (approach (d+1)).comp (tendsto_add_atTop_nat 1)
  have s := ((approach d).add ((approach (d+2)).const_mul 3)).div_const 4
  exact tendsto_nhds_unique (t.congr (fun n => by exact radial.eq_3 n d)) s

/-- The difference p(d) - 3 p(d+1) is constant by the first step equation.
The finite-time upper bound forces that constant to be zero. -/
lemma one_letter : eventual 1 = 1/3 := by
  have eq (d : ℕ) : eventual d - 3 * eventual (d+1) = eventual 0 - 3 * eventual 1 := by
    induction d with
    | zero => rfl
    | succ d ih => linarith [harmonic d]
  have h := decay.sub ((decay.comp (tendsto_add_atTop_nat 1)).const_mul 3)
  have k := tendsto_nhds_unique (h.congr eq) tendsto_const_nhds
  have h0 : eventual 0 = 1 := by
    simpa only [radial] using (tendsto_nhds_unique (approach 0)
      (show Tendsto (fun n => radial n 0) atTop (𝓝 1) by
        simp only [radial];exact tendsto_const_nhds))
  linarith

lemma first_return : F wind = 1/3 := by
  have e (n : ℕ) : (∑ j ∈ range (n+1), hit wind j 0) = radial n 1 := by
    rw [firstStep]
    simp_rw [radial_eq]
    change avg (fun _ : Letter => radial n 1) = _
    norm_num [avg,Letter]
  have h := (finiteHit wind).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact (tendsto_nhds_unique (h.congr e) (approach 1)).trans one_letter

theorem certificate :
    (∀ l, (run l).letters = FreeGroup.reduce l ∧ turns (run l).letters = turns l) ∧
    (∀ x d, turns (wind x d).letters = plane (turns x.letters) d) ∧
    Meet.infinitelyOften plane 1 ∧ Meet.infinitelyOften wind 0 ∧
    F wind = 1/3 ∧ 1 - F wind = 2/3 := by
  exact ⟨history,counts,Meet.recurrent _ recurrentPlane,
    Meet.transient _ (by rw [first_return];norm_num),first_return,by rw [first_return];norm_num⟩

end Arche.Lessons.Astra.ClaimsWalks1.Nails
