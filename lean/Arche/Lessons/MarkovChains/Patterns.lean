import Mathlib

open Finset
noncomputable section
namespace Arche.Lessons.MarkovChains.Patterns

variable {S : Type} [Fintype S] [DecidableEq S]

structure Chain (S : Type) [Fintype S] where
  p : Matrix S S ℝ
  pos : ∀ x y, 0 ≤ p x y
  row : ∀ x, ∑ y, p x y = 1

variable (C : Chain S)
def Reach := Relation.ReflTransGen (fun x y => 0 < C.p x y)

omit [DecidableEq S] in
lemma avg (x : S) (c : ℝ) : ∑ y, C.p x y * c = c := by
  rw [← sum_mul, C.row, one_mul]

omit [DecidableEq S] in
lemma upper (x : S) {f : S → ℝ} {c : ℝ} (h : ∀ y, f y ≤ c) :
    ∑ y, C.p x y * f y ≤ c :=
  (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (C.pos x y)).trans_eq (avg C x c)

omit [DecidableEq S] in
lemma strict (x z : S) {f : S → ℝ} {c : ℝ} (h : ∀ y, f y ≤ c)
    (hz : 0 < C.p x z) (lt : f z < c) : ∑ y, C.p x y * f y < c :=
  (sum_lt_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_left (h y) (C.pos x y))
    ⟨z, mem_univ _, mul_lt_mul_of_pos_left lt hz⟩).trans_eq (avg C x c)

variable (A : Finset S)

/-- Sum over paths avoiding A at times 0 through t. -/
def q : ℕ → S → ℝ
  | 0, x => if x ∈ A then 0 else 1
  | t+1, x => if x ∈ A then 0 else ∑ y, C.p x y * q t y

lemma bounds (t : ℕ) (x : S) : 0 ≤ q C A t x ∧ q C A t x ≤ 1 := by
  induction t generalizing x with
  | zero => simp [q]; split <;> simp
  | succ t ih =>
    rw [q]
    split
    · simp
    exact ⟨sum_nonneg fun y _ => mul_nonneg (C.pos x y) (ih y).1,
      upper C x fun y => (ih y).2⟩

lemma decreasing (x : S) : Antitone fun t => q C A t x := by
  apply antitone_nat_of_succ_le
  intro t
  induction t generalizing x with
  | zero =>
    by_cases h : x ∈ A
    · simp [q,h]
    exact (bounds C A 1 x).2.trans_eq (by simp [q,h])
  | succ t ih =>
    conv_rhs => rw [q]
    rw [q]
    split
    · exact le_rfl
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (C.pos x y)

lemma chance (x a : S) (ha : a ∈ A) (path : Reach C x a) :
    ∃ t, q C A t x < 1 := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, by simp [q,ha]⟩
  | @head x y edge _ ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+1, ?_⟩
    rw [q]
    split
    · exact zero_lt_one
    exact strict C x y (fun z => (bounds C A t z).2) edge ht

variable [Nonempty S]

lemma block (reach : ∀ x, ∃ a ∈ A, Reach C x a) :
    ∃ n : ℕ, 0 < n ∧ ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x, q C A n x ≤ r := by
  have someTime (x : S) : ∃ t, q C A t x < 1 := by
    obtain ⟨a,ha,h⟩ := reach x
    exact chance C A x a ha h
  choose t ht using someTime
  obtain ⟨u,_,hu⟩ := exists_max_image univ t univ_nonempty
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun x => q C A (t x) x) univ_nonempty
  exact ⟨max 1 (t u), by omega, _, (bounds C A (t v) v).1, ht v, fun x =>
    (decreasing C A x ((hu x (mem_univ _)).trans (le_max_right _ _))).trans (hv x (mem_univ _))⟩

omit [Nonempty S] in
lemma cut (n : ℕ) (r : ℝ) (h : ∀ x, q C A n x ≤ r)
    (m : ℕ) (x : S) : q C A (m+n) x ≤ q C A m x * r := by
  induction m generalizing x with
  | zero =>
    by_cases hx : x ∈ A
    · cases n <;> simp [q,hx]
    simpa [q,hx] using h x
  | succ m ih =>
    conv_rhs => rw [q]
    rw [Nat.succ_add, q]
    split
    · simp
    rw [sum_mul]
    exact sum_le_sum fun y _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih y) (C.pos x y)


def later : ℕ → S → ℝ
  | 0, _ => 1
  | t+1, x => ∑ y, C.p x y * q C A t y

def Decay (u : ℕ → S → ℝ) :=
  ∃ c θ : ℝ, 0 < c ∧ 0 ≤ θ ∧ θ < 1 ∧
    (∀ t x, u t x ≤ c * θ^t) ∧ ∀ x, Summable fun t => u t x

/-- prob.chains.hitting-finite.proof. Both conventions for the initial time. -/
theorem geometric (reach : ∀ x, ∃ a ∈ A, Reach C x a) :
    Decay (q C A) ∧ Decay (later C A) := by
  obtain ⟨n,hn,r,hr,hr1,h⟩ := block C A reach
  have blocks (j : ℕ) (x : S) : q C A (j*n) x ≤ r^j := by
    induction j with
    | zero => simpa using (bounds C A 0 x).2
    | succ j ih =>
      rw [Nat.succ_mul, pow_succ]
      exact (cut C A n r h _ x).trans (mul_le_mul_of_nonneg_right ih hr)
  have root : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ r ≤ θ^n := by
    rcases hr.eq_or_lt with e|e
    · exact ⟨1/2, by norm_num, by norm_num, e.ge.trans (by positivity)⟩
    obtain ⟨θ,hθ,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
      (continuous_id.pow n).continuousOn (show r ∈ Set.Icc ((0:ℝ)^n) (1^n) by
        simpa [zero_pow hn.ne'] using And.intro hr hr1.le)
    change θ^n = r at he
    refine ⟨θ, lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_, he.ge⟩
    · intro heq
      rw [← heq, zero_pow hn.ne'] at he
      exact e.ne he
    · intro heq
      rw [heq, one_pow] at he
      exact hr1.ne he.symm
  obtain ⟨θ,hθ,h1,hle⟩ := root
  let c := (θ^n)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have bound (t : ℕ) (x : S) : q C A t x ≤ c * θ^t := by
    let j := t/n
    have low : j*n ≤ t := Nat.div_mul_le_self t n
    have high : t ≤ j*n+n := by
      have := Nat.mod_add_div t n
      have := Nat.mod_lt t hn
      unfold j
      rw [Nat.mul_comm]
      omega
    refine (decreasing C A x low).trans ((blocks j x).trans ?_)
    refine (pow_le_pow_left₀ hr hle j).trans ?_
    rw [← pow_mul, Nat.mul_comm, show c = (θ^n)⁻¹ from rfl, inv_mul_eq_div]
    apply (le_div_iff₀ (by positivity : 0 < θ^n)).mpr
    rw [← pow_add]
    exact pow_le_pow_of_le_one hθ.le h1.le high
  have finish (u : ℕ → S → ℝ) (d : ℝ) (hd : 0 < d)
      (hu : ∀ t x, 0 ≤ u t x) (hb : ∀ t x, u t x ≤ d * θ^t) : Decay u :=
    ⟨d,θ,hd,hθ.le,h1,hb,fun x => Summable.of_nonneg_of_le (fun t => hu t x)
      (fun t => hb t x) ((summable_geometric_of_lt_one hθ.le h1).mul_left d)⟩
  refine ⟨finish _ c hc (fun t x => (bounds C A t x).1) bound,
    finish _ (c/θ) (by positivity) ?_ ?_⟩
  · rintro (_|t) x
    · exact zero_le_one
    exact sum_nonneg fun y _ => mul_nonneg (C.pos x y) (bounds C A t y).1
  · rintro (_|t) x
    · rw [later,pow_zero,mul_one, le_div_iff₀ hθ, one_mul]
      exact h1.le.trans (one_le_inv₀ (by positivity : 0 < θ^n) |>.mpr
        (pow_le_one₀ hθ.le h1.le))
    rw [later, pow_succ, show c / θ * (θ ^ t * θ) = c * θ^t by field_simp]
    exact upper C x (bound t)


/-- From no useful suffix (0), H leads to 1 and T to 0.
From 1 one outcome completes the pattern (2), the other leads to r. -/
def coin (r : Fin 3) : Chain (Fin 3) where
  p := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 1/2 else 0) + (if j = 1 then 1/2 else 0)
    else if i = 1 then (if j = 2 then 1/2 else 0) + (if j = r then 1/2 else 0)
    else if j = 2 then 1 else 0
  pos := by
    intro i j
    simp only [Matrix.of_apply]
    split_ifs <;> norm_num
  row := by
    intro i
    fin_cases i <;> simp [sum_add_distrib] <;> norm_num

def waitTime (r i : Fin 3) := ∑' t, q (coin r) {2} t i

lemma finiteEquations (r : Fin 3) (hr : r ≠ 2) :
    waitTime r 0 = 1 + waitTime r 1 / 2 + waitTime r 0 / 2 ∧
    waitTime r 1 = 1 + waitTime r r / 2 := by
  have one : Reach (coin r) 1 2 := .single (by norm_num [coin,Ne.symm hr])
  have reach (x : Fin 3) : ∃ a ∈ ({2} : Finset (Fin 3)), Reach (coin r) x a := by
    refine ⟨2,by simp,?_⟩
    fin_cases x
    · exact one.head (by norm_num [coin])
    · exact one
    · exact .refl
  obtain ⟨_,_,_,_,_,_,hs⟩ := (geometric (coin r) {2} reach).1
  have first (i) (hi : i ≠ 2) :
      waitTime r i = 1 + ∑ j, (coin r).p i j * waitTime r j := by
    unfold waitTime
    rw [(hs i).tsum_eq_zero_add]
    simp only [q,mem_singleton,hi,ite_false]
    rw [Summable.tsum_finsetSum (fun j _ => (hs j).mul_left ((coin r).p i j))]
    simp only [tsum_mul_left]
  have doneState : waitTime r 2 = 0 := by
    unfold waitTime
    have h (t) : q (coin r) {2} t 2 = 0 := by cases t <;> simp [q]
    simp [h]
  have u := first 0 (by decide)
  have v := first 1 (by decide)
  simp [coin,add_mul,sum_add_distrib,doneState] at u v
  constructor <;> linarith

/-- x.prob.chains.patterns.solution. HH resets on T and HT retains H on H. -/
theorem patterns : waitTime 0 0 = 6 ∧ waitTime 1 0 = 4 := by
  constructor
  · obtain ⟨u,v⟩ := finiteEquations 0 (by decide)
    have first : waitTime 0 0 = 2 + waitTime 0 1 := by linarith
    have reset : waitTime 0 0 = 3 + waitTime 0 0 / 2 := by linarith
    linarith
  · obtain ⟨u,v⟩ := finiteEquations 1 (by decide)
    have retain : waitTime 1 1 = 2 := by linarith
    linarith

end Arche.Lessons.MarkovChains.Patterns
