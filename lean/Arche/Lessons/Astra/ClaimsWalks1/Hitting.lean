import Arche.Lessons.Astra.ClaimsWalks1.Shared
noncomputable section
namespace Arche.Lessons.Astra.ClaimsWalks1.Hitting
open Shared Finset Filter Topology
open scoped Classical
variable {V : Type*} (G : Net V) (A B : Set V)

/-- First-step recursion. Success means hitting A within n steps before B,
including a hit at time zero. Isolated sites have no outgoing steps. -/
def byTime : ℕ → V → ℝ
  | 0, x => if x ∈ A then 1 else 0
  | n+1, x => if x ∈ A then 1 else if x ∈ B then 0 else mean G (byTime n) x

lemma mean_le {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (x : V) : mean G f x ≤ mean G g x := by
  apply div_le_div_of_nonneg_right _ (deg_nn G x)
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (by positivity)

lemma mean_one (x : V) (hx : 0 < deg G x) : mean G (fun _ => 1) x = 1 := by
  simp only [mean,mul_one]
  exact div_self hx.ne'

lemma bound (n : ℕ) (x : V) : byTime G A B n x ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing x with
  | zero => simp [byTime]; split <;> norm_num
  | succ n ih =>
    rw [byTime]
    split_ifs
    · simp
    · simp
    refine ⟨div_nonneg (sum_nonneg fun y _ => mul_nonneg (by positivity) (ih y).1)
      (deg_nn G x), (mean_le G (g := fun _ => 1) (fun y => (ih y).2) x).trans ?_⟩
    rcases (deg_nn G x).eq_or_lt with h|h
    · simp [mean,← h]
    exact (mean_one G x h).le

lemma mono (x : V) : Monotone (fun n => byTime G A B n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero =>
    by_cases h : x ∈ A
    · simp [byTime,h]
    simpa only [byTime, ite_eq_right h] using (bound G A B 1 x).1
  | succ n ih =>
    simp only [byTime]
    split_ifs <;> first | exact le_rfl | exact mean_le G ih x

def hit (x : V) := ⨆ n, byTime G A B n x

lemma tend (x : V) : Tendsto (fun n => byTime G A B n x) atTop (𝓝 (hit G A B x)) :=
  tendsto_atTop_ciSup (mono G A B x)
    ⟨1,by rintro _ ⟨n,rfl⟩; exact (bound G A B n x).2⟩

lemma tend_mean (x : V) : Tendsto (fun n => mean G (byTime G A B n) x)
    atTop (𝓝 (mean G (hit G A B) x)) :=
  (tendsto_finsetSum _ (fun y _ => (tend G A B y).const_mul (G.w x y : ℝ))).div_const _

lemma eqn (x : V) : hit G A B x =
    if x ∈ A then 1 else if x ∈ B then 0 else mean G (hit G A B) x := by
  apply tendsto_nhds_unique ((tend G A B x).comp (tendsto_add_atTop_nat 1))
  simp only [Function.comp_def,byTime]
  split_ifs <;> first | exact tendsto_const_nhds | exact tend_mean G A B x

lemma bound_hit (x : V) : hit G A B x ∈ Set.Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tend G A B x) (Eventually.of_forall fun n => bound G A B n x)

variable (o : V)
def H (n : ℕ) := byTime G {o} B n
def escape := 1 - mean G (hit G {o} ∅) o

lemma home (n : ℕ) : H G B o n o = 1 := by cases n <;> simp [H,byTime]

lemma finite (n : ℕ) : (Function.support (H G B o n)).Finite := by
  induction n with
  | zero => exact (Set.finite_singleton o).subset (by simp [H,byTime,Function.support])
  | succ n ih =>
    apply ((Set.finite_singleton o).union (ih.biUnion (fun x _ => (G.nb x).finite_toSet))).subset
    intro x hx
    by_contra h
    apply hx
    have hx' : x ≠ o := fun e => h (Or.inl e)
    simp only [H,byTime,Set.mem_singleton_iff,ite_eq_right hx']
    split
    · rfl
    unfold mean
    rw [sum_eq_zero,zero_div]
    intro y hy
    have t : H G B o n y = 0 := by
      by_contra hn
      exact h (Or.inr (Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨hn,(nb_sym G).mpr hy⟩⟩))
    rw [show byTime G {o} B n y = 0 from t,mul_zero]

lemma subharmonic (n : ℕ) (x : V) (hx : x ≠ o) (h : x ∉ B) :
    lap G (H G B o n) x ≤ 0 := by
  have t := mono G {o} B x (Nat.le_succ n)
  change byTime G {o} B n x ≤ byTime G {o} B (n+1) x at t
  rw [byTime,ite_eq_right (show x ∉ ({o} : Set V) from hx),ite_eq_right h] at t
  rw [lap_eq]
  exact mul_nonpos_of_nonneg_of_nonpos (deg_nn G x) (sub_nonpos.mpr t)
end Arche.Lessons.Astra.ClaimsWalks1.Hitting
