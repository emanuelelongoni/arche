import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch2.Signal
noncomputable section
abbrev V := ℕ → ℂ
def S : V →ₗ[ℂ] V where
  toFun u n := Nat.casesOn n 0 (fun j => u j)
  map_add' := by intro u v;funext n;cases n <;> simp
  map_smul' := by intro c u;funext n;cases n <;> simp

@[simp] lemma s0 (u : V) : S u 0 = 0 := rfl
@[simp] lemma ss (u : V) (n : ℕ) : S u (n+1) = u n := rfl
@[simp] lemma delay2 (u : V) : S (S u) 2 = u 0 := rfl
@[simp] lemma delay3 (u : V) : S (S u) 3 = u 1 := rfl
@[simp] lemma delay4 (u : V) : S (S u) 4 = u 2 := rfl

def δ : V := fun n => if n = 0 then 1 else 0
def response : V
  | 0 => 1
  | 1 => 1/2
  | 2 => 1/4
  | _ => 0
def recording : V
  | 0 => 2
  | 2 => 4
  | _ => 0
def answer : V
  | 0 => 2
  | 1 => 1
  | 2 => 9/2
  | 3 => 2
  | 4 => 1
  | _ => 0

theorem clicks (T : V →ₗ[ℂ] V) (clock : ∀ u, T (S u) = S (T u)) (h : T δ = response) :
    T recording = answer ∧ T recording 0 = 2 ∧ T recording 1 = 1 ∧
    T recording 2 = 9/2 ∧ T recording 3 = 2 := by
  have e : recording = (2:ℂ) • δ + (4:ℂ) • S (S δ) := by
    funext n
    match n with
    | 0 | 1 | 2 | _+3 => norm_num [recording,δ]
  have out : T recording = answer := by
    rw [e,map_add,map_smul,map_smul,clock,clock,h]
    funext n
    match n with
    | 0 | 1 | 2 | 3 | 4 | _+5 => norm_num [answer,response]
  rw [out]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def Device (T : V → V) := (∀ c : ℂ, ∀ u v, T (c • u + v) = c • T u + T v) ∧
  ∀ u, T (S u) = S (T u)
def echo (u : V) := u + S u
def timed (u : V) (n : ℕ) := n * u n
def square (u : V) (n : ℕ) := (u n)^2
def late (u : V) := (1/2:ℂ) • S (S (S u))

theorem learned : Device echo ∧ ¬ Device timed ∧ ¬ Device square ∧ Device late := by
  refine ⟨⟨?_,?_⟩,?_,?_,⟨?_,?_⟩⟩
  · intro c u v
    simp only [echo,map_add,map_smul,smul_add]
    abel
  · intro u
    simp [echo]
  · intro h
    have e := congrFun (h.2 δ) 1
    norm_num [timed,S,δ] at e
  · intro h
    have e := congrFun (h.1 2 δ 0) 0
    norm_num [square,δ] at e
  · intro c u v
    simp only [late,map_add,map_smul,smul_add,smul_comm (1/2:ℂ) c]
  · intro u
    simp [late]

def undo (v : V) : V
  | 0 => v 0
  | n+1 => v (n+1) - undo v n

def noise (n : ℕ) : ℂ := (-1)^n/1000

theorem error :
    Function.LeftInverse undo echo ∧ Function.RightInverse undo echo ∧
    (∀ n, undo δ n = (-1)^n) ∧
    (∀ n, ‖noise n‖ = 1/1000) ∧
    (∀ u : V, ∀ n : ℕ, ‖undo (echo u + noise) n - u n‖ = ((n:ℝ)+1)/1000) ∧
    (∀ u : V, 1/10 < ‖undo (echo u + noise) 100 - u 100‖) := by
  have amp (u : V) (n : ℕ) :
      ‖undo (echo u + noise) n - u n‖ = ((n:ℝ)+1)/1000 := by
    have e : undo (echo u + noise) n - u n = (-1)^n * (n+1:ℂ)/1000 := by
      induction n with
      | zero => simp [undo,noise,echo]
      | succ n ih =>
        rw [undo,Pi.add_apply,echo,Pi.add_apply,ss,noise,pow_succ]
        push_cast
        unfold echo at ih
        linear_combination -ih
    rw [e,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      show (n+1:ℂ) = ((n+1:ℝ):ℂ) by simp,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    norm_num
  refine ⟨?_,?_,?_,?_,amp,?_⟩
  · intro u
    funext n
    induction n with
    | zero => simp [undo,echo]
    | succ n ih => rw [undo,ih];simp [echo]
  · intro v
    funext n
    cases n with
    | zero => simp [echo,undo]
    | succ n => simp [echo,undo]
  · intro n
    induction n with
    | zero => simp [undo,δ]
    | succ n ih => rw [undo,ih,pow_succ];simp [δ]
  · intro n
    norm_num [noise,norm_div,norm_pow]
  · intro u
    rw [amp]
    norm_num
end
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch2.Signal
