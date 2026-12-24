import Mathlib
import Arche.Lessons.Lambda.Terms
import Arche.Lessons.Lambda.Numerals
import Arche.Lessons.Lambda.ChurchRosser

namespace Arche.Lessons.Lambda.Powers
open Terms Terms.T Numerals ChurchRosser

def addT := lam (lam (lam (lam
  (ap (ap (v 3) (v 1)) (ap (ap (v 2) (v 1)) (v 0))))))
def mulT := lam (lam (lam (ap (v 2) (ap (v 1) (v 0)))))

theorem combine (f x m n) : it f (it f x n) m = it f x (m+n) := by
  induction m with
  | zero => simp [it]
  | succ m i => rw [Nat.succ_add,it,i,it]

theorem repeatPower (f x m n) : EqB (it (power f n) x m) (it f x (m*n)) := by
  induction m with
  | zero => simp only [Nat.zero_mul,it]; exact .refl _
  | succ m i =>
    rw [Nat.succ_mul,Nat.add_comm (m*n) n,← combine f x n (m*n),it]
    exact .trans _ _ _ (appB (.refl _) i) (runPower _ _ _)

theorem composePower (m n f) : EqB (ap (num m) (power f n)) (power f (m*n)) := by
  refine .trans _ _ _ (firstNum _ _) ?_
  have e : ren Nat.succ (power f n) = power (ren Nat.succ f) n := by
    simp only [power,ren,renIt,rr]; rfl
  unfold power at *
  rw [show ren Nat.succ (lam (it (ren Nat.succ f) (v 0) n)) = _ from e]
  exact absB (repeatPower _ _ _ _)

theorem addition (m n) : EqB (ap (ap addT (num m)) (num n)) (num (m+n)) := by
  have a := beta (lam (lam (lam
    (ap (ap (v 3) (v 1)) (ap (ap (v 2) (v 1)) (v 0)))))) (num m)
  have b := beta (lam (lam
    (ap (ap (num m) (v 1)) (ap (ap (v 2) (v 1)) (v 0))))) (num n)
  simp only [inst,sub,liftS,cons,Function.comp_apply,renNum,closedNum,ren] at a b
  refine .trans _ _ _ (appB a (.refl _)) (.trans _ _ _ b (absB (absB ?_)))
  rw [← combine]
  exact .trans _ _ _ (appB (.refl _) (runNum n _ _)) (runNum m _ _)

theorem multiplication (m n) : EqB (ap (ap mulT (num m)) (num n)) (num (m*n)) := by
  have a := beta (lam (lam (ap (v 2) (ap (v 1) (v 0))))) (num m)
  have b := beta (lam (ap (num m) (ap (v 1) (v 0)))) (num n)
  simp only [inst,sub,liftS,cons,Function.comp_apply,renNum,closedNum,ren] at a b
  exact .trans _ _ _ (appB a (.refl _)) (.trans _ _ _ b
    (absB (.trans _ _ _ (appB (.refl _) (firstNum n _)) (composePower m n (v 0)))))

theorem repeated (n m) : EqB (it (num n) (v 0) (m+1)) (power (v 0) (n^(m+1))) := by
  induction m with
  | zero => rw [pow_one]; exact firstNum n _
  | succ m i =>
    rw [pow_succ n (m+1),Nat.mul_comm,it]
    exact .trans _ _ _ (appB (.refl _) i) (composePower _ _ _)

/-- x.logic.lambda.powers.solution, both arithmetic operators and positive exponents. -/
theorem powers (m n : ℕ) (h : 1 ≤ m) :
    EqB (ap (ap addT (num m)) (num n)) (num (m+n)) ∧
    EqB (ap (ap mulT (num m)) (num n)) (num (m*n)) ∧
    EqB (ap (num m) (num n)) (num (n^m)) ∧ Red (ap (num m) (num n)) (num (n^m)) ∧ Normal (num (n^m)) := by
  suffices EqB (ap (num m) (num n)) (num (n^m)) by
    obtain ⟨z,r,s⟩ := joinB this
    have e := stop (normalNum _) s
    subst z
    exact ⟨addition m n,multiplication m n,this,r,normalNum _⟩
  cases m with
  | zero => omega
  | succ m =>
    have e := firstNum (m+1) (num n)
    rw [power,renNum] at e
    exact .trans _ _ _ e (absB (repeated n m))

/-- x.logic.lambda.powers.solution, the excluded exponent. -/
theorem zeroCase (n) : EqB (ap (num 0) (num n)) (lam (v 0)) ∧
    ¬ EqB (ap (num 0) (num n)) (num 1) := by
  have e : EqB (ap (num 0) (num n)) (lam (v 0)) := firstNum 0 _
  refine ⟨e,fun g => ?_⟩
  cases uniqueB (.trans _ _ _ (.symm _ _ e) g) (lamN (varN _)) (normalNum 1)
end Arche.Lessons.Lambda.Powers
