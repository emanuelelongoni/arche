import Mathlib

namespace Arche.Lessons.NoncommutativeRings.Shift

open Module LinearMap Submodule
noncomputable section

/-- x.ring.noncomm.shift.solution (a). -/
theorem shifts (K : Type*) [Field K] :
    ∃ a b : Module.End K (ℕ → K), a*b = 1 ∧ b*a ≠ 1 := by
  let a : Module.End K (ℕ → K) :=
    { toFun := fun x i => x (i+1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let b : Module.End K (ℕ → K) :=
    { toFun := fun x i => Nat.casesOn i 0 x
      map_add' := by intro x y; funext i; cases i <;> simp
      map_smul' := by intro c x; funext i; cases i <;> simp }
  refine ⟨a,b,rfl,fun h => zero_ne_one (α := K) ?_⟩
  exact congrArg (fun t : Module.End K (ℕ → K) => t (fun _ => 1) 0) h

/-- x.ring.noncomm.shift.solution (b). -/
theorem finite (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    [FiniteDimensional K A] (a b : A) (h : a*b = 1) : b*a = 1 := by
  let f := LinearMap.mul K A b
  have hi : Function.Injective f :=
    Function.LeftInverse.injective (g := (a * ·)) (by intro x; change a*(b*x) = x; rw [← mul_assoc,h,one_mul])
  obtain ⟨c,hc⟩ := (LinearMap.injective_iff_surjective.mp hi) 1
  change b*c = 1 at hc
  have e : a = c := by calc
    a = a*(b*c) := by rw [hc,mul_one]
    _ = c := by rw [← mul_assoc,h,one_mul]
  rwa [e]

/-- x.ring.noncomm.shift.solution (c). -/
theorem infinite {R : Type*} [Ring R] (a b : R) (h : a*b = 1) (k : b*a ≠ 1) :
    let e := 1-b*a
    let p := fun n : ℕ => b^n*e*a^n
    e*e = e ∧ (∀ n, p n*p n = p n) ∧ Function.Injective p := by
  intro e p
  have ha : a*e = 0 := by simp [e,mul_sub,← mul_assoc,h]
  have hb : e*b = 0 := by simp [e,sub_mul,mul_assoc,h]
  have he : e*e = e := by
    change e*(1-b*a) = e
    rw [mul_sub,mul_one,← mul_assoc,hb,zero_mul,sub_zero]
  have cancel (n : ℕ) : a^n*b^n = 1 := pow_mul_pow_eq_one n h
  have idem (n : ℕ) : p n*p n = p n := by
    calc
      _ = b^n*e*(a^n*b^n)*e*a^n := by simp only [p,mul_assoc]
      _ = p n := by rw [cancel,mul_one,mul_assoc (b^n) e e,he]
  have orth (m n : ℕ) (lt : m < n) : p m ≠ p n := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lt
    have z : p m*p (m+1+r) = 0 := by
      unfold p
      rw [pow_add b, pow_succ b]
      calc
        _ = b^m*e*(a^m*b^m)*b*b^r*e*a^(m+1+r) := by simp only [mul_assoc]
        _ = 0 := by rw [cancel,mul_one,mul_assoc (b^m) e b,hb]; simp
    intro eq
    rw [← eq,idem] at z
    apply k
    apply (sub_eq_zero.mp (show e = 0 from ?_)).symm
    calc
      e = (a^m*b^m)*e*(a^m*b^m) := by rw [cancel,one_mul,mul_one]
      _ = a^m*p m*b^m := by simp only [p,mul_assoc]
      _ = 0 := by rw [z,mul_zero,zero_mul]
  exact ⟨he,idem,fun m n eq => le_antisymm (le_of_not_gt fun l => orth n m l eq.symm)
    (le_of_not_gt fun l => orth m n l eq)⟩

/-- x.ring.noncomm.shift.solution, all three assertions. -/
theorem solution (K : Type*) [Field K] :
    (∃ a b : Module.End K (ℕ → K), a*b = 1 ∧ b*a ≠ 1) ∧
    (∀ {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
      (a b : A), a*b = 1 → b*a = 1) ∧
    (∀ {R : Type*} [Ring R] (a b : R), a*b = 1 → b*a ≠ 1 →
      let e := 1-b*a
      let p := fun n : ℕ => b^n*e*a^n
      e*e = e ∧ (∀ n, p n*p n = p n) ∧ Function.Injective p) :=
  ⟨shifts K, fun a b => finite K a b, fun a b => infinite a b⟩

end
end Arche.Lessons.NoncommutativeRings.Shift
