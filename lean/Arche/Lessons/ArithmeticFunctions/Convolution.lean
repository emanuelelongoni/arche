import Mathlib

namespace Arche.Lessons.ArithmeticFunctions.Convolution
open Finset Nat
variable {A : Type*} [CommRing A] (f g h : ArithmeticFunction A)

lemma swap : f * g = g * f := by
  ext n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  conv_lhs => rw [← map_swap_divisorsAntidiagonal, sum_map]
  exact sum_congr rfl fun _ _ => mul_comm _ _

-- ((ab,c),(a,b)) and ((a,bc),(b,c)) encode the very same triple.
lemma triples : f * g * h = f * (g * h) := by
  ext n
  simp only [ArithmeticFunction.mul_apply, sum_mul, mul_sum, sum_sigma']
  apply sum_nbij' (fun ⟨(_,c),(a,b)⟩ => ⟨(a,b*c),(b,c)⟩)
    (fun ⟨(a,_),(b,c)⟩ => ⟨(a*b,c),(a,b)⟩) <;> aesop (add simp mul_assoc)

lemma dist : f * (g + h) = f * g + f * h := by
  ext n
  rw [ArithmeticFunction.mul_apply, add_apply, ArithmeticFunction.mul_apply,
    ArithmeticFunction.mul_apply, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => mul_add (f t.1) (g t.2) (h t.2)

lemma delta : f * 1 = f := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  rw [ArithmeticFunction.mul_apply, sum_eq_single (n,1)]
  · simp
  · rintro ⟨a,b⟩ hab ne
    have hb : b ≠ 1 := by
      intro e
      subst b
      simp at hab
      exact ne (by simp [hab.1])
    simp [hb]
  · simp [hn]

/-- nt.functions.convolution.proof (a), the defining commutative ring laws. -/
theorem ringLaws :
    f * g = g * f ∧ f * g * h = f * (g * h) ∧ f * (g + h) = f * g + f * h ∧
    (f + g) * h = f * h + g * h ∧ f * 1 = f ∧ 1 * f = f ∧
    f + g = g + f ∧ f + g + h = f + (g + h) ∧ f + 0 = f ∧ -f + f = 0 := by
  refine ⟨swap f g, triples f g h, dist f g h, ?_, delta f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [swap, dist, swap h f, swap h g]
  · rw [swap, delta]
  · ext n; exact add_comm (f n) (g n)
  · ext n; exact add_assoc (f n) (g n) (h n)
  · ext n; exact add_zero (f n)
  · ext n; exact neg_add_cancel (f n)

lemma first : (f * g) 1 = f 1 * g 1 := by
  rw [ArithmeticFunction.mul_apply]
  simp

noncomputable def solve (u : Aˣ) (n : ℕ) : A :=
  if n = 0 then 0 else if n = 1 then ↑u⁻¹ else
    -(↑u⁻¹ : A) * ∑ k : n.properDivisors,
      have : k.val < n := (mem_properDivisors.mp k.property).2
      f (n / k.val) * solve u k.val
termination_by n

lemma constructed (u : Aˣ) (hu : ↑u = f 1) :
    ∃ g : ArithmeticFunction A, f * g = 1 := by
  let g : ArithmeticFunction A := ⟨solve f u, by rw [solve, ite_eq_left rfl]⟩
  refine ⟨g, ?_⟩
  ext n
  by_cases hz : n = 0
  · subst n; simp
  by_cases ho : n = 1
  · subst n
    rw [first, ← hu]
    change (u : A) * solve f u 1 = _
    rw [solve]
    simp
  have E : g n = -(↑u⁻¹ : A) * ∑ k ∈ n.properDivisors, f (n / k) * g k := by
    change solve f u n = _
    rw [solve, ite_eq_right hz, ite_eq_right ho]
    conv_rhs => rhs; rw [← sum_attach, attach_eq_univ]
    rfl
  rw [ArithmeticFunction.mul_apply,
    sum_divisorsAntidiagonal' (fun a b => f a * g b), ← cons_self_properDivisors hz,
    sum_cons, Nat.div_self (Nat.pos_of_ne_zero hz), E, ← hu, ArithmeticFunction.one_apply,
    ite_eq_right ho, ← mul_assoc]
  simp

/-- nt.functions.convolution.proof (b), necessity, recursive existence and uniqueness. -/
theorem criterion : (∃ g : ArithmeticFunction A, f * g = 1) ↔ IsUnit (f 1) := by
  constructor
  · rintro ⟨g,e⟩
    exact .of_mul_eq_one (g 1) (by rw [← first, e]; simp)
  · rintro ⟨u,hu⟩
    exact constructed f u hu

/-- nt.functions.convolution.proof, uniqueness and the other inverse equation. -/
theorem uniqueInverse (e : f * g = 1) :
    g * f = 1 ∧ ∀ h : ArithmeticFunction A, f * h = 1 → h = g := by
  have E := (swap g f).trans e
  refine ⟨E, fun h eh => ?_⟩
  have unit := (criterion f).mp ⟨g,e⟩
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n; simp
    have H := DFunLike.congr_fun (eh.trans e.symm) n
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
      sum_divisorsAntidiagonal' (fun a b => f a * h b),
      sum_divisorsAntidiagonal' (fun a b => f a * g b), ← cons_self_properDivisors hz,
      sum_cons, sum_cons, Nat.div_self (Nat.pos_of_ne_zero hz)] at H
    have S : ∑ k ∈ n.properDivisors, f (n/k) * h k =
        ∑ k ∈ n.properDivisors, f (n/k) * g k :=
      sum_congr rfl fun k hk => by rw [ih k (mem_properDivisors.mp hk).2]
    rw [S] at H
    exact unit.mul_right_inj.mp (add_right_cancel H)

/-- nt.functions.convolution.proof, field specialization. -/
theorem fieldCase {K : Type*} [Field K] (a : ArithmeticFunction K) :
    (∃ b : ArithmeticFunction K, a * b = 1) ↔ a 1 ≠ 0 :=
  (criterion a).trans isUnit_iff_ne_zero

def spike (a : A) : ArithmeticFunction A := ⟨fun n => if n = 1 then a else 0, by simp⟩

/-- nt.functions.false-nonzero-at-one.witness, including the rational inverse. -/
theorem witness :
    spike (2 : ℤ) 1 ≠ 0 ∧
    (∀ b : ArithmeticFunction ℤ, Even ((spike (2 : ℤ) * b) 1) ∧ spike (2 : ℤ) * b ≠ 1) ∧
    (∀ a : ArithmeticFunction ℤ, (∃ b, a * b = 1) ↔ a 1 = 1 ∨ a 1 = -1) ∧
    spike (2 : ℚ) * spike (1/2) = 1 := by
  refine ⟨by simp [spike], ?_, fun a => (criterion a).trans Int.isUnit_iff, ?_⟩
  · intro b
    rw [first]
    constructor
    · exact ⟨b 1, by simp [spike, two_mul]⟩
    · intro E
      have H := first (spike (2 : ℤ)) b
      rw [E] at H
      simp [spike] at H
      omega
  · ext n
    rw [ArithmeticFunction.mul_apply, sum_divisorsAntidiagonal (fun a b =>
      spike (2 : ℚ) a * spike (1/2) b)]
    by_cases hn : n = 0
    · subst n; simp
    rw [sum_eq_single 1]
    · by_cases e : n = 1 <;> norm_num [spike, ArithmeticFunction.one_apply,e]
    · intro d _ hd; simp [spike,hd]
    · simp [hn]
end Arche.Lessons.ArithmeticFunctions.Convolution
