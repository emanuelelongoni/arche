import Mathlib

namespace Arche.RingAxioms

section Signs
variable {R : Type*} [Ring R]

theorem cancel (a b r : R) (h : a + r = b + r) : a = b := by
  have t := congrArg (· + -r) h
  rwa [add_assoc, add_assoc, add_neg_cancel, add_zero, add_zero] at t

theorem absorb (a : R) : a * 0 = 0 ∧ 0 * a = 0 := by
  constructor
  · apply cancel _ _ (a * 0)
    rw [← mul_add, add_zero, zero_add]
  · apply cancel _ _ (0 * a)
    rw [← add_mul, add_zero, zero_add]

theorem twice (a : R) : - -a = a := by
  apply cancel _ _ (-a)
  rw [neg_add_cancel, add_neg_cancel]

theorem signs (a b : R) : (-a) * b = -(a * b) ∧ a * (-b) = -(a * b) := by
  constructor
  · apply cancel _ _ (a * b)
    rw [← add_mul, neg_add_cancel, (absorb b).2, neg_add_cancel]
  · apply cancel _ _ (a * b)
    rw [← mul_add, neg_add_cancel, (absorb a).1, neg_add_cancel]

theorem both (a b : R) : (-a) * (-b) = a * b := by
  have h : (-a) * (-b) + a * (-b) = 0 := by
    rw [← add_mul, neg_add_cancel, (absorb (-b)).2]
  apply cancel _ _ (a * (-b))
  rw [h, (signs a b).2, add_neg_cancel]

theorem multiples (a b : R) (m n : ℤ) :
    (m • a) * (n • b) = (m*n) • (a*b) := by
  rw [smul_mul_assoc, mul_smul_comm, mul_smul]

theorem binary : (0 : ZMod 2) ≠ 1 ∧ ∀ a : ZMod 2, a = -a := by
  decide
end Signs

section Sides
variable {R : Type*} [NonUnitalRing R]

theorem meet (l r : R) (hl : ∀ a, l*a = a) (hr : ∀ a, a*r = a) : l = r :=
  (hr l).symm.trans (hl r)

theorem division (e : R) (right : ∀ a, a*e = a)
    (inv : ∀ a : R, a ≠ 0 → ∃ b, b*a = e) :
    (∀ a, e*a = a) ∧ ∀ a : R, a ≠ 0 → ∃ b, b*a = e ∧ a*b = e := by
  by_cases trivialRing : ∀ x : R, x = 0
  · exact ⟨fun a => (trivialRing (e*a)).trans (trivialRing a).symm,
           fun a ha => (ha (trivialRing a)).elim⟩
  have ne : e ≠ 0 := by
    obtain ⟨a, ha⟩ := not_forall.mp trivialRing
    intro he
    exact ha ((right a).symm.trans (by rw [he, mul_zero]))
  have left (a : R) : e*a = a := by
    by_contra h
    obtain ⟨x, hx⟩ := inv _ (sub_ne_zero.mpr h)
    rw [mul_sub, ← mul_assoc, right, sub_self] at hx
    exact ne hx.symm
  refine ⟨left, ?_⟩
  intro a ha
  obtain ⟨b, hb⟩ := inv a ha
  have bn : b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hb
    exact ne hb.symm
  obtain ⟨c, hc⟩ := inv b bn
  have ca : c = a := by
    calc
      c = c*e := (right c).symm
      _ = c*(b*a) := by rw [hb]
      _ = a := by rw [← mul_assoc, hc, left]
  exact ⟨b, hb, ca ▸ hc⟩
end Sides

theorem evens :
    Even (0 : ℤ) ∧ (∀ a b : ℤ, Even a → Even b → Even (a+b) ∧ Even (a*b)) ∧
    (∀ a : ℤ, Even a → Even (-a)) ∧ ¬ ∃ e : ℤ, Even e ∧ ∀ a : ℤ, Even a → e*a = a := by
  refine ⟨⟨0, by simp⟩, fun _ _ ha hb => ⟨ha.add hb, ha.mul_right _⟩, fun _ ha => ha.neg, ?_⟩
  rintro ⟨e, ⟨k, hk⟩, h⟩
  have ht := h 2 ⟨1, rfl⟩
  omega

open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def D (a b : ℝ) : M := !![a,a;b,b]
def T (a b : ℝ) : M := !![a,b;0,0]

theorem dupMul (a b x y : ℝ) : D a b * D x y = D (a*(x+y)) (b*(x+y)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two, mul_add]

theorem dupRight :
    Set.Infinite (Set.range (fun t : ℝ => D t (1-t))) ∧
    (∀ x y : ℝ, (∀ a b, D a b * D x y = D a b) ↔ x+y=1) ∧
    Function.Injective (fun t : ℝ => D t (1-t)) ∧
    (∀ t a b, D a b * D t (1-t) = D a b) ∧ D 1 0 * D 0 1 ≠ D 0 1 * D 1 0 := by
  have criterion (x y : ℝ) : (∀ a b, D a b * D x y = D a b) ↔ x+y=1 := by
    constructor
    · intro h
      simpa [dupMul, D] using congrArg (fun A : M => A 0 0) (h 1 0)
    · intro h a b
      rw [dupMul, h, mul_one, mul_one]
  have inj : Function.Injective (fun t : ℝ => D t (1-t)) :=
    fun _ _ h => congrArg (fun A : M => A 0 0) h
  refine ⟨Set.infinite_range_of_injective inj, criterion, inj, fun t => (criterion t _).2 (by ring), ?_⟩
  intro h
  rw [dupMul, dupMul] at h
  simp [D] at h

theorem dupLeft : ¬ ∃ x y, ∀ a b, D x y * D a b = D a b := by
  rintro ⟨x,y,h⟩
  have f := h 0 1
  have g := h 1 0
  rw [dupMul, zero_add, mul_one, mul_one] at f
  rw [dupMul, add_zero, mul_one, mul_one] at g
  have hx : x = 0 := congrArg (fun A : M => A 0 0) f
  have hy : y = 0 := congrArg (fun A : M => A 1 0) g
  rw [hx, hy] at g
  exact zero_ne_one (α := ℝ) (congrArg (fun A : M => A 0 0) g)

theorem topMul (a b x y : ℝ) : T a b * T x y = T (a*x) (a*y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two]

theorem topSides : (∀ a b, T 1 0 * T a b = T a b) ∧
    (¬ ∃ x y, ∀ a b, T a b * T x y = T a b) ∧
    T 1 0 * T 0 1 ≠ T 0 1 * T 1 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    rw [topMul, one_mul, one_mul]
  · rintro ⟨x,y,h⟩
    have eq := h 0 1
    rw [topMul, zero_mul, zero_mul] at eq
    exact zero_ne_one (α := ℝ) (congrArg (fun A : M => A 0 1) eq)
  · intro h
    rw [topMul, topMul, one_mul, one_mul, zero_mul, zero_mul] at h
    exact one_ne_zero (α := ℝ) (congrArg (fun A : M => A 0 1) h)

def N (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0,0,a;0,0,0;0,0,0]

theorem nullProducts :
    N 1 ≠ N 0 ∧ (∀ a b, N a * N b = N 0) ∧ ¬ ∃ e, ∀ a, N e * N a = N a := by
  have nz : N 1 ≠ N 0 := fun h => one_ne_zero (α := ℝ)
    (congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 2) h)
  have prod (a b) : N a * N b = N 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨nz, prod, ?_⟩
  rintro ⟨e,h⟩
  exact nz ((h 1).symm.trans (prod e 1))


theorem dupClosed : ∃ S : NonUnitalSubring M, ∀ A : M, A ∈ S ↔ ∃ a b, A = D a b := by
  let S : NonUnitalSubring M := {
    carrier := { A | ∃ a b, A = D a b }
    zero_mem' := by
      refine ⟨0, 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    add_mem' := by
      rintro _ _ ⟨a,b,rfl⟩ ⟨x,y,rfl⟩
      refine ⟨a+x, b+y, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D]
    neg_mem' := by
      rintro _ ⟨a,b,rfl⟩
      refine ⟨-a, -b, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D]
    mul_mem' := by
      rintro _ _ ⟨a,b,rfl⟩ ⟨x,y,rfl⟩
      exact ⟨_, _, dupMul a b x y⟩ }
  exact ⟨S, fun _ => Iff.rfl⟩

theorem topClosed : ∃ S : NonUnitalSubring M, ∀ A : M, A ∈ S ↔ ∃ a b, A = T a b := by
  let S : NonUnitalSubring M := {
    carrier := { A | ∃ a b, A = T a b }
    zero_mem' := by
      refine ⟨0, 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    add_mem' := by
      rintro _ _ ⟨a,b,rfl⟩ ⟨x,y,rfl⟩
      refine ⟨a+x, b+y, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [T]
    neg_mem' := by
      rintro _ ⟨a,b,rfl⟩
      refine ⟨-a, -b, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [T]
    mul_mem' := by
      rintro _ _ ⟨a,b,rfl⟩ ⟨x,y,rfl⟩
      exact ⟨_, _, topMul a b x y⟩ }
  exact ⟨S, fun _ => Iff.rfl⟩

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

theorem nullClosed : ∃ S : NonUnitalSubring M3, ∀ A : M3, A ∈ S ↔ ∃ a, A = N a := by
  let S : NonUnitalSubring M3 := {
    carrier := { A | ∃ a, A = N a }
    zero_mem' := by
      refine ⟨0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    add_mem' := by
      rintro _ _ ⟨a,rfl⟩ ⟨x,rfl⟩
      refine ⟨a+x, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [N]
    neg_mem' := by
      rintro _ ⟨a,rfl⟩
      refine ⟨-a, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [N]
    mul_mem' := by
      rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨0, nullProducts.2.1 a b⟩ }
  exact ⟨S, fun _ => Iff.rfl⟩

end Arche.RingAxioms
