import Mathlib.GroupTheory.Perm.Support.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-! # An automorphism that keeps every class and is no conjugation

Certificate for `grp.self.false-class-preserving.witness`. The numbers `1, 2, 3, …` of the text are
`0, 1, 2, …` here. So `π` exchanges `0` and `1`, `2` and `3`, and so on, and the odd number `a` of the
text is an even number. -/

namespace Arche.Lessons.Next.N2Self.ClassPreserving

open Equiv

/-- The permutations of the numbers that move only finitely many of them. -/
def F : Subgroup (Perm ℕ) where
  carrier := {x | {n | x n ≠ n}.Finite}
  one_mem' := by simp
  mul_mem' {x y} hx hy := (hx.union hy).subset fun n hn => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hn (by rw [Perm.mul_apply, h.2, h.1])
  inv_mem' {x} hx := hx.subset fun n hn h => hn (Perm.inv_eq_iff_eq.mpr h.symm)

theorem mem_F {x : Perm ℕ} : x ∈ F ↔ {n | x n ≠ n}.Finite := Iff.rfl

/-- The neighbour of a number. -/
def other (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

theorem other_other (n : ℕ) : other (other n) = n := by unfold other; split_ifs <;> omega

/-- The permutation `π` that exchanges all neighbours at once. -/
def π : Perm ℕ := ⟨other, other, other_other, other_other⟩

theorem π_apply (n : ℕ) : π n = if n % 2 = 0 then n + 1 else n - 1 := rfl

theorem π_inv : π⁻¹ = π := rfl

/-- `π` moves every number, so it does not lie in `F`. -/
theorem π_not_mem : π ∉ F := by
  intro h
  have all : {n | π n ≠ n} = Set.univ := Set.eq_univ_of_forall fun n => by
    change π n ≠ n
    rw [π_apply]; split_ifs <;> omega
  rw [mem_F, all] at h
  exact Set.infinite_univ h

/-- `π x π⁻¹` moves only the images under `π` of the numbers that `x` moves. -/
theorem conj_mem {x : Perm ℕ} (hx : x ∈ F) : π * x * π⁻¹ ∈ F := by
  refine (hx.image π).subset fun n hn => ⟨π⁻¹ n, fun h => hn ?_, π.apply_symm_apply n⟩
  rw [Perm.mul_apply, Perm.mul_apply, h]
  exact π.apply_symm_apply n

/-- `π (π x π⁻¹) π⁻¹ = x`. -/
theorem conj_conj (x : Perm ℕ) : π * (π * x * π⁻¹) * π⁻¹ = x := by
  have sq : π * π = 1 := by rw [← π_inv, inv_mul_eq_one, π_inv]
  rw [π_inv]
  calc π * (π * x * π) * π = (π * π) * x * (π * π) := by group
    _ = x := by rw [sq, one_mul, mul_one]

/-- The automorphism `f(x) = π x π⁻¹` of `F`. Its inverse is itself. -/
def f : MulAut F where
  toFun x := ⟨π * x * π⁻¹, conj_mem x.2⟩
  invFun x := ⟨π * x * π⁻¹, conj_mem x.2⟩
  left_inv x := Subtype.ext (conj_conj x)
  right_inv x := Subtype.ext (conj_conj x)
  map_mul' x y := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

theorem coe_f (x : F) : (f x : Perm ℕ) = π * x * π⁻¹ := rfl

/-- The product `π_k` of the first `k` exchanges. -/
def first : ℕ → Perm ℕ
  | 0 => 1
  | k + 1 => first k * swap (2 * k) (2 * k + 1)

/-- `π_k` agrees with `π` on the first `2k` numbers and fixes all larger ones. -/
theorem first_apply (k n : ℕ) : first k n = if n < 2 * k then π n else n := by
  induction k generalizing n with
  | zero => simp [first]
  | succ k ih =>
    rw [first, Perm.mul_apply, ih, swap_apply_def]
    simp only [π_apply]
    split_ifs <;> omega

theorem first_mem (k : ℕ) : first k ∈ F :=
  (Set.finite_lt_nat (2 * k)).subset fun n hn => by
    by_contra h
    exact hn (by rw [first_apply]; exact ite_eq_right h)

/-- `π` sends the first `2k` numbers to themselves. -/
theorem π_lt {k n : ℕ} : π n < 2 * k ↔ n < 2 * k := by
  rw [π_apply]; split_ifs <;> omega

theorem first_inv_apply (k n : ℕ) : (first k)⁻¹ n = if n < 2 * k then π n else n := by
  rw [Perm.inv_eq_iff_eq, first_apply]
  by_cases h : n < 2 * k
  · rw [ite_eq_left h, ite_eq_left (π_lt.mpr h)]; exact (other_other n).symm
  · rw [ite_eq_right h, ite_eq_right h]

/-- If `x` moves none of the numbers from `2k` on, then `π x π⁻¹ = π_k x π_k⁻¹`. -/
theorem same_conj {x : Perm ℕ} {k : ℕ} (hx : ∀ n, 2 * k ≤ n → x n = n) :
    π * x * π⁻¹ = first k * x * (first k)⁻¹ := by
  -- `x` keeps the set of the first `2k` numbers
  have keep : ∀ n, n < 2 * k → x n < 2 * k := by
    intro n hn
    by_contra h
    have := x.injective (hx (x n) (not_lt.mp h))
    omega
  ext n
  simp only [Perm.mul_apply, π_inv, first_inv_apply]
  by_cases h : n < 2 * k
  · -- both agree on the first `2k` numbers
    rw [ite_eq_left h, first_apply, ite_eq_left (keep _ (π_lt.mpr h))]
  · -- both fix all larger numbers
    have h' : ¬ π n < 2 * k := fun e => h (π_lt.mp e)
    rw [ite_eq_right h, hx n (not_lt.mp h), first_apply, ite_eq_right h, hx _ (not_lt.mp h')]
    exact other_other n

/-- `f` keeps every class: `f(x) = π_k x π_k⁻¹` for some `k`. -/
theorem keeps_classes (x : F) : ∃ k, f x = ⟨first k, first_mem k⟩ * x * ⟨first k, first_mem k⟩⁻¹ := by
  obtain ⟨m, hm⟩ := x.2.bddAbove
  refine ⟨m + 1, Subtype.ext (same_conj fun n hn => ?_)⟩
  by_contra h
  have := hm h
  omega

/-- `f` is no conjugation by an element of `F`. -/
theorem no_conjugation (σ : F) : f ≠ MulAut.conj σ := by
  intro h
  -- a number `a` after which `σ` moves nothing
  obtain ⟨m, hm⟩ := σ.2.bddAbove
  have fixes : ∀ n, m < n → (σ : Perm ℕ) n = n := fun n hn => by
    by_contra e
    have := hm e
    omega
  set a := 2 * (m + 1) with ha
  have mem : swap a (a + 2) ∈ F := (Set.toFinite {a, a + 2}).subset fun n hn => by
    by_contra e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at e
    exact hn (swap_apply_of_ne_of_ne e.1 e.2)
  have eq : π * swap a (a + 2) * π⁻¹ = σ * swap a (a + 2) * (σ : Perm ℕ)⁻¹ :=
    congrArg Subtype.val (DFunLike.congr_fun h (⟨swap a (a + 2), mem⟩ : F))
  -- a conjugation relabels: the two sides are `(a+1 a+3)` and `(a a+2)`
  rw [← swap_apply_apply, ← swap_apply_apply, fixes a (by omega), fixes (a + 2) (by omega)] at eq
  have p : π a = a + 1 := by rw [π_apply, ite_eq_left (by omega)]
  have q : π (a + 2) = a + 3 := by rw [π_apply, ite_eq_left (by omega)]
  rw [p, q] at eq
  have := congrArg (fun z : Perm ℕ => z a) eq
  simp only [swap_apply_left] at this
  rw [swap_apply_of_ne_of_ne (by omega) (by omega)] at this
  omega

/-- `grp.self.false-class-preserving.witness`, refuting `grp.self.false-class-preserving`. The
permutation `π` lies outside `F`, conjugation by `π` is an automorphism `f` of `F` with `f² = id`, it
sends every element to a conjugate in `F`, and it is no conjugation by an element of `F`. So the
general claim is false. -/
theorem class_preserving :
    (π ∉ F ∧ (∀ x : F, (f x : Perm ℕ) = π * x * π⁻¹) ∧ f⁻¹ = f ∧
      (∀ x : F, ∃ g : F, f x = g * x * g⁻¹) ∧ ∀ σ : F, ¬ ∀ x : F, f x = σ * x * σ⁻¹) ∧
    ¬ ∀ (G : Type) [Group G] (h : MulAut G),
      (∀ x, ∃ g, h x = g * x * g⁻¹) → ∃ g, ∀ x, h x = g * x * g⁻¹ := by
  have keep : ∀ x : F, ∃ g : F, f x = g * x * g⁻¹ := fun x =>
    let ⟨k, hk⟩ := keeps_classes x
    ⟨_, hk⟩
  have none : ∀ σ : F, ¬ ∀ x : F, f x = σ * x * σ⁻¹ := fun σ h =>
    no_conjugation σ (MulEquiv.ext h)
  refine ⟨⟨π_not_mem, coe_f, rfl, keep, none⟩, fun claim => ?_⟩
  obtain ⟨σ, hσ⟩ := claim F f keep
  exact none σ hσ

end Arche.Lessons.Next.N2Self.ClassPreserving
