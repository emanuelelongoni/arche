import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Arche.Developments.TorsorFibreOfMultiplication.Check04

/-!
Certificate for the check `dev.grp.actions.torsors.fibre-of-multiplication.check-04`.

A torsor is a non-empty set on which the group acts so that for any two points `x, y` exactly one
group element carries `x` to `y`. The answer is options (a), (d), (f) (indices 0, 3, 5):

* (a) `A₃` on `{1,2,3}` (`Fin 3`, points `0 1 2`), by application `g i`: torsor.
* (b) `S₃` on `Fin 3`: not a torsor; `(1 2) = swap 0 1` and `(1 2 3) = finRotate 3` both send `0` to `1`.
* (c) `ℤ` on `ℝ` by `n • t = t + n`: free, but `0` is not carried to `1/2`.
* (d) `ℝ` on `ℝ` by `s • t = t + s`: torsor.
* (e) `S₃` on `S₃` by conjugation: the point `1` is fixed by every element (so by a non-identity one),
  and `(1 2)` is not a conjugate of `1`.
* (f) `H = {1, (1 2)}` on the coset `C = (1 3)H` by `h • y = y h⁻¹`: torsor, where `C = {(1 3), (1 2 3)}`.
  `H` is given as an explicit set with closure proofs, `C` as the set `{(1 3) h : h ∈ H}`.

Conventions: `S₃ = Equiv.Perm (Fin 3)`, cycles on `1,2,3` are written on `0,1,2`, products compose
right to left.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- (a) `A₃` acting on the three points is a torsor: exactly one element carries `i` to `j`. -/
theorem option_a (i j : Fin 3) :
    ∃! g : S3, g ∈ alternatingGroup (Fin 3) ∧ g i = j := by
  simp only [Equiv.Perm.mem_alternatingGroup]
  revert i j
  simp only [ExistsUnique]
  decide

/-- (b) `S₃` on three points is not a torsor: two different elements carry `0` to `1`. -/
theorem option_b_wrong :
    ∃ i j : Fin 3, ∃ g g' : S3, g ≠ g' ∧ g i = j ∧ g' i = j :=
  ⟨0, 1, Equiv.swap 0 1, finRotate 3, by decide, by decide, by decide⟩

/-- (c) `ℤ` on `ℝ` by translation: no integer carries `0` to `1/2`. -/
theorem option_c_not_transitive : ¬ ∃ n : ℤ, (0 : ℝ) + (n : ℝ) = 1 / 2 := by
  rintro ⟨n, hn⟩
  have h1 : (2 * n : ℝ) = 1 := by linarith
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast h1
  omega

/-- (c) The action of `ℤ` on `ℝ` is free. -/
theorem option_c_free : ∀ (n : ℤ) (t : ℝ), t + n = t → n = 0 := by
  intro n t h
  have : (n : ℝ) = 0 := by linarith
  exact_mod_cast this

/-- (d) `ℝ` on `ℝ` by translation is a torsor. -/
theorem option_d (t t' : ℝ) : ∃! s : ℝ, t + s = t' := by
  refine ⟨t' - t, by ring, ?_⟩
  intro s hs
  linarith

/-- (e) Conjugation fixes the point `1`. -/
theorem option_e_fixed : ∀ g : S3, g * 1 * g⁻¹ = 1 := by
  intro g; simp

/-- (e) There is a non-identity element, so the stabiliser of `1` is not trivial. -/
theorem option_e_nontrivial : ∃ g : S3, g ≠ 1 :=
  ⟨Equiv.swap 0 1, by decide⟩

/-- (e) The point `(1 2)` is not in the orbit of `1`. -/
theorem option_e_not_transitive : ¬ ∃ g : S3, g * 1 * g⁻¹ = Equiv.swap 0 1 := by
  rintro ⟨g, hg⟩
  rw [option_e_fixed g] at hg
  exact absurd hg (by decide)

/-- The subgroup `H = {1, (1 2)}`, as an explicit set. -/
def H : Set S3 := {h | h = 1 ∨ h = Equiv.swap 0 1}

/-- `H` is closed under multiplication. -/
theorem H_mul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H := by
  intro a ha b hb
  simp only [H, Set.mem_ofPred_eq] at *
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- `H` is closed under inverses. -/
theorem H_inv : ∀ a ∈ H, a⁻¹ ∈ H := by
  intro a ha
  simp only [H, Set.mem_ofPred_eq] at *
  rcases ha with rfl | rfl <;> decide

/-- `H` contains the identity. -/
theorem H_one : (1 : S3) ∈ H := Or.inl rfl

/-- The coset `C = (1 3) H`. -/
def C : Set S3 := {y | ∃ h ∈ H, y = Equiv.swap 0 2 * h}

/-- `(1 3)(1 2) = (1 2 3)`. -/
theorem swap_mul_swap : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 = finRotate 3 := by decide

/-- `C = {(1 3), (1 2 3)}`. -/
theorem C_eq : C = {Equiv.swap 0 2, finRotate 3} := by
  ext y
  simp only [C, H, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, rfl | rfl, rfl⟩
    · left; simp
    · right; exact swap_mul_swap
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨Equiv.swap 0 1, Or.inr rfl, swap_mul_swap.symm⟩

/-- (f) The action `y ↦ y h⁻¹` of `H` stays in `C`. -/
theorem option_f_closed : ∀ y ∈ C, ∀ h : S3, h ∈ H → y * h⁻¹ ∈ C := by
  rintro y ⟨k, hk, rfl⟩ h hh
  exact ⟨k * h⁻¹, H_mul _ hk _ (H_inv _ hh), by simp [mul_assoc]⟩

/-- (f) For any two points of `C` exactly one `h ∈ H` has `y h⁻¹ = y'`. -/
theorem option_f : ∀ y ∈ C, ∀ y' ∈ C, ∃! h : S3, h ∈ H ∧ y * h⁻¹ = y' := by
  intro y hy y' hy'
  rw [C_eq] at hy hy'
  simp only [H, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hy' ⊢
  simp only [ExistsUnique]
  rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> decide

/-- The certificate for check 04. -/
theorem certificate :
    (∀ i j : Fin 3, ∃! g : S3, g ∈ alternatingGroup (Fin 3) ∧ g i = j) ∧
    (∃ i j : Fin 3, ∃ g g' : S3, g ≠ g' ∧ g i = j ∧ g' i = j) ∧
    ((¬ ∃ n : ℤ, (0 : ℝ) + (n : ℝ) = 1 / 2) ∧ (∀ (n : ℤ) (t : ℝ), t + n = t → n = 0)) ∧
    (∀ t t' : ℝ, ∃! s : ℝ, t + s = t') ∧
    ((∀ g : S3, g * 1 * g⁻¹ = 1) ∧ (∃ g : S3, g ≠ 1) ∧
      ¬ ∃ g : S3, g * 1 * g⁻¹ = Equiv.swap 0 1) ∧
    ((∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) ∧ (∀ a ∈ H, a⁻¹ ∈ H) ∧ (1 : S3) ∈ H ∧
      Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 = finRotate 3 ∧
      C = {Equiv.swap 0 2, finRotate 3} ∧
      (∀ y ∈ C, ∀ h : S3, h ∈ H → y * h⁻¹ ∈ C) ∧
      (∀ y ∈ C, ∀ y' ∈ C, ∃! h : S3, h ∈ H ∧ y * h⁻¹ = y')) :=
  ⟨option_a, option_b_wrong, ⟨option_c_not_transitive, option_c_free⟩, option_d,
    ⟨option_e_fixed, option_e_nontrivial, option_e_not_transitive⟩,
    ⟨H_mul, H_inv, H_one, swap_mul_swap, C_eq, option_f_closed, option_f⟩⟩

end Arche.Developments.TorsorFibreOfMultiplication.Check04
