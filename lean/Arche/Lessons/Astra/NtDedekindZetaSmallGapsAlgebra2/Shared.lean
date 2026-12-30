import Arche.Lessons.GenusTheory.TwoDiscriminants

/-! The oriented quadratic order of discriminant −56 and its ideals of norms 3 and 2. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Shared

open Ideal
open Arche.Lessons.QuadraticIdeals.Forms (Form eval equivalent)
open Arche.Lessons.GenusTheory SharedForms TwoDiscriminants
open Arche.Lessons.GenusTheory.Shared (R nm Belongs absNorm_elem norm_coord lattice)
open scoped nonZeroDivisors

set_option maxHeartbeats 600000

abbrev O := R 0 14
abbrev NZ := (Ideal O)⁰
abbrev C := ClassGroup O
abbrev cl := ClassGroup.mk0 (R := O)
abbrev size (I : NZ) := absNorm I.val
abbrev F := Form (0 ^ 2 - 4 * 14)

def w : O := ⟨0, 1⟩

lemma coords (z : O) : nm z = z.re ^ 2 + 14 * z.im ^ 2 := by
  simp [norm_coord, Arche.Lessons.QuadraticIdeals.Forms.N]

lemma avoid (n : ℤ) (lo : 2 ≤ n) (hi : n ≤ 3) (x y : ℤ) : x ^ 2 + 14 * y ^ 2 ≠ n := by
  intro h
  have hy : y = 0 := by
    by_contra hn
    have := sq_pos_of_ne_zero hn
    nlinarith [sq_nonneg x]
  subst y
  have h₁ : -1 ≤ x := by by_contra! h'; nlinarith
  have h₂ : x ≤ 1 := by by_contra! h'; nlinarith
  interval_cases x <;> norm_num at h <;> omega

lemma P_norm : absNorm (span ({3, 1 + w} : Set O)) = 3 := by
  exact_mod_cast (show (absNorm (span ({3, 1 + w} : Set O)) : ℤ) = 3 from
    (lattice (d := 0) (k := 14) b3 (1 + w) (by decide) (by decide)).2.1)

lemma Q_norm : absNorm (span ({2, w} : Set O)) = 2 := by
  exact_mod_cast (show (absNorm (span ({2, w} : Set O)) : ℤ) = 2 from
    (lattice (d := 0) (k := 14) b2 w (by decide) (by decide)).2.1)

def P : NZ := ⟨span {3, 1 + w}, absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [P_norm]; decide)⟩
def Q : NZ := ⟨span {2, w}, absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [Q_norm]; decide)⟩
def c : C := cl P

lemma nonzero (I : NZ) : I.val ≠ ⊥ := nonZeroDivisors.coe_ne_zero I

lemma prime_of_norm {I : NZ} {p : ℕ} (hp : p.Prime) (e : size I = p) : I.val.IsPrime :=
  isPrime_of_irreducible_absNorm (show Irreducible (size I) from e.symm ▸ hp.prime.irreducible)

lemma P_prime : P.val.IsPrime := prime_of_norm (by decide : Nat.Prime 3) P_norm
lemma Q_prime : Q.val.IsPrime := prime_of_norm (by decide : Nat.Prime 2) Q_norm

lemma P_class : c = cls b3 := by
  apply cls_eq (I := P)
  obtain ⟨hb, ha, _, hn⟩ := (lattice (d := 0) (k := 14) b3 (1 + w) (by decide) (by decide))
  exact ⟨_, _, hb, fun x y => (hn x y).trans (congrArg (· * eval b3 x y) ha.symm)⟩

lemma Q_class : cl Q = cls b2 := by
  apply cls_eq (I := Q)
  obtain ⟨hb, ha, _, hn⟩ := (lattice (d := 0) (k := 14) b2 w (by decide) (by decide))
  exact ⟨_, _, hb, fun x y => (hn x y).trans (congrArg (· * eval b2 x y) ha.symm)⟩

def bar (I : NZ) : NZ :=
  ⟨Classes.conj I.val, absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by
    rw [Classes.absNorm_conj]; exact absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr I.property)⟩

lemma bar_size (I : NZ) : size (bar I) = size I := Classes.absNorm_conj _

lemma bar_product (I : NZ) : I.val * (bar I).val = span {((size I : ℤ) : O)} :=
  Classes.mul_conj (nonzero I)

lemma bar_class (I : NZ) : cl (bar I) = (cl I)⁻¹ :=
  eq_inv_of_mul_eq_one_right (Classes.mk0_principal (bar_product I))

lemma card : Nat.card C = 4 := card56

lemma reduced (f : F) : equivalent f b1 ∨ equivalent f b2 ∨ equivalent f b3 ∨ equivalent f b4 :=
  (list56 f).imp cls_iff.mp (Or.imp cls_iff.mp (Or.imp cls_iff.mp cls_iff.mp))

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Shared
