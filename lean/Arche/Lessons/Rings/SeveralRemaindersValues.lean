import Mathlib

noncomputable section
namespace Arche.Rings.SeveralRemaindersValues
open Polynomial
open Ideal.Quotient (mk)

variable {A : Type*} [CommRing A]

-- Step 1 (homomorphism). Pair the two evaluation homomorphisms.
def eps (A : Type*) [CommRing A] : A[X] →+* A × A :=
  (evalRingHom 1).prod (evalRingHom (-1))

theorem coords (f : A[X]) : eps A f = (f.eval 1, f.eval (-1)) := rfl

-- Step 2 (reduce). The two indicator sums run over exactly the support of f.
def evenSum (f : A[X]) := ∑ n ∈ f.support, if n % 2 = 0 then f.coeff n else 0
def oddSum (f : A[X]) := ∑ n ∈ f.support, if n % 2 = 0 then 0 else f.coeff n

theorem lower (n : ℕ) : ∃ q : A[X],
    X^n = (if n % 2 = 0 then 1 else X) + q * (X^2-1) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | more n ih _ =>
    obtain ⟨q,h⟩ := ih
    refine ⟨q + X^n, ?_⟩
    rw [show (n+2)%2 = n%2 by omega, add_mul, ← add_assoc, ← h]
    have step : (X : A[X])^(n+2) - X^n = X^n*(X^2-1) := by rw [pow_add]; ring
    rw [← step]
    abel

theorem reduce (f : A[X]) : ∃ q : A[X],
    f = C (evenSum f) + C (oddSum f) * X + q * (X^2-1) := by
  choose q h using (lower (A := A))
  refine ⟨∑ n ∈ f.support, C (f.coeff n) * q n, ?_⟩
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  simp only [evenSum, oddSum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [h n]
  split <;> simp <;> ring

-- Step 3 (kernel). Evaluate the linear part and kill the multiple.
def K (A : Type*) [CommRing A] := Ideal.span ({X^2-1} : Set A[X])

theorem linear (a b : A) : eps A (C a + C b * X) = (a+b,a-b) := by
  simp [coords, sub_eq_add_neg]

theorem vanish (q : A[X]) : eps A (q * (X^2-1)) = 0 := by
  simp [coords]

theorem values (f : A[X]) :
    eps A f = (evenSum f + oddSum f, evenSum f - oddSum f) := by
  obtain ⟨q,h⟩ := reduce f
  conv_lhs => rw [h, map_add, vanish, add_zero, linear]

-- State cancellation explicitly to avoid imposing a domain hypothesis.
theorem kernel (cancel : ∀ a : A, 2*a = 0 → a = 0) : RingHom.ker (eps A) = K A := by
  ext f
  rw [RingHom.mem_ker, K, Ideal.mem_span_singleton]
  constructor
  · intro h
    rw [values, Prod.mk_eq_zero] at h
    have ha := cancel (evenSum f) (by linear_combination h.1 + h.2)
    have hb := cancel (oddSum f) (by linear_combination h.1 - h.2)
    obtain ⟨q,e⟩ := reduce f
    exact ⟨q, by simpa [ha,hb,mul_comm] using e⟩
  · rintro ⟨q,rfl⟩
    rw [mul_comm]
    exact vanish q

-- Step 4 (integer-image). Use the actual range as D, with its membership law.
theorem parity (u v : ℤ) : (u,v) ∈ (eps ℤ).range ↔ ∃ b : ℤ, u-v = 2*b := by
  constructor
  · rintro ⟨f,h⟩
    rw [values, Prod.mk.injEq] at h
    exact ⟨oddSum f, by rw [← h.1, ← h.2]; ring⟩
  · rintro ⟨b,h⟩
    exact ⟨C (v+b) + C b * X, by rw [linear, Prod.mk.injEq]; constructor <;> omega⟩

theorem kerZ : RingHom.ker (eps ℤ) = K ℤ := kernel (by intros; omega)

def intIso : (ℤ[X] ⧸ K ℤ) ≃+* (eps ℤ).range :=
  (Ideal.quotEquivOfEq kerZ.symm).trans (RingHom.quotientKerEquivRange _)

-- Step 5 (idempotents). Factor each coordinate equation, then test all four pairs.
theorem candidates (u : ℤ) (h : u*u = u) : u = 0 ∨ u = 1 := by
  have e : u*(u-1) = 0 := by rw [mul_sub,h,mul_one,sub_self]
  exact (mul_eq_zero.mp e).imp_right sub_eq_zero.mp

theorem idempotents (z : ℤ[X] ⧸ K ℤ) : z^2 = z ↔ z = 0 ∨ z = 1 := by
  constructor
  · intro h
    have e := congrArg intIso h
    rw [pow_two, map_mul] at e
    have p := congrArg Subtype.val e
    let u := (intIso z).val.1
    let v := (intIso z).val.2
    have hu : u*u = u := congrArg Prod.fst p
    have hv : v*v = v := congrArg Prod.snd p
    obtain ⟨b,hb⟩ := (parity u v).mp (intIso z).property
    rcases candidates u hu with h₁ | h₁ <;> rcases candidates v hv with h₂ | h₂
    · left
      apply intIso.injective
      rw [map_zero]
      exact Subtype.ext (Prod.ext h₁ h₂)
    · omega
    · omega
    · right
      apply intIso.injective
      rw [map_one]
      exact Subtype.ext (Prod.ext h₁ h₂)
  · rintro (rfl | rfl) <;> simp

-- Step 6 (rational-image). Interpolate with halves and evaluate both classes.
theorem onto : Function.Surjective (eps ℚ) := by
  rintro ⟨u,v⟩
  refine ⟨C ((u+v)/2) + C ((u-v)/2) * X, ?_⟩
  rw [linear, Prod.mk.injEq]
  constructor <;> ring

theorem kerQ : RingHom.ker (eps ℚ) = K ℚ := kernel (by intros; linarith)

def ratIso : (ℚ[X] ⧸ K ℚ) ≃+* ℚ × ℚ :=
  (Ideal.quotEquivOfEq kerQ.symm).trans (RingHom.quotientKerEquivOfSurjective onto)

theorem evaluation :
    RingHom.ker (eps ℤ) = K ℤ ∧ RingHom.ker (eps ℚ) = K ℚ ∧
    (∀ u v : ℤ, (u,v) ∈ (eps ℤ).range ↔ ∃ b : ℤ, u-v = 2*b) ∧
    (∀ f : ℤ[X], (intIso (mk (K ℤ) f)).val = (f.eval 1, f.eval (-1))) ∧
    (∀ z : ℤ[X] ⧸ K ℤ, z^2 = z ↔ z = 0 ∨ z = 1) ∧
    Function.Surjective (eps ℚ) ∧
    (∀ f : ℚ[X], ratIso (mk (K ℚ) f) = (f.eval 1, f.eval (-1))) ∧
    ratIso (mk (K ℚ) (C (1/2) * (1+X))) = (1,0) ∧
    ratIso (mk (K ℚ) (C (1/2) * (1-X))) = (0,1) := by
  have applyQ (f : ℚ[X]) : ratIso (mk (K ℚ) f) = (f.eval 1, f.eval (-1)) := rfl
  refine ⟨kerZ, kerQ, parity, fun _ => rfl, idempotents, onto, applyQ, ?_, ?_⟩ <;>
    rw [applyQ] <;> norm_num

#print axioms evaluation
end Arche.Rings.SeveralRemaindersValues
