import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal


/-- The arithmetic assumptions used to put the discriminant in the form -p. -/
structure PrimeData (p : ℕ) : Prop where
  prime : p.Prime
  large : 3 < p
  mod : p % 8 = 3

def delta (p : ℕ) : ℂ := Real.sqrt p * Complex.I
def om (p : ℕ) : ℂ := (1 + delta p) / 2
def ints (p : ℕ) : Subring ℂ := Subring.closure {om p}
def quad (p : ℕ) := IntermediateField.adjoin ℚ ({delta p} : Set ℂ)

/-- The upper half-plane parameter of the integral basis (ω, 1). -/
def tau (p : ℕ) (h : PrimeData p) : UpperHalfPlane :=
  ⟨om p, by
    have := h.prime.pos
    simp [om, delta, Complex.div_ofNat_im]
    positivity⟩

lemma delta_sq (p : ℕ) : delta p ^ 2 = -(p : ℂ) := by
  rw [delta, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  simp

lemma om_sq {p : ℕ} (h : PrimeData p) : om p ^ 2 = om p - ↑((p+1)/4 : ℕ) := by
  have ha := h.mod
  have he : (4 : ℂ) * ↑((p+1)/4 : ℕ) = (p : ℂ) + 1 := by exact_mod_cast (show 4*((p+1)/4) = p+1 by omega)
  unfold om
  linear_combination (delta_sq p + he) / 4

lemma om_mem (p : ℕ) : om p ∈ ints p := Subring.subset_closure (mem_singleton _)

lemma coeffs {p : ℕ} (h : PrimeData p) {x : ℂ} : x ∈ ints p ↔
    ∃ a b : ℤ, x = a + b * om p := by
  let S : Subring ℂ :=
    { carrier := {x | ∃ a b : ℤ, x = a + b * om p}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
        exact ⟨a+c,b+d,by push_cast; ring⟩
      neg_mem' := by
        rintro _ ⟨a,b,rfl⟩
        exact ⟨-a,-b,by push_cast; ring⟩
      mul_mem' := by
        rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
        refine ⟨a*c-b*d*↑((p+1)/4 : ℕ), a*d+b*c+b*d, ?_⟩
        have he := om_sq h
        generalize (p+1)/4 = k at he ⊢
        push_cast
        linear_combination (b : ℂ) * (d : ℂ) * he }
  constructor
  · have hs : ints p ≤ S := Subring.closure_le.mpr <| singleton_subset_iff.mpr ⟨0,1,by simp⟩
    exact fun hx => hs hx
  · rintro ⟨a,b,rfl⟩
    exact (ints p).add_mem (intCast_mem (ints p) _)
      ((ints p).mul_mem (intCast_mem (ints p) _) (om_mem _))

lemma independent {p : ℕ} (h : PrimeData p) {a b : ℤ} (he : (a : ℂ) + b * om p = 0) :
    a = 0 ∧ b = 0 := by
  have him := congrArg Complex.im he
  have hzero : (om p).im ≠ 0 := (tau p h).im_pos.ne'
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    zero_mul, add_zero, zero_add, Complex.zero_im] at him
  have hb : b = 0 := by exact_mod_cast (mul_eq_zero.mp him).resolve_right hzero
  subst b
  simp at he
  exact ⟨he,rfl⟩

/-- All symmetries used below are abstract field automorphisms, with no continuity assumed. -/
abbrev Sym := ℂ ≃+* ℂ

/-- The lattice c times the full order. -/
structure Scaled (p : ℕ) (c : ℂ) (L : PeriodPair) : Prop where
  nonzero : c ≠ 0
  lattice : ∀ z, z ∈ L.lattice ↔ ∃ x ∈ ints p, z = c*x

def invariant (L : PeriodPair) : ℂ := 1728 * L.g₂^3 / (L.g₂^3 - 27 * L.g₃^2)

def cubic {R : Type*} [CommRing R] (j : ℤ) : Polynomial R :=
  (Polynomial.X - Polynomial.C 16)^3 - Polynomial.C (j : R) * Polynomial.X
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared

