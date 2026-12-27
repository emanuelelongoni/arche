import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet3.Divisors
open MeasureTheory Set Real
noncomputable section

abbrev R (m : ℕ) :=
  ((Int.castRingHom (ZMod m)).comp (RingHom.fst ℤ ℤ)).eqLocus
    ((Int.castRingHom (ZMod m)).comp (RingHom.snd ℤ ℤ))

def left (m : ℕ) : R m := ⟨(m,0), by
  change ((m : ℤ) : ZMod m) = (0 : ℤ)
  simp⟩
def right (m : ℕ) : R m := ⟨(0,m), by
  change ((0 : ℤ) : ZMod m) = (m : ℤ)
  simp⟩
def diag (m : ℕ) (n : ℤ) : R m := ⟨(n,n),rfl⟩
def reduce (m p : ℕ) : R m →+* ZMod p :=
  (Int.castRingHom (ZMod p)).comp ((RingHom.fst ℤ ℤ).comp (R m).subtype)

lemma mem (m p : ℕ) (x : R m) :
    x ∈ RingHom.ker (reduce m p) ↔ (p : ℤ) ∣ x.val.1 :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem certificate (m : ℕ) (hm : 1 ≤ m) :
    (∀ p : ℕ, ∀ x : R m, x ∈ RingHom.ker (reduce m p) ↔ (p : ℤ) ∣ x.val.1) ∧
    (∀ Q : Ideal (R m), Q.IsPrime ∧ left m ∈ Q ∧ right m ∈ Q ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ Q = RingHom.ker (reduce m p)) ∧
    Function.Injective (fun p : ℕ => RingHom.ker (reduce m p)) ∧
    (∀ x : R m, (∃ y : R m, y ≠ 0 ∧ x*y = 0) ↔ x.val.1 = 0 ∨ x.val.2 = 0) := by
  refine ⟨mem m, ?_, ?_, ?_⟩
  · intro Q
    constructor
    · rintro ⟨hq,hl,hr⟩
      let _ : Q.IsPrime := hq
      let f := Ideal.Quotient.mk Q
      have fd (n : ℤ) : f (diag m n) = n := by
        have e : diag m n = (n : R m) := by
          apply Subtype.ext
          change (n,n) = (R m).subtype (n : R m)
          rw [map_intCast]
          rfl
        rw [e,map_intCast]
      have hfm : (m : (R m ⧸ Q)) = 0 := by
        have e : diag m m = left m + right m := by
          apply Subtype.ext
          change ((m : ℤ),(m : ℤ)) = ((m : ℤ)+0,0+(m : ℤ))
          simp
        have hz : f (diag m m) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          (by rw [e]; exact Q.add_mem hl hr)
        rw [fd, Int.cast_natCast] at hz
        exact hz
      let p := ringChar (R m ⧸ Q)
      have hd : p ∣ m := (ringChar.spec _ _).mp hfm
      let _ : NeZero p := ⟨by intro he; rw [he,zero_dvd_iff] at hd; omega⟩
      refine ⟨p,(CharP.char_is_prime_of_pos (R m ⧸ Q) p).out,hd,?_⟩
      ext x
      obtain ⟨k,hk⟩ := ((ZMod.intCast_eq_intCast_iff x.val.1 x.val.2 m).mp x.property).dvd
      have e : x = diag m x.val.1 + diag m k * right m := by
        apply Subtype.ext
        change x.val = (x.val.1 + k*0,x.val.1 + k*(m : ℤ))
        exact Prod.ext (by simp) (by linarith)
      have fx : f x = x.val.1 := by
        calc
          f x = f (diag m x.val.1 + diag m k * right m) := congrArg f e
          _ = _ := by
            rw [map_add,map_mul,show f (right m) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr,
              mul_zero,add_zero,fd]
      rw [mem, ← Ideal.Quotient.eq_zero_iff_mem]
      change f x = 0 ↔ _
      rw [fx]
      exact CharP.intCast_eq_zero_iff (R m ⧸ Q) p x.val.1
    · rintro ⟨p,hp,hd,rfl⟩
      let _ : Fact p.Prime := ⟨hp⟩
      refine ⟨RingHom.ker_isPrime _, (mem m p _).mpr ?_, (mem m p _).mpr (dvd_zero _)⟩
      exact Int.natCast_dvd_natCast.mpr hd
  · intro p q e
    change RingHom.ker (reduce m p) = RingHom.ker (reduce m q) at e
    have d (k : ℕ) : p ∣ k ↔ q ∣ k := by
      have t := mem m p (diag m k)
      rw [e,mem] at t
      replace t := t.symm
      change (p : ℤ) ∣ (k : ℤ) ↔ (q : ℤ) ∣ (k : ℤ) at t
      simpa only [Int.natCast_dvd_natCast] using t
    exact Nat.dvd_antisymm ((d q).mpr dvd_rfl) ((d p).mp dvd_rfl)
  · intro x
    constructor
    · rintro ⟨y,hy,hxy⟩
      by_contra! h
      apply hy
      apply Subtype.ext
      exact Prod.ext
        ((mul_eq_zero.mp (show x.val.1*y.val.1 = 0 from congrArg (fun z : R m => z.val.1) hxy)).resolve_left h.1)
        ((mul_eq_zero.mp (show x.val.2*y.val.2 = 0 from congrArg (fun z : R m => z.val.2) hxy)).resolve_left h.2)
    · have h : (m : ℤ) ≠ 0 := by omega
      rintro (hx|hx)
      · refine ⟨left m,fun e => h (congrArg (fun z : R m => z.val.1) e),?_⟩
        apply Subtype.ext
        change (x.val.1*(m : ℤ),x.val.2*0) = (0,0)
        simp [hx]
      · refine ⟨right m,fun e => h (congrArg (fun z : R m => z.val.2) e),?_⟩
        apply Subtype.ext
        change (x.val.1*0,x.val.2*(m : ℤ)) = (0,0)
        simp [hx]

end
end Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet3.Divisors
