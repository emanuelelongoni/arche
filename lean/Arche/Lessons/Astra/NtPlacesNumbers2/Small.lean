import Arche.Lessons.Astra.NtPlacesNumbers2.Invariants

/-! Small residue fields. For each possible value of t the displayed element of prime norm generates the ideal. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Small

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared


open Ideal
variable {F : Type*} [Field F]

theorem five (x : F) (e : x^3 = 6) (p : (5:F) = 0) (pow : x^5 = x) : x = 1 := by
  have one : x^3 = 1 := by linear_combination e + p
  have ne : x ≠ 0 := by intro h; simp [h] at one
  apply mul_left_cancel₀ ne
  linear_combination pow - x^2 * one

theorem seven (x : F) (e : x^3 = 6) (p : (7:F) = 0) : x = -1 ∨ x = -2 ∨ x = -4 := by
  have prod : (x+1)*((x+2)*(x+4)) = 0 := by
    linear_combination e + (x^2+2*x+2)*p
  simpa only [mul_eq_zero,add_eq_zero_iff_eq_neg] using prod

theorem possible (p : ℕ) (h : p.Prime) (le : p ≤ 8) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  interval_cases p <;> first | decide | exact absurd h (by decide)

theorem generator [Fintype F] (x : F) (e : x^3 = 6) (le : Fintype.card F ≤ 8) :
    ∃ a b c : ℤ, (a:F) + b*x + c*x^2 = 0 ∧
      (a^3 + 6*b^3 + 36*c^3 - 18*a*b*c).natAbs.Prime := by
  let p := ringChar F
  have pr : p.Prime := CharP.char_is_prime F _
  have dvd : p ∣ Fintype.card F := (ringChar.spec _ _).mp (Nat.cast_card_eq_zero F)
  have size := Fintype.card_pos (α := F)
  have ep : (p : F) = 0 := (ringChar.spec _ _).mpr dvd_rfl
  rcases possible _ pr ((Nat.le_of_dvd size dvd).trans le) with h|h|h|h
  · rw [h] at ep
    norm_num at ep
    have z : x = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination e + 3*ep)
    exact ⟨2,-1,0,by norm_num [z]; exact ep,by decide⟩
  · rw [h] at ep
    norm_num at ep
    have z : x = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination e + 2*ep)
    exact ⟨3,2,1,by norm_num [z]; exact ep,by decide⟩
  · rw [h] at ep dvd
    norm_num at ep
    have card : Fintype.card F = 5 := by omega
    have o := five x e ep (by rw [← card]; exact FiniteField.pow_card x)
    exact ⟨-1,1,0,by norm_num [o],by decide⟩
  · rw [h] at ep
    norm_num at ep
    rcases seven x e ep with u|u|u
    · exact ⟨1,1,0,by norm_num [u],by decide⟩
    · refine ⟨7,-2,-1,?_,by decide⟩
      rw [u]; push_cast; linear_combination ep
    · refine ⟨-5,1,1,?_,by decide⟩
      rw [u]; push_cast; linear_combination ep

variable {K : Type*} [Field K] [NumberField K] (m : Model K)

include m in
theorem principal : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I prime low
  let P := (I : Ideal (𝓞 K))
  have ne : P ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  have : P.IsMaximal := prime.isMaximal ne
  let F := (𝓞 K) ⧸ P
  let : Field F := Ideal.Quotient.field P
  have : Finite F := finiteQuotientOfFreeOfNeBot P ne
  let := Fintype.ofFinite F
  let q : 𝓞 K →+* F := Ideal.Quotient.mk P
  have size : Fintype.card F ≤ 8 := by
    have h : (absNorm P : ℝ) < 9 := low.trans_lt (Invariants.bound m)
    have h' : absNorm P < 9 := by exact_mod_cast h
    rw [absNorm_eq_natCard,Nat.card_eq_fintype_card] at h'
    exact Nat.le_of_lt_succ h'
  obtain ⟨a,b,c,zero,h⟩ := generator (q m.t) (by rw [← map_pow,m.cube,map_ofNat]) size
  have mem : elem m a b c ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (elem m a b c) = 0
    simpa only [elem,map_add,map_mul,map_pow,map_intCast] using zero
  have norm : (absNorm (Ideal.span {elem m a b c})).Prime := by
    rw [absNorm_span_singleton,Norm.normZ]
    exact h
  have max : (Ideal.span {elem m a b c}).IsMaximal :=
    (isPrime_of_irreducible_absNorm ((Nat.prime_iff.mp norm).irreducible)).isMaximal (by
      intro bot; rw [bot,absNorm_bot] at norm; exact norm.ne_zero rfl)
  have eq := max.eq_of_le prime.ne_top ((span_singleton_le_iff_mem P).mpr mem)
  exact ⟨elem m a b c,eq.symm⟩

end Arche.Lessons.Astra.NtPlacesNumbers2.Small
