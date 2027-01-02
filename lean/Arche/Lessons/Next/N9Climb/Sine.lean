import Arche.Lessons.Next.N1Circle.Entire
import Arche.Lessons.Next.N9Climb.PrimesBelow

/-!
# The zeros of the sine

Certificate for `ring.climb.eg-sine`.  The ring `E` of the entire functions and the division by
`z - a` come from the certificate of `ring.factors.entire`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.Sine

open Arche.Lessons.Next.N1Circle.Entire Real

/-- The place `kπ`. -/
noncomputable def at' (k : ℤ) : ℂ := k * π

/-- The map `f ↦ f(kπ)`. -/
noncomputable def value (k : ℤ) : E →+* ℂ := (Pi.evalRingHom (fun _ : ℂ => ℂ) (at' k)).comp E.subtype

theorem value_apply (k : ℤ) (f : E) : value k f = f.1 (at' k) := rfl

/-- The kernel `P_k` of `f ↦ f(kπ)`. -/
noncomputable def P (k : ℤ) : Ideal E := RingHom.ker (value k)

theorem mem_P {k : ℤ} {f : E} : f ∈ P k ↔ f.1 (at' k) = 0 := Iff.rfl

/-- The sine. -/
noncomputable def sine : E := ⟨Complex.sin, Complex.differentiable_sin⟩

/-- The functions that vanish at `kπ` are the multiples of `z - kπ`. -/
theorem P_eq (k : ℤ) : P k = Ideal.span {lin (at' k)} := by
  ext f
  rw [mem_P, Ideal.mem_span_singleton, lin_dvd_iff]

/-- `P_k` is prime, because `ℂ` is a domain. -/
theorem P_prime (k : ℤ) : (P k).IsPrime := RingHom.ker_isPrime (value k)

theorem sine_mem (k : ℤ) : sine ∈ P k := Complex.sin_int_mul_pi k

/-- `cos kπ ≠ 0`, because `sin kπ = 0`. -/
theorem cos_ne (k : ℤ) : Complex.cos (at' k) ≠ 0 := fun h => by
  have h1 := Complex.sin_sq_add_cos_sq (at' k)
  rw [h, show Complex.sin (at' k) = 0 from sine_mem k] at h1
  simp at h1

/-- `sin z = (z - kπ) h(z)` with `h(kπ) = cos kπ`, the derivative of the sine at `kπ`. -/
theorem exists_h (k : ℤ) : ∃ h : E, sine = lin (at' k) * h ∧ h.1 (at' k) = Complex.cos (at' k) := by
  obtain ⟨h, hh⟩ := (lin_dvd_iff (at' k) sine).mpr (sine_mem k)
  refine ⟨h, hh, ?_⟩
  have d1 : HasDerivAt (fun z => (z - at' k) * h.1 z) (Complex.cos (at' k)) (at' k) := by
    have e : (fun z => (z - at' k) * h.1 z) = Complex.sin :=
      (funext fun z => congrArg (fun f : E => f.1 z) hh).symm
    rw [e]
    exact Complex.hasDerivAt_sin _
  have dh : Differentiable ℂ h.1 := h.2
  have d2 := ((hasDerivAt_id (at' k)).sub_const (at' k)).mul (dh (at' k)).hasDerivAt
  have := d2.unique d1
  simpa using this

/-- No prime ideal over the sine lies properly inside `P_k`. -/
theorem no_smaller {k : ℤ} {Q : Ideal E} (hQ : Q.IsPrime) (hs : sine ∈ Q) (le : Q ≤ P k) :
    Q = P k := by
  obtain ⟨h, hh, hk⟩ := exists_h k
  have h1 : h ∉ P k := fun h0 => cos_ne k (hk ▸ mem_P.mp h0)
  have h2 : lin (at' k) ∈ Q := (hQ.mem_or_mem (hh ▸ hs)).resolve_right fun h0 => h1 (le h0)
  exact le_antisymm le (P_eq k ▸ (Ideal.span_singleton_le_iff_mem Q).mpr h2)

theorem at_injective : Function.Injective at' := fun k l h => by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact_mod_cast mul_right_cancel₀ hp h

/-- The ideals `P_k` are different from one another. -/
theorem P_injective : Function.Injective P := fun k l h => by
  have h1 : lin (at' k) ∈ P l := h ▸ mem_P.mpr (sub_self _)
  exact (at_injective (sub_eq_zero.mp (mem_P.mp h1))).symm

/-- Every `P_k` is minimal over the ideal that the sine generates. -/
theorem P_minimal (k : ℤ) : P k ∈ (Ideal.span {sine}).minimalPrimes :=
  ⟨⟨P_prime k, (Ideal.span_singleton_le_iff_mem _).mpr (sine_mem k)⟩, fun _ hQ le =>
    (no_smaller hQ.1 ((Ideal.span_singleton_le_iff_mem _).mp hQ.2) le).ge⟩

theorem infinite : (Ideal.span {sine}).minimalPrimes.Infinite :=
  (Set.infinite_range_of_injective P_injective).mono (by rintro _ ⟨k, rfl⟩; exact P_minimal k)

/-- `E` is not Noetherian, by part (b) of `ring.climb.primes-below`. -/
theorem not_noetherian : ¬ IsNoetherianRing E := fun _ =>
  infinite (PrimesBelow.primes_below.{0, 0}.1 E (Ideal.span {sine})).2.1

/-- The functions that vanish at `kπ` for all `k ≥ n`. -/
noncomputable def I (n : ℤ) : Ideal E := ⨅ k : {k : ℤ // n ≤ k}, P k

theorem mem_I {n : ℤ} {f : E} : f ∈ I n ↔ ∀ k : ℤ, n ≤ k → f.1 (at' k) = 0 := by
  simp only [I, Submodule.mem_iInf, Subtype.forall]
  rfl

/-- `sin z / (z - nπ)` lies in `I_{n+1}` and not in `I_n`. -/
theorem quotient_mem {n : ℤ} {q : E} (hq : sine = lin (at' n) * q) : q ∈ I (n + 1) ∧ q ∉ I n := by
  constructor
  · refine mem_I.mpr fun k hk => ?_
    have h1 : (lin (at' n) * q).1 (at' k) = 0 := hq ▸ sine_mem k
    rw [mul_apply, lin_apply] at h1
    refine (mul_eq_zero.mp h1).resolve_left fun h0 => ?_
    have := at_injective (sub_eq_zero.mp h0)
    omega
  · intro h
    obtain ⟨h', hh, hk⟩ := exists_h n
    have : lin (at' n) * q = lin (at' n) * h' := hq ▸ hh
    rw [mul_left_cancel₀ (lin_prime _).ne_zero this] at h
    exact cos_ne n (hk ▸ mem_I.mp h n le_rfl)

/-- The climb is strict at each place. -/
theorem climb (n : ℤ) : I n < I (n + 1) := by
  refine lt_of_le_of_ne (fun f hf => mem_I.mpr fun k hk => mem_I.mp hf k (by omega)) fun e => ?_
  obtain ⟨q, hq, -⟩ := exists_h n
  exact (quotient_mem hq).2 (e ▸ (quotient_mem hq).1)

/-- Certificate for `ring.climb.eg-sine`. -/
theorem eg_sine :
    -- the ideals `P_k`
    (∀ k : ℤ, (P k : Set E) = {f : E | f.1 (k * π) = 0} ∧ P k = Ideal.span {lin (k * π)} ∧
      (P k).IsPrime ∧ sine ∈ P k) ∧
    -- the function `h`
    (∀ k : ℤ, ∃ h : E, sine = lin (k * π) * h ∧ h.1 (k * π) = Complex.cos (k * π) ∧ h ∉ P k) ∧
    -- nothing lies between, and there are infinitely many
    (∀ (k : ℤ) (Q : Ideal E), Q.IsPrime → sine ∈ Q → Q ≤ P k → Q = P k) ∧
    Function.Injective P ∧ (∀ k, P k ∈ (Ideal.span {sine}).minimalPrimes) ∧
    (Ideal.span {sine}).minimalPrimes.Infinite ∧
    ¬ IsNoetherianRing E ∧
    -- the climb
    (∀ n : ℤ, (I n : Set E) = {f : E | ∀ k : ℤ, n ≤ k → f.1 (k * π) = 0} ∧ I n < I (n + 1) ∧
      ∃ q : E, (∀ z : ℂ, z ≠ n * π → q.1 z = Complex.sin z / (z - n * π)) ∧
        q ∈ I (n + 1) ∧ q ∉ I n) := by
  refine ⟨fun k => ⟨rfl, P_eq k, P_prime k, sine_mem k⟩, fun k => ?_,
    fun k Q hQ hs le => no_smaller hQ hs le, P_injective, P_minimal, infinite, not_noetherian,
    fun n => ⟨Set.ext fun f => mem_I, climb n, ?_⟩⟩
  · obtain ⟨h, hh, hk⟩ := exists_h k
    exact ⟨h, hh, hk, fun h0 => cos_ne k (hk ▸ mem_P.mp h0)⟩
  · obtain ⟨q, hq, -⟩ := exists_h n
    refine ⟨q, fun z hz => ?_, quotient_mem hq⟩
    have h1 : Complex.sin z = (z - n * π) * q.1 z := congrArg (fun f : E => f.1 z) hq
    rw [h1, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz)]

end Arche.Lessons.Next.N9Climb.Sine
