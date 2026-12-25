import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import Arche.Lessons.ComplexAnalysis.Zeros
import Arche.Lessons.Rings.FactorPowers

/-!
# Factoring functions with infinitely many zeros

The proof of `ring.factors.entire`: in the ring of entire functions the irreducible elements are the
`z - a` up to units, and exactly the functions with finitely many zeros are products of them.
-/

namespace Arche.Lessons.Next.N1Circle.Entire

open Filter Topology Set

/-- The ring `E` of all functions `ℂ → ℂ` that are holomorphic on the whole plane. -/
def E : Subring (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  mul_mem' hf hg := Differentiable.mul hf hg
  one_mem' := differentiable_const (1 : ℂ)
  add_mem' hf hg := Differentiable.add hf hg
  zero_mem' := differentiable_const (0 : ℂ)
  neg_mem' hf := Differentiable.neg hf

/-- The function `z - a`. -/
def lin (a : ℂ) : E := ⟨fun z => z - a, differentiable_id.sub_const a⟩

@[simp] theorem lin_apply (a z : ℂ) : (lin a).1 z = z - a := rfl

theorem mul_apply (f g : E) (z : ℂ) : (f * g).1 z = f.1 z * g.1 z := rfl

/-- The identity theorem on the plane, for a function that is `0` at points other than `a` as near
to `a` as one likes. -/
theorem eq_zero_of_frequently {f : E} {a : ℂ} (h : ∃ᶠ z in 𝓝[≠] a, f.1 z = 0) : f = 0 := by
  have h' : ∃ᶠ z in 𝓝[≠] a, f.1 z = 0 ∧ z ≠ a :=
    h.and_eventually (eventually_mem_nhdsWithin)
  obtain ⟨z, lim, hz⟩ := exists_seq_forall_of_frequently h'
  have e := ComplexAnalysis.Zeros.identity isOpen_univ isConnected_univ (mem_univ a)
    (Differentiable.differentiableOn f.2) (differentiableOn_const (0 : ℂ)) z
    (fun _ => mem_univ _) (fun n => (hz n).2) (lim.mono_right nhdsWithin_le_nhds)
    (fun n => (hz n).1)
  exact Subtype.ext (funext fun z => e (mem_univ z))

/-- The local form of a function `f ≠ 0`: `f = (z - a) ^ m g` with `g(a) ≠ 0`, and `f` has no zero
near `a`, except possibly `a`. -/
theorem split_zero {f : E} (hf : f ≠ 0) (a : ℂ) :
    ∃ (m : ℕ) (g : E), g.1 a ≠ 0 ∧ f = lin a ^ m * g ∧ ∀ᶠ z in 𝓝[≠] a, f.1 z ≠ 0 := by
  rcases ComplexAnalysis.Zeros.localForm isOpen_univ (mem_univ a)
    (Differentiable.differentiableOn f.2) with h | ⟨m, g, hg, ga, e, -, ev⟩
  · exact absurd (eq_zero_of_frequently (h.filter_mono nhdsWithin_le_nhds).frequently) hf
  · exact ⟨m, ⟨g, differentiableOn_univ.mp hg⟩, ga,
      Subtype.ext (funext fun z => e z (mem_univ z)), ev⟩

/-- Step 1. If `f ≠ 0` and `f g = 0`, then `g` is `0` near a point, except perhaps there. -/
theorem eq_zero_of_mul {f g : E} (hf : f ≠ 0) (h : f * g = 0) : g = 0 := by
  obtain ⟨-, -, -, -, ev⟩ := split_zero hf 0
  refine eq_zero_of_frequently (a := 0) (Eventually.frequently (ev.mono fun z hz => ?_))
  have := congrArg (fun k : E => k.1 z) h
  exact (mul_eq_zero.mp this).resolve_left hz

/-- Step 1. `E` is an integral domain. -/
instance : IsDomain E :=
  have : NoZeroDivisors E := ⟨fun {f g} h => by
    by_cases hf : f = 0
    · exact Or.inl hf
    · exact Or.inr (eq_zero_of_mul hf h)⟩
  have : Nontrivial E := ⟨0, 1, fun h => zero_ne_one (congrArg (fun k : E => k.1 0) h)⟩
  NoZeroDivisors.to_isDomain E

/-- Step 1. The units are the functions without zeros: the inverse is `1 / f`. -/
theorem isUnit_iff (f : E) : IsUnit f ↔ ∀ z, f.1 z ≠ 0 := by
  constructor
  · rintro h z hz
    obtain ⟨g, hg⟩ := h.exists_right_inv
    have := congrArg (fun k : E => k.1 z) hg
    simp only [mul_apply, hz, zero_mul] at this
    exact zero_ne_one this
  · intro h
    refine IsUnit.of_mul_eq_one ⟨fun z => (f.1 z)⁻¹, Differentiable.fun_inv f.2 h⟩ ?_
    exact Subtype.ext (funext fun z => mul_inv_cancel₀ (h z))

/-- Step 2. `z - a` divides `f` if and only if `f(a) = 0`. -/
theorem lin_dvd_iff (a : ℂ) (f : E) : lin a ∣ f ↔ f.1 a = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    simp [mul_apply]
  · intro h
    by_cases hf : f = 0
    · exact hf ▸ dvd_zero _
    obtain ⟨m, g, ga, e, -⟩ := split_zero hf a
    have hm : m ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at e
      exact ga (e ▸ h)
    exact e ▸ (dvd_pow_self _ hm).mul_right g

/-- `z - a` has the zero `a`, so it is not a unit. -/
theorem lin_not_isUnit (a : ℂ) : ¬ IsUnit (lin a) :=
  fun h => (isUnit_iff _).mp h a (sub_self a)

/-- Step 2. `z - a` is prime, because `f(a) g(a) = 0` only if `f(a) = 0` or `g(a) = 0`. -/
theorem lin_prime (a : ℂ) : Prime (lin a) := by
  refine ⟨fun h => ?_, lin_not_isUnit a, fun f g h => ?_⟩
  · have := congrArg (fun k : E => k.1 (a + 1)) h
    simp only [lin_apply, add_sub_cancel_left] at this
    exact one_ne_zero this
  · rw [lin_dvd_iff, mul_apply, mul_eq_zero] at h
    simpa only [lin_dvd_iff] using h

/-- Step 3. An irreducible element has a zero `a`, and it is `z - a` times a unit. -/
theorem irreducible_iff (f : E) : Irreducible f ↔ ∃ a, Associated (lin a) f := by
  constructor
  · intro h
    have : ∃ a, f.1 a = 0 := by
      by_contra no
      exact h.not_isUnit ((isUnit_iff f).mpr (not_exists.mp no))
    obtain ⟨a, ha⟩ := this
    obtain ⟨g, rfl⟩ := (lin_dvd_iff a f).mpr ha
    obtain ⟨u, rfl⟩ := (h.isUnit_or_isUnit rfl).resolve_left (lin_not_isUnit a)
    exact ⟨a, u, rfl⟩
  · rintro ⟨a, h⟩
    exact h.irreducible (lin_prime a).irreducible

/-- All irreducible elements are prime. -/
theorem prime_of_irreducible (f : E) (h : Irreducible f) : Prime f := by
  obtain ⟨a, ha⟩ := (irreducible_iff f).mp h
  exact ha.prime (lin_prime a)

/-- Step 4. A product of `n` irreducible elements has at most `n` zeros. -/
theorem zeros_of_product (s : Multiset E) (hs : ∀ p ∈ s, Irreducible p) :
    {z | s.prod.1 z = 0}.Finite ∧ {z | s.prod.1 z = 0}.ncard ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty =>
    have : {z | (Multiset.prod (0 : Multiset E)).1 z = 0} = ∅ := by
      ext z
      simp
    rw [this]
    simp
  | cons p s ih =>
    obtain ⟨fin, card⟩ := ih fun q hq => hs q (Multiset.mem_cons_of_mem hq)
    obtain ⟨a, u, hu⟩ := (irreducible_iff p).mp (hs p (Multiset.mem_cons_self p s))
    have e : {z | (p ::ₘ s).prod.1 z = 0} = insert a {z | s.prod.1 z = 0} := by
      ext z
      have hz := (isUnit_iff u.1).mp u.isUnit z
      simp only [Multiset.prod_cons, mem_ofPred_eq, mem_insert_iff, mul_apply, ← hu, lin_apply,
        mul_eq_zero, hz, or_false, sub_eq_zero]
    rw [e, Multiset.card_cons]
    exact ⟨fin.insert a, (ncard_insert_le _ _).trans (by omega)⟩

/-- Step 4. Split off the finitely many zeros, each with its order. What remains is a unit. -/
theorem split_all (S : Finset ℂ) : ∀ f : E, f ≠ 0 → {z | f.1 z = 0} = S →
    ∃ s : Multiset E, (∀ p ∈ s, Irreducible p) ∧ Associated s.prod f := by
  induction S using Finset.induction_on with
  | empty =>
    intro f _ h
    have hu : IsUnit f := (isUnit_iff f).mpr fun z hz => by
      have : z ∈ {z | f.1 z = 0} := hz
      simp [h] at this
    exact ⟨0, by simp, by simpa using (associated_one_iff_isUnit.mpr hu).symm⟩
  | insert a S ha ih =>
    intro f hf h
    obtain ⟨m, g, ga, e, -⟩ := split_zero hf a
    have fa : f.1 a = 0 := by
      have : a ∈ {z | f.1 z = 0} := by rw [h]; simp
      exact this
    have g0 : g ≠ 0 := by rintro rfl; exact ga rfl
    have hg : {z | g.1 z = 0} = S := by
      ext z
      have hz : f.1 z = 0 ↔ z = a ∨ z ∈ S := by
        have := congrArg (z ∈ ·) h
        simpa using this
      have ez : f.1 z = (z - a) ^ m * g.1 z := congrArg (fun k : E => k.1 z) e
      by_cases za : z = a
      · subst za
        simp [ga, ha]
      · rw [ez, mul_eq_zero, or_iff_right (pow_ne_zero m (sub_ne_zero.mpr za)),
          or_iff_right za] at hz
        simpa using hz
    obtain ⟨s, hs, as⟩ := ih g g0 hg
    refine ⟨Multiset.replicate m (lin a) + s, fun p hp => ?_, ?_⟩
    · rcases Multiset.mem_add.mp hp with hp | hp
      · exact Multiset.eq_of_mem_replicate hp ▸ (lin_prime a).irreducible
      · exact hs p hp
    · rw [Multiset.prod_add, Multiset.prod_replicate, e]
      exact as.mul_left _

/-- Step 4. A unit can be moved into one of the factors, if there is one. -/
theorem absorb {f : E} (hu : ¬ IsUnit f) {s : Multiset E} (hs : ∀ p ∈ s, Irreducible p)
    (h : Associated s.prod f) : ∃ t : Multiset E, (∀ p ∈ t, Irreducible p) ∧ t.prod = f := by
  obtain ⟨u, rfl⟩ := h
  induction s using Multiset.induction_on with
  | empty => exact absurd (by simp) hu
  | cons p s _ =>
    refine ⟨(p * u) ::ₘ s, fun q hq => ?_, by simp only [Multiset.prod_cons]; ring⟩
    rcases Multiset.mem_cons.mp hq with rfl | hq
    · exact (irreducible_mul_units u).mpr (hs p (Multiset.mem_cons_self p s))
    · exact hs q (Multiset.mem_cons_of_mem hq)

/-- The function `sin πz`. -/
noncomputable def sinPi : E :=
  ⟨fun z => Complex.sin (Real.pi * z),
    Complex.differentiable_sin.comp (differentiable_id.const_mul (Real.pi : ℂ))⟩

theorem sinPi_int (n : ℤ) : sinPi.1 n = 0 := by
  change Complex.sin (Real.pi * n) = 0
  rw [mul_comm]
  exact Complex.sin_int_mul_pi n

/-- `ring.factors.entire`, all parts. -/
theorem entire :
    -- (a)
    (IsDomain E ∧ ∀ f : E, IsUnit f ↔ ∀ z, f.1 z ≠ 0) ∧
    -- (b)
    ((∀ f : E, Irreducible f ↔ ∃ a, Associated (lin a) f) ∧
      ∀ f : E, Irreducible f → Prime f) ∧
    -- (c)
    (∀ f : E, f ≠ 0 → ¬ IsUnit f →
      ((∃ s : Multiset E, (∀ p ∈ s, Irreducible p) ∧ s.prod = f) ↔ {z | f.1 z = 0}.Finite) ∧
      ∀ s t : Multiset E, (∀ p ∈ s, Irreducible p) → (∀ p ∈ t, Irreducible p) →
        s.prod = f → t.prod = f → Multiset.Rel Associated s t) ∧
    -- the example
    ((∀ n : ℤ, lin n ∣ sinPi) ∧
      ¬ ∃ s : Multiset E, (∀ p ∈ s, Irreducible p) ∧ s.prod = sinPi) := by
  refine ⟨⟨inferInstance, isUnit_iff⟩, ⟨irreducible_iff, prime_of_irreducible⟩,
    fun f hf hu => ⟨⟨?_, fun fin => ?_⟩, fun s t hs ht es et => ?_⟩,
    fun n => (lin_dvd_iff _ _).mpr (sinPi_int n), ?_⟩
  · rintro ⟨s, hs, rfl⟩
    exact (zeros_of_product s hs).1
  · obtain ⟨s, hs, as⟩ := split_all fin.toFinset f hf (by simp)
    exact absorb hu hs as
  · exact ((FactorPowers.matching prime_of_irreducible).1 s t hs ht
      (es.trans et.symm ▸ Associated.refl _)).1
  · rintro ⟨s, hs, e⟩
    have fin := (zeros_of_product s hs).1
    rw [e] at fin
    refine Set.infinite_range_of_injective (f := fun n : ℤ => (n : ℂ)) Int.cast_injective
      (fin.subset ?_)
    rintro _ ⟨n, rfl⟩
    exact sinPi_int n

end Arche.Lessons.Next.N1Circle.Entire
