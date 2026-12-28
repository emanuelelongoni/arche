import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! # Where two integer polynomials vanish together -/

namespace Arche.Lessons.Next.N1Shape.CurvesMeet
open Polynomial

/-- The prime ideals of `ℤ` are `(0)` and the `(p)`. -/
theorem primes_int (J : Ideal ℤ) (hJ : J.IsPrime) :
    J = ⊥ ∨ ∃ p : ℕ, p.Prime ∧ J = Ideal.span {(p : ℤ)} := by
  obtain ⟨n, hn⟩ := (IsPrincipalIdealRing.principal J).principal
  change J = Ideal.span {n} at hn
  subst hn
  by_cases h0 : n = 0
  · left; simp [h0]
  · right
    refine ⟨n.natAbs, Int.prime_iff_natAbs_prime.mp ((Ideal.span_singleton_prime h0).mp hJ), ?_⟩
    rw [Int.span_natAbs]

/-- The inverse image of `(n)` under `h ↦ h(a)` is `(n, X - a)`. -/
theorem mem_line (a n : ℤ) (h : ℤ[X]) :
    h ∈ Ideal.span {C n, X - C a} ↔ n ∣ h.eval a := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨u, v, rfl⟩
    simp
  · rintro ⟨k, hk⟩
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := h)
    refine ⟨C k, q, ?_⟩
    rw [hk, C_mul] at hq
    linear_combination -hq

/-- Step 1. A prime ideal with `X - a` is the inverse image of a prime ideal of `ℤ`. -/
theorem correspondence (a : ℤ) (P : Ideal ℤ[X]) (hP : P.IsPrime) (ha : X - C a ∈ P) :
    ∃ J : Ideal ℤ, J.IsPrime ∧ P = J.comap (evalRingHom a) := by
  refine ⟨P.comap C, hP.comap C, ?_⟩
  ext h
  have hd : h - C (h.eval a) ∈ P := P.mem_of_dvd X_sub_C_dvd_sub_C_eval ha
  rw [Ideal.mem_comap, Ideal.mem_comap, coe_evalRingHom]
  exact ⟨fun hh => by simpa using P.sub_mem hh hd, fun hh => by simpa using P.add_mem hd hh⟩

/-- The ideals `(p, X - a)` are prime. -/
theorem line_prime (a : ℤ) {p : ℕ} (hp : p.Prime) :
    (Ideal.span {C (p : ℤ), X - C a}).IsPrime := by
  have h : Ideal.span {C (p : ℤ), X - C a} =
      (Ideal.span {(p : ℤ)}).comap (evalRingHom a) := by
    ext h
    rw [mem_line, Ideal.mem_comap, Ideal.mem_span_singleton, coe_evalRingHom]
  rw [h]
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  exact this.comap _

/-- Part (a) for `f(a) ≠ 0`. -/
theorem on_line (f : ℤ[X]) (a : ℤ) (hf : f.eval a ≠ 0) (P : Ideal ℤ[X]) :
    (P.IsPrime ∧ f ∈ P ∧ X - C a ∈ P) ↔
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ f.eval a ∧ P = Ideal.span {C (p : ℤ), X - C a} := by
  constructor
  · rintro ⟨hP, hfP, ha⟩
    obtain ⟨J, hJ, rfl⟩ := correspondence a P hP ha
    rw [Ideal.mem_comap, coe_evalRingHom] at hfP
    rcases primes_int J hJ with rfl | ⟨p, hp, rfl⟩
    · exact (hf (Ideal.mem_bot.mp hfP)).elim
    · refine ⟨p, hp, Ideal.mem_span_singleton.mp hfP, ?_⟩
      ext h
      rw [mem_line, Ideal.mem_comap, Ideal.mem_span_singleton, coe_evalRingHom]
  · rintro ⟨p, hp, hd, rfl⟩
    exact ⟨line_prime a hp, (mem_line a p f).mpr hd, Ideal.subset_span (by simp)⟩

/-- Part (a) for `f(a) = 0`. -/
theorem on_line_zero (f : ℤ[X]) (a : ℤ) (hf : f.eval a = 0) (P : Ideal ℤ[X]) (hP : P.IsPrime)
    (ha : X - C a ∈ P) : f ∈ P := by
  obtain ⟨J, -, rfl⟩ := correspondence a P hP ha
  rw [Ideal.mem_comap, coe_evalRingHom, hf]
  exact J.zero_mem

/-- Step 2. A common divisor of positive degree over `ℚ` gives one over `ℤ`. -/
theorem descend (f g : ℤ[X]) (z : ℚ[X]) (hz : 0 < z.natDegree)
    (hf : z ∣ f.map (Int.castRingHom ℚ)) (hg : z ∣ g.map (Int.castRingHom ℚ)) :
    ∃ q : ℤ[X], 0 < q.natDegree ∧ q ∣ f ∧ q ∣ g := by
  obtain ⟨b, hb, hN⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) z
  set N := IsLocalization.integerNormalization (nonZeroDivisors ℤ) z
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have hN : N.map (Int.castRingHom ℚ) = C (b : ℚ) * z := by
    rw [← smul_eq_C_mul, Int.cast_smul_eq_zsmul]; exact hN
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hN0 : N ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hN
    exact mul_ne_zero (C_ne_zero.mpr hb0) hz0 hN.symm
  have hc : (N.content : ℚ) ≠ 0 := by exact_mod_cast mt content_eq_zero_iff.mp hN0
  have hq : C (N.content : ℚ) * N.primPart.map (Int.castRingHom ℚ) = C (b : ℚ) * z := by
    rw [← hN]
    conv_rhs => rw [N.eq_C_content_mul_primPart, Polynomial.map_mul, map_C]
    rfl
  have hqz : N.primPart.map (Int.castRingHom ℚ) ∣ z := by
    refine ⟨C ((b : ℚ)⁻¹ * N.content), ?_⟩
    have e : C ((b : ℚ)⁻¹) * C (b : ℚ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hb0, C_1]
    rw [C_mul]
    linear_combination (-z) * e - C ((b : ℚ)⁻¹) * hq
  have deg : (N.primPart.map (Int.castRingHom ℚ)).natDegree = z.natDegree := by
    rw [← natDegree_C_mul hc, hq, natDegree_C_mul hb0]
  rw [natDegree_map_eq_of_injective (RingHom.injective_int _)] at deg
  exact ⟨N.primPart, deg ▸ hz,
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ N.isPrimitive_primPart).mpr (hqz.trans hf),
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ N.isPrimitive_primPart).mpr (hqz.trans hg)⟩

/-- Step 2. An integer `m ≠ 0` of the form `U f + V g`. -/
theorem integer_in_ideal (f g : ℤ[X]) (hf : f ≠ 0)
    (h : ∀ d : ℤ[X], d ∣ f → d ∣ g → d = 1 ∨ d = -1) :
    ∃ (m : ℤ) (U V : ℤ[X]), m ≠ 0 ∧ U * f + V * g = C m := by
  have inj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  have cop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
    refine isCoprime_of_irreducible_dvd
      (fun h0 => hf ((Polynomial.map_eq_zero_iff inj).mp h0.1)) fun z hz h1 h2 => ?_
    obtain ⟨q, hq, h3, h4⟩ := descend f g z hz.natDegree_pos h1 h2
    rcases h q h3 h4 with rfl | rfl <;> simp at hq
  obtain ⟨u, v, e⟩ := cop
  obtain ⟨b, hb, hU⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) u
  obtain ⟨c, hc, hV⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) v
  set U := IsLocalization.integerNormalization (nonZeroDivisors ℤ) u
  set V := IsLocalization.integerNormalization (nonZeroDivisors ℤ) v
  have hU : U.map (Int.castRingHom ℚ) = C (b : ℚ) * u := by
    rw [← smul_eq_C_mul, Int.cast_smul_eq_zsmul]; exact hU
  have hV : V.map (Int.castRingHom ℚ) = C (c : ℚ) * v := by
    rw [← smul_eq_C_mul, Int.cast_smul_eq_zsmul]; exact hV
  refine ⟨b * c, C c * U, C b * V,
    mul_ne_zero (nonZeroDivisors.ne_zero hb) (nonZeroDivisors.ne_zero hc), ?_⟩
  apply Polynomial.map_injective _ inj
  have hC : ∀ n : ℤ, (C n).map (Int.castRingHom ℚ) = C (n : ℚ) := fun n => map_C _
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, hU, hV, hC, hC, hC, Int.cast_mul, C_mul]
  linear_combination C (b : ℚ) * C (c : ℚ) * e

/-- The kernel of reduction modulo `p` lies in every ideal that contains `p`. -/
theorem ker_reduction (p : ℕ) (P : Ideal ℤ[X]) (hp : C (p : ℤ) ∈ P) :
    RingHom.ker (mapRingHom (Int.castRingHom (ZMod p))) ≤ P := by
  intro h hh
  rw [RingHom.mem_ker, coe_mapRingHom] at hh
  refine P.mem_of_dvd ((C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_) hp
  have hi : (h.map (Int.castRingHom (ZMod p))).coeff i = 0 := by rw [hh, coeff_zero]
  rw [coeff_map, eq_intCast] at hi
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi

/-- Step 3. Over one `p` there are only finitely many, one for each irreducible factor. -/
theorem fibre_finite (p : ℕ) (hp : p.Prime) (f : ℤ[X])
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) :
    {P : Ideal ℤ[X] | P.IsPrime ∧ C (p : ℤ) ∈ P ∧ f ∈ P}.Finite := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let π := mapRingHom (Int.castRingHom (ZMod p))
  have hπ : Function.Surjective π := map_surjective _ (ZMod.ringHom_surjective _)
  refine ((UniqueFactorizationMonoid.normalizedFactors (π f)).toFinset.finite_toSet.image
    fun q => (Ideal.span {q}).comap π).subset ?_
  rintro P ⟨hP, hpP, hfP⟩
  have hker : RingHom.ker π ≤ P := ker_reduction p P hpP
  have hQ : (P.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ hker
  have hfQ : π f ∈ P.map π := Ideal.mem_map_of_mem π hfP
  have hPQ : (P.map π).comap π = P := by
    rw [Ideal.comap_map_of_surjective π hπ, sup_eq_left]; exact hker
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal (P.map π)).principal
  change P.map π = Ideal.span {q} at hq
  rw [hq] at hQ hfQ hPQ
  have hdvd : q ∣ π f := Ideal.mem_span_singleton.mp hfQ
  have hq0 : q ≠ 0 := fun h => hf (zero_dvd_iff.mp (h ▸ hdvd))
  have hirr : Irreducible q := ((Ideal.span_singleton_prime hq0).mp hQ).irreducible
  obtain ⟨r, hr, hqr⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf hirr hdvd
  exact ⟨r, Multiset.mem_toFinset.mpr hr, by
    change (Ideal.span {r}).comap π = P
    rw [← Ideal.span_singleton_eq_span_singleton.mpr hqr, hPQ]⟩

/-- Part (b). -/
theorem finitely_many (f g : ℤ[X]) (h : ∀ d : ℤ[X], d ∣ f → d ∣ g → d = 1 ∨ d = -1) :
    {P : Ideal ℤ[X] | P.IsPrime ∧ f ∈ P ∧ g ∈ P}.Finite := by
  have unit : ∀ (d : ℤ[X]) (P : Ideal ℤ[X]), P.IsPrime → (d = 1 ∨ d = -1) → d ∉ P := by
    rintro d P hP (rfl | rfl) hd
    · exact hP.one_notMem hd
    · exact hP.one_notMem (by simpa using P.neg_mem hd)
  by_cases hf : f = 0
  · refine Set.finite_empty.subset ?_
    rintro P ⟨hP, -, hg⟩
    exact unit g P hP (h g (hf ▸ dvd_zero g) dvd_rfl) hg
  by_cases hg : g = 0
  · refine Set.finite_empty.subset ?_
    rintro P ⟨hP, hf, -⟩
    exact unit f P hP (h f dvd_rfl (hg ▸ dvd_zero f)) hf
  obtain ⟨m, U, V, hm, e⟩ := integer_in_ideal f g hf h
  have fin : ∀ p ∈ (m.natAbs.primeFactors : Set ℕ),
      {P : Ideal ℤ[X] | P.IsPrime ∧ C (p : ℤ) ∈ P ∧ f ∈ P ∧ g ∈ P}.Finite := by
    intro p hp
    have hp := Nat.prime_of_mem_primeFactors hp
    by_cases h1 : f.map (Int.castRingHom (ZMod p)) = 0
    · by_cases h2 : g.map (Int.castRingHom (ZMod p)) = 0
      · have dv : ∀ q : ℤ[X], q.map (Int.castRingHom (ZMod p)) = 0 → C (p : ℤ) ∣ q := by
          intro q hq
          exact Ideal.mem_span_singleton.mp
            (ker_reduction p _ (Ideal.mem_span_singleton_self _) hq)
        have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        rcases h _ (dv f h1) (dv g h2) with h | h <;>
        · have := congrArg (eval 0) h
          simp only [eval_C, eval_neg, eval_one] at this
          omega
      · exact (fibre_finite p hp g h2).subset fun P hP => ⟨hP.1, hP.2.1, hP.2.2.2⟩
    · exact (fibre_finite p hp f h1).subset fun P hP => ⟨hP.1, hP.2.1, hP.2.2.1⟩
  refine (m.natAbs.primeFactors.finite_toSet.biUnion fin).subset ?_
  rintro P ⟨hP, hfP, hgP⟩
  have hmP : m ∈ P.comap C := by
    rw [Ideal.mem_comap, ← e]
    exact P.add_mem (P.mul_mem_left _ hfP) (P.mul_mem_left _ hgP)
  rcases primes_int _ (hP.comap C) with h0 | ⟨p, hp, h0⟩
  · rw [h0] at hmP
    exact (hm (Ideal.mem_bot.mp hmP)).elim
  · have hpP : (p : ℤ) ∈ P.comap C := h0 ▸ Ideal.mem_span_singleton_self _
    rw [h0, Ideal.mem_span_singleton] at hmP
    exact Set.mem_biUnion (Nat.mem_primeFactors.mpr
      ⟨hp, Int.natCast_dvd.mp hmP, Int.natAbs_ne_zero.mpr hm⟩) ⟨hP, hpP, hfP, hgP⟩

/-- The example `X² + 1` and `X - 7`. -/
theorem example_fifty (P : Ideal ℤ[X]) :
    (P.IsPrime ∧ X ^ 2 + 1 ∈ P ∧ X - C 7 ∈ P) ↔
      P = Ideal.span {C 2, X - C 7} ∨ P = Ideal.span {C 5, X - C 7} := by
  have e : (X ^ 2 + 1 : ℤ[X]).eval 7 = 50 := by simp
  rw [on_line _ 7 (by rw [e]; norm_num), e]
  constructor
  · rintro ⟨p, hp, hd, rfl⟩
    have hd : p ∣ 2 * 5 ^ 2 := by norm_num; exact_mod_cast hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · left; rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h]; rfl
    · right; rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h)]; rfl
  · rintro (rfl | rfl)
    · exact ⟨2, Nat.prime_two, by norm_num, rfl⟩
    · exact ⟨5, Nat.prime_five, by norm_num, rfl⟩

/-- `ring.spec.curves-meet.proof`: parts (a) and (b) and the example. -/
theorem curves_meet :
    (∀ (f : ℤ[X]) (a : ℤ),
      (f.eval a ≠ 0 → ∀ P : Ideal ℤ[X], (P.IsPrime ∧ f ∈ P ∧ X - C a ∈ P) ↔
        ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ f.eval a ∧ P = Ideal.span {C (p : ℤ), X - C a}) ∧
      (f.eval a = 0 → ∀ P : Ideal ℤ[X], P.IsPrime → X - C a ∈ P → f ∈ P)) ∧
    (∀ f g : ℤ[X], (∀ d : ℤ[X], d ∣ f → d ∣ g → d = 1 ∨ d = -1) →
      {P : Ideal ℤ[X] | P.IsPrime ∧ f ∈ P ∧ g ∈ P}.Finite) ∧
    (¬ ∃ z : ℂ, z ^ 2 + 1 = 0 ∧ z - 7 = 0) ∧
    ∀ P : Ideal ℤ[X], (P.IsPrime ∧ X ^ 2 + 1 ∈ P ∧ X - C 7 ∈ P) ↔
      P = Ideal.span {C 2, X - C 7} ∨ P = Ideal.span {C 5, X - C 7} := by
  refine ⟨fun f a => ⟨on_line f a, on_line_zero f a⟩, finitely_many, ?_, example_fifty⟩
  rintro ⟨z, h1, h2⟩
  rw [sub_eq_zero.mp h2] at h1
  norm_num at h1

end Arche.Lessons.Next.N1Shape.CurvesMeet
