import Arche.Lessons.CommutativeRings.LocalZero

/-!
# A group that is near every prime number like the integers

`M` is the group of the rational numbers `a / b` whose denominator `b ≥ 1` is not divisible by the
square of a prime number.
-/

namespace Arche.Lessons.Next.N1Near.Squarefree

open LocalizedModule Arche.Lessons.CommutativeRings

/-! ## The group -/

/-- The denominators allowed: `b ≥ 1`, not divisible by the square of a prime number. -/
def Good (b : ℕ) : Prop := 1 ≤ b ∧ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ b

/-- The least common multiple of two such denominators is again of this kind. -/
theorem Good.lcm {b c : ℕ} (hb : Good b) (hc : Good c) : Good (b.lcm c) := by
  refine ⟨Nat.lcm_pos hb.1 hc.1, fun p hp h => ?_⟩
  have b0 := Nat.one_le_iff_ne_zero.mp hb.1
  have c0 := Nat.one_le_iff_ne_zero.mp hc.1
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero b0 c0), Nat.factorization_lcm b0 c0,
    Finsupp.sup_apply, le_sup_iff, ← hp.pow_dvd_iff_le_factorization b0,
    ← hp.pow_dvd_iff_le_factorization c0] at h
  rcases h with h | h
  exacts [hb.2 p hp h, hc.2 p hp h]

theorem good_one : Good 1 := ⟨le_rfl, fun p hp h => by
  have := Nat.le_of_dvd one_pos h
  have := hp.two_le
  nlinarith⟩

theorem good_prime {p : ℕ} (hp : p.Prime) : Good p := ⟨hp.one_le, fun q hq h => by
  have e : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp ((dvd_pow_self q two_ne_zero).trans h)
  subst e
  have := Nat.le_of_dvd hq.pos h
  have := hq.two_le
  nlinarith⟩

/-- The group `M`, a submodule of `ℚ` over `ℤ`. -/
def M : Submodule ℤ ℚ where
  carrier := {x | ∃ (a : ℤ) (b : ℕ), Good b ∧ x = a / b}
  zero_mem' := ⟨0, 1, good_one, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    obtain ⟨u, hu⟩ := Nat.dvd_lcm_left b d
    obtain ⟨v, hv⟩ := Nat.dvd_lcm_right b d
    have hL := hb.lcm hd
    have L0 : ((b.lcm d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hL.1)
    have b0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hb.1)
    have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd.1)
    have hu' : ((b.lcm d : ℕ) : ℚ) = b * u := by exact_mod_cast hu
    have hv' : ((b.lcm d : ℕ) : ℚ) = d * v := by exact_mod_cast hv
    refine ⟨a * u + c * v, b.lcm d, hL, ?_⟩
    rw [eq_div_iff L0, add_mul]
    nth_rw 1 [hu']
    rw [hv']
    push_cast
    field_simp
  smul_mem' := by
    rintro n _ ⟨a, b, hb, rfl⟩
    exact ⟨n * a, b, hb, by simp [mul_div_assoc]⟩

theorem mem_M {x : ℚ} : x ∈ M ↔ ∃ (a : ℤ) (b : ℕ), Good b ∧ x = a / b := Iff.rfl

theorem inv_mem {p : ℕ} (hp : p.Prime) : (1 / p : ℚ) ∈ M := ⟨1, p, good_prime hp, by simp⟩

/-- `5/6 ∈ M`. -/
theorem five_sixths : (5 / 6 : ℚ) ∈ M := by
  refine ⟨5, 6, ⟨by norm_num, fun p hp h => ?_⟩, by norm_num⟩
  have := Nat.le_of_dvd (by norm_num) h
  have h2 := hp.two_le
  have : p = 2 := by nlinarith
  subst this
  omega

/-- `1/4 ∉ M`. -/
theorem quarter : (1 / 4 : ℚ) ∉ M := by
  rintro ⟨a, b, hb, e⟩
  have b0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hb.1)
  rw [div_eq_div_iff (by norm_num) b0, one_mul] at e
  have e' : (b : ℤ) = a * 4 := by exact_mod_cast e
  exact hb.2 2 Nat.prime_two (by omega)

/-! ## Near one prime number -/

/-- `p` divides the denominator of an element of `M` at most once: `p x = c / d` with `p ∤ d`. -/
theorem times_prime {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ∈ M) :
    ∃ (c : ℤ) (d : ℕ), ¬ p ∣ d ∧ (p : ℚ) * x = c / d := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases h : p ∣ b
  · obtain ⟨d, rfl⟩ := h
    have hd : ¬ p ∣ d := fun h => hb.2 p hp (by rw [sq]; exact Nat.mul_dvd_mul_left p h)
    refine ⟨a, d, hd, ?_⟩
    push_cast
    rw [← mul_div_assoc, mul_div_mul_left _ _ p0]
  · exact ⟨p * a, b, h, by push_cast; rw [mul_div_assoc]⟩

/-- `M_(p) = (1/p) ℤ_(p)`, as sets of rational numbers. -/
theorem near_eq {p : ℕ} (hp : p.Prime) :
    {y : ℚ | ∃ x ∈ M, ∃ s : ℕ, ¬ p ∣ s ∧ y = x / s} =
      {y : ℚ | ∃ (a : ℤ) (s : ℕ), ¬ p ∣ s ∧ y = 1 / p * (a / s)} := by
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  ext y
  constructor
  · rintro ⟨x, hx, s, hs, rfl⟩
    obtain ⟨c, d, hd, e⟩ := times_prime hp hx
    refine ⟨c, d * s, fun h => (hp.dvd_mul.mp h).elim hd hs, ?_⟩
    push_cast
    rw [← div_div, ← e]
    field_simp
  · rintro ⟨a, s, hs, rfl⟩
    refine ⟨a • (1 / p : ℚ), M.smul_mem a (inv_mem hp), s, hs, ?_⟩
    rw [zsmul_eq_mul]
    ring

/-- The prime ideal `(p)` of `ℤ`. -/
abbrev ideal (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

instance ideal_prime (p : ℕ) [hp : Fact p.Prime] : (ideal p).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp.out)

theorem mem_compl {p : ℕ} [Fact p.Prime] {s : ℤ} :
    s ∈ (ideal p).primeCompl ↔ ¬ (p : ℤ) ∣ s :=
  not_congr Ideal.mem_span_singleton

/-- The maximal ideals of `ℤ` are the ideals `(p)`. -/
theorem maximal_eq (P : Ideal ℤ) [hP : P.IsMaximal] : ∃ p : ℕ, p.Prime ∧ P = ideal p := by
  obtain ⟨n, rfl⟩ := (IsPrincipalIdealRing.principal P).principal
  have n0 : n ≠ 0 := by
    rintro rfl
    exact Int.not_isField (Ring.isField_iff_maximal_bot.mpr (by simpa using hP))
  have hn : Prime n := (Ideal.span_singleton_prime n0).mp hP.isPrime
  exact ⟨n.natAbs, Int.prime_iff_natAbs_prime.mp hn, (Int.span_natAbs n).symm⟩

section Near

variable (p : ℕ) [hp : Fact p.Prime]

/-- The generator `1/p` of `M_(p)`. -/
noncomputable def gen : LocalizedModule (ideal p).primeCompl M := mk ⟨1 / p, inv_mem hp.out⟩ 1

/-- Every element of `M_(p)` is a multiple of `1/p`. -/
theorem gen_surjective :
    Function.Surjective (LinearMap.toSpanSingleton (Localization (ideal p).primeCompl) _ (gen p)) := by
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  intro y
  induction y using LocalizedModule.induction_on with | _ m s
  obtain ⟨c, d, hd, e⟩ := times_prime hp.out m.2
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h => hd (h ▸ dvd_zero p)
  let d' : (ideal p).primeCompl := ⟨d, mem_compl.mpr (by exact_mod_cast hd)⟩
  refine ⟨Localization.mk c (d' * s), ?_⟩
  rw [LinearMap.toSpanSingleton_apply, gen, mk_smul_mk, mul_one]
  have key : c • (⟨1 / p, inv_mem hp.out⟩ : M) = d' • m := by
    apply Subtype.ext
    change c • (1 / p : ℚ) = (d : ℤ) • (m : ℚ)
    rw [zsmul_eq_mul, zsmul_eq_mul]
    rw [eq_div_iff d0] at e
    push_cast
    field_simp
    linear_combination -e
  rw [key, mk_cancel_common_left]

/-- `(a/s) (1/p) = 0` only if `a/s = 0`. -/
theorem gen_injective :
    Function.Injective (LinearMap.toSpanSingleton (Localization (ideal p).primeCompl) _ (gen p)) := by
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [injective_iff_map_eq_zero]
  intro z
  induction z using Localization.induction_on with | _ z
  obtain ⟨a, s⟩ := z
  intro h
  rw [LinearMap.toSpanSingleton_apply, gen, mk_smul_mk, mul_one, ← zero_mk 1, mk_eq] at h
  obtain ⟨u, hu⟩ := h
  have hu' : (u : ℤ) • (a • (1 / p : ℚ)) = 0 := by
    simpa [Submonoid.smul_def] using congrArg Subtype.val hu
  have u0 : (u : ℤ) ≠ 0 := fun h => mem_compl.mp u.2 (h ▸ dvd_zero _)
  have a0 : a = 0 := by simpa [u0, p0] using hu'
  rw [a0, Localization.mk_zero]

/-- Multiplication by `1/p`, an isomorphism from `ℤ_(p)` to `M_(p)`. -/
noncomputable def iso : Localization (ideal p).primeCompl ≃ₗ[Localization (ideal p).primeCompl]
    LocalizedModule (ideal p).primeCompl M :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (gen p))
    ⟨gen_injective p, gen_surjective p⟩

theorem iso_apply (z) : iso p z = z • gen p := rfl

end Near

/-! ## Altogether -/

/-- Finitely many elements of `M` have a common denominator. -/
theorem common (F : Finset ℚ) (hF : ∀ x ∈ F, x ∈ M) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ x ∈ F, ∃ a : ℤ, x = a / b := by
  choose! a b hb e using fun x hx => mem_M.mp (hF x hx)
  have pos : ∀ x ∈ F, b x ≠ 0 := fun x hx => Nat.one_le_iff_ne_zero.mp (hb x hx).1
  have B0 : ∏ x ∈ F, b x ≠ 0 := Finset.prod_ne_zero_iff.mpr pos
  refine ⟨∏ x ∈ F, b x, Nat.one_le_iff_ne_zero.mpr B0, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem b hx
  have c0 : (c : ℚ) ≠ 0 := by
    rintro h
    exact B0 (by rw [hc, Nat.cast_eq_zero.mp h, mul_zero])
  refine ⟨a x * c, ?_⟩
  rw [hc]
  push_cast
  rw [mul_div_mul_right _ _ c0]
  exact e x hx

/-- If `q` does not divide the common denominator, `1/q` is not a combination. -/
theorem not_combination {F : Finset ℚ} {b q : ℕ} (hb : 1 ≤ b) (hq : q.Prime) (hqb : ¬ q ∣ b)
    (hF : ∀ x ∈ F, ∃ a : ℤ, x = a / b) : (1 / q : ℚ) ∉ Submodule.span ℤ (F : Set ℚ) := by
  have b0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hb)
  have q0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  intro h
  -- all combinations have the denominator `b`
  have le : Submodule.span ℤ (F : Set ℚ) ≤ Submodule.span ℤ {(1 / b : ℚ)} := by
    refine Submodule.span_le.mpr fun x hx => ?_
    obtain ⟨a, rfl⟩ := hF x hx
    exact Submodule.mem_span_singleton.mpr ⟨a, by rw [zsmul_eq_mul, mul_one_div]⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (le h)
  rw [zsmul_eq_mul, mul_one_div, div_eq_div_iff b0 q0, one_mul] at ha
  have : (b : ℤ) = a * q := by exact_mod_cast ha.symm
  exact hqb (Int.natCast_dvd_natCast.mp ⟨a, by rw [this, mul_comm]⟩)

/-- `M` is not finitely generated. -/
theorem not_fg : ¬ M.FG := by
  rintro ⟨F, hF⟩
  obtain ⟨b, hb, e⟩ := common F fun x hx => hF ▸ Submodule.subset_span hx
  obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes (b + 1)
  refine not_combination hb hq (fun h => ?_) e (hF ▸ inv_mem hq)
  have := Nat.le_of_dvd hb h
  omega

theorem not_finite : ¬ Module.Finite ℤ M := fun h => not_fg (Module.Finite.iff_fg.mp h)

/-- `M` is not isomorphic to `ℤ`. -/
theorem not_iso : IsEmpty (M ≃ₗ[ℤ] ℤ) := ⟨fun e => not_finite (Module.Finite.equiv e.symm)⟩

/-- The isomorphisms near the prime numbers do not come from one map `ℤ → M`. -/
theorem no_map (f : ℤ →ₗ[ℤ] M) : ¬ ∀ (P : Ideal ℤ) [P.IsMaximal],
    Function.Bijective (map P.primeCompl f) := fun h =>
  not_iso.false (LinearEquiv.ofBijective f
    ⟨(LocalZero.maps f).1.mpr fun P _ => (h P).1, (LocalZero.maps f).2.mpr fun P _ => (h P).2⟩).symm

/-- Certifies `ring.near.eg-squarefree`: the group `M`, its examples, the equality
`M_(p) = (1/p) ℤ_(p)`, the isomorphism `ℤ_(p) → M_(p)` by multiplication by `1/p`, that `1/q` is
not a combination of elements with a common denominator prime to `q`, and that `M` is not finitely
generated and not isomorphic to `ℤ`; no map `ℤ → M` is an isomorphism near all maximal ideals. -/
theorem example_squarefree :
    (∀ x : ℚ, x ∈ M ↔ ∃ (a : ℤ) (b : ℕ),
      (1 ≤ b ∧ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ b) ∧ x = a / b) ∧
    ((5 / 6 : ℚ) ∈ M ∧ (1 / 4 : ℚ) ∉ M) ∧
    (∀ p : ℕ, p.Prime → {y : ℚ | ∃ x ∈ M, ∃ s : ℕ, ¬ p ∣ s ∧ y = x / s} =
      {y : ℚ | ∃ (a : ℤ) (s : ℕ), ¬ p ∣ s ∧ y = 1 / p * (a / s)}) ∧
    (∀ (p : ℕ) [hp : Fact p.Prime],
      ∃ e : Localization (ideal p).primeCompl ≃ₗ[Localization (ideal p).primeCompl]
        LocalizedModule (ideal p).primeCompl M,
      ∀ z, e z = z • mk ⟨1 / p, inv_mem hp.out⟩ 1) ∧
    (∀ F : Finset ℚ, (∀ x ∈ F, x ∈ M) → ∃ b : ℕ, 1 ≤ b ∧ (∀ x ∈ F, ∃ a : ℤ, x = a / b) ∧
      ∀ q : ℕ, q.Prime → ¬ q ∣ b → (1 / q : ℚ) ∉ Submodule.span ℤ (F : Set ℚ)) ∧
    ¬ Module.Finite ℤ M ∧ IsEmpty (M ≃ₗ[ℤ] ℤ) ∧
    ∀ f : ℤ →ₗ[ℤ] M, ¬ ∀ (P : Ideal ℤ) [P.IsMaximal],
      Function.Bijective (map P.primeCompl f) := by
  refine ⟨fun _ => mem_M, ⟨five_sixths, quarter⟩, fun p hp => near_eq hp,
    fun p _ => ⟨iso p, iso_apply p⟩, fun F hF => ?_, not_finite, not_iso, no_map⟩
  obtain ⟨b, hb, e⟩ := common F hF
  exact ⟨b, hb, e, fun q hq hqb => not_combination hb hq hqb e⟩

end Arche.Lessons.Next.N1Near.Squarefree
