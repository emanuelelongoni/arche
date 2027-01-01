import Arche.Lessons.First.W6Points.Kernels
import Arche.Lessons.First.W6Polynomials.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# What complex numbers see of the real polynomials

Certificate for `x.ring.points.real-polynomials.solution`.  Part (d) uses the fundamental theorem of
algebra from Mathlib, as the problem allows.  Mathlib's results on irreducible real polynomials, on
minimal polynomials and on principal ideal rings are not used.
-/

namespace Arche.Lessons.First.W6Points.RealPolynomials

open Polynomial ComplexConjugate

/-- For a fixed complex number `z`, taking the value `f ↦ f(z)` is a homomorphism `ℝ[X] → ℂ`. -/
noncomputable def value (z : ℂ) : ℝ[X] →+* ℂ := eval₂RingHom Complex.ofRealHom z

/-- The real polynomials that vanish at `z`. -/
noncomputable def P (z : ℂ) : Ideal ℝ[X] := RingHom.ker (value z)

theorem mem_P {z : ℂ} {f : ℝ[X]} : f ∈ P z ↔ value z f = 0 := Iff.rfl

@[simp] theorem value_X (z : ℂ) : value z X = z := eval₂_X _ _

@[simp] theorem value_C (z : ℂ) (r : ℝ) : value z (C r) = r := eval₂_C _ _

theorem value_real (r : ℝ) (f : ℝ[X]) : value r f = (f.eval r : ℝ) :=
  eval₂_at_apply Complex.ofRealHom r

/-- The quadratic polynomial `X² - 2aX + a² + b²`. -/
noncomputable def quad (a b : ℝ) : ℝ[X] := X ^ 2 - C (2 * a) * X + C (a ^ 2 + b ^ 2)

theorem quad_degree (a b : ℝ) : (quad a b).natDegree = 2 := by
  rw [quad]; compute_degree!

theorem quad_monic (a b : ℝ) : (quad a b).Monic := by
  rw [quad]; monicity!

/-- `m = (X - z)(X - z̄)`, read at a complex number `w`. -/
theorem value_quad (a b : ℝ) (w : ℂ) : value w (quad a b) =
    (w - (a + b * Complex.I)) * (w - conj ((a : ℂ) + b * Complex.I)) := by
  simp only [quad, map_add, map_sub, map_mul, map_pow, value_X, value_C, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  linear_combination ((b : ℂ) ^ 2) * Complex.I_sq

/-- `m = (X - z)(X - z̄)` as complex polynomials. -/
theorem quad_map (a b : ℝ) : (quad a b).map Complex.ofRealHom =
    (X - C ((a : ℂ) + b * Complex.I)) * (X - C (conj ((a : ℂ) + b * Complex.I))) := by
  refine Polynomial.funext fun w => ?_
  rw [eval_map]
  exact (value_quad a b w).trans (by simp)

/-- Step 1 for a real number: a root splits off a linear factor. -/
theorem generator_real (r : ℝ) : P r = Ideal.span {X - C r} := by
  ext f
  rw [mem_P, value_real, Complex.ofReal_eq_zero, W6Polynomials.Roots.root_iff,
    Ideal.mem_span_singleton]
  rfl

/-- Step 1 for a number that is not real: divide by `m`, and the remainder `cX + d` is zero. -/
theorem generator_complex (a b : ℝ) (hb : b ≠ 0) :
    P (a + b * Complex.I) = Ideal.span {quad a b} := by
  have hm : value (a + b * Complex.I) (quad a b) = 0 := by rw [value_quad, sub_self, zero_mul]
  ext f
  rw [Ideal.mem_span_singleton, mem_P]
  constructor
  · intro hf
    have e := modByMonic_add_div f (quad a b)
    have hd : (f %ₘ quad a b).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt f (quad_monic a b) fun h => by
        have := quad_degree a b
        simp [h] at this
      rw [quad_degree] at this
      omega
    obtain ⟨c, d, hr⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
    have h0 : (c : ℂ) * (a + b * Complex.I) + d = 0 := by
      have h := congrArg (value (a + b * Complex.I)) e
      rwa [map_add, map_mul, hm, zero_mul, add_zero, hf, hr, map_add, map_mul, value_C, value_X,
        value_C] at h
    have him : c * b = 0 := by simpa using congrArg Complex.im h0
    have hre : c * a + d = 0 := by simpa using congrArg Complex.re h0
    have hc : c = 0 := (mul_eq_zero.1 him).resolve_right hb
    have hd0 : d = 0 := by simpa [hc] using hre
    rw [hr, hc, hd0, C_0, zero_mul, add_zero, zero_add] at e
    exact ⟨_, e.symm⟩
  · rintro ⟨q, rfl⟩
    rw [map_mul, hm, zero_mul]

/-- For a real polynomial the value at the conjugate is the conjugate value. -/
theorem value_conj (z : ℂ) (f : ℝ[X]) : value (conj z) f = conj (value z f) := by
  have h : value (conj z) = (starRingEnd ℂ).comp (value z) := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · rw [RingHom.comp_apply, value_C, value_C, Complex.conj_ofReal]
    · rw [RingHom.comp_apply, value_X, value_X]
  rw [h, RingHom.comp_apply]

/-- Step 2. `w` is a zero of the generator of `P z`. For real `z` this has only the zero `z = z̄`, and otherwise
the zeros are `z` and `z̄`. -/
theorem equal_iff (z w : ℂ) : P z = P w ↔ w = z ∨ w = conj z := by
  constructor
  · intro h
    by_cases hz : z.im = 0
    · obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = z := ⟨z.re, Complex.ext rfl (by simp [hz])⟩
      have hg : X - C r ∈ P w := by
        rw [← h, generator_real]; exact Ideal.mem_span_singleton_self _
      rw [mem_P, map_sub, value_X, value_C, sub_eq_zero] at hg
      exact Or.inl hg
    · have hg : quad z.re z.im ∈ P w := by
        have hg := generator_complex z.re z.im hz
        rw [Complex.re_add_im] at hg
        rw [← h, hg]
        exact Ideal.mem_span_singleton_self _
      rw [mem_P, value_quad, Complex.re_add_im, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hg
      exact hg
  · rintro (rfl | rfl)
    · rfl
    · ext f
      rw [mem_P, mem_P, value_conj, map_eq_zero (starRingEnd ℂ)]

/-- Step 3 for a real number: the values are the real numbers. -/
theorem real_kernel (r : ℝ) :
    Function.Surjective (evalRingHom r) ∧ RingHom.ker (evalRingHom r) = P r := by
  refine ⟨fun c => ⟨C c, eval_C⟩, ?_⟩
  ext f
  rw [mem_P, value_real, Complex.ofReal_eq_zero]
  rfl

/-- Step 3 for a number that is not real: the numbers `c + dz` are all complex numbers. -/
theorem value_surjective {z : ℂ} (hz : z.im ≠ 0) : Function.Surjective (value z) := by
  intro u
  refine ⟨C (u.re - u.im / z.im * z.re) + C (u.im / z.im) * X, ?_⟩
  rw [map_add, map_mul, value_C, value_C, value_X]
  apply Complex.ext
  · simp
  · simp [hz]

/-- Step 3. Each `P z` is maximal. -/
theorem maximal (z : ℂ) : (P z).IsMaximal := by
  by_cases hz : z.im = 0
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = z := ⟨z.re, Complex.ext rfl (by simp [hz])⟩
    obtain ⟨hs, hk⟩ := real_kernel r
    exact hk ▸ Kernels.kernel_maximal _ hs
  · exact Kernels.kernel_maximal _ (value_surjective hz)

/-- Step 3, the quotient is isomorphic to the image. -/
theorem quotient_real (r : ℝ) :
    ∃ e : (ℝ[X] ⧸ P r) ≃+* ℝ, ∀ f, e (Ideal.Quotient.mk _ f) = f.eval r := by
  obtain ⟨hs, hk⟩ := real_kernel r
  rw [← hk]
  exact Kernels.descend _ hs

theorem quotient_complex {z : ℂ} (hz : z.im ≠ 0) :
    ∃ e : (ℝ[X] ⧸ P z) ≃+* ℂ, ∀ f, e (Ideal.Quotient.mk _ f) = value z f :=
  Kernels.descend _ (value_surjective hz)

/-- The zero ideal is not maximal: `(X)` is a larger proper ideal. -/
theorem bot_not_maximal : ¬ (⊥ : Ideal ℝ[X]).IsMaximal := by
  intro h
  have h1 : (⊥ : Ideal ℝ[X]) < Ideal.span {X} := by
    rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
    exact X_ne_zero
  have h2 : (1 : ℝ[X]) ∈ Ideal.span {(X : ℝ[X])} := by
    rw [h.1.2 _ h1]; exact Submodule.mem_top
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 h2
  have := congrArg (eval 0) hq
  simp at this

/-- Step 4, first half. A maximal ideal consists of the multiples of a monic polynomial `m` that is not
constant. In the proof `m` has the least degree among the elements other than `0`. -/
theorem least (M : Ideal ℝ[X]) (hM : M.IsMaximal) :
    ∃ m : ℝ[X], m.Monic ∧ m.natDegree ≠ 0 ∧ M = Ideal.span {m} := by
  classical
  have hne : ∃ n, ∃ f ∈ M, f ≠ 0 ∧ f.natDegree = n := by
    by_contra! h
    refine bot_not_maximal ((Submodule.eq_bot_iff M).2 (fun f hf => ?_) ▸ hM)
    by_contra h0
    exact h _ f hf h0 rfl
  obtain ⟨g, hg, hg0, hgn⟩ := Nat.find_spec hne
  have hmin : ∀ f ∈ M, f ≠ 0 → g.natDegree ≤ f.natDegree := fun f hf h0 =>
    hgn ▸ Nat.find_min' hne ⟨f, hf, h0, rfl⟩
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg0
  have hmonic : (g * C g.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hg0
  have hdeg : (g * C g.leadingCoeff⁻¹).natDegree = g.natDegree :=
    natDegree_mul_C (inv_ne_zero hlc)
  have hmem : g * C g.leadingCoeff⁻¹ ∈ M := M.mul_mem_right _ hg
  generalize g * C g.leadingCoeff⁻¹ = m at hmonic hdeg hmem
  have hconst : m.natDegree ≠ 0 := fun h => by
    rw [eq_one_of_monic_natDegree_zero hmonic h] at hmem
    exact hM.ne_top ((Ideal.eq_top_iff_one M).2 hmem)
  refine ⟨m, hmonic, hconst, le_antisymm (fun f hf => ?_)
    ((Ideal.span_singleton_le_iff_mem M).2 hmem)⟩
  have e := modByMonic_add_div f m
  have hr : f %ₘ m ∈ M := by
    rw [eq_sub_of_add_eq e]
    exact M.sub_mem hf (M.mul_mem_right _ hmem)
  have h0 : f %ₘ m = 0 := by
    by_contra h0
    have h1 := hmin _ hr h0
    have h2 := natDegree_modByMonic_lt f hmonic fun h => hconst (by rw [h, natDegree_one])
    omega
  rw [h0, zero_add] at e
  exact Ideal.mem_span_singleton.2 ⟨_, e.symm⟩

/-- Every nonconstant real polynomial has a complex zero: the fact that part (d) allows. -/
theorem complex_zero {m : ℝ[X]} (hm : m.natDegree ≠ 0) : ∃ z : ℂ, value z m = 0 := by
  have h : 0 < (m.map Complex.ofRealHom).degree := by
    rw [degree_map]
    exact natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero hm)
  obtain ⟨z, hz⟩ := Complex.exists_root h
  exact ⟨z, by rwa [IsRoot.def, eval_map] at hz⟩

/-- Step 4. Every maximal ideal is some `P z`. -/
theorem all_maximal (M : Ideal ℝ[X]) (hM : M.IsMaximal) : ∃ z, M = P z := by
  obtain ⟨m, -, hm, rfl⟩ := least M hM
  obtain ⟨z, hz⟩ := complex_zero hm
  have hle : Ideal.span {m} ≤ P z := (Ideal.span_singleton_le_iff_mem _).2 hz
  exact ⟨z, hM.eq_of_le (maximal z).ne_top hle⟩

/-- `x.ring.points.real-polynomials.solution`. Parts (a), (b), (c) and (d). -/
theorem realPolynomials :
    ((∀ r : ℝ, P r = Ideal.span {X - C r}) ∧
      ∀ a b : ℝ, b ≠ 0 →
        P (a + b * Complex.I) = Ideal.span {X ^ 2 - C (2 * a) * X + C (a ^ 2 + b ^ 2)}) ∧
    (∀ z w : ℂ, P z = P w ↔ w = z ∨ w = conj z) ∧
    ((∀ z : ℂ, (P z).IsMaximal) ∧
      (∀ r : ℝ, ∃ e : (ℝ[X] ⧸ P r) ≃+* ℝ, ∀ f, e (Ideal.Quotient.mk _ f) = f.eval r) ∧
      ∀ z : ℂ, z.im ≠ 0 →
        ∃ e : (ℝ[X] ⧸ P z) ≃+* ℂ, ∀ f, e (Ideal.Quotient.mk _ f) = value z f) ∧
    ∀ M : Ideal ℝ[X], M.IsMaximal → ∃ z : ℂ, M = P z :=
  ⟨⟨generator_real, generator_complex⟩, equal_iff,
    ⟨maximal, quotient_real, fun _ hz => quotient_complex hz⟩, all_maximal⟩

end Arche.Lessons.First.W6Points.RealPolynomials
