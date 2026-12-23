import Arche.Lessons.ModularForms.Sublattices
import Arche.Lessons.ModularForms.Structure

open Complex Finset
open scoped Real
noncomputable section
namespace Arche.Lessons.ModularForms.Hecke

def q (z : ℂ) := exp (2 * π * I * z)

private lemma filterSum (p n : ℕ) (hp : p ≠ 0) :
    ∑ b ∈ range p, (exp (2 * π * I / p) ^ n)^b =
      if p ∣ n then (p : ℂ) else 0 := by
  have h := Complex.isPrimitiveRoot_exp p hp
  split_ifs with hd
  · rw [(h.pow_eq_one_iff_dvd n).mpr hd]
    simp
  have hm := geom_sum_mul (exp (2 * π * I / p) ^ n) p
  rw [← pow_mul, mul_comm n p, pow_mul, h.pow_eq_one, one_pow, sub_self] at hm
  exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr (mt (h.pow_eq_one_iff_dvd n).mp hd))

/-- nt.modforms.hecke.proof, step 2. Average a Fourier mode, including the constant mode. -/
theorem averageMode (p n : ℕ) (hp : p.Prime) (z : ℂ) :
    (∑ b ∈ range p, q ((z+b)/p)^n) / p =
      if p ∣ n then q z^(n/p) else 0 := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have splitMode (b : ℕ) : q ((z+b)/p)^n =
      q (z/p)^n * (exp (2 * π * I / p)^n)^b := by
    rw [q, q, show 2 * π * I * ((z+b)/p) =
      2 * π * I * (z/p) + b * (2 * π * I / p) by ring,
      exp_add, exp_natCast_mul, mul_pow, ← pow_mul, mul_comm b n, pow_mul]
  simp_rw [splitMode]
  rw [← mul_sum, filterSum p n hp.ne_zero]
  split_ifs with hd
  · rw [mul_div_cancel_right₀ _ hn]
    obtain ⟨m,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hp.pos, pow_mul, q, ← exp_natCast_mul, q]
    field_simp
  · simp

/-- The coefficients of T_p f for f = Σ a(n)qⁿ. -/
def coeff (p k : ℕ) (a : ℕ → ℂ) (n : ℕ) :=
  a (p*n) + (p : ℂ)^(k-1) * (if p ∣ n then a (n/p) else 0)

/-- nt.modforms.hecke.proof, step 2. The coefficient operator preserves zero constant term. -/
theorem constant (p k : ℕ) (a : ℕ → ℂ) :
    coeff p k a 0 = (1 + (p : ℂ)^(k-1)) * a 0 ∧
    (a 0 = 0 → coeff p k a 0 = 0) := by
  simp [coeff, add_mul]
  intro h; simp [h]

/-- The coefficients of Δ. -/
def tau (n : ℕ) := (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n

/-- nt.modforms.hecke.proof, step 3. The first coefficient of the transformed
discriminant is tau(p), and the original first coefficient is one. -/
theorem first (p : ℕ) (hp : p.Prime) :
    coeff p 12 tau 1 = tau p ∧ tau 1 = 1 := by
  exact ⟨by simp [coeff, hp.not_dvd_one], ModularForm.discriminant_qExpansion_coeff_one⟩

open UpperHalfPlane ModularForm Lattices Sublattices
open scoped MatrixGroups Manifold

/-- nt.modforms.hecke.proof, step 2. Sum the filtered modes and reindex both series. -/
theorem expansion (p k : ℕ) (hp : p.Prime) (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    HasSum (fun n => coeff p k (fun i => (qExpansion 1 f).coeff i) n * q z ^ n)
      ((p : ℂ)^(k-1) * f (stretch p hp z) +
        (∑ b ∈ range p, f (shift p hp z b)) / p) := by
  let a := fun i => (qExpansion 1 f).coeff i
  have series (w : ℍ) : HasSum (fun n => a n * q w ^ n) (f w) := by
    simpa [a, q, Function.Periodic.qParam] using
      ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL w
  have inj : Function.Injective (fun n : ℕ => p*n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  have off (n : ℕ) (hn : n ∉ Set.range (fun i : ℕ => p*i)) : ¬ p ∣ n :=
    fun ⟨i,hi⟩ => hn ⟨i,hi.symm⟩
  have A : HasSum (fun n => (if p ∣ n then a (n/p) else 0) * q z ^ n)
      (f (stretch p hp z)) := by
    apply (inj.hasSum_iff (fun n hn => by simp [off n hn])).mp
    have hq : q (stretch p hp z) = q z ^ p := by
      change q (p * (z : ℂ)) = _
      rw [q,q,← exp_natCast_mul]; ring_nf
    simpa [Function.comp_def, Nat.mul_div_cancel_left _ hp.pos, hq, pow_mul] using
      series (stretch p hp z)
  have B : HasSum (fun n => a (p*n) * q z^n) ((∑ b ∈ range p, f (shift p hp z b)) / p) := by
    have H := (hasSum_sum (s := range p) (fun b _ => series (shift p hp z b))).div_const (p : ℂ)
    have H' : HasSum (fun n => a n * (if p ∣ n then q z^(n/p) else 0))
        ((∑ b ∈ range p, f (shift p hp z b)) / p) := by
      simp_rw [← mul_sum, mul_div_assoc] at H
      simp_rw [← averageMode p _ hp]
      exact H
    simpa [Function.comp_def, Nat.mul_div_cancel_left _ hp.pos] using
      (inj.hasSum_iff (fun n hn => by simp [off n hn])).mpr H'
  simpa only [coeff, a, add_mul, mul_assoc, add_comm] using (A.mul_left ((p : ℂ)^(k-1))).add B

/-- The function that belongs to the sum over the sublattices of index p. -/
def T (p k : ℕ) (hp : p.Prime) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (p : ℂ)^(k-1) * f (stretch p hp z) + (∑ b ∈ range p, f (shift p hp z b)) / p

/-- nt.modforms.hecke.proof, step 2. T_p f is invariant, because it comes from the
sum over all sublattices of index p. -/
theorem invariant (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (f : ℍ → ℂ)
    (hf : ∀ γ : SL(2, ℤ), f ∣[(k : ℤ)] γ = f) (γ : SL(2, ℤ)) :
    T p k hp f ∣[(k : ℤ)] γ = T p k hp f := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, ⟨hF, hb⟩, -⟩ := (correspondence k).2 f hf
  have h := (correspondence k).1 _ (average_homogeneous p k F hF) γ
  have e : Sublattices.average p k F ∘ base = T p k hp f := by
    funext z
    rw [Function.comp_apply, average_base p k hk F hF z]
    simp only [hb, T]
  rwa [e] at h

private lemma affine (f : ℍ → ℂ) (hf : MDiff f) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (G : ℍ → ℍ) (hG : ∀ z : ℍ, (G z : ℂ) = g z) : MDiff (fun z => f (G z)) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  have maps : Set.MapsTo g {z | 0 < z.im} {z | 0 < z.im} := fun z hz => by
    have := (G ⟨z, hz⟩).im_pos
    rw [← coe_im, hG] at this
    exact this
  refine (hf.comp hg.differentiableOn maps).congr fun z hz => ?_
  have e : G (ofComplex z) = ofComplex (g z) := by
    apply UpperHalfPlane.ext
    rw [hG, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos (maps hz)]
  simp only [Function.comp_apply, e]

/-- nt.modforms.hecke.proof, step 2. T_p f is holomorphic on ℍ. -/
theorem holomorphic (p k : ℕ) (hp : p.Prime) (f : ℍ → ℂ) (hf : MDiff f) :
    MDiff (T p k hp f) := by
  have h1 := affine f hf (fun z => p * z) (by fun_prop) (stretch p hp) (fun _ => rfl)
  have h2 (b : ℕ) := affine f hf (fun z => (z + b) / p) (by fun_prop)
    (fun z => shift p hp z b) (fun _ => rfl)
  rw [UpperHalfPlane.mdifferentiable_iff] at h1 ⊢
  simp_rw [UpperHalfPlane.mdifferentiable_iff] at h2
  exact (h1.const_mul _).add ((DifferentiableOn.fun_sum fun b _ => h2 b).div_const _)

/-- nt.modforms.hecke.proof, step 2: part (a) with the expansion of T_p f. -/
theorem newForm (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (f : ModularForm 𝒮ℒ k) :
    ∃ g : ModularForm 𝒮ℒ k,
      (∀ z : ℍ, HasSum (fun n => coeff p k (fun i => (qExpansion 1 f).coeff i) n * q z ^ n) (g z)) ∧
      ∀ n, (qExpansion 1 g).coeff n = coeff p k (fun i => (qExpansion 1 f).coeff i) n := by
  have hs := invariant p k hp hk f (fun γ => f.slash_action_eq' _ ⟨γ, rfl⟩)
  have hx : ∀ z : ℍ, HasSum (fun n => coeff p k (fun i => (qExpansion 1 f).coeff i) n •
      Function.Periodic.qParam 1 z ^ n) (T p k hp f z) := fun z => by
    simpa [q, T, Function.Periodic.qParam] using expansion p k hp f z
  let g : ModularForm 𝒮ℒ k :=
    { toFun := T p k hp f
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hs γ
      holo' := holomorphic p k hp f f.holo'
      bdd_at_cusps' := by
        intro a ha
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at ha
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z ha]
        intro γ _
        rw [hs γ]
        exact isBoundedAtImInfty_of_hasSum_qExpansion one_pos hx }
  exact ⟨g, expansion p k hp f, fun n =>
    (ModularFormClass.qExpansion_coeff_unique (f := g) one_pos one_mem_strictPeriods_SL hx n).symm⟩

/-- nt.modforms.hecke.proof, step 3. T_pΔ is a multiple of Δ, and the coefficient of q
determines the factor. -/
theorem recursion (p : ℕ) (hp : p.Prime) (n : ℕ) :
    tau (p*n) = tau p * tau n - (p : ℂ)^11 * (if p ∣ n then tau (n/p) else 0) := by
  obtain ⟨g, -, hg⟩ := newForm p 12 hp (by decide) (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  change ∀ n, _ = coeff p 12 tau n at hg
  have t0 : tau 0 = 0 := by
    have := discriminant_qExpansion_order
    exact PowerSeries.coeff_of_lt_order 0 (by rw [this]; norm_num)
  have g0 : (qExpansion 1 g).coeff 0 = 0 := by rw [hg]; exact (constant p 12 tau).2 t0
  -- S₁₂ = ℂΔ: the quotient by Δ has weight zero, so it is constant.
  let Q : ModularForm 𝒮ℒ 0 := Structure.quotient (toCuspForm g g0)
  have hq (z : ℍ) : g z = (qExpansion 1 Q).coeff 0 * discriminant z := by
    have h := congrFun (Structure.divide (toCuspForm g g0)) z
    rw [Pi.mul_apply, show Structure.quotient (toCuspForm g g0) z = _ from
      Structure.weightZero Q z, mul_comm] at h
    exact h
  have hc (n : ℕ) : (qExpansion 1 g).coeff n = (qExpansion 1 Q).coeff 0 * tau n := by
    refine (ModularFormClass.qExpansion_coeff_unique (f := g)
      (c := fun n => (qExpansion 1 Q).coeff 0 * tau n) one_pos
      one_mem_strictPeriods_SL (fun z => ?_) n).symm
    have h := ModularForm.hasSum_qExpansion (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
      one_pos one_mem_strictPeriods_SL z
    rw [hq]
    simpa only [smul_eq_mul, mul_assoc] using! h.mul_left ((qExpansion 1 Q).coeff 0)
  have c1 : (qExpansion 1 Q).coeff 0 = tau p := by
    have := hc 1
    rwa [hg, (first p hp).1, (first p hp).2, mul_one, eq_comm] at this
  have h := hc n
  rw [hg, c1, coeff] at h
  linear_combination h

/-- nt.modforms.hecke.proof, step 3. The first formula for one prime power, by
induction on the exponent with the same recursion on both sides. -/
theorem split (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : ¬ p ∣ n) (r : ℕ) :
    tau (p^r*n) = tau (p^r) * tau n := by
  have two : ∀ r, tau (p^r*n) = tau (p^r) * tau n ∧
      tau (p^(r+1)*n) = tau (p^(r+1)) * tau n := by
    intro r
    induction r with
    | zero =>
      refine ⟨by simp [(first p hp).2], ?_⟩
      have := recursion p hp n
      simpa [hn] using this
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      have a := recursion p hp (p^(r+1)*n)
      have b := recursion p hp (p^(r+1))
      have da : p^(r+1)*n/p = p^r*n := by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      have db : p^(r+1)/p = p^r := by rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
      rw [ite_eq_left ((dvd_pow_self p (Nat.succ_ne_zero r)).mul_right n), da, ← mul_assoc,
        ← pow_succ', ih.1, ih.2] at a
      rw [ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero r)), db, ← pow_succ'] at b
      rw [a, b]
      ring
  exact (two r).1

/-- nt.modforms.hecke.proof, step 3. Split off the prime powers of m one after the other. -/
theorem multiplicative (m n : ℕ) (h : m.Coprime n) : tau (m*n) = tau m * tau n := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.coprime_zero_left] at h
      simp [h, (first 2 Nat.prime_two).2]
    by_cases h1 : m = 1
    · simp [h1, (first 2 Nat.prime_two).2]
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨r, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
    have hr : r ≠ 0 := by rintro rfl; exact hm' (by simpa using hd)
    have hn : ¬ p ∣ n := fun hn => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hd hn)
    have hl : m' < p^r*m' := by
      have := Nat.one_lt_pow hr hp.one_lt
      have := Nat.pos_of_mul_pos_left hm
      nlinarith
    rw [mul_assoc, split p hp _ (hp.dvd_mul.not.mpr (by tauto)), split p hp _ hm',
      ih m' hl n (h.coprime_dvd_left (dvd_mul_left _ _)), mul_assoc]

/-- nt.modforms.hecke.proof. Part (a) for modular forms and for cusp forms, and part (b). -/
theorem hecke :
    (∀ p k : ℕ, p.Prime → 1 ≤ k →
      (∀ f : ModularForm 𝒮ℒ k, ∃ g : ModularForm 𝒮ℒ k,
        (∀ z : ℍ, HasSum (fun n => coeff p k (fun i => (qExpansion 1 f).coeff i) n * q z ^ n) (g z)) ∧
        ∀ n, (qExpansion 1 g).coeff n = coeff p k (fun i => (qExpansion 1 f).coeff i) n) ∧
      ∀ f : CuspForm 𝒮ℒ k, ∃ g : CuspForm 𝒮ℒ k,
        (∀ z : ℍ, HasSum (fun n => coeff p k (fun i => (qExpansion 1 f).coeff i) n * q z ^ n) (g z)) ∧
        ∀ n, (qExpansion 1 g).coeff n = coeff p k (fun i => (qExpansion 1 f).coeff i) n) ∧
    (∀ m n : ℕ, m.Coprime n → tau (m*n) = tau m * tau n) ∧
    ∀ p r : ℕ, p.Prime → 1 ≤ r →
      tau (p^(r+1)) = tau p * tau (p^r) - (p : ℂ)^11 * tau (p^(r-1)) := by
  refine ⟨fun p k hp hk => ⟨newForm p k hp hk, fun f => ?_⟩, multiplicative, fun p r hp hr => ?_⟩
  · obtain ⟨g, h1, h2⟩ := newForm p k hp hk (f : ModularForm 𝒮ℒ k)
    have f0 : (qExpansion 1 f).coeff 0 = 0 :=
      (isCuspForm_iff_coeffZero_eq_zero (f : ModularForm 𝒮ℒ k)).mp ⟨f, rfl⟩
    exact ⟨toCuspForm g ((h2 0).trans ((constant p k _).2 f0)), h1, h2⟩
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have b := recursion p hp (p^(s+1))
    rwa [ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero s)), ← pow_succ',
      show p^(s+1)/p = p^(s+1-1) by
        rw [Nat.add_sub_cancel, pow_succ', Nat.mul_div_cancel_left _ hp.pos]] at b

end Arche.Lessons.ModularForms.Hecke
