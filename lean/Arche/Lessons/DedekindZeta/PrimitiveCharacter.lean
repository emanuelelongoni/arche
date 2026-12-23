import Arche.Lessons.DedekindZeta.SharedCharacters

namespace Arche.Lessons.DedekindZeta.PrimitiveCharacter
open Complex Filter Set
open Arche.Lessons.AnalyticPrimes Arche.Lessons.DedekindZeta.SharedCharacters
open scoped Topology LSeries.notation
noncomputable section
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

omit [NeZero q] in
lemma map_mul_int (a b : ℤ) : χ (a * b : ℤ) = χ a * χ b := by push_cast; exact map_mul χ _ _

omit [NeZero q] in
lemma coprime_of_dvd {n : ℤ} {c : ℕ} (h : c ∣ q) (hn : IsCoprime n q) : IsCoprime n c :=
  hn.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr h)

/-- Step 1. The greatest common divisor of two admissible numbers is admissible. -/
lemma gcd_admissible {c c' : ℕ} (h : Admissible χ c) (h' : Admissible χ c') :
    Admissible χ (Nat.gcd c c') := by
  refine ⟨(Nat.gcd_dvd_left c c').trans h.1, fun n hn h1 => ?_⟩
  -- the Chinese remainder theorem: `k₀ ≡ 1` modulo `c` and `k₀ ≡ n` modulo `c'`
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h1.symm
  have bez := Nat.gcd_eq_gcd_ab c c'
  set u := Nat.gcdA c c'
  set v := Nat.gcdB c c'
  let k₀ : ℤ := 1 + c * (u * t)
  have e₀ : k₀ = n + c' * (-(v * t)) := by
    simp only [k₀]
    rw [bez] at ht
    linear_combination -ht
  have co : IsCoprime k₀ c := ⟨1, -(u * t), by simp only [k₀]; ring⟩
  have co' : IsCoprime k₀ c' := by
    rw [e₀]
    exact (coprime_of_dvd h'.1 hn).add_mul_left_left _
  have col : IsCoprime k₀ (Nat.lcm c c' : ℕ) :=
    (co.mul_right co').of_isCoprime_of_dvd_right (by exact_mod_cast Nat.lcm_dvd_mul c c')
  -- change `k₀` by a multiple of the least common multiple to make it coprime to `q`
  obtain ⟨k, hk, hkk⟩ := exists_coprime (Nat.lcm_dvd h.1 h'.1) k₀ col
  have k1 : k ≡ 1 [ZMOD c] :=
    (hkk.of_dvd (by exact_mod_cast Nat.dvd_lcm_left c c')).trans
      (Int.modEq_iff_dvd.mpr ⟨-(u * t), by simp only [k₀]; ring⟩)
  have kn : k ≡ n [ZMOD c'] :=
    (hkk.of_dvd (by exact_mod_cast Nat.dvd_lcm_right c c')).trans
      (Int.modEq_iff_dvd.mpr ⟨v * t, by rw [e₀]; ring⟩)
  obtain ⟨n', hn', inv⟩ := exists_inverse n hn
  have kn' : k * n' ≡ 1 [ZMOD c'] :=
    (kn.mul_right n').trans (inv.of_dvd (Int.natCast_dvd_natCast.mpr h'.1))
  have a := h'.2 _ (hk.mul_left hn') kn'
  have b := congr χ inv
  rw [map_mul_int, h.2 k hk k1, one_mul] at a
  rwa [map_mul_int, a, mul_one, Int.cast_one, map_one] at b

variable (χ) in
/-- Step 1, second part. The least admissible number divides all others. -/
lemma exists_least : ∃ c, 0 < c ∧ Admissible χ c ∧ ∀ d, Admissible χ d → c ∣ d := by
  classical
  have ex : ∃ c, Admissible χ c := ⟨q, dvd_rfl, fun n _ h => by simpa using congr χ h⟩
  have h := Nat.find_spec ex
  refine ⟨Nat.find ex, Nat.pos_of_dvd_of_pos h.1 (NeZero.pos q), h, fun d hd => ?_⟩
  have le := Nat.find_min' ex (gcd_admissible h hd)
  have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos h.1 (NeZero.pos q)) (Nat.gcd_dvd_left (Nat.find ex) d)
  exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm this le)

/-- Step 2, the character `χ*`: its value at `a` is `χ n` for any `n ≡ a` modulo `c` that is
coprime to `q`. -/
lemma descend {c : ℕ} (h : Admissible χ c) :
    ∃ ψ : DirichletCharacter ℂ c, ∀ n : ℤ, IsCoprime n q → χ n = ψ n := by
  classical
  have := NeZero.of_pos (Nat.pos_of_dvd_of_pos h.1 (NeZero.pos q))
  have unit (a : (ZMod c)ˣ) : ∃ n : ℤ, IsCoprime n q ∧ (n : ZMod c) = a := by
    obtain ⟨n, hn, e⟩ := exists_coprime h.1 ((a : ZMod c).val : ℤ)
      ((ZMod.isUnit_intCast_iff_isCoprime _ c).mp (by simp)).symm
    refine ⟨n, hn, ?_⟩
    simpa using (ZMod.intCast_eq_intCast_iff _ _ c).mpr e
  choose r hr er using unit
  -- another choice gives the same value
  have indep {n k : ℤ} (hn : IsCoprime n q) (hk : IsCoprime k q) (e : (n : ZMod c) = k) :
      χ n = χ k := by
    obtain ⟨n', hn', inv⟩ := exists_inverse n hn
    have kn := (ZMod.intCast_eq_intCast_iff _ _ c).mp e
    have a := h.2 _ (hk.mul_left hn') ((kn.symm.mul_right n').trans
      (inv.of_dvd (Int.natCast_dvd_natCast.mpr h.1)))
    have b := congr χ inv
    rw [map_mul_int] at a b
    rw [Int.cast_one, map_one] at b
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one a) (b.trans a.symm)
  let f : (ZMod c)ˣ →* ℂ :=
    { toFun := fun a => χ (r a)
      map_one' := by
        rw [indep (hr 1) isCoprime_one_left (by simp [er])]
        simp
      map_mul' := fun a b => by
        rw [← map_mul_int]
        exact indep (hr _) ((hr a).mul_left (hr b)) (by push_cast; simp [er]) }
  refine ⟨MulChar.ofUnitHom f.toHomUnits, fun n hn => ?_⟩
  have u : IsUnit (n : ZMod c) :=
    (ZMod.isUnit_intCast_iff_isCoprime n c).mpr (coprime_of_dvd h.1 hn).symm
  have e := MulChar.ofUnitHom_coe f.toHomUnits u.unit
  rw [IsUnit.unit_spec] at e
  rw [e, MonoidHom.coe_toHomUnits]
  exact indep hn (hr _) (by simp [er])

/-- The primitive character `ψ` modulo `c` belongs to `χ`. -/
def Belongs (χ : DirichletCharacter ℂ q) (x : Σ c : ℕ, DirichletCharacter ℂ c) : Prop :=
  x.1 ∣ q ∧ Primitive x.2 ∧ ∀ n : ℤ, IsCoprime n q → χ n = x.2 n

/-- Step 2. Part (a). -/
theorem existsUnique_pair (χ : DirichletCharacter ℂ q) :
    ∃! x : Σ c : ℕ, DirichletCharacter ℂ c, Belongs χ x := by
  obtain ⟨c, pos, hc, least⟩ := exists_least χ
  obtain ⟨ψ, hψ⟩ := descend hc
  refine ⟨⟨c, ψ⟩, ⟨hc.1, fun d lt hd => ?_, hψ⟩, ?_⟩
  · -- a smaller admissible divisor for `χ*` is admissible for `χ`
    have : Admissible χ d := ⟨hd.1.trans hc.1, fun n hn h1 => by
      rw [hψ n hn]; exact hd.2 n (coprime_of_dvd hc.1 hn) h1⟩
    exact absurd (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd.1 pos) (least d this)) (not_le.mpr lt)
  · rintro ⟨c', φ⟩ ⟨hd, prim, hφ⟩
    dsimp only at hd prim hφ
    have adm : Admissible χ c' := ⟨hd, fun n hn h1 => by
      rw [hφ n hn, congr φ h1, Int.cast_one, map_one]⟩
    have cc := least c' adm
    have pos' := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
    have : c = c' := by
      by_contra ne
      refine prim c (lt_of_le_of_ne (Nat.le_of_dvd pos' cc) ne) ⟨cc, fun n hn h1 => ?_⟩
      obtain ⟨k, hk, hkn⟩ := exists_coprime hd n hn
      rw [← congr φ hkn, ← hφ k hk]
      exact hc.2 k hk ((hkn.of_dvd (Int.natCast_dvd_natCast.mpr cc)).trans h1)
    subst this
    congr 1
    refine MulChar.ext fun a => ?_
    have := NeZero.of_pos pos
    obtain ⟨n, hn, e⟩ := exists_coprime hd ((a : ZMod c).val : ℤ)
      ((ZMod.isUnit_intCast_iff_isCoprime _ c).mp (by simp)).symm
    have e' : (n : ZMod c) = a := by simpa using (ZMod.intCast_eq_intCast_iff _ _ c).mpr e
    rw [← e', ← hφ n hn, ← hψ n hn]

/-- The finite product of part (b). -/
def factors {c : ℕ} (q : ℕ) (ψ : DirichletCharacter ℂ c) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))

omit [NeZero q] in
lemma factors_differentiable {c : ℕ} (ψ : DirichletCharacter ℂ c) :
    Differentiable ℂ (factors q ψ) := by
  intro s
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  fun_prop (disch := simp [hn])

lemma factor_ne_zero {c : ℕ} (ψ : DirichletCharacter ℂ c) {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 0 < s.re) : 1 - ψ p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro e
  have h : ‖ψ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, norm_natCast_cpow_of_pos hp.pos, neg_re]
    exact (mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith))
  rw [← sub_eq_zero.mp e, norm_one] at h
  exact lt_irrefl _ h

/-- Step 3 for `Re s > 1`: compare the two Euler products prime by prime. -/
theorem series_eq {x : Σ c : ℕ, DirichletCharacter ℂ c} (hx : Belongs χ x) {s : ℂ}
    (hs : 1 < s.re) : LSeries ↗χ s = LSeries ↗x.2 s * factors q x.2 s := by
  obtain ⟨c, ψ⟩ := x
  obtain ⟨hc, -, agree⟩ := hx
  dsimp only at hc agree ⊢
  have X := (Characters.product χ hs).2.1
  have Y := (Characters.product ψ hs).2.1
  have F : HasProd (fun p : Nat.Primes => if (p : ℕ) ∈ q.primeFactors
      then 1 - ψ p * (p : ℂ) ^ (-s) else 1) (factors q ψ s) := by
    let f : ℕ → ℂ := fun p => if p ∈ q.primeFactors then 1 - ψ p * (p : ℂ) ^ (-s) else 1
    have H : HasProd (fun p : Nat.Primes => f p) (∏ p ∈ q.primeFactors.subtype Nat.Prime, f p) :=
      hasProd_prod_of_ne_finset_one fun p hp =>
        ite_eq_right (fun h => hp (Finset.mem_subtype.mpr h))
    rw [Finset.prod_subtype_of_mem f (fun p hp => Nat.prime_of_mem_primeFactors hp)] at H
    convert! H using 1
    exact Finset.prod_congr rfl fun p hp => (ite_eq_left hp).symm
  refine X.unique ((Y.mul F).congr_fun fun p => ?_)
  by_cases hp : (p : ℕ) ∣ q
  · -- the factor of `χ` is `1`
    have mem : (p : ℕ) ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨p.2, hp, NeZero.ne q⟩
    have z : χ (p : ℕ) = 0 := by
      apply MulChar.map_nonunit
      rwa [ZMod.isUnit_prime_iff_not_dvd p.2, not_not]
    rw [ite_eq_left mem, z, zero_mul, sub_zero, inv_one,
      inv_mul_cancel₀ (factor_ne_zero ψ p.2 (by linarith))]
  · -- the factors are equal
    have nm : (p : ℕ) ∉ q.primeFactors := fun h => hp (Nat.dvd_of_mem_primeFactors h)
    have co := agree (p : ℕ) (by
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd p.2).mpr hp))
    rw [ite_eq_right nm, mul_one]
    simp only [Int.cast_natCast] at co
    rw [co]

/-- nt.dedekind-zeta.primitive.proof. Part (a), with the comparison to Mathlib's `conductor` and
`primitiveCharacter`, and part (b) for the pair of part (a). -/
theorem primitive (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∃! x : Σ c : ℕ, DirichletCharacter ℂ c, Belongs χ x) ∧
    Belongs χ ⟨χ.conductor, χ.primitiveCharacter⟩ ∧
    ∀ (c : ℕ) [NeZero c] (ψ : DirichletCharacter ℂ c), Belongs χ ⟨c, ψ⟩ →
      (∀ s : ℂ, 1 < s.re → LSeriesSummable ↗χ s ∧ LSeriesSummable ↗ψ s ∧
        LSeries ↗χ s = LSeries ↗ψ s * ∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))) ∧
      (χ ≠ 1 → (∀ s : ℂ, 0 < s.re →
          Tendsto (fun N => Characters.partialSums χ N s) atTop (𝓝 (χ.LFunction s)) ∧
          Tendsto (fun N => Characters.partialSums ψ N s) atTop (𝓝 (ψ.LFunction s)) ∧
          χ.LFunction s = ψ.LFunction s * ∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))) ∧
        (χ.LFunction 1 = 0 ↔ ψ.LFunction 1 = 0)) := by
  refine ⟨existsUnique_pair χ, ⟨χ.conductor_dvd_level, ?_, fun n hn => ?_⟩, fun c _ ψ h => ?_⟩
  · have := NeZero.mk (χ.conductor_ne_zero)
    exact (primitive_iff _).mpr χ.primitiveCharacter_isPrimitive
  · exact (χ.primitiveCharacter_apply_of_isCoprime hn).symm
  refine ⟨fun s hs => ⟨(Characters.product χ hs).1, (Characters.product ψ hs).1,
    series_eq h hs⟩, fun hχ => ?_⟩
  -- `χ*` is not principal either
  have hψ : ψ ≠ 1 := by
    rintro rfl
    refine hχ (MulChar.ext fun a => ?_)
    have co : IsCoprime ((a : ZMod q).val : ℤ) q :=
      ((ZMod.isUnit_intCast_iff_isCoprime _ q).mp (by simp)).symm
    have e := h.2.2 _ co
    have u : IsUnit (((a : ZMod q).val : ℤ) : ZMod c) :=
      (ZMod.isUnit_intCast_iff_isCoprime _ c).mpr (coprime_of_dvd h.1 co).symm
    rw [MulChar.one_apply u] at e
    simpa using e
  have eq : ∀ s : ℂ, 0 < s.re → χ.LFunction s = ψ.LFunction s * factors q ψ s := by
    have U : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
    refine (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd U)
      (((DirichletCharacter.differentiable_LFunction hψ).mul
        (factors_differentiable ψ)).differentiableOn.analyticOnNhd U)
      (convex_halfSpace_re_gt 0).isPreconnected (show (2 : ℂ) ∈ {w : ℂ | (0 : ℝ) < w.re} by simp) ?_)
    · filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show (2 : ℂ) ∈ {w : ℂ | (1 : ℝ) < w.re} by simp)] with w hw
      have hw' : 1 < w.re := hw
      rw [χ.LFunction_eq_LSeries hw', ψ.LFunction_eq_LSeries hw']
      exact series_eq h hw'
  refine ⟨fun s hs => ⟨tendsto_LFunction χ hχ hs, tendsto_LFunction ψ hψ hs, eq s hs⟩, ?_⟩
  have nz : factors q ψ 1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    factor_ne_zero ψ (Nat.prime_of_mem_primeFactors hp) (by simp)
  rw [eq 1 (by simp), mul_eq_zero, or_iff_left nz]

end
end Arche.Lessons.DedekindZeta.PrimitiveCharacter
