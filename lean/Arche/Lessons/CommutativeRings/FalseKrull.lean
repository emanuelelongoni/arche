import Mathlib

namespace Arche.Lessons.CommutativeRings.FalseKrull

open AddMonoidAlgebra
variable (K : Type*) [Field K]
abbrev Series := AddMonoidAlgebra K ℚ≥0

private def exponent (m : ℕ) : ℕ →+ ℚ≥0 where
  toFun n := n / (m : ℚ≥0)
  map_zero' := by simp
  map_add' := by simp [add_div]

private theorem common (s : Finset ℚ≥0) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ q ∈ s, ∃ n, exponent m n = q := by
  let m := ∏ q ∈ s, q.den
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => q.den_pos.ne'
  refine ⟨m, hm, fun q hq => ?_⟩
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun q : ℚ≥0 => q.den) hq
  refine ⟨q.num * k, ?_⟩
  change ((↑(q.num * k) : ℚ≥0) / m) = q
  rw [div_eq_iff (by exact_mod_cast hm : (m:ℚ≥0) ≠ 0)]
  change m = _ at hk
  rw [hk, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, NNRat.mul_den_eq_num]

private theorem polynomial (p : Series K) (m : ℕ)
    (h : ∀ q ∈ p.coeff.support, ∃ n, exponent m n = q) :
    p ∈ (mapDomainRingHom K (exponent m)).range := by
  rw [← sum_coeff_single p, Finsupp.sum]
  apply Subring.sum_mem
  intro q hq
  obtain ⟨n,hn⟩ := h q hq
  refine ⟨single n (p.coeff q), ?_⟩
  change mapDomain (exponent m) _ = _
  rw [mapDomain_single, hn]

private theorem domainProof : NoZeroDivisors (Series K) := by
  constructor
  intro p q eq
  obtain ⟨m, hm, h⟩ := common (p.coeff.support ∪ q.coeff.support)
  let f := mapDomainRingHom K (exponent m)
  have inj : Function.Injective f := mapDomain_injective (by
    intro i j e
    change (i : ℚ≥0) / m = j / m at e
    exact_mod_cast (div_left_inj₀ (by exact_mod_cast hm : (m:ℚ≥0) ≠ 0)).mp e)
  obtain ⟨a,ha⟩ := polynomial K p m (fun r hr => h r (Finset.mem_union_left _ hr))
  obtain ⟨b,hb⟩ := polynomial K q m (fun r hr => h r (Finset.mem_union_right _ hr))
  have ab : a*b = 0 := inj (by rw [map_mul, map_zero, ha, hb, eq])
  rcases mul_eq_zero.mp ab with e | e
  · left; rw [← ha,e,map_zero]
  · right; rw [← hb,e,map_zero]

def positive : Ideal (Series K) where
  carrier := {p | p.coeff 0 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change (p+q).coeff 0 = 0
    simp [show p.coeff 0 = 0 from hp, show q.coeff 0 = 0 from hq]
  smul_mem' := by
    intro p q hq
    change (p*q).coeff 0 = 0
    rw [coeff_mul_antidiag p q 0 {(0,0)} (by rintro ⟨a,b⟩; simp)]
    simp [show q.coeff 0 = 0 from hq]

/-- ring.comm.false-krull.witness. -/
theorem certificate : IsDomain (Series K) ∧ positive K ≠ ⊤ ∧ positive K ^ 2 = positive K ∧
    (⨅ n : ℕ, positive K ^ n) = positive K ∧ positive K ≠ ⊥ := by
  let I := positive K
  have mono (q : ℚ≥0) (hq : q ≠ 0) (a : K) : single q a ∈ I := by
    change (single q a).coeff 0 = 0
    simp [hq]
  have proper : I ≠ ⊤ := by
    intro e
    have h : (1 : Series K).coeff 0 = 0 := (I.eq_top_iff_one.mp e)
    exact one_ne_zero (coeff_one_zero.symm.trans h)
  have idem : I * I = I := by
    apply le_antisymm Ideal.mul_le_left
    intro p hp
    rw [← sum_coeff_single p, Finsupp.sum]
    apply Ideal.sum_mem
    intro q hq
    have ne : q ≠ 0 := by rintro rfl; exact Finsupp.mem_support_iff.mp hq hp
    have half : q/2 ≠ 0 := div_ne_zero ne (by norm_num)
    simpa [single_mul_single, add_halves] using
      Ideal.mul_mem_mul (mono _ half (p.coeff q)) (mono _ half 1)
  have powers (n : ℕ) : I ^ (n+1) = I := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, idem]
  have := domainProof K
  refine ⟨NoZeroDivisors.to_isDomain _, proper, (pow_two I).trans idem, ?_, ?_⟩
  · exact le_antisymm ((iInf_le _ 1).trans (powers 0).le)
      (le_iInf fun n => by cases n with
                           | zero => simp
                           | succ n => exact (powers n).ge)
  · intro e
    have h := mono 1 one_ne_zero 1
    rw [show I = ⊥ from e, Ideal.mem_bot] at h
    simp at h


open Filter Topology ContDiff
noncomputable section

abbrev G := Germ (𝓝 (0 : ℝ)) ℝ

def smooth : Subring G where
  carrier := {g | ∃ f : ℝ → ℝ, (∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ f x) ∧
    (f : G) = g}
  zero_mem' := ⟨fun _ => 0, Eventually.of_forall fun _ => contDiffAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, Eventually.of_forall fun _ => contDiffAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
    exact ⟨f+g, (h.and k).mono fun _ e => e.1.add e.2, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
    exact ⟨f*g, (h.and k).mono fun _ e => e.1.mul e.2, rfl⟩
  neg_mem' := by
    rintro _ ⟨f,h,rfl⟩
    exact ⟨-f, h.mono fun _ e => e.neg, rfl⟩

def vanish : Ideal smooth := RingHom.ker (Germ.valueRingHom.comp smooth.subtype)

def germOf (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : smooth :=
  ⟨f, f, Eventually.of_forall fun _ => hf.contDiffAt, rfl⟩

def flat (a : ℝ) : smooth := germOf (fun x => expNegInvGlue (a*x^2))
  (expNegInvGlue.contDiff.comp (contDiff_const.mul (contDiff_id.pow 2)))

private theorem nonzero (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (h : ∃ᶠ x in 𝓝 (0:ℝ), f x ≠ 0) : germOf f hf ≠ 0 := by
  intro e
  have eq : (f : G) = ((fun _ : ℝ => (0:ℝ)) : G) := congrArg Subtype.val e
  exact h ((Germ.coe_eq.mp eq).mono fun x hx => not_not.mpr hx)

/-- ring.comm.false-krull.witness, smooth germ remark. -/
theorem smoothExample : ¬ IsDomain smooth ∧ flat 1 ≠ 0 ∧
    ∀ n : ℕ, flat 1 ∈ vanish ^ n := by
  constructor
  · intro dom
    let f := germOf expNegInvGlue expNegInvGlue.contDiff
    let g := germOf (fun x => expNegInvGlue (-x)) (expNegInvGlue.contDiff.comp contDiff_id.neg)
    have hf : f ≠ 0 := nonzero _ _ ((frequently_gt_nhds (0:ℝ)).mono fun x hx =>
      (expNegInvGlue.pos_of_pos hx).ne')
    have hg : g ≠ 0 := nonzero _ _ ((frequently_lt_nhds (0:ℝ)).mono fun x hx =>
      (expNegInvGlue.pos_of_pos (neg_pos.mpr hx)).ne')
    apply mul_ne_zero hf hg
    apply Subtype.ext
    have e : (fun x : ℝ => expNegInvGlue x * expNegInvGlue (-x)) = fun _ => 0 := by
      funext x
      rcases le_total x 0 with h|h
      · rw [expNegInvGlue.zero_of_nonpos h, zero_mul]
      · rw [expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr h), mul_zero]
    exact congrArg (fun t : ℝ → ℝ => (t : G)) e
  refine ⟨nonzero _ _ ((frequently_gt_nhds (0:ℝ)).mono fun x hx =>
    (expNegInvGlue.pos_of_pos (by positivity : 0 < 1*x^2)).ne'), ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have pos : (0:ℝ) < n := by positivity
  have mem : flat n ∈ vanish := by
    change expNegInvGlue ((n:ℝ) * (0:ℝ)^2) = 0
    simp [expNegInvGlue.zero]
  have eq : flat 1 = flat n ^ n := by
    apply Subtype.ext
    have e : (fun x : ℝ => expNegInvGlue (1*x^2)) =
        (fun x : ℝ => expNegInvGlue (n*x^2)) ^ n := by
      funext x
      rw [Pi.pow_apply]
      by_cases hx : x = 0
      · simp [hx, expNegInvGlue.zero, zero_pow hn]
      simp only [expNegInvGlue, ite_eq_right (not_le.mpr (by positivity : 0 < 1*x^2)),
        ite_eq_right (not_le.mpr (by positivity : 0 < (n:ℝ)*x^2)), ← Real.exp_natCast_mul]
      congr 1
      field_simp
    exact (congrArg (fun t : ℝ → ℝ => (t : G)) e).trans (Germ.coe_pow _ _)
  rw [eq]
  exact Ideal.pow_mem_pow mem n

end

end Arche.Lessons.CommutativeRings.FalseKrull
