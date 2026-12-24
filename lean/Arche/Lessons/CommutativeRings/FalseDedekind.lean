import Mathlib

namespace Arche.Lessons.CommutativeRings.FalseDedekind
open Zsqrtd Ideal Polynomial
abbrev R := Zsqrtd (-3)
abbrev w : R := Zsqrtd.sqrtd
abbrev b : R := 1 + w
noncomputable def P : Ideal R := Ideal.span {2,b}
noncomputable def D : Ideal R := Ideal.span {2}

instance : IsDomain R := by
  have : NoZeroDivisors R := by
    constructor
    intro x y h
    have e := congrArg Zsqrtd.norm h
    rw [norm_mul, norm_zero, mul_eq_zero, norm_eq_zero_iff (by decide : (-3 : ℤ) < 0),
      norm_eq_zero_iff (by decide : (-3 : ℤ) < 0)] at e
    exact e
  exact NoZeroDivisors.to_isDomain R

lemma noetherian : IsNoetherianRing R := by
  apply isNoetherianRing_of_surjective ℤ[X] R (Polynomial.eval₂RingHom (Int.castRingHom R) w)
  rintro ⟨x,y⟩
  refine ⟨C x + X * C y, ?_⟩
  simp only [coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
  exact Zsqrtd.decompose.symm

lemma residues (n : ℕ) [NeZero n] :
    Nat.card (R ⧸ Ideal.span {(n : R)}) = n^2 := by
  let I := Ideal.span {(n : R)}
  let f : ZMod n × ZMod n → R ⧸ I := fun z =>
    Ideal.Quotient.mk I ⟨z.1.val,z.2.val⟩
  have same (a c : R) : Ideal.Quotient.mk I a = Ideal.Quotient.mk I c ↔
      (a.re : ZMod n) = c.re ∧ (a.im : ZMod n) = c.im := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← Int.cast_natCast, intCast_dvd,
      re_sub, im_sub, eq_comm (a := (a.re : ZMod n)), eq_comm (a := (a.im : ZMod n)),
      ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have bij : Function.Bijective f := by
    constructor
    · intro a c h
      simpa [f, same, Prod.ext_iff] using h
    · intro z
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨(a.re,a.im), ?_⟩
      simp [f,same]
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, Nat.card_eq_fintype_card,
    ZMod.card, sq]

lemma maximal (Q : Ideal R) (nz : Q ≠ ⊥) (pr : Q.IsPrime) : Q.IsMaximal := by
  obtain ⟨r, hr, nr⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have pos : 0 < r.norm := lt_of_le_of_ne (norm_nonneg (by decide : (-3 : ℤ) ≤ 0) r)
    (Ne.symm (mt (norm_eq_zero_iff (by decide : (-3 : ℤ) < 0) r).mp nr))
  let n := r.norm.toNat
  have nn : NeZero n := ⟨by unfold n; omega⟩
  have sub : Ideal.span {(n : R)} ≤ Q := by
    rw [Ideal.span_singleton_le_iff_mem, ← Int.cast_natCast, Int.toNat_of_nonneg pos.le,
      norm_eq_mul_conj]
    exact Q.mul_mem_right _ hr
  have fin : Finite (R ⧸ Ideal.span {(n : R)}) :=
    Nat.finite_of_card_ne_zero (by rw [residues]; exact pow_ne_zero _ nn.out)
  have := Finite.of_surjective _ (Ideal.Quotient.factor_surjective sub)
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

lemma twoMem : (2 : R) ∈ P := Ideal.subset_span (by simp)
lemma bMem : b ∈ P := Ideal.subset_span (by simp)

lemma square : P * P = D * P := by
  have sub : D ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr twoMem)
  refine le_antisymm ?_ (mul_le_mul_left sub P)
  have dt : (2 : R) ∈ D := Ideal.subset_span (by simp)
  have bb : b * b = 2 * (b - 2) := by
    ext <;> norm_num [b,w]
  have last : b * b ∈ D * P := bb.symm ▸ Ideal.mul_mem_mul dt (P.sub_mem bMem twoMem)
  change Ideal.span {(2 : R),b} * Ideal.span {2,b} ≤ D * P
  rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact Ideal.mul_mem_mul dt twoMem
  · exact Ideal.mul_mem_mul dt bMem
  · rw [mul_comm b]; exact Ideal.mul_mem_mul dt bMem
  · exact last

lemma odd : b ∉ D := by
  intro h
  obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp h
  have := congrArg Zsqrtd.im hx
  norm_num [b,w] at this
  omega

def UniqueProducts : Prop := ∀ I : Ideal R, I ≠ ⊥ →
  ∃! Z : Multiset (PrimeSpectrum R), (Z.map PrimeSpectrum.asIdeal).prod = I

/-- ring.comm.false-dedekind.witness. Cancelling the multiset for P forces b into (2). -/
theorem counterexample : IsDomain R ∧ IsNoetherianRing R ∧
    (∀ Q : Ideal R, Q ≠ ⊥ → Q.IsPrime → Q.IsMaximal) ∧ ¬ UniqueProducts := by
  refine ⟨inferInstance, noetherian, maximal, fun h => ?_⟩
  have pd : D ≠ ⊥ := by simp [D]
  have pp : P ≠ ⊥ := ne_bot_of_le_ne_bot pd (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr twoMem))
  obtain ⟨A,ha,_⟩ := h P pp
  obtain ⟨B,hb,_⟩ := h D pd
  have u := h (P*P) (mul_ne_zero pp pp)
  have e : A+A = B+A := u.unique (by simp [ha]) (by simp [ha,hb,square])
  have eq := add_right_cancel e
  rw [eq,hb] at ha
  exact odd (ha.symm ▸ bMem)
open scoped NumberField
open IsCyclotomicExtension

/-- ring.comm.false-dedekind.witness. The missing half is integral. -/
theorem missingHalf : ¬ IsIntegrallyClosed R := by
  intro closed
  let K := FractionRing R
  let f := algebraMap R K
  have inj : Function.Injective f := IsFractionRing.injective R K
  have two : (2 : K) ≠ 0 := by
    rw [← map_ofNat f 2]
    exact (map_ne_zero_iff f inj).mpr (by norm_num)
  let t := f b / 2
  have rel : t ^ 2 - t + 1 = 0 := by
    have e : b ^ 2 - 2 * b + 4 = 0 := by ext <;> norm_num [sq,b,w]
    have h := congrArg f e
    simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero] at h
    rw [← map_add] at h
    dsimp [t]
    field_simp
    linear_combination h
  have integral : IsIntegral R t := by
    refine ⟨X^2 - (X - C 1), monic_X_pow_sub ?_, ?_⟩
    · rw [degree_X_sub_C]; norm_num
    · change aeval t (X^2 - (X - C 1) : R[X]) = 0
      simp only [map_sub, map_pow, aeval_X, map_one]
      linear_combination rel
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral integral
  apply odd
  refine Ideal.mem_span_singleton.mpr ⟨a, inj ?_⟩
  rw [map_mul, map_ofNat, show f a = t from ha, mul_div_cancel₀ _ two]

noncomputable abbrev O := 𝓞 (CyclotomicField 3 ℚ)

/-- ring.comm.false-dedekind.witness. Adjoining the half gives the full ring of
integers of the third cyclotomic field, in which P extends to (2). -/
theorem repair : IsDedekindDomain O ∧ ∃ (f : R →+* O) (t : O), Function.Injective f ∧
    2*t = f b ∧ t^2-t+1 = 0 ∧ Algebra.adjoin ℤ ({t} : Set O) = ⊤ ∧
    P.map f = Ideal.span {2} := by
  refine ⟨inferInstance, ?_⟩
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := by
    convert CyclotomicField.isCyclotomicExtension 3 ℚ using 1
    exact Subsingleton.elim _ _
  have : IsCyclotomicExtension {3} ℤ O := IsCyclotomicExtension.ringOfIntegers (K := CyclotomicField 3 ℚ) (n := 3)
  let z := zeta 3 ℤ O
  have hz : IsPrimitiveRoot z 3 := zeta_spec 3 ℤ O
  have eq : z^2 + z + 1 = 0 := by
    apply (mul_eq_zero.mp (show (z-1)*(z^2+z+1) = 0 by
      linear_combination hz.pow_eq_one)).resolve_left
    exact sub_ne_zero.mpr (hz.ne_one (by decide))
  let t := -z
  have rel : t^2 - t + 1 = 0 := by dsimp [t]; linear_combination eq
  let root : {a : O // a*a = ↑(-3 : ℤ)} := ⟨2*t-1, by
    push_cast
    linear_combination 4 * rel⟩
  let f : R →+* O := Zsqrtd.lift root
  have fb : 2*t = f b := by
    simp [f,b,w,Zsqrtd.lift_apply_apply,root]
  refine ⟨f,t,Zsqrtd.lift_injective root (fun n e => by nlinarith [sq_nonneg n]),fb,rel,?_,?_⟩
  · have full : Algebra.adjoin ℤ ({z} : Set O) = ⊤ := adjoin_primitive_root_eq_top hz
    refine top_unique (full.ge.trans (Algebra.adjoin_le ?_))
    rw [Set.singleton_subset_iff]
    simpa [t] using (Algebra.adjoin ℤ ({t} : Set O)).neg_mem
      (Algebra.subset_adjoin (Set.mem_singleton t))
  · rw [P, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_ofNat, ← fb]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (by simp))
    intro a ha
    apply Ideal.mem_span_singleton.mpr
    rcases Set.mem_insert_iff.mp ha with rfl|e
    · exact dvd_refl _
    · rw [Set.mem_singleton_iff.mp e]; exact dvd_mul_right _ _

/-- ring.comm.false-dedekind.witness, including the integral closure correction. -/
theorem witness : IsDomain R ∧ IsNoetherianRing R ∧
    (∀ Q : Ideal R, Q ≠ ⊥ → Q.IsPrime → Q.IsMaximal) ∧ ¬ UniqueProducts ∧
    ¬ IsIntegrallyClosed R ∧ IsDedekindDomain O ∧
    ∃ (f : R →+* O) (t : O), Function.Injective f ∧
      2*t = f b ∧ t^2-t+1 = 0 ∧ Algebra.adjoin ℤ ({t} : Set O) = ⊤ ∧
      P.map f = Ideal.span {2} :=
  ⟨counterexample.1, counterexample.2.1, counterexample.2.2.1,
    counterexample.2.2.2, missingHalf, repair⟩
end Arche.Lessons.CommutativeRings.FalseDedekind
