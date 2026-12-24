import Arche.Lessons.Valuations.Shared
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Rings in which divisibility is a total order. -/

namespace Arche.Lessons.Valuations.ValuationRing
open Shared

universe u w
variable {R : Type w} {K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (R K) in
/-- (a) `R` is the ring of a valuation of `K`. -/
def OfValuation : Prop :=
  ∃ (Γ : Type u) (_ : AddCommGroup Γ) (_ : LinearOrder Γ) (_ : IsOrderedAddMonoid Γ)
    (v : AddValuation K (WithTop Γ)), IsRingOf R v

variable (R K) in
/-- (b) Of `x` and `x⁻¹` one lies in `R`. -/
def ElementOrInverse : Prop :=
  ∀ x : K, x ≠ 0 → (∃ r : R, algebraMap R K r = x) ∨ ∃ r : R, algebraMap R K r = x⁻¹

variable (R) in
/-- (c) The ideals are totally ordered. -/
def IdealsTotal : Prop := ∀ I J : Ideal R, I ≤ J ∨ J ≤ I

/-- Step 1. (a) implies (c), for values in any ordered group. -/
lemma idealsTotal_of_valuation {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {v : AddValuation K (WithTop Γ)} (h : IsRingOf R v) : IdealsTotal R := by
  intro I J
  by_cases hIJ : I ≤ J
  · exact Or.inl hIJ
  right
  obtain ⟨x, hx, hxJ⟩ := Set.not_subset.mp hIJ
  intro y hy
  have lt : v (algebraMap R K x) < v (algebraMap R K y) := by
    by_contra! le
    exact hxJ (J.mem_of_dvd ((dvd_iff h y x).mpr le) hy)
  exact I.mem_of_dvd ((dvd_iff h x y).mpr lt.le) hx

/-- Step 2. (c) implies (b). -/
lemma elementOrInverse (h : IdealsTotal R) : ElementOrInverse R K := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hbK : algebraMap R K b ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
  have haK : algebraMap R K a ≠ 0 := by rintro e; simp [e] at hx
  rcases h (Ideal.span {a}) (Ideal.span {b}) with h | h
  · left
    obtain ⟨r, rfl⟩ := Ideal.span_singleton_le_span_singleton.mp h
    exact ⟨r, by rw [map_mul]; field_simp⟩
  · right
    obtain ⟨r, rfl⟩ := Ideal.span_singleton_le_span_singleton.mp h
    exact ⟨r, by rw [map_mul]; field_simp⟩

/-! Step 3. The group `Kˣ / Rˣ`, ordered by divisibility. -/

variable (R K) in
/-- The units of `R` in the group `Kˣ`. -/
def unitGroup : Subgroup Kˣ := (Units.map (algebraMap R K : R →* K)).range

variable (R K) in
/-- `Γ = Kˣ / Rˣ`, written with `+`. -/
def Divisibility : Type u := Additive (Kˣ ⧸ unitGroup R K)

instance : AddCommGroup (Divisibility R K) :=
  inferInstanceAs (AddCommGroup (Additive (Kˣ ⧸ unitGroup R K)))

variable (R K) in
/-- The projection. -/
def cls (x : Kˣ) : Divisibility R K := Additive.ofMul (QuotientGroup.mk x)

omit [IsDomain R] [IsFractionRing R K] in
lemma cls_mul (x y : Kˣ) : cls R K (x * y) = cls R K x + cls R K y := rfl

omit [IsDomain R] [IsFractionRing R K] in
lemma cls_surjective : Function.Surjective (cls R K) := fun a => by
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  exact ⟨x, congrArg Additive.ofMul hx⟩

omit [IsDomain R] [IsFractionRing R K] in
lemma cls_eq {x y : Kˣ} : cls R K x = cls R K y ↔ ∃ u : Rˣ, algebraMap R K u = (y / x : K) := by
  change Additive.ofMul (QuotientGroup.mk x) = Additive.ofMul (QuotientGroup.mk y) ↔ _
  rw [Additive.ofMul.apply_eq_iff_eq, QuotientGroup.eq]
  constructor
  · rintro ⟨u, hu⟩
    have := congrArg Units.val hu
    exact ⟨u, by simpa [div_eq_inv_mul] using this⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, Units.ext (by simpa [div_eq_inv_mul] using hu)⟩

/-- `v x ≤ v y` means `y / x ∈ R`, for some representatives. -/
def Below (a b : Divisibility R K) : Prop :=
  ∃ x y : Kˣ, cls R K x = a ∧ cls R K y = b ∧ ∃ r : R, algebraMap R K r = (y / x : K)

omit [IsDomain R] [IsFractionRing R K] in
/-- This does not depend on the choice of representatives. -/
lemma below_cls {x y : Kˣ} :
    Below (cls R K x) (cls R K y) ↔ ∃ r : R, algebraMap R K r = (y / x : K) := by
  constructor
  · rintro ⟨x', y', hx, hy, r, hr⟩
    obtain ⟨s, hs⟩ := cls_eq.mp hx.symm
    obtain ⟨t, ht⟩ := cls_eq.mp hy
    refine ⟨r * s * t, ?_⟩
    rw [map_mul, map_mul, hr, hs, ht]
    have := x.ne_zero; have := x'.ne_zero; have := y'.ne_zero
    field_simp
  · exact fun h => ⟨x, y, rfl, rfl, h⟩

open scoped Classical in
/-- The order; it is total by (b). -/
@[instance_reducible] noncomputable def order (h : ElementOrInverse R K) : LinearOrder (Divisibility R K) where
  le := Below
  le_refl a := by
    obtain ⟨x, rfl⟩ := cls_surjective a
    exact below_cls.mpr ⟨1, by simp⟩
  le_trans a b c hab hbc := by
    obtain ⟨x, rfl⟩ := cls_surjective a
    obtain ⟨y, rfl⟩ := cls_surjective b
    obtain ⟨z, rfl⟩ := cls_surjective c
    obtain ⟨r, hr⟩ := below_cls.mp hab
    obtain ⟨s, hs⟩ := below_cls.mp hbc
    refine below_cls.mpr ⟨r * s, ?_⟩
    rw [map_mul, hr, hs]
    have := x.ne_zero; have := y.ne_zero
    field_simp
  le_antisymm a b hab hba := by
    obtain ⟨x, rfl⟩ := cls_surjective a
    obtain ⟨y, rfl⟩ := cls_surjective b
    obtain ⟨r, hr⟩ := below_cls.mp hab
    obtain ⟨s, hs⟩ := below_cls.mp hba
    have e : r * s = 1 := by
      apply IsFractionRing.injective R K
      rw [map_mul, hr, hs, map_one]
      have := x.ne_zero; have := y.ne_zero
      field_simp
    exact cls_eq.mpr ⟨⟨r, s, e, by rw [mul_comm]; exact e⟩, hr⟩
  le_total a b := by
    obtain ⟨x, rfl⟩ := cls_surjective a
    obtain ⟨y, rfl⟩ := cls_surjective b
    rcases h (y / x : K) (div_ne_zero y.ne_zero x.ne_zero) with h | h
    · exact Or.inl (below_cls.mpr h)
    · exact Or.inr (below_cls.mpr (by rwa [inv_div] at h))
  toDecidableLE := Classical.decRel _

omit [IsDomain R] in
/-- The order is compatible with the addition. -/
lemma order_add (h : ElementOrInverse R K) :
    letI := order h
    IsOrderedAddMonoid (Divisibility R K) := by
  let := order h
  refine { add_le_add_left := fun a b hab c => ?_ }
  obtain ⟨x, rfl⟩ := cls_surjective a
  obtain ⟨y, rfl⟩ := cls_surjective b
  obtain ⟨z, rfl⟩ := cls_surjective c
  obtain ⟨r, hr⟩ := below_cls.mp hab
  change Below _ _
  rw [← cls_mul, ← cls_mul]
  refine below_cls.mpr ⟨r, ?_⟩
  rw [hr]
  have := x.ne_zero; have := z.ne_zero
  push_cast
  field_simp

omit [IsDomain R] in
/-- Step 3. (b) implies (a): the projection is a valuation with the ring `R`, and `Kˣ / Rˣ` is its
value group. -/
lemma projection (h : ElementOrInverse R K) :
    letI := order h
    letI := order_add h
    ∃ v : AddValuation K (WithTop (Divisibility R K)),
      (∀ x : Kˣ, v x = (cls R K x : WithTop (Divisibility R K))) ∧ IsRingOf R v := by
  classical
  let := order h
  let := order_add h
  let f : K → WithTop (Divisibility R K) := fun x =>
    if hx : x = 0 then ⊤ else (cls R K (Units.mk0 x hx) : WithTop (Divisibility R K))
  have f0 : f 0 = ⊤ := by simp [f]
  have fu (x : K) (hx : x ≠ 0) : f x = (cls R K (Units.mk0 x hx) : WithTop _) := by simp [f, hx]
  have fle (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
      f x ≤ f y ↔ ∃ r : R, algebraMap R K r = y / x := by
    rw [fu x hx, fu y hy, WithTop.coe_le_coe]; exact below_cls
  have f1 : f 1 = 0 := by
    rw [fu 1 one_ne_zero, Units.mk0_one]; rfl
  have add (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (hs : x + y ≠ 0) (le : f x ≤ f y) :
      f x ≤ f (x + y) := by
    obtain ⟨r, hr⟩ := (fle x y hx hy).mp le
    exact (fle _ _ hx hs).mpr ⟨1 + r, by rw [map_add, map_one, hr]; field_simp⟩
  let v : AddValuation K (WithTop (Divisibility R K)) := AddValuation.of f f0 f1
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      by_cases hs : x + y = 0
      · rw [hs, f0]; exact le_top
      rcases le_total (f x) (f y) with le | le
      · exact (min_le_left _ _).trans (add x y hx hy hs le)
      · rw [add_comm x y] at hs ⊢
        exact (min_le_right _ _).trans (add y x hy hx hs le))
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx, f0]
      by_cases hy : y = 0
      · simp [hy, f0]
      rw [fu x hx, fu y hy, fu _ (mul_ne_zero hx hy), Units.mk0_mul, cls_mul, WithTop.coe_add])
  have vf (x : K) : v x = f x := rfl
  refine ⟨v, fun x => by rw [vf, fu _ x.ne_zero, Units.mk0_val], fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx
    exact ⟨fun _ => ⟨0, map_zero _⟩, fun _ => by rw [vf, f0]; exact le_top⟩
  · rw [vf, ← f1, fle 1 x one_ne_zero hx, div_one]

omit [IsDomain R] in
lemma ofValuation (h : ElementOrInverse R K) : OfValuation R K := by
  obtain ⟨v, -, hv⟩ := projection h
  exact ⟨Divisibility R K, _, order h, order_add h, v, hv⟩

/-- Step 4. There is exactly one maximal ideal. -/
lemma oneMaximal (h : IdealsTotal R) : ∃! M : Ideal R, M.IsMaximal := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  refine ⟨M, hM, fun N hN => ?_⟩
  rcases h M N with le | le
  · exact (hM.eq_of_le hN.ne_top le).symm
  · exact hN.eq_of_le hM.ne_top le

/-- Step 4. A generator of least value divides the others. -/
lemma oneGenerator {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {v : AddValuation K (WithTop Γ)} (h : IsRingOf R v) (I : Ideal R) (fg : I.FG) :
    ∃ a, I = Ideal.span {a} := by
  obtain ⟨s, rfl⟩ := fg
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp⟩
  obtain ⟨a, ha, least⟩ := s.exists_min_image (fun r => v (algebraMap R K r)) hs
  refine ⟨a, le_antisymm (Ideal.span_le.mpr fun b hb => ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ha))⟩
  exact Ideal.mem_span_singleton.mpr ((dvd_iff h a b).mpr (least b hb))

omit [IsDomain R] [IsFractionRing R K] in
/-- Step 4. An element of `K` that is integral over `R` lies in `R`: solve the equation for `x`. -/
lemma integral_mem (h : ElementOrInverse R K) (x : K) (hx : IsIntegral R x) :
    ∃ r : R, algebraMap R K r = x := by
  by_cases x0 : x = 0
  · exact ⟨0, by rw [x0, map_zero]⟩
  refine (h x x0).elim id ?_
  rintro ⟨s, hs⟩
  obtain ⟨p, monic, hp⟩ := hx
  rw [Polynomial.eval₂_eq_sum_range] at hp
  cases hn : p.natDegree with
  | zero =>
    have one : p = 1 := monic.natDegree_eq_zero.mp hn
    simp [one] at hp
  | succ n =>
    rw [Finset.sum_range_succ, monic.coeff_natDegree, map_one, one_mul, hn] at hp
    refine ⟨-∑ i ∈ Finset.range (n + 1), p.coeff i * s ^ (n - i), ?_⟩
    have e : x = x ^ (n + 1) * x⁻¹ ^ n := by
      rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ x0, one_pow, mul_one]
    rw [e, eq_neg_of_add_eq_zero_right hp, neg_mul, Finset.sum_mul, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
    rw [map_mul, map_pow, hs, mul_assoc]
    congr 1
    conv_rhs => rw [← Nat.add_sub_cancel' hi', pow_add, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ x0, one_pow, one_mul]

variable (R K) in
/-- `ring.valuations.valuation-ring.proof`. The three conditions are equivalent, and they imply
that `R` has exactly one maximal ideal, is integrally closed, and that its finitely generated
ideals are generated by one element. -/
theorem valuationRing :
    List.TFAE [OfValuation R K, ElementOrInverse R K, IdealsTotal R] ∧
    (IdealsTotal R → (∃! M : Ideal R, M.IsMaximal) ∧ IsIntegrallyClosed R ∧
      ∀ I : Ideal R, I.FG → ∃ a, I = Ideal.span {a}) := by
  constructor
  · tfae_have 1 → 3 := fun ⟨_, _, _, _, _, h⟩ => idealsTotal_of_valuation h
    tfae_have 3 → 2 := elementOrInverse
    tfae_have 2 → 1 := ofValuation
    tfae_finish
  · intro h
    have b : ElementOrInverse R K := elementOrInverse h
    obtain ⟨Γ, _, _, _, v, hv⟩ := ofValuation b
    exact ⟨oneMaximal h, (isIntegrallyClosed_iff K).mpr fun {x} hx => integral_mem b x hx,
      oneGenerator hv⟩

end Arche.Lessons.Valuations.ValuationRing
