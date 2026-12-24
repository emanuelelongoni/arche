import Arche.Lessons.EllipticCurves.Pairs
import Arche.Lessons.EllipticCurves.Count
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-! The curves `y² = x³ - n²x` for `n = 1, 5, 34` have the ranks `0, 1, 2`. -/
namespace Arche.Lessons.EllipticCurves.ThreeRanks
open WeierstrassCurve Affine Shared Pairs IsDedekindDomain IsLocalRing

section torsion

/-- The prime `3` of `ℤ`. -/
def three : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {3}
  isPrime := (Ideal.span_singleton_prime (by decide)).mpr Int.prime_three
  ne_bot := by simp

lemma mem_three {z : ℤ} : z ∈ three.asIdeal ↔ (3:ℤ) ∣ z := Ideal.mem_span_singleton

/-- The rational numbers without `3` in the denominator, and their residue field. -/
noncomputable abbrev O := (three.valuation ℚ).valuationSubring
abbrev k := ResidueField O


lemma residue_natCast (n : ℕ) : (n : k) = 0 ↔ (3:ℤ) ∣ n :=
  (HeightOneSpectrum.natCast_residueField_valuationSubring_eq_zero_iff three n).trans mem_three

instance : CharP k 3 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr ((residue_natCast 3).mpr (dvd_refl _))

/-- The residue field is `ℤ/3ℤ`: a denominator prime to `3` is `1` or `-1` modulo `3`. -/
noncomputable def field : ZMod 3 ≃+* k :=
  RingEquiv.ofBijective (ZMod.castHom (dvd_refl 3) k) ⟨RingHom.injective _, by
    intro z
    obtain ⟨⟨q,hq⟩,rfl⟩ := residue_surjective z
    have den : ¬ (3:ℤ) ∣ (q.den:ℤ) := by
      intro h
      have num : ¬ (3:ℤ) ∣ q.num := fun h' => by
        have := Nat.dvd_gcd (Int.natCast_dvd.mp h' : 3 ∣ _) (Int.natCast_dvd_natCast.mp h)
        rw [q.reduced] at this
        omega
      have a : three.valuation ℚ (algebraMap ℤ ℚ q.den) < 1 :=
        (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mpr (mem_three.mpr h)
      have b : ¬ three.valuation ℚ (algebraMap ℤ ℚ q.num) < 1 := fun c =>
        num (mem_three.mp ((HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mp c))
      apply b
      have e : algebraMap ℤ ℚ q.num = q * algebraMap ℤ ℚ q.den := by
        simp [Rat.mul_den_eq_num]
      rw [e, map_mul]
      exact lt_of_le_of_lt (mul_le_mul_left hq _) (by rwa [one_mul])
    have e : (residue O ⟨q,hq⟩) * (q.den : k) = (q.num : k) := by
      rw [← map_natCast (residue O), ← map_intCast (residue O), ← map_mul]
      congr 1
      exact Subtype.ext (Rat.mul_den_eq_num q)
    have d0 : (q.den : k) ≠ 0 := fun h => den ((residue_natCast _).mp h)
    refine ⟨(q.num : ZMod 3) * (q.den : ZMod 3)⁻¹, ?_⟩
    rw [map_mul, map_inv₀, map_intCast, map_natCast, ← e, mul_assoc, mul_inv_cancel₀ d0, mul_one]⟩

/-- The reduced curve has four points, by the count of `nt.elliptic.count` for `p = 3`. -/
lemma reduced_count {n : ℤ} (hn : ¬ (3:ℤ) ∣ n) (V : WeierstrassCurve k)
    (hV : V = ⟨0,0,0,-(n:k)^2,0⟩) [V.IsElliptic] : Nat.card V.toAffine.Point = 4 := by
  have n0 : (n : ZMod 3) ≠ 0 := fun h => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp h)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have c := (Count.count (p := 3) rfl ((n : ZMod 3)^2) (pow_ne_zero 2 n0)).2
  rw [show (4:ℕ) = 3+1 from rfl, ← c, ← Nat.card_eq_fintype_card]
  have eq (x y : ZMod 3) : V.toAffine.Nonsingular (field x) (field y) ↔
      y^2 = x^3-(n:ZMod 3)^2*x := by
    rw [← equation_iff_nonsingular, equation_iff, hV, ← field.injective.eq_iff]
    simp only [map_pow, map_sub, map_mul, map_intCast]
    constructor <;> intro h <;> linear_combination h
  let F : Option (Count.Points ((n : ZMod 3)^2)) → V.toAffine.Point
    | none => 0
    | some ⟨x,y,h⟩ => .some (field x) (field y) ((eq x y).mpr h)
  refine (Nat.card_congr (Equiv.ofBijective F ⟨?_,?_⟩)).symm
  · rintro (_|⟨x,y,h⟩) (_|⟨x',y',h'⟩) e
    · rfl
    · exact absurd e.symm (Point.some_ne_zero _)
    · exact absurd e (Point.some_ne_zero _)
    · obtain ⟨a,b⟩ := Point.some.inj e
      obtain rfl := field.injective a
      obtain rfl := field.injective b
      rfl
  · intro P
    cases P with
    | zero => exact ⟨none,rfl⟩
    | some x y h =>
      obtain ⟨x,rfl⟩ := field.surjective x
      obtain ⟨y,rfl⟩ := field.surjective y
      exact ⟨some ⟨x,y,(eq x y).mp h⟩,rfl⟩

/-- nt.elliptic.torsion (b) for `p = 3`: the number of points of finite order divides `4`. -/
lemma torsion_dvd {n : ℤ} (hn : ¬ (3:ℤ) ∣ n) :
    Nat.card (AddCommGroup.torsion (curve n).Point) ∣ 4 := by
  classical
  let C : WeierstrassCurve O := ⟨0,0,0,-(n:O)^2,0⟩
  have base : C.baseChange ℚ = curve n := by
    simp [C, curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have int : IsIntegral O (curve n) := ⟨C,base.symm⟩
  have model : integralModel O (curve n) = C := integralModel_eq_of_baseChange_eq base
  have red : C.map (residue O) = ⟨0,0,0,-(n:k)^2,0⟩ := by
    simp [C, WeierstrassCurve.map]
  have nk : (n:k) ≠ 0 := fun h => hn ((CharP.intCast_eq_zero_iff k 3 n).mp h)
  have ell : C.IsElliptic := by
    refine ⟨(residue_ne_zero_iff_isUnit _).mp ?_⟩
    rw [← map_Δ, red]
    -- the discriminant is `64n⁶`, and `3` does not divide it
    have : (⟨0,0,0,-(n:k)^2,0⟩ : WeierstrassCurve k).Δ = (n:k)^6 := by
      have three0 : (3:k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
      simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
      linear_combination 21*(n:k)^6*three0
    rw [this]
    exact pow_ne_zero 6 nk
  have : (integralModel O (curve n)).IsElliptic := model ▸ ell
  have d := Point.card_torsion_dvd_card_reduction three (W := curve n) (by
    intro p hp h
    rw [three, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    -- `3^(p-1)` does not divide the prime `p`
    have h' : 3^(p-1) ∣ p := by exact_mod_cast h
    have l := Nat.le_of_dvd hp.pos h'
    have := hp.two_le
    have : p-1 < 3^(p-1) := Nat.lt_pow_self (by norm_num)
    have e : p = 3^(p-1) := by omega
    have two : 2 ≤ p-1 ∨ p = 2 := by omega
    rcases two with t|rfl
    · exact Nat.Prime.not_prime_pow t (e ▸ hp)
    · norm_num at h')
  rwa [reduced_count hn _ (by rw [model, red])] at d

/-- The four points `O`, `(0,0)`, `(n,0)`, `(-n,0)`. -/
def fourPoints {n : ℤ} (hn : n ≠ 0) : Set (curve n).Point :=
  {0, .some 0 0 (on hn (by ring)), .some n 0 (on hn (by ring)), .some (-n) 0 (on hn (by ring))}

/-- The points of finite order. -/
lemma torsion_eq {n : ℤ} (hn : n ≠ 0) (h3 : ¬ (3:ℤ) ∣ n) :
    {P : (curve n).Point | IsOfFinAddOrder P} = fourPoints hn := by
  have nq : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have sq2 : (n:ℚ) ≠ -n := fun h => nq (by linarith)
  have card : (fourPoints hn).ncard = 4 := by
    unfold fourPoints
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair] <;>
      simp [nq, nq.symm, sq2]
  have fin : {P : (curve n).Point | IsOfFinAddOrder P}.Finite := by
    have := (Rank.ofRoots (curve_eq n) (split hn)).1
    exact Set.toFinite ((AddCommGroup.torsion (curve n).Point : AddSubgroup _) : Set (curve n).Point)
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ fin).symm
  · have two {x : ℚ} (H : (curve n).Nonsingular x 0) : IsOfFinAddOrder (Point.some x 0 H) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,two_pos,by
        rw [two_nsmul]
        exact Point.add_self_of_Y_eq (by simp [negY, curve])⟩
    rintro _ (rfl|rfl|rfl|rfl)
    · exact IsOfFinAddOrder.zero
    all_goals exact two _
  · rw [card]
    exact Nat.le_of_dvd (by norm_num) (torsion_dvd h3)
end torsion

/-- What the example says for all three curves: the points of finite order, their pairs, and the
restrictions on the pairs `(b₁,b₃)` of all points. -/
def Common {n : ℤ} (hn : n ≠ 0) : Prop :=
  {P : (curve n).Point | IsOfFinAddOrder P} = fourPoints hn ∧
  (Ph hn 0 = pr (1,1) ∧ Ph hn (.some 0 0 (on hn (by ring))) = pr (-1,n) ∧
    Ph hn (.some n 0 (on hn (by ring))) = pr (n,2*n) ∧
    Ph hn (.some (-n) 0 (on hn (by ring))) = pr (-n,2)) ∧
  ∀ P, ∃ p : ℤ × ℤ, p.1 ∣ n ∧ (∀ q : ℕ, q.Prime → (q:ℤ) ∣ p.2 → (q:ℤ) ∣ 2*n) ∧ 0 < p.2 ∧
    Ph hn P = pr p

lemma common {n : ℤ} (hn : 0 < n) (h3 : ¬ (3:ℤ) ∣ n) : Common hn.ne' := by
  refine ⟨torsion_eq hn.ne' h3,axisPairs hn.ne',fun P => ?_⟩
  obtain ⟨p,h1,h2,h0,-,h⟩ := bound hn (N := 2*n) (fun _ _ k => k) P
  exact ⟨p,h1,fun q _ k => k.trans h2,h0,h⟩

/-- A point with the pair `(1,2)` has `y ≠ 0`, if none of the pairs with `y = 0` is `(1,2)`. -/
lemma oneTwo {n : ℤ} (hn : n ≠ 0)
    (off : ∀ q ∈ ({(1,1),(-1,n),(n,2*n),(-n,2)} : Finset (ℤ × ℤ)), Nz q ∧ ¬ Same q (1,2))
    (P : (curve n).Point) (h : Ph hn P = pr (1,2)) :
    ∃ m d u v t : ℤ, IsCoprime m d ∧ m = u^2 ∧ m-n*d^2 = 2*v^2 ∧ m+n*d^2 = 2*t^2 := by
  have clash {q : ℤ × ℤ} (hq : q ∈ ({(1,1),(-1,n),(n,2*n),(-n,2)} : Finset (ℤ × ℤ)))
      (k : Ph hn P = pr q) : False :=
    (off q hq).2 ((pr_eq (off q hq).1 (by decide)).mp (k.symm.trans h))
  cases P with
  | zero => exact (clash (q := (1,1)) (by simp) (axisPairs hn).1).elim
  | some x y H =>
  by_cases y0 : y = 0
  · subst y0
    rcases axis_only hn H with k|k|k <;> exact (clash (by simp) k).elim
  obtain ⟨m,d,u,v,t,cop,h1,h2,h3⟩ := equations (curve_eq n) (split hn) H y0 squarefree_one
    (b₂ := 2) Int.prime_two.squarefree Int.prime_two.squarefree ⟨2, by norm_num⟩ h
  exact ⟨m,d,u,v,t,cop,by linarith,h2,by linarith⟩

lemma n1 : (1:ℤ) ≠ 0 := by decide
lemma n5 : (5:ℤ) ≠ 0 := by decide
lemma n34 : (34:ℤ) ≠ 0 := by decide

/-- `n = 5`: the pair `(1,2)` is impossible, since `2` is not a square modulo `5`. -/
lemma five_not (P : (curve 5).Point) : Ph n5 P ≠ pr (1,2) := by
  intro h
  obtain ⟨m,d,u,v,t,cop,h1,-,h3⟩ := oneTwo n5 (by decide +kernel) P h
  have five : ∀ u t : ZMod 5, u^2 = 2*t^2 → u = 0 ∧ t = 0 := by decide
  have p5 : Prime (5:ℤ) := by norm_num
  have e := congrArg (Int.cast : ℤ → ZMod 5) (show u^2+5*d^2 = 2*t^2 by rw [← h3, h1])
  push_cast at e
  rw [show (5:ZMod 5) = 0 by decide, zero_mul, add_zero] at e
  obtain ⟨u',rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mp (five _ _ e).1
  obtain ⟨t',rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t 5).mp (five _ _ e).2
  have hd : (5:ℤ) ∣ d := by
    refine p5.dvd_of_dvd_pow (n := 2) ⟨2*t'^2-u'^2, ?_⟩
    rw [h1] at h3; push_cast at h3; linarith
  exact p5.not_isUnit (cop.isUnit_of_dvd' ⟨5*u'^2, by rw [h1]; push_cast; ring⟩ hd)

lemma odd_sq {z : ℤ} (hz : Odd z) : z^2 % 8 = 1 := by
  obtain ⟨k,rfl⟩ := hz
  obtain ⟨j,hj⟩ := Int.even_mul_succ_self k
  have : (2*k+1)^2 = 8*j+1 := by linear_combination 4*hj
  omega

/-- `n = 34`: the pair `(1,2)` is impossible, since `3` is not a square modulo `8`. -/
lemma thirtyFour_not (P : (curve 34).Point) : Ph n34 P ≠ pr (1,2) := by
  intro h
  obtain ⟨m,d,u,v,t,cop,h1,h2,h3⟩ := oneTwo n34 (by decide +kernel) P h
  have hu : Even u := by
    have : Even (u^2) := ⟨v^2+17*d^2, by rw [← h1]; linarith⟩
    exact (Int.even_pow.mp this).1
  obtain ⟨w,rfl⟩ := hu
  have hd : Odd d := by
    by_contra e
    have e := (Int.not_odd_iff_even.mp e).two_dvd
    exact Int.prime_two.not_isUnit (cop.isUnit_of_dvd' ⟨2*w^2, by rw [h1]; ring⟩ e)
  -- after division by `2`
  have a : 2*w^2-17*d^2 = v^2 := by rw [h1] at h2; linarith
  have b : 2*w^2+17*d^2 = t^2 := by rw [h1] at h3; linarith
  have hd8 := odd_sq hd
  have hv : Odd v := by
    have : Odd (v^2) := by rw [Int.odd_iff]; omega
    exact (Int.odd_pow.mp this).resolve_right (by decide)
  have hv8 := odd_sq hv
  have hw : Odd w := by
    by_contra e
    obtain ⟨c,rfl⟩ := Int.not_odd_iff_even.mp e
    have : (c+c)^2 = 4*c^2 := by ring
    omega
  have hw8 := odd_sq hw
  have t8 : t^2 % 8 = 3 := by omega
  rcases Int.even_or_odd t with ⟨c,rfl⟩|ht
  · have : (c+c)^2 = 4*c^2 := by ring
    omega
  · have := odd_sq ht
    omega

/-- Divisors as members of an explicit list. -/
lemma listed {a N : ℤ} (hN : 0 < N) (S : Finset ℤ) (h : a ∣ N)
    (all : ∀ b ∈ Finset.Icc (-N) N, b ∣ N → b ∈ S) : a ∈ S :=
  all a (Finset.mem_Icc.mpr (abs_le.mp (Int.le_of_dvd hN ((abs_dvd a N).mpr h)))) h

lemma positive {a N : ℤ} (hN : 0 < N) (S : Finset ℤ) (h : a ∣ N) (pos : 0 < a)
    (all : ∀ b ∈ Finset.Icc 1 N, b ∣ N → b ∈ S) : a ∈ S :=
  all a (Finset.mem_Icc.mpr ⟨pos,Int.le_of_dvd hN h⟩) h

/-- The curve `y² = x³ - n²x` has the rank `r`, and the group `B` of all pairs and `E/2E` have
`4·2^r` elements. -/
def HasRank {n : ℤ} (hn : n ≠ 0) (r : ℕ) : Prop :=
  Nonempty ((curve n).Point ≃+ AddCommGroup.torsion (curve n).Point × (Fin r → ℤ)) ∧
  Nat.card (Ph hn).range = 4*2^r ∧
  Nat.card ((curve n).Point ⧸ Rank.Dbl (curve n).Point) = 4*2^r

/-- Rank `0` for `n = 1`, and all rational points. -/
theorem one : HasRank n1 0 ∧ fourPoints n1 = Set.univ := by
  obtain ⟨h0,h1,h2,h3⟩ := axisPairs n1
  have up : Nat.card (Ph n1).range ≤ 4 := by
    refine (range_le _ _ ({1,-1} ×ˢ {1,2}) fun P => ?_).trans (by decide)
    obtain ⟨⟨b,c⟩,hb,hc,c0,-,h⟩ := bound (n := 1) (N := 2) (by decide) (fun _ _ k => k) P
    exact ⟨(b,c),Finset.mk_mem_product (listed (by decide) _ hb (by decide))
      (positive (by decide) _ hc c0 (by decide)),h⟩
  obtain ⟨b,c,⟨i⟩,-⟩ := conclude (curve_eq 1) (split n1) 0 (lt_of_le_of_lt up (by norm_num)) ⊤
    {(1,1),(-1,1),(1,2),(-1,2)} (by decide) (by decide +kernel) (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact ⟨_,trivial,h0⟩
      · exact ⟨_,trivial,h1⟩
      · exact ⟨_,trivial,h2⟩
      · exact ⟨_,trivial,h3⟩) (by decide)
  refine ⟨⟨⟨i⟩,b,c⟩,?_⟩
  -- the group is its torsion group, which has the four points
  rw [← torsion_eq n1 (by decide), Set.eq_univ_iff_forall]
  intro P
  obtain ⟨m,m0,hm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (i P).1.2
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,m0,i.injective ?_⟩
  rw [map_nsmul, map_zero]
  exact Prod.ext (Subtype.ext hm) (Subsingleton.elim _ _)

/-- Rank `1` for `n = 5`; `(-4,6)` and the points of finite order generate a subgroup of odd
index. -/
theorem five : HasRank n5 1 ∧
    let H := AddSubgroup.closure (insert (.some (-4) 6 (on n5 (by norm_num))) (fourPoints n5))
    H.index ≠ 0 ∧ Odd H.index := by
  obtain ⟨h0,h1,h2,h3⟩ := axisPairs n5
  have up : Nat.card (Ph n5).range ≤ 15 := by
    refine (range_le _ _ ((({1,-1,5,-5} ×ˢ {1,2,5,10}) : Finset (ℤ × ℤ)).erase (1,2)) fun P => ?_).trans (by decide)
    obtain ⟨⟨b,c⟩,hb,hc,c0,-,h⟩ := bound (n := 5) (N := 10) (by decide) (fun _ _ k => k) P
    refine ⟨(b,c),Finset.mem_erase.mpr ⟨?_,Finset.mk_mem_product
      (listed (by decide) _ hb (by decide)) (positive (by decide) _ hc c0 (by decide))⟩,h⟩
    rintro e; rw [e] at h; exact five_not P h
  have hP : Ph n5 (.some (-4) 6 (on n5 (by norm_num))) = pr (-1,1) :=
    pair_of n5 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
      ⟨2, by norm_num⟩ ⟨1, by norm_num⟩
  -- five different pairs, so more than four
  obtain ⟨b,c,i,ind⟩ := conclude (curve_eq 5) (split n5) 1 (lt_of_le_of_lt up (by norm_num))
    (AddSubgroup.closure (insert (.some (-4) 6 (on n5 (by norm_num))) (fourPoints n5)))
    {(1,1),(-1,5),(5,2*5),(-5,2),(-1,1)} (by decide) (by decide +kernel) (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl
      · exact ⟨_,AddSubgroup.subset_closure (by simp [fourPoints]),h0⟩
      · exact ⟨_,AddSubgroup.subset_closure (.inr (.inr (.inl rfl))),h1⟩
      · exact ⟨_,AddSubgroup.subset_closure (.inr (.inr (.inr (.inl rfl)))),h2⟩
      · exact ⟨_,AddSubgroup.subset_closure (.inr (.inr (.inr (.inr rfl)))),h3⟩
      · exact ⟨_,AddSubgroup.subset_closure (.inl rfl),hP⟩) (by decide)
  exact ⟨⟨i,b,c⟩,ind⟩

/-- The sixteen pairs of the four cosets for `n = 34`. -/
def sixteen : Finset (ℤ × ℤ) := {(1,1),(-1,34),(34,17),(-34,2),(-1,2),(1,17),(-34,34),(34,1),
  (-2,2),(2,17),(-17,34),(17,1),(2,1),(-2,34),(17,17),(-17,2)}

/-- Rank `2` for `n = 34`; `(-16,120)`, `(-2,48)` and the points of finite order generate a
subgroup of odd index. -/
theorem thirtyFour : HasRank n34 2 ∧
    let H := AddSubgroup.closure (insert (.some (-16) 120 (on n34 (by norm_num)))
      (insert (.some (-2) 48 (on n34 (by norm_num))) (fourPoints n34)))
    H.index ≠ 0 ∧ Odd H.index := by
  obtain ⟨h0,h1,h2,h3⟩ := axisPairs n34
  have up : Nat.card (Ph n34).range ≤ 31 := by
    refine (range_le _ _ ((({1,-1,2,-2,17,-17,34,-34} ×ˢ {1,2,17,34}) : Finset (ℤ × ℤ)).erase (1,2))
      fun P => ?_).trans (by decide)
    obtain ⟨⟨b,c⟩,hb,hc,c0,-,h⟩ := bound (n := 34) (N := 34) (by decide) (fun p hp k =>
      (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2) (k.trans (by decide))) P
    refine ⟨(b,c),Finset.mem_erase.mpr ⟨?_,Finset.mk_mem_product
      (listed (by decide) _ hb (by decide +kernel))
      (positive (by decide) _ hc c0 (by decide +kernel))⟩,h⟩
    rintro e; rw [e] at h; exact thirtyFour_not P h
  let P : (curve 34).Point := .some (-16) 120 (on n34 (by norm_num))
  let Q : (curve 34).Point := .some (-2) 48 (on n34 (by norm_num))
  let H := AddSubgroup.closure (insert P (insert Q (fourPoints n34)))
  have mP : P ∈ H := AddSubgroup.subset_closure (.inl rfl)
  have mQ : Q ∈ H := AddSubgroup.subset_closure (.inr (.inl rfl))
  have hP : Ph n34 P = pr (-1,2) :=
    pair_of n34 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
      ⟨4, by norm_num⟩ ⟨6, by norm_num⟩
  have hQ : Ph n34 Q = pr (-2,2) :=
    pair_of n34 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
      ⟨2, by norm_num⟩ ⟨8, by norm_num⟩
  have tor : ∀ p ∈ ({(1,1),(-1,34),(34,2*34),(-34,2)} : Finset (ℤ × ℤ)),
      ∃ X ∈ H, Ph n34 X = pr p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact ⟨_,H.zero_mem,h0⟩
    · exact ⟨_,AddSubgroup.subset_closure (.inr (.inr (.inr (.inl rfl)))),h1⟩
    · exact ⟨_,AddSubgroup.subset_closure (.inr (.inr (.inr (.inr (.inl rfl))))),h2⟩
    · exact ⟨_,AddSubgroup.subset_closure (.inr (.inr (.inr (.inr (.inr rfl))))),h3⟩
  have rep : ∀ p ∈ ({(1,1),(-1,2),(-2,2),(2,1)} : Finset (ℤ × ℤ)),
      ∃ X ∈ H, Ph n34 X = pr p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact ⟨_,H.zero_mem,h0⟩
    · exact ⟨P,mP,hP⟩
    · exact ⟨Q,mQ,hQ⟩
    · refine ⟨P+Q,H.add_mem mP mQ,?_⟩
      rw [map_add, hP, hQ, pr_add (by decide) (by decide)]
      exact (pr_eq (by decide) (by decide)).mpr (by decide +kernel)
  obtain ⟨b,c,i,ind⟩ := conclude (curve_eq 34) (split n34) 2 (lt_of_le_of_lt up (by norm_num)) H
    sixteen (by decide) (by decide +kernel) (by
      intro p hp
      have cosets : ∀ p ∈ sixteen, ∃ t ∈ ({(1,1),(-1,34),(34,2*34),(-34,2)} : Finset (ℤ × ℤ)),
          ∃ r ∈ ({(1,1),(-1,2),(-2,2),(2,1)} : Finset (ℤ × ℤ)),
            Nz t ∧ Nz r ∧ Nz (t*r) ∧ Nz p ∧ Same (t*r) p := by decide +kernel
      obtain ⟨t,ht,r,hr,nt,nr,ntr,np,k⟩ := cosets p hp
      obtain ⟨X,mX,hX⟩ := tor t ht
      obtain ⟨Y,mY,hY⟩ := rep r hr
      exact ⟨X+Y,H.add_mem mX mY,by
        rw [map_add, hX, hY, pr_add nt nr, (pr_eq ntr np).mpr k]⟩) (by decide)
  exact ⟨⟨i,b,c⟩,ind⟩

/-- nt.elliptic.eg-three-ranks. The common part for `n = 1, 5, 34`; rank `0` and exactly four
rational points for `n = 1`; rank `1` for `n = 5` and rank `2` for `n = 34`, where the pair
`(1,2)` does not occur and the points named generate a subgroup of odd index. -/
theorem threeRanks :
    (Common n1 ∧ Common n5 ∧ Common n34) ∧
    (HasRank n1 0 ∧ fourPoints n1 = Set.univ) ∧
    (HasRank n5 1 ∧ (∀ P, Ph n5 P ≠ pr (1,2)) ∧
      let H := AddSubgroup.closure (insert (.some (-4) 6 (on n5 (by norm_num))) (fourPoints n5))
      H.index ≠ 0 ∧ Odd H.index) ∧
    (HasRank n34 2 ∧ (∀ P, Ph n34 P ≠ pr (1,2)) ∧
      let H := AddSubgroup.closure (insert (.some (-16) 120 (on n34 (by norm_num)))
        (insert (.some (-2) 48 (on n34 (by norm_num))) (fourPoints n34)))
      H.index ≠ 0 ∧ Odd H.index) :=
  ⟨⟨common (by decide) (by decide),common (by decide) (by decide),common (by decide) (by decide)⟩,
    one,⟨five.1,five_not,five.2⟩,⟨thirtyFour.1,thirtyFour_not,thirtyFour.2⟩⟩

end Arche.Lessons.EllipticCurves.ThreeRanks
