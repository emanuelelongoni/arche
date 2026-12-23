import Mathlib

namespace Arche.Lessons.Transcendence.LindemannWeierstrass
open Finset Polynomial
noncomputable section
open scoped Classical

variable {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
variable {ι : Type} [Fintype ι]

section Formal
open AddMonoidAlgebra
private def substitute (φ : K →+* ℂ) : AddMonoidAlgebra K K →+* ℂ :=
  liftNCRingHom φ (G := K)
    { toFun := fun x => Complex.exp (φ x.toAdd)
      map_one' := by simp
      map_mul' := by intros; simp [Complex.exp_add] }
    (fun _ _ => Commute.all _ _)

omit [FiniteDimensional ℚ K] [IsGalois ℚ K] in
private lemma atSingle (φ : K →+* ℂ) (a b : K) :
    substitute φ (single a b) = φ b * Complex.exp (φ a) := by
  rw [substitute, liftNCRingHom_single]; rfl

-- A product has a surviving term: take the two lexicographically largest exponents.
omit [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K] in
private lemma leading (φ : K →+* ℂ) : UniqueSums K := by
  let key (x : K) : ℝ ×ₗ ℝ := toLex ((φ x).re, (φ x).im)
  have inj : Function.Injective key := by
    intro x y e
    have h := congrArg ofLex e
    exact φ.injective (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have add (x y : K) : key (x+y) = key x + key y := by
    unfold key
    rw [map_add,Complex.add_re,Complex.add_im]
    rfl
  constructor
  intro A B hA hB
  obtain ⟨x,hx,hX⟩ := exists_max_image A key hA
  obtain ⟨y,hy,hY⟩ := exists_max_image B key hB
  refine ⟨x,hx,y,hy,?_⟩
  intro u v hu hv eq
  have he : key u + key v = key x + key y := by rw [← add,← add,eq]
  have e : u = x := inj ((hX u hu).eq_or_lt.resolve_right fun h =>
    (add_lt_add_of_lt_of_le h (hY v hv)).ne he)
  exact ⟨e,add_left_cancel (e ▸ eq : x+v = x+y)⟩

omit [IsGalois ℚ K] in
private lemma symmetrize (φ : K →+* ℂ) (a b : ι → K) (ha : Function.Injective a)
    (hb : ∃ i, b i ≠ 0) (he : ∑ i, φ (b i) * Complex.exp (φ (a i)) = 0) :
    ∃ f : AddMonoidAlgebra K K, f ≠ 0 ∧ substitute φ f = 0 ∧
      (∀ σ : Gal(K/ℚ), ∀ x, σ (f.coeff x) = f.coeff x) ∧
      ∀ σ : Gal(K/ℚ), ∀ x, f.coeff (σ x) = f.coeff x := by
  let : UniqueSums K := leading φ
  let F (σ : Gal(K/ℚ)) : AddMonoidAlgebra K K := ∑ i, single (a i) (σ (b i))
  have hn (σ) : F σ ≠ 0 := by
    obtain ⟨i,hi⟩ := hb
    intro hz
    have e := congrArg (fun g : AddMonoidAlgebra K K => g.coeff (a i)) hz
    simp [F,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,coeff_single,Finsupp.single_apply,
      ha.eq_iff] at e
    exact hi e
  let H := ∏ σ, F σ
  have hnH : H ≠ 0 := prod_ne_zero_iff.mpr fun σ _ => hn σ
  have hzH : substitute φ H = 0 := by
    rw [show H = _ from rfl, map_prod]
    apply prod_eq_zero (mem_univ (1 : Gal(K/ℚ)))
    simpa [F,atSingle] using he
  have rat (τ : Gal(K/ℚ)) : mapRingHom K τ.toRingHom H = H := by
    unfold H
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
    simp [F, mapRingHom_single]
  let T (σ : Gal(K/ℚ)) := mapDomainRingEquiv K σ.toAddEquiv
  let f := ∏ σ, T σ H
  refine ⟨f, prod_ne_zero_iff.mpr (fun σ _ => (map_ne_zero_iff _ (T σ).injective).mpr hnH),
    ?_, ?_, ?_⟩
  · unfold f
    rw [map_prod]
    apply prod_eq_zero (mem_univ (1 : Gal(K/ℚ)))
    have e : T 1 H = H := by ext; simp [T,coeff_mapDomainRingEquiv]; rfl
    rw [e,hzH]
  · intro τ x
    have e : mapRingHom K τ.toRingHom f = f := by
      unfold f
      rw [map_prod]
      refine prod_congr rfl fun σ _ => ?_
      ext y
      simp only [T, coeff_mapRingHom, coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
      exact congrArg (fun z : AddMonoidAlgebra K K => z.coeff (σ.symm y)) (rat τ)
    exact congrArg (fun z : AddMonoidAlgebra K K => z.coeff x) e
  · intro τ x
    have e : T τ f = f := by
      unfold f
      rw [map_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
      ext y
      simp [T,coeff_mapDomainRingEquiv]; rfl
    conv => lhs; rw [← e]
    simp [T,coeff_mapDomainRingEquiv]
end Formal

private lemma fixedInt {x : K} (hi : IsIntegral ℤ x) (h : ∀ σ : Gal(K/ℚ), σ x = x) :
    ∃ z : ℤ, (z : K) = x := by
  obtain ⟨r,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed x).mpr h
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral ℤ r from isIntegral_algebraMap_iff.mp hi)
  exact ⟨z, by rw [← hz]; simp⟩

private lemma clear (φ : K →+* ℂ) (a b : ι → K) (ha : Function.Injective a)
    (hb : ∃ i, b i ≠ 0) (he : ∑ i, φ (b i) * Complex.exp (φ (a i)) = 0) :
    ∃ (s : Finset K) (c : K → ℤ), s.Nonempty ∧ (∀ x ∈ s, c x ≠ 0) ∧
      (∀ σ : Gal(K/ℚ), ∀ x, σ x ∈ s ↔ x ∈ s) ∧
      (∀ σ : Gal(K/ℚ), ∀ x ∈ s, c (σ x) = c x) ∧
      ∑ x ∈ s, (c x : ℂ) * Complex.exp (φ x) = 0 := by
  obtain ⟨f,hn,hz,hr,hs⟩ := symmetrize φ a b ha hb he
  let s := f.coeff.support
  let : Algebra.IsAlgebraic ℤ K :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ x)⟩
  obtain ⟨d,hd,hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (s.image f.coeff)
  have hc (x : K) : ∃ z : ℤ, (z : K) = d * f.coeff x := by
    by_cases hx : x ∈ s
    · apply fixedInt
      · simpa [zsmul_eq_mul] using hi _ (mem_image_of_mem f.coeff hx)
      · intro σ; simp [hr σ]
    · exact ⟨0, by simp [Finsupp.notMem_support_iff.mp hx]⟩
  choose c hc using hc
  refine ⟨s,c,Finsupp.support_nonempty_iff.mpr (fun h => hn (AddMonoidAlgebra.ext h)),
    ?_, ?_, ?_, ?_⟩
  · intro x hx eq
    exact mul_ne_zero (show (d : K) ≠ 0 by exact_mod_cast hd) (Finsupp.mem_support_iff.mp hx)
      ((hc x).symm.trans (by simp [eq]))
  · intro σ x; simp [s,hs σ]
  · intro σ x _
    apply Int.cast_injective (α := K)
    rw [hc,hc,hs]
  · have eq := congrArg (substitute φ) (AddMonoidAlgebra.sum_coeff_single f)
    rw [Finsupp.sum, map_sum, hz] at eq
    simp only [atSingle] at eq
    rw [← mul_zero (d : ℂ), ← eq, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have e := congrArg φ (hc x)
    simp only [map_intCast,map_mul] at e
    rw [e,mul_assoc]

omit [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K] in
private lemma translate (u : K[X]) (k : K) :
    (sumIDeriv (taylor k u)).eval 0 = (sumIDeriv u).eval k := by
  have hc : Function.Commute (taylor k) (derivative (R := K)) := taylor_derivative k
  have ht : sumIDeriv (taylor k u) = taylor k (sumIDeriv u) := by
    rw [sumIDeriv_apply, sumIDeriv_apply, natDegree_taylor, map_sum]
    exact sum_congr rfl fun j _ => (hc.iterate_right j u).symm
  rw [ht, taylor_eval, zero_add]

private def poly (s : Finset K) (l : ℤ) (i : K) (p : ℕ) :=
  C (l : K) * (C (l : K) * (X-C i))^(p-1) *
    (∏ j ∈ s.erase i, C (l : K) * (X-C j))^p

private def D (s : Finset K) (l : ℤ) (i : K) :=
  (l : K) * ∏ j ∈ s.erase i, ((l : K)*i - l*j)

private def F (s : Finset K) (l : ℤ) (i : K) (p : ℕ) (k : K) :=
  (sumIDeriv (poly s l i p)).eval k / ((p-1).factorial : K)

omit [FiniteDimensional ℚ K] [IsGalois ℚ K] in
private lemma residue {s : Finset K} {l : ℤ} (hl : ∀ j ∈ s, IsIntegral ℤ ((l : K)*j))
    {i k : K} (hi : i ∈ s) (hk : k ∈ s) {p : ℕ} (hp : 0 < p) :
    ∃ z : K, IsIntegral ℤ z ∧ F s l i p k = (if k = i then D s l i ^ p else 0) + p*z := by
  let R := integralClosure ℤ K
  let L : R := ⟨l,isIntegral_intCast _⟩
  let δ (j : K) : R := if h : j ∈ s then ⟨_,hl j h⟩ else 0
  let B (j : K) : R[X] := C L * X + C (δ k - δ j)
  let Q := C L * B i ^ (p-1) * (∏ j ∈ s.erase i, B j)^p
  have hm (j : K) (hj : j ∈ s) : (δ j : K) = (l : K)*j := by simp [δ,hj]
  have hB (j : K) (hj : j ∈ s) :
      (B j).map R.val.toRingHom = taylorAlgHom k (C (l : K) * (X-C j)) := by
    rw [map_mul, map_sub]
    simp [B,hm k hk,hm j hj,L]
    ring
  have hQ : Q.map R.val.toRingHom = taylor k (poly s l i p) := by
    change _ = taylorAlgHom k _
    unfold Q poly
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
      Polynomial.map_prod, hB i hi, prod_congr rfl (fun j hj => hB j (mem_of_mem_erase hj))]
    conv => rhs; rw [map_mul, map_mul, map_pow, map_pow, map_prod]
    simp [L]
  have factor : ∃ v : R[X], Q = (X-C 0)^(p-1)*v ∧
      (↑(v.eval 0) : K) = if k = i then D s l i ^ p else 0 := by
    by_cases h : k = i
    · subst k
      refine ⟨C L ^ p * (∏ j ∈ s.erase i, B j)^p, ?_, ?_⟩
      · have e : B i = C L * X := by simp [B]
        unfold Q
        rw [e,mul_pow,← mul_assoc,← pow_succ',Nat.sub_add_cancel hp]
        simp; ring
      · simp only [↓reduceIte]
        rw [D,mul_pow,eval_mul,eval_pow,eval_C,eval_pow,eval_prod]
        change R.val (L ^ p * (∏ j ∈ s.erase i, eval 0 (B j)) ^ p) = _
        rw [map_mul,map_pow,map_pow,map_prod]
        congr 2
        refine prod_congr rfl fun j hj => ?_
        simp [B,hm i hi,hm j (mem_of_mem_erase hj)]
    · have hd : X ^ p ∣ Q := by
        apply dvd_mul_of_dvd_right
        apply pow_dvd_pow_of_dvd
        apply dvd_trans _ (dvd_prod_of_mem B (mem_erase.mpr ⟨h,hk⟩))
        simp [B]
      obtain ⟨v,hv⟩ := hd
      exact ⟨X*v,by rw [hv,map_zero,sub_zero,← mul_assoc,← pow_succ,Nat.sub_add_cancel hp],
        by simp [h]⟩
  obtain ⟨v,hv,he⟩ := factor
  obtain ⟨q,_,hq⟩ := eval_sumIDeriv_of_pos Q hp
  refine ⟨↑(q.eval 0), (q.eval 0).property, ?_⟩
  rw [F,← translate,← hQ,sumIDeriv_map,eval_zero_map,hq _ hv]
  have hf : p.factorial = p * (p-1).factorial := by
    cases p with
    | zero => omega
    | succ p => exact Nat.factorial_succ p
  simp only [nsmul_eq_mul,hf,map_add,map_mul,map_natCast,Nat.cast_mul,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,Subalgebra.coe_val,he]
  rw [div_eq_iff (by exact_mod_cast (Nat.factorial_pos (p-1)).ne')]
  ring

private def J (s : Finset K) (b : K → ℤ) (l : ℤ) (p : ℕ) (i : K) :=
  -∑ k ∈ s, (b k : K) * F s l i p k

section Symmetry
variable {s : Finset K} {b : K → ℤ} {l : ℤ}
variable (hs : ∀ σ : Gal(K/ℚ), ∀ x, σ x ∈ s ↔ x ∈ s)
variable (hb : ∀ σ : Gal(K/ℚ), ∀ x ∈ s, b (σ x) = b x)
include hs hb

omit hb in
private lemma invariant (g : K → K) (hg : ∀ σ : Gal(K/ℚ), ∀ i ∈ s, σ (g i) = g (σ i))
    (hi : ∀ i ∈ s, IsIntegral ℤ (g i)) :
    ∃ z : ℤ, (z : K) = ∏ i ∈ s, g i := by
  apply fixedInt (IsIntegral.prod _ hi)
  intro σ
  rw [map_prod]
  exact prod_equiv σ.toEquiv (fun j => (hs σ j).symm) (hg σ)

omit [FiniteDimensional ℚ K] [IsGalois ℚ K] in
private lemma conjugate (p : ℕ) (σ : Gal(K/ℚ)) (i : K) :
    σ (J s b l p i) = J s b l p (σ i) := by
  have hm : (poly s l i p).map σ.toRingHom = poly s l (σ i) p := by
    unfold poly
    rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,
      Polynomial.map_prod, prod_equiv σ.toEquiv (t := s.erase (σ i))
        (g := fun j => C (l : K) * (X-C j))
        (fun j => by simp [hs,σ.injective.eq_iff]) (fun j _ => by simp)]
    simp
  rw [J,J,map_neg,map_sum]
  refine congrArg Neg.neg (sum_equiv σ.toEquiv (fun j => (hs σ j).symm) ?_)
  intro k hk
  change σ _ = (b (σ k) : K) * _
  rw [map_mul,map_intCast,hb σ k hk,F,F,map_div₀,map_natCast,← hm,sumIDeriv_map]
  exact congrArg (fun z : K => (b k : K) * (z / (p-1).factorial))
    (eval_map_apply σ.toRingHom k).symm

private lemma discriminant (hl : ∀ j ∈ s, IsIntegral ℤ ((l : K)*j))
    (hl0 : l ≠ 0) (hb0 : ∀ j ∈ s, b j ≠ 0) :
    ∃ A : ℤ, A ≠ 0 ∧ (A : K) = ∏ j ∈ s, (b j : K) * D s l j := by
  let g (j : K) := (b j : K) * D s l j
  have hi (j : K) (hj : j ∈ s) : IsIntegral ℤ (g j) :=
    (isIntegral_intCast _).mul ((isIntegral_intCast _).mul
      (IsIntegral.prod _ fun k hk => (hl j hj).sub (hl k (mem_of_mem_erase hk))))
  have hg (σ : Gal(K/ℚ)) (j : K) (hj : j ∈ s) : σ (g j) = g (σ j) := by
    unfold g D
    rw [map_mul,map_intCast,hb σ j hj,map_mul,map_intCast,map_prod]
    congr 2
    exact prod_equiv σ.toEquiv (fun k => by simp [hs,σ.injective.eq_iff]) (fun k _ => by simp)
  obtain ⟨A,hA⟩ := invariant hs g hg hi
  refine ⟨A,?_,hA⟩
  have hL : (l : K) ≠ 0 := by exact_mod_cast hl0
  have hne : (A : K) ≠ 0 := by
    rw [hA]
    refine prod_ne_zero_iff.mpr fun j hj => mul_ne_zero (by exact_mod_cast hb0 j hj)
      (mul_ne_zero hL (prod_ne_zero_iff.mpr fun k hk => ?_))
    exact sub_ne_zero.mpr (fun e => (mem_erase.mp hk).1 (mul_left_cancel₀ hL e).symm)
  exact_mod_cast hne
end Symmetry

private lemma nonzero {s : Finset K} {b : K → ℤ} {l : ℤ}
    (hl : ∀ j ∈ s, IsIntegral ℤ ((l : K)*j))
    {A : ℤ} (ha : A ≠ 0) (hA : (A : K) = ∏ j ∈ s, (b j : K) * D s l j)
    {p : ℕ} (hp : p.Prime) (hbig : A.natAbs < p) (i : K) (hi : i ∈ s) :
    IsIntegral ℤ (J s b l p i) ∧ J s b l p i ≠ 0 := by
  have hd (j : K) (hj : j ∈ s) : IsIntegral ℤ (D s l j) :=
    (isIntegral_intCast _).mul
      (IsIntegral.prod _ fun k hk => (hl j hj).sub (hl k (mem_of_mem_erase hk)))
  choose! z hz he using fun k hk => residue hl hi (show k ∈ s from hk) hp.pos
  let w := ∑ k ∈ s, (b k : K) * z k
  have hw : IsIntegral ℤ w := IsIntegral.sum _ fun k hk => (isIntegral_intCast _).mul (hz k hk)
  have eq : J s b l p i = -((b i : K) * D s l i ^ p + p*w) := by
    unfold J w
    rw [mul_sum]
    have e (k : K) (hk : k ∈ s) :
        (b k : K) * F s l i p k =
        (if k = i then (b i : K) * D s l i ^ p else 0) + p * ((b k : K)*z k) := by
      rw [he k hk]
      split_ifs with h
      · subst k; ring
      · ring
    rw [sum_congr rfl e,sum_add_distrib]
    simp [hi]
  rw [eq]
  refine ⟨(((isIntegral_intCast _).mul ((hd i hi).pow _)).add
    ((isIntegral_natCast _).mul hw)).neg, neg_ne_zero.mpr ?_⟩
  intro h
  let v := ∏ j ∈ s.erase i, (b j : K) * D s l j
  have hv : IsIntegral ℤ v := IsIntegral.prod _ fun j hj =>
    (isIntegral_intCast _).mul (hd j (mem_of_mem_erase hj))
  have hv' : (A : K) = (b i : K) * D s l i * v :=
    hA.trans (mul_prod_erase _ _ hi).symm
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have quot : (A : K)^p / p = -(w * (b i : K)^(p-1) * v^p) := by
    rw [hv',mul_pow,mul_pow,div_eq_iff hp0]
    conv => lhs; lhs; lhs; rw [← Nat.sub_add_cancel hp.pos, pow_succ]
    linear_combination ((b i : K)^(p-1) * v^p) * h
  have hq : IsIntegral ℤ ((A : K)^p / p) := by
    rw [quot]
    exact ((hw.mul ((isIntegral_intCast _).pow _)).mul (hv.pow _)).neg
  obtain ⟨t,ht⟩ := fixedInt hq (by intro σ; simp)
  have hdv : (p : ℤ) ∣ A^p := by
    refine ⟨t, ?_⟩
    have e := (eq_div_iff hp0).mp ht
    rw [mul_comm] at e
    exact_mod_cast e.symm
  rw [Int.natCast_dvd,Int.natAbs_pow] at hdv
  exact hbig.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (hp.dvd_of_dvd_pow hdv))

open Filter Topology


private def P (u : ℂ[X]) (z : ℂ) :=
  Complex.exp z * (sumIDeriv u).eval 0 - (sumIDeriv u).eval z

private lemma segment (u : ℂ[X]) (z : ℂ) : P u z =
    ∫ t in (0:ℝ)..1, z * Complex.exp (z - t • z) * u.eval (t • z) := by
  let G (t : ℝ) := -(Complex.exp (z - t • z) * (sumIDeriv u).eval (t • z))
  have der (t : ℝ) : HasDerivAt G (z * Complex.exp (z - t • z) * u.eval (t • z)) t := by
    have d := (hasDerivAt_id' t).smul_const z
    have e := (d.const_sub z).cexp
    have f := ((sumIDeriv u).hasDerivAt (t • z)).comp t d
    convert! (e.mul f).fun_neg using 1
    nth_rw 1 [sumIDeriv_eq_self_add u]
    simp only [one_smul, eval_add, Function.comp_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [G,P]
  ring

private lemma smallP (u v : ℂ[X]) (z : ℂ) :
    Tendsto (fun p : ℕ => P (u^(p-1) * v^p) z / ((p-1).factorial : ℂ)) atTop (𝓝 0) := by
  let g (t : ℝ) := max ‖u.eval (t • z)‖ 1 * ‖v.eval (t • z)‖
  obtain ⟨c,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := g) (by unfold g; fun_prop)
  have he (p : ℕ) (x : ℝ) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
      ‖(u^(p-1) * v^p).eval (x • z)‖ ≤ c ^ p := by
    have hg : g x ≤ c := (le_abs_self _).trans (hc x ⟨hx.1.le,hx.2⟩)
    refine le_trans ?_ (pow_le_pow_left₀ (by unfold g; positivity) hg p)
    rw [eval_mul,eval_pow,eval_pow,norm_mul,norm_pow,norm_pow]
    unfold g
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ (1:ℝ)) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le p 1))) (by positivity)
  obtain ⟨d,hd⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t : ℝ => z * Complex.exp (z - t • z)) (by fun_prop)
  have bound (p : ℕ) : ‖P (u^(p-1)*v^p) z‖ ≤ d * c^p := by
    rw [segment]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := d*c^p) ?_) (by simp)
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [norm_mul]
    exact mul_le_mul (hd x ⟨hx.1.le,hx.2⟩) (he p x hx) (norm_nonneg _)
      ((norm_nonneg _).trans (hd x ⟨hx.1.le,hx.2⟩))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop d c 1)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (bound p) (by positivity)

omit [FiniteDimensional ℚ K] [IsGalois ℚ K] in
private lemma vanishes (φ : K →+* ℂ) (s : Finset K) (b : K → ℤ)
    (he : ∑ k ∈ s, (b k : ℂ) * Complex.exp (φ k) = 0) (l : ℤ) (i : K) :
    Tendsto (fun p => φ (J s b l p i)) atTop (𝓝 0) := by
  let u := X - C i
  let v := C (l : K) * ∏ j ∈ s.erase i, C (l : K) * (X-C j)
  have hpoly (p : ℕ) (hp : 0 < p) : poly s l i p = u^(p-1) * v^p := by
    unfold poly u v
    rw [mul_pow,mul_pow,← mul_assoc,← pow_succ',Nat.sub_add_cancel hp]
    ring
  have ht := tendsto_finsetSum s (fun k _ =>
    (smallP (u.map φ) (v.map φ) (φ k)).const_mul (b k : ℂ))
  simp only [mul_zero,sum_const_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with p hp
  have eq (k : K) :
      (b k : ℂ) * (P ((u.map φ)^(p-1) * (v.map φ)^p) (φ k) / ((p-1).factorial : ℂ)) =
        (b k : ℂ) * Complex.exp (φ k) * φ (F s l i p 0) - φ ((b k : K) * F s l i p k) := by
    simp only [P,F,hpoly p hp,map_mul,map_intCast,map_div₀,map_natCast,
      ← eval_map_apply φ,← sumIDeriv_map, Polynomial.map_mul, Polynomial.map_pow,map_zero]
    ring
  simp_rw [eq]
  rw [sum_sub_distrib,← sum_mul,he,zero_mul,zero_sub,J,map_neg,map_sum]

private lemma noRelation (φ : K →+* ℂ) (a b : ι → K) (ha : Function.Injective a)
    (hb : ∃ i, b i ≠ 0) : ∑ i, φ (b i) * Complex.exp (φ (a i)) ≠ 0 := by
  intro h
  obtain ⟨s,c,hs,hc,stable,constant,he⟩ := clear φ a b ha hb h
  let : Algebra.IsAlgebraic ℤ K :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ x)⟩
  obtain ⟨l,hl0,hl⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ s
  simp only [zsmul_eq_mul] at hl
  obtain ⟨A,ha0,hA⟩ := discriminant stable constant hl hl0 hc
  have ht := tendsto_finsetProd s (fun i _ => vanishes φ s c he l i)
  rw [prod_const,zero_pow (card_pos.mpr hs).ne'] at ht
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp ht).eventually_lt_const zero_lt_one)
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (m+A.natAbs+1)
  have hJ := nonzero hl ha0 hA hpr (by omega)
  obtain ⟨z,hz⟩ := invariant stable (J s c l p) (fun σ i _ => conjugate stable constant p σ i)
    (fun i hi => (hJ i hi).1)
  have hn : (z : K) ≠ 0 := hz.symm ▸ prod_ne_zero_iff.mpr (fun i hi => (hJ i hi).2)
  have small := hm p (by omega)
  rw [← map_prod,← hz,map_intCast,Complex.norm_intCast] at small
  have hn' : z ≠ 0 := by exact_mod_cast hn
  have := abs_pos.mpr hn'
  norm_cast at small
  omega

/-- nt.transc.lindemann-weierstrass.proof (a). Symmetrize in the finite Galois
closure, then apply the integral argument to all conjugate exponents. -/
theorem linear (a b : ι → ℂ) (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hb : ∀ i, IsAlgebraic ℚ (b i)) (inj : Function.Injective a) (hn : ∃ i, b i ≠ 0) :
    ∑ i, b i * Complex.exp (a i) ≠ 0 := by
  let E := algebraicClosure ℚ ℂ
  let x (i : ι) : E := ⟨_,mem_algebraicClosure_iff.mpr (ha i)⟩
  let y (i : ι) : E := ⟨_,mem_algebraicClosure_iff.mpr (hb i)⟩
  let S := Set.range x ∪ Set.range y
  have : S.Finite := (Set.finite_range x).union (Set.finite_range y)
  let : Finite S := this
  let N := FiniteGaloisIntermediateField.adjoin ℚ S
  let A (i : ι) : N := ⟨x i,FiniteGaloisIntermediateField.subset_adjoin ℚ S (.inl ⟨i,rfl⟩)⟩
  let B (i : ι) : N := ⟨y i,FiniteGaloisIntermediateField.subset_adjoin ℚ S (.inr ⟨i,rfl⟩)⟩
  let φ := E.val.toRingHom.comp N.toIntermediateField.val.toRingHom
  apply noRelation φ A B
  · intro i j h; exact inj (congrArg φ h)
  · obtain ⟨i,hi⟩ := hn
    exact ⟨i,fun h => hi ((congrArg φ h).trans (map_zero φ))⟩

/-- nt.transc.lindemann-weierstrass.proof (b). Distinct monomials give
distinct exponents by rational linear independence. -/
theorem polynomial (a : ι → ℂ) (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hli : LinearIndependent ℚ a) (q : MvPolynomial ι ℂ)
    (hq : q ≠ 0) (hc : ∀ d, IsAlgebraic ℚ (q.coeff d)) :
    MvPolynomial.eval (fun i => Complex.exp (a i)) q ≠ 0 := by
  let e (d : ι →₀ ℕ) := ∑ i, (d i : ℂ)*a i
  have inj : Function.Injective e := by
    intro d r h
    have hsum : ∑ i, ((d i : ℚ) - r i) • a i = 0 := by
      simp only [sub_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr h
    ext i
    exact_mod_cast sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hsum i)
  have he (d : ι →₀ ℕ) : IsAlgebraic ℚ (e d) := by
    apply IsIntegral.isAlgebraic
    exact IsIntegral.sum _ fun i _ =>
      (isIntegral_natCast _).mul (isAlgebraic_iff_isIntegral.mp (ha i))
  have hn := MvPolynomial.support_nonempty.mpr hq
  obtain ⟨d,hd⟩ := hn
  have H := linear (fun r : q.support => e r) (fun r => q.coeff r)
    (fun r => he r) (fun r => hc r) (inj.comp Subtype.val_injective)
    ⟨⟨d,hd⟩,MvPolynomial.mem_support_iff.mp hd⟩
  rw [MvPolynomial.eval_eq',← sum_attach]
  simpa [e,Complex.exp_sum,Complex.exp_natCast_mul] using H

/-- nt.transc.lindemann-weierstrass.proof. Linear and polynomial forms. -/
theorem both (a : ι → ℂ) (ha : ∀ i, IsAlgebraic ℚ (a i)) :
    (Function.Injective a → ∀ b : ι → ℂ, (∀ i, IsAlgebraic ℚ (b i)) →
      (∃ i, b i ≠ 0) → ∑ i, b i * Complex.exp (a i) ≠ 0) ∧
    (LinearIndependent ℚ a → ∀ q : MvPolynomial ι ℂ, q ≠ 0 →
      (∀ d, IsAlgebraic ℚ (q.coeff d)) →
      MvPolynomial.eval (fun i => Complex.exp (a i)) q ≠ 0) :=
  ⟨fun inj b hb => linear a b ha hb inj, polynomial a ha⟩

end
end Arche.Lessons.Transcendence.LindemannWeierstrass
