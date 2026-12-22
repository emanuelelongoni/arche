import Mathlib

noncomputable section
namespace Arche.ReductionTests
open Polynomial

def Unsplit {R : Type*} [Ring R] (f : R[X]) : Prop :=
  0 < f.natDegree ∧ ∀ g h : R[X], f = g*h →
    g.natDegree < f.natDegree → h.natDegree < f.natDegree → False

theorem shift {K : Type*} [Field K] (f : K[X]) (a : K) :
    Irreducible f ↔ Irreducible (f.comp (X + C a)) := by
  rw [← taylor_apply]
  exact (MulEquiv.irreducible_iff (taylorEquiv a)).symm

theorem mapDegree {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (f : R[X])
    (hd : (f.map φ).natDegree = f.natDegree) (hi : Unsplit (f.map φ)) :
    Unsplit f := by
  refine ⟨hd ▸ hi.1,fun g h e dg dh => hi.2 (g.map φ) (h.map φ) ?_ ?_ ?_⟩
  · rw [e,Polynomial.map_mul]
  · rw [hd]; exact lt_of_le_of_lt natDegree_map_le dg
  · rw [hd]; exact lt_of_le_of_lt natDegree_map_le dh

theorem primeDegree {R : Type*} [CommRing R] [IsDomain R] (r : R) (hr : Prime r)
    (f : R[X]) (hu : ¬r ∣ f.leadingCoeff) :
    let φ := Ideal.Quotient.mk (Ideal.span {r})
    IsDomain (R ⧸ Ideal.span {r}) ∧ (f.map φ).degree = f.degree ∧
      (Unsplit (f.map φ) → Unsplit f) := by
  let : (Ideal.span {r}).IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hr
  intro φ
  have hn : φ f.leadingCoeff ≠ 0 := by
    simpa [φ, Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] using hu
  have hd := degree_map_eq_of_leadingCoeff_ne_zero φ hn
  exact ⟨inferInstance,hd,mapDegree φ f (natDegree_eq_of_degree_eq hd)⟩

theorem unsplitOfIrred {K : Type*} [Field K] {p : K[X]} (hd : 0 < p.natDegree)
    (hi : Irreducible p) : Unsplit p := by
  refine ⟨hd,?_⟩
  intro g h e dg dh
  have nz : g*h ≠ 0 := e ▸ hi.ne_zero
  have d := congrArg natDegree e
  rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at d
  rcases hi.isUnit_or_isUnit e with hu|hu <;> have := natDegree_eq_zero_of_isUnit hu <;> omega

theorem lowDegree {K : Type*} [Field K] (p : K[X]) (lo : 2 ≤ p.natDegree)
    (hi : p.natDegree ≤ 3) : Irreducible p ↔ ∀ x : K, p.eval x ≠ 0 := by
  have nz := ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)
  constructor
  · intro irr x hx
    obtain ⟨q,e⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from hx)
    have hprod : (X-C x)*q ≠ 0 := e ▸ nz
    have d := congrArg natDegree e
    rw [natDegree_mul (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod),
      natDegree_X_sub_C] at d
    exact (unsplitOfIrred (by omega) irr).2 _ _ e (by rw [natDegree_X_sub_C]; omega) (by omega)
  · intro no
    refine ⟨not_isUnit_of_natDegree_pos _ (by omega),?_⟩
    intro g h e
    have hprod : g*h ≠ 0 := e ▸ nz
    have gn := left_ne_zero_of_mul hprod
    have hn := right_ne_zero_of_mul hprod
    have d := congrArg natDegree e
    rw [natDegree_mul gn hn] at d
    by_cases dg : g.natDegree = 0
    · exact .inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree gn,dg]; rfl))
    by_cases dh : h.natDegree = 0
    · exact .inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hn,dh]; rfl))
    exfalso
    rcases (show g.natDegree = 1 ∨ h.natDegree = 1 by omega) with u|u
    · obtain ⟨x,hx⟩ := g.exists_root_of_natDegree_eq_one u
      exact no x (by rw [e,eval_mul,show g.eval x = 0 from hx,zero_mul])
    · obtain ⟨x,hx⟩ := h.exists_root_of_natDegree_eq_one u
      exact no x (by rw [e,eval_mul,show h.eval x = 0 from hx,mul_zero])

theorem quadratic {K : Type*} [Field K] (p : K[X]) (d : p.natDegree = 2) :
    Irreducible p ↔ ∀ x : K, p.eval x ≠ 0 := lowDegree p d.ge (by omega)

theorem cubic {K : Type*} [Field K] (p : K[X]) (d : p.natDegree = 3) :
    Irreducible p ↔ ∀ x : K, p.eval x ≠ 0 := lowDegree p (by omega) d.le

theorem liftMonic {p : ℕ} [Fact p.Prime] (f : ℤ[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    Unsplit f ∧ Irreducible f ∧ Irreducible (f.map (algebraMap ℤ ℚ)) := by
  let φ := Int.castRingHom (ZMod p)
  have he := hm.natDegree_map φ
  have hu := mapDegree φ f he (unsplitOfIrred (by rwa [he]) hi)
  have iz : Irreducible f := by
    rw [hm.irreducible_iff_lt_natDegree_lt (by intro h; simp [h] at hd)]
    rintro g gm dg ⟨h,e⟩
    rw [Finset.mem_Ioc] at dg
    have hh := gm.of_mul_monic_left (e ▸ hm : (g*h).Monic)
    have d := congrArg natDegree e
    rw [gm.natDegree_mul hh] at d
    exact hu.2 g h e (by omega) (by omega)
  exact ⟨hu,iz,(hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp iz⟩

def A : ℤ[X] := X^3 + C 6 * X^2 + C 5 * X + 1
def B : ℤ[X] := X^3 + C 3 * X^2 + C 5 * X + C 2
def D : ℤ[X] := X^3 + C 3 * X^2 - C 6 * X + C 9
def E : ℤ[X] := X^4 - X + 1
def res (p : ℕ) (f : ℤ[X]) := f.map (Int.castRingHom (ZMod p))

theorem worked : res 3 A = X^3 + C 2 * X + 1 ∧
    (∀ i : ZMod 3, (res 3 A).eval i = 1) ∧ Irreducible (res 3 A) ∧
    Unsplit A ∧ Irreducible A ∧ Irreducible (A.map (algebraMap ℤ ℚ)) := by
  have e : res 3 A = X^3 + C 2 * X + 1 := by
    simp only [A,res,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow, Polynomial.map_one,map_C,map_X,Int.coe_castRingHom,Int.cast_ofNat,
      show (6 : ZMod 3) = 0 by decide,show (5 : ZMod 3) = 2 by decide]
    simp
  have h : ∀ i : ZMod 3, (res 3 A).eval i = 1 := by
    intro i; rw [e]; simp; revert i; decide
  have hi : Irreducible (res 3 A) := by
    apply (cubic _ (by rw [e]; compute_degree!)).mpr
    intro i; rw [h]; exact one_ne_zero
  exact ⟨e,h,hi,liftMonic A (by unfold A; monicity!) (by rw [show A.natDegree = 3 by unfold A; compute_degree!]; decide) hi⟩

theorem trial : res 3 B = X^3 + C 2 * X + C 2 ∧
    (∀ i : ZMod 3, (res 3 B).eval i = 2) ∧ Irreducible (res 3 B) ∧
    Unsplit B ∧ Irreducible B ∧ Irreducible (B.map (algebraMap ℤ ℚ)) := by
  have e : res 3 B = X^3 + C 2 * X + C 2 := by
    simp only [B,res,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,map_C,map_X,Int.coe_castRingHom,Int.cast_ofNat,
      show (3 : ZMod 3) = 0 by decide,show (5 : ZMod 3) = 2 by decide]
    simp
  have h : ∀ i : ZMod 3, (res 3 B).eval i = 2 := by
    intro i; rw [e]; simp; revert i; decide
  have hi : Irreducible (res 3 B) := by
    apply (cubic _ (by rw [e]; compute_degree!)).mpr
    intro i; rw [h]; decide
  exact ⟨e,h,hi,liftMonic B (by unfold B; monicity!) (by rw [show B.natDegree = 3 by unfold B; compute_degree!]; decide) hi⟩

theorem mixed : res 2 D = X^3 + X^2 + 1 ∧
    (∀ i : ZMod 2, (res 2 D).eval i = 1) ∧ Irreducible (res 2 D) ∧
    Unsplit D ∧ Irreducible D ∧ Irreducible (D.map (algebraMap ℤ ℚ)) := by
  have e : res 2 D = X^3 + X^2 + 1 := by
    simp only [D,res,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,map_C,map_X,Int.coe_castRingHom,Int.cast_ofNat,
      show (3 : ZMod 2) = 1 by decide,show (6 : ZMod 2) = 0 by decide,show (9 : ZMod 2) = 1 by decide]
    simp
  have h : ∀ i : ZMod 2, (res 2 D).eval i = 1 := by
    intro i; rw [e]; simp; revert i; decide
  have hi : Irreducible (res 2 D) := by
    apply (cubic _ (by rw [e]; compute_degree!)).mpr
    intro i; rw [h]; exact one_ne_zero
  exact ⟨e,h,hi,liftMonic D (by unfold D; monicity!) (by rw [show D.natDegree = 3 by unfold D; compute_degree!]; decide) hi⟩

theorem wrongShift :
    B.comp (X-1) = X^3+C 2*X-1 ∧ B.comp (X-1) ≠ X^3+C 3*X+C 5 ∧
    (res 2 B).eval 0 = 0 ∧ (res 2 (B.comp (X-1))).eval 1 = 0 := by
  have e : B.comp (X-1) = X^3+C 2*X-1 := by
    simp only [B,add_comp,mul_comp,pow_comp,C_comp,X_comp]
    norm_num; ring
  refine ⟨e,?_,?_,?_⟩
  · rw [e]; intro t; have := congrArg (eval (0 : ℤ)) t; norm_num at this
  · simp [res,B]; decide
  · rw [e]; simp [res]; decide

theorem wrongPrime : res 3 D = X^3 ∧ res 3 D ≠ X^3 + C 2 * X + C 2 := by
  have e : res 3 D = X^3 := by
    simp only [D,res,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,map_C,map_X,Int.coe_castRingHom,Int.cast_ofNat,
      show (3 : ZMod 3) = 0 by decide,show (6 : ZMod 3) = 0 by decide,show (9 : ZMod 3) = 0 by decide]
    simp
  refine ⟨e,?_⟩
  rw [e]; intro t; have := congrArg (eval (0 : ZMod 3)) t; simp at this; revert this; decide

def U : (ZMod 3)[X] := X^3 + X^2 + X + C 2

theorem exampleThree : U.Monic ∧ U.natDegree = 3 ∧ U.eval 0 = 2 ∧ U.eval 1 = 2 ∧
    U.eval 2 = 1 ∧ Irreducible U := by
  have d : U.natDegree = 3 := by unfold U; compute_degree!
  refine ⟨by unfold U; monicity!,d,?_,?_,?_,(cubic U d).mpr ?_⟩
  all_goals simp [U]
  all_goals decide

theorem quartic {R : Type*} [CommRing R] [IsDomain R] (p : R[X])
    (m : p.Monic) (d : p.natDegree = 4) (hn : ∀ t, p.eval t ≠ 0)
    (bad : ∀ a b c e : R, b*e = p.coeff 0 → b*c+a*e = p.coeff 1 →
      b+a*c+e = p.coeff 2 → a+c = p.coeff 3 → False) : Irreducible p := by
  rw [m.irreducible_iff_lt_natDegree_lt (by intro h; simp [h] at d)]
  rintro g gm dg ⟨h,eq⟩
  rw [Finset.mem_Ioc,d] at dg
  have hm := gm.of_mul_monic_left (eq ▸ m : (g*h).Monic)
  rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with u|u
  · apply hn (-(g.coeff 0))
    rw [eq,eval_mul]
    have z : g.eval (-(g.coeff 0)) = 0 := by
      conv => lhs; arg 2; rw [gm.eq_X_add_C u]
      simp
    rw [z,zero_mul]
  have dh : h.natDegree = 2 := by rw [eq,gm.natDegree_mul hm,u] at d; omega
  have g2 := gm.coeff_natDegree
  have h2 := hm.coeff_natDegree
  rw [u] at g2
  rw [dh] at h2
  have g3 : g.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h3 : h.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have one : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  have two : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  have three : Finset.HasAntidiagonal.antidiagonal (3 : ℕ) = {(0,3),(1,2),(2,1),(3,0)} := by decide
  apply bad (g.coeff 1) (g.coeff 0) (h.coeff 1) (h.coeff 0)
  · rw [eq,mul_coeff_zero]
  · rw [eq,coeff_mul,one]; simp
  · rw [eq,coeff_mul,two]; simp [g2,h2]; ring
  · rw [eq,coeff_mul,three]; simp [g2,h2,g3,h3]

theorem quarticZ : Irreducible (X^4+1 : ℤ[X]) := by
  apply quartic _ (by monicity!) (by compute_degree!)
  · intro t
    simp; positivity
  intro a b c e h0 h1 h2 h3
  norm_num [coeff_X_pow,coeff_one,coeff_X] at h0 h1 h2 h3
  have b1 := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h0)
  have hc : c = -a := by omega
  subst c
  rcases b1 with rfl|rfl <;> norm_num at h0 h2
  · have f : a ≤ -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a ≥ 2 := by omega
    rcases f with f|f|f|f|f <;> nlinarith
  · nlinarith

theorem quarticF : Irreducible (X^4+X+1 : (ZMod 2)[X]) := by
  apply quartic _ (by monicity!) (by compute_degree!)
  · intro t; simp; revert t; decide
  intro a b c e h0 h1 h2 h3
  norm_num [coeff_X_pow,coeff_one,coeff_X] at h0 h1 h2 h3
  revert a b c e
  decide

theorem fourth : res 2 E = X^4+X+1 ∧ Irreducible (res 2 E) ∧
    Unsplit E ∧ Irreducible E ∧ Irreducible (E.map (algebraMap ℤ ℚ)) := by
  have e : res 2 E = X^4+X+1 := by
    simp [res,E,sub_eq_add_neg,CharTwo.neg_eq]
  have hi := e.symm ▸ quarticF
  exact ⟨e,hi,liftMonic E (by unfold E; monicity!)
    (by rw [show E.natDegree = 4 by unfold E; compute_degree!]; decide) hi⟩

theorem squareChoice (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (∃ x : ZMod p, x^2 = -1) ∨ (∃ x : ZMod p, x^2 = 2) ∨ (∃ x : ZMod p, x^2 = -2) := by
  have two : (2 : ZMod p) ≠ 0 := by
    have := (Fact.out : Nat.Prime p).two_le
    intro e
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  obtain ⟨a,ha⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (-1))
  obtain ⟨b,hb⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (Units.mk0 2 two))
  have A : (g : ZMod p)^a = -1 := by simpa using congrArg Units.val ha
  have B : (g : ZMod p)^b = 2 := by simpa using congrArg Units.val hb
  by_cases ua : a % 2 = 0
  · left; exact ⟨(g : ZMod p)^(a/2),by rw [← pow_mul,show a/2*2 = a by omega,A]⟩
  by_cases ub : b % 2 = 0
  · right; left; exact ⟨(g : ZMod p)^(b/2),by rw [← pow_mul,show b/2*2 = b by omega,B]⟩
  right; right
  exact ⟨(g : ZMod p)^((a+b)/2),by rw [← pow_mul,show (a+b)/2*2 = a+b by omega,pow_add,A,B]; ring⟩

theorem always (p : ℕ) [Fact p.Prime] :
    let f := res p (X^4+1)
    f = X^4+1 ∧ f.natDegree = 4 ∧ ¬ IsUnit f ∧ ¬ Irreducible f ∧
      ∃ g h : (ZMod p)[X], f = g*h ∧ g.natDegree = 2 ∧ h.natDegree = 2 := by
  intro f
  have ef : f = X^4+1 := by simp [f,res]
  have de : f.natDegree = 4 := by rw [ef]; compute_degree!
  have split : ∃ g h : (ZMod p)[X], f = g*h ∧ g.natDegree = 2 ∧ h.natDegree = 2 := by
    rw [ef]
    by_cases hp : p = 2
    · subst p
      refine ⟨X^2+1,X^2+1,?_,by compute_degree!,by compute_degree!⟩
      have h : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
      linear_combination -X^2 * h
    rcases squareChoice p hp with ⟨a,ha⟩|⟨a,ha⟩|⟨a,ha⟩
    · refine ⟨X^2-C a,X^2+C a,?_,by compute_degree!,by compute_degree!⟩
      have h := congrArg (C : ZMod p →+* (ZMod p)[X]) ha
      rw [map_pow,map_neg,map_one] at h
      linear_combination h
    · refine ⟨X^2+1-C a*X,X^2+1+C a*X,?_,by compute_degree!,by compute_degree!⟩
      have h := congrArg (C : ZMod p →+* (ZMod p)[X]) ha
      rw [map_pow,map_ofNat] at h
      linear_combination X^2 * h
    · refine ⟨X^2-1-C a*X,X^2-1+C a*X,?_,by compute_degree!,by compute_degree!⟩
      have h := congrArg (C : ZMod p →+* (ZMod p)[X]) ha
      rw [map_pow,map_neg,map_ofNat] at h
      linear_combination X^2 * h
  refine ⟨ef,de,not_isUnit_of_natDegree_pos f (by omega),?_,split⟩
  obtain ⟨g,h,e,dg,dh⟩ := split
  intro hi
  rcases hi.isUnit_or_isUnit e with hu|hu <;> have := natDegree_eq_zero_of_isUnit hu <;> omega

theorem allPrimes :
    Irreducible (X^4+1 : ℤ[X]) ∧ (∀ p : ℕ, Nat.Prime p →
      ¬ Irreducible (res p (X^4+1))) ∧
    (X^4+1 : ℤ[X]) ≠ (X^2)^2 - (-1)^2 ∧ (X^4+1 : ℤ[X]) = (X^2)^2 - (-1) := by
  refine ⟨quarticZ,fun p hp => ?_,?_,by ring⟩
  · let : Fact p.Prime := ⟨hp⟩
    exact (always p).2.2.2.1
  · intro h
    have := congrArg (eval (0 : ℤ)) h
    norm_num at this

def H : ℤ[X] := 1-X-X^2-C 2*X^3
def G : ℤ[X] := 1+X+X^2
def L : ℤ[X] := 1-C 2*X

theorem candidates (a : ℤ) (ha : a ≠ 0) :
    (1+a ∣ (3 : ℤ)) ↔ a = -4 ∨ a = -2 ∨ a = 2 := by
  constructor
  · intro h
    have := Int.natAbs_le_of_dvd_ne_zero h (by decide)
    have hl : -4 ≤ a := by omega
    have hu : a ≤ 2 := by omega
    interval_cases a <;> first | decide | contradiction
  · rintro (rfl|rfl|rfl) <;> decide

theorem kroneckerExample :
    H.eval 0 = 1 ∧ H.eval 1 = -3 ∧ G.eval 0 = 1 ∧ G.eval 1 = 3 ∧
    L.eval 0 = 1 ∧ L.eval 1 = -1 ∧ H = L*G ∧
    let j := algebraMap ℤ ℚ
    (G.map j).eval (1/4) = 21/16 ∧ (G.map j).eval (1/2) = 7/4 ∧
    (G.map j).eval (-1/2) = 3/4 ∧
    (∀ a : ℤ, a ≠ 0 → 1+a ∣ (3 : ℤ) → ¬ (1+C a*X) ∣ G) ∧
    Irreducible (L.map j) ∧ Irreducible (G.map j) ∧
    H.map j = L.map j * G.map j := by
  have he : H = L*G := by unfold H L G; norm_num; ring
  let j := algebraMap ℤ ℚ
  have eg : G.map j = 1+X+X^2 := by simp [G,j]
  have el : L.map j = 1-C 2*X := by simp [L,j,map_ofNat]
  have x : (G.map j).eval (1/4) = 21/16 := by rw [eg]; norm_num
  have y : (G.map j).eval (1/2) = 7/4 := by rw [eg]; norm_num
  have z : (G.map j).eval (-1/2) = 3/4 := by rw [eg]; norm_num
  refine ⟨by norm_num [H],by norm_num [H],by norm_num [G],by norm_num [G],
    by norm_num [L],by norm_num [L],he,x,y,z,?_,?_,?_,by rw [he,Polynomial.map_mul]⟩
  · intro a ha hd h
    obtain ⟨r,hr⟩ := h
    have impossible (t : ℚ) (zero : 1 + (a : ℚ)*t = 0) : (G.map j).eval t = 0 := by
      rw [hr,Polynomial.map_mul,eval_mul]
      simp [j,zero]
    rcases (candidates a ha).mp hd with rfl|rfl|rfl
    · have h := impossible (1/4) (by norm_num)
      rw [x] at h; norm_num at h
    · have h := impossible (1/2) (by norm_num)
      rw [y] at h; norm_num at h
    · have h := impossible (-1/2) (by norm_num)
      rw [z] at h; norm_num at h
  · rw [el]; apply irreducible_of_degree_eq_one; compute_degree!
  · have d : (G.map j).natDegree = 2 := by rw [eg]; compute_degree!
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three d.ge (by omega),
        roots_eq_zero_iff_not_isRoot (ne_zero_of_natDegree_gt (show 0 < (G.map j).natDegree by omega))]
    intro t
    rw [eg, IsRoot]; simp
    nlinarith [sq_nonneg (2*t+1)]

theorem translated :
    E.comp (X+1) = X^4+C 4*X^3+C 6*X^2+C 3*X+1 ∧
    res 2 (E.comp (X+1)) = X^4+X+1 ∧
    Irreducible ((E.map (algebraMap ℤ ℚ)).comp (X+1)) ∧
    Irreducible (E.map (algebraMap ℤ ℚ)) := by
  have e : E.comp (X+1) = X^4+C 4*X^3+C 6*X^2+C 3*X+1 := by
    simp [E]; ring
  have he : res 2 (E.comp (X+1)) = X^4+X+1 := by
    rw [e]
    simp only [res,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_one,map_C,map_X,Int.coe_castRingHom,Int.cast_ofNat,
      show (4 : ZMod 2) = 0 by decide,show (6 : ZMod 2) = 0 by decide,show (3 : ZMod 2) = 1 by decide]
    simp
  have hi : Irreducible (res 2 (E.comp (X+1))) := he.symm ▸ quarticF
  have m : (E.comp (X+1)).Monic := by rw [e]; monicity!
  have d : (E.comp (X+1)).natDegree = 4 := by rw [e]; compute_degree!
  have tr := (liftMonic _ m (by omega) hi).2.2
  rw [Polynomial.map_comp] at tr
  simp only [Polynomial.map_add,map_X,Polynomial.map_one] at tr
  exact ⟨e,he,tr,(shift _ (1 : ℚ)).mpr (by simpa using tr)⟩
theorem allSplittings :
    Irreducible (X^4+1 : ℤ[X]) ∧ ∀ p : ℕ, ∀ [Fact p.Prime],
      (let f := res p (X^4+1)
       f = X^4+1 ∧ f.natDegree = 4 ∧ ¬ IsUnit f ∧ ¬ Irreducible f ∧
        ∃ g h : (ZMod p)[X], f = g*h ∧ g.natDegree = 2 ∧ h.natDegree = 2) ∧
      (p ≠ 2 → (∃ x : ZMod p, x^2 = -1) ∨ (∃ x : ZMod p, x^2 = 2) ∨
        (∃ x : ZMod p, x^2 = -2)) :=
  ⟨quarticZ, fun p _ => ⟨always p, squareChoice p⟩⟩
end Arche.ReductionTests
