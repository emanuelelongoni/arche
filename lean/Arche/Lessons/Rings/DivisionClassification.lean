import Arche.Lessons.Rings.UniqueDivision

namespace Arche.Division
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R] {d : R → ℕ}
variable {K : Subring R} {z : R}
local notation "E" => eval₂RingHom K.subtype z

theorem independent (small : ∀ a : R, a ∈ K ↔ Small a) (Z : Side z) :
    Function.Injective E := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p
  induction p using Polynomial.degree_lt_wf.induction with
  | h p ih =>
    intro h
    by_cases hp : p = 0
    · exact hp
    have e := congrArg E (divX_mul_X_add p)
    rw [map_add,map_mul,h] at e
    simp only [coe_eval₂RingHom,eval₂_X,eval₂_C,Subring.subtype_apply] at e
    have c : (p.coeff 0 : R) = 0 := by
      rcases (small _).mp (p.coeff 0).property with c|u
      · exact c
      exact False.elim (Z.2.1 (isUnit_of_dvd_unit
        ⟨-(eval₂ K.subtype z p.divX),by linear_combination e⟩ u))
    rw [c,add_zero] at e
    have t := ih p.divX (degree_divX_lt hp) ((mul_eq_zero.mp e).resolve_right Z.1)
    have c' : p.coeff 0 = 0 := Subtype.ext c
    simpa [t,c'] using (divX_mul_X_add p).symm

theorem rename (small : ∀ a : R, a ∈ K ↔ Small a) (Z : Side z) :
    ∃ σ : (E).range ≃+* K[X], ∀ p : K[X], σ ((E).rangeRestrict p) = p := by
  let e := RingEquiv.ofBijective (E).rangeRestrict
    ⟨fun _ _ h => independent small Z (congrArg Subtype.val h),fun ⟨_,p,h⟩ => ⟨p,Subtype.ext h⟩⟩
  exact ⟨e.symm,e.symm_apply_apply⟩

variable (D : Pair d)
include D

theorem expand (U : UniqueDiv d) (small : ∀ a : R, a ∈ K ↔ Small a) (Z : Side z) :
    Function.Surjective E := by
  intro a
  induction a using (measure d).wf.induction with
  | h a ih =>
    by_cases ha : a = 0
    · exact ⟨0,by simp [ha]⟩
    obtain ⟨q,r,e,s⟩ := Z.2.2 a
    let c : K := ⟨r,(small r).mpr s⟩
    have ec : E (C c) = r := by simp [c]
    by_cases hq : q = 0
    · exact ⟨C c,by simpa [hq,ec] using e.symm⟩
    have lo := strict D hq Z.1 Z.2.1
    have top : d (q*z) ≤ d a := by
      have l : q*z = a + -r := by linear_combination -e
      rcases s with rfl|u
      · rw [l,neg_zero,add_zero]
      have ne : a + -r ≠ 0 := l ▸ mul_ne_zero hq Z.1
      rw [l]
      exact ((criterion D).mp U _ _ ha u.neg.ne_zero ne).trans (max_le le_rfl
        (((unitTest D u.neg.ne_zero).mp u.neg).trans (D.lower (one_dvd _) ha)))
    obtain ⟨p,hp⟩ := ih q (lt_of_lt_of_le lo top)
    exact ⟨p*X+C c,by rw [map_add,map_mul,hp,ec];simpa using e.symm⟩

theorem shape (U : UniqueDiv d) (small : ∀ a : R, a ∈ K ↔ Small a) (Z : Side z) :
    StrictMono (fun n : ℕ => d (z^n)) ∧ ∀ p : K[X], p ≠ 0 → d (E p) = d (z^p.natDegree) := by
  have grow : StrictMono (fun n : ℕ => d (z^n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    simp only [pow_succ]
    exact strict D (pow_ne_zero _ Z.1) Z.1 Z.2.1
  refine ⟨grow,?_⟩
  intro p
  induction p using (measure (fun f : K[X] => f.natDegree)).wf.induction with
  | h p ih =>
    intro hp
    have inj := independent small Z
    have ne (q : K[X]) (h : q ≠ 0) : E q ≠ 0 := fun e => h (inj (e.trans (map_zero E).symm))
    have hu := ((small _).mp p.leadingCoeff.property).resolve_left
      (show (p.leadingCoeff : R) ≠ 0 from fun e => (leadingCoeff_ne_zero.mpr hp) (Subtype.ext e))
    let t := (p.leadingCoeff : R)*z^p.natDegree
    have tn : t ≠ 0 := mul_ne_zero hu.ne_zero (pow_ne_zero _ Z.1)
    have et : d t = d (z^p.natDegree) := by
      apply le_antisymm
      · exact D.lower (by
          obtain ⟨v,hv⟩ := isUnit_iff_dvd_one.mp hu
          exact ⟨v,by dsimp [t];rw [mul_right_comm,← hv,one_mul]⟩) (pow_ne_zero _ Z.1)
      exact D.lower (dvd_mul_left _ _) tn
    have e : E p.eraseLead + t = E p := by
      have w := congrArg E (eraseLead_add_C_mul_X_pow p)
      rw [map_add,map_mul,map_pow] at w
      simpa [t] using w
    rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with lt|zero
    · by_cases h : p.eraseLead = 0
      · rw [h,map_zero,zero_add] at e
        rw [← e,et]
      have less : d (E p.eraseLead) < d t := by rw [ih _ lt h,et];exact grow lt
      have B := (criterion D).mp U
      rw [← et]
      apply le_antisymm
      · have b := B _ _ (ne _ h) tn (e.symm ▸ ne _ hp)
        rwa [e,max_eq_right less.le] at b
      · have v : E p + -E p.eraseLead = t := by rw [← e];ring
        have b := B _ _ (ne _ hp) (neg_ne_zero.mpr (ne _ h)) (v.symm ▸ tn)
        rw [v,neg D (ne _ h)] at b
        exact (le_max_iff.mp b).resolve_right less.not_ge
    · rw [zero,map_zero,zero_add] at e
      rw [← e,et]


theorem fromDegree {A : Type*} [CommRing A] (e : A[X] ≃+* R)
    {f : ℕ → ℕ} (hf : StrictMono f)
    (formula : ∀ p : A[X], p ≠ 0 → d (e p) = f p.natDegree) : UniqueDiv d := by
  apply (criterion D).mpr
  intro a b
  obtain ⟨p,rfl⟩ := e.surjective a
  obtain ⟨q,rfl⟩ := e.surjective b
  rw [← map_add]
  intro hp hq hs
  have n (v : A[X]) (h : e v ≠ 0) : v ≠ 0 := fun t => h (by rw [t,map_zero])
  rw [formula _ (n _ hp),formula _ (n _ hq),formula _ (n _ hs)]
  exact (hf.monotone (natDegree_add_le p q)).trans_eq hf.monotone.map_max

theorem fieldCase (h : IsField R) :
    (∀ a : R, a ≠ 0 → d a = d 1) ∧ UniqueDiv d := by
  have c (a : R) (n : a ≠ 0) : d a = d 1 := by
    obtain ⟨b,hb⟩ := h.mul_inv_cancel n
    exact le_antisymm (D.lower (show a ∣ (1:R) from ⟨b,hb.symm⟩) one_ne_zero)
      (D.lower (one_dvd _) n)
  refine ⟨c,?_⟩
  intro a q t r s ha e hr hs
  have vanishes (u : R) (hu : u = 0 ∨ d u < d a) : u = 0 := by
    by_contra hn
    have lt := hu.resolve_left hn
    rw [c u hn,c a ha] at lt
    exact lt_irrefl _ lt
  have eq := (vanishes r hr).trans (vanishes s hs).symm
  exact ⟨(simultaneous ha e).mpr eq,eq⟩

theorem classify : UniqueDiv d ↔
    (IsField R ∧ ∀ x : R, x ≠ 0 → d x = d 1) ∨
    (¬ IsField R ∧ (∃ z : R, Side z) ∧ ∃ K : Subring R, IsField K ∧
      (∀ a : R, a ∈ K ↔ Small a) ∧ ∀ z : R, Side z →
      ∃ e : K[X] ≃+* R, (∀ p, e p = eval₂ K.subtype z p) ∧
        ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ p : K[X], p ≠ 0 → d (e p) = f p.natDegree) := by
  constructor
  · intro U
    by_cases h : IsField R
    · exact Or.inl ⟨h,(fieldCase D h).1⟩
    obtain ⟨K,hK,k⟩ := coefficients D U
    refine Or.inr ⟨h,existsSide D h,K,hK,k,?_⟩
    intro z Z
    let e := RingEquiv.ofBijective (eval₂RingHom K.subtype z)
      ⟨independent k Z,expand D U k Z⟩
    exact ⟨e,fun _ => rfl,fun n => d (z^n),shape D U k Z⟩
  · rintro (⟨h,_⟩|⟨_,⟨z,hz⟩,K,_,_,all⟩)
    · exact (fieldCase D h).2
    obtain ⟨e,_,f,hf,form⟩ := all z hz
    exact fromDegree D e hf form

omit D in
theorem polynomials {F : Type*} [Field F] (f : ℕ → ℕ) (hf : StrictMono f) :
    Pair (fun p : F[X] => f p.natDegree) ∧ UniqueDiv (fun p : F[X] => f p.natDegree) := by
  have pair : Pair (fun p : F[X] => f p.natDegree) := by
    constructor
    · intro a b h n
      exact hf.monotone (natDegree_le_of_dvd h n)
    intro a b ha
    refine ⟨b/a,b%a,?_,?_⟩
    · rw [mul_comm,add_comm,EuclideanDomain.mod_add_div]
    by_cases h : b%a = 0
    · exact Or.inl h
    have lt := degree_mod_lt b ha
    rw [degree_eq_natDegree h,degree_eq_natDegree ha] at lt
    exact Or.inr (hf (WithBot.coe_lt_coe.mp lt))
  refine ⟨pair,?_⟩
  intro a q t r s ha e hr hs
  suffices h : r = s from ⟨(simultaneous ha e).mpr h,h⟩
  by_contra n
  have hd : r-s ≠ 0 := sub_ne_zero.mpr n
  have lo := natDegree_le_of_dvd (show a ∣ r-s from ⟨t-q,by linear_combination e⟩) hd
  rcases hr with rfl|lr
  · have nz : s ≠ 0 := Ne.symm n
    rw [zero_sub,natDegree_neg] at lo
    exact (hs.resolve_left nz).not_ge (hf.monotone lo)
  rcases hs with rfl|ls
  · rw [sub_zero] at lo
    exact lr.not_ge (hf.monotone lo)
  have hi := hf.monotone (lo.trans (natDegree_sub_le r s))
  rw [hf.monotone.map_max] at hi
  exact (max_lt lr ls).not_ge hi

omit D in
theorem notLeast : Pair Int.natAbs ∧ Side (3:ℤ) ∧ (2:ℤ) ≠ 0 ∧ ¬ IsUnit (2:ℤ) ∧
    (2:ℤ).natAbs < (3:ℤ).natAbs := by
  refine ⟨⟨fun h n => Int.natAbs_le_of_dvd_ne_zero h n,?_⟩,(integers 3).mpr (by simp),
    by decide,by decide,by decide⟩
  intro a b ha
  exact ⟨b/a,b%a,by rw [mul_comm,add_comm,Int.emod_add_mul_ediv],
    Or.inr (by rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (Int.emod_nonneg b ha)];exact Int.emod_lt_abs b ha)⟩

end Arche.Division
