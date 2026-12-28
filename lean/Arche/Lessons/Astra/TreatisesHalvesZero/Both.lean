import Mathlib

namespace Arche.Lessons.Astra.TreatisesHalvesZero.Both

open Polynomial

variable {R : Type*} [CommRing R] {u v r s : R}

abbrev modBy (u : R) := Ideal.Quotient.mk (Ideal.span {u})

lemma formula (he : r*u + s*v = 1) (a b : R) :
    u ∣ (a*s*v + b*r*u) - a ∧ v ∣ (a*s*v + b*r*u) - b := by
  constructor
  · exact ⟨(b-a)*r,by linear_combination a * he⟩
  · exact ⟨(a-b)*s,by linear_combination b * he⟩

lemma both (he : r*u + s*v = 1) (t : R) : u*v ∣ t ↔ u ∣ t ∧ v ∣ t := by
  refine ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,?_⟩
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  refine ⟨b*r+a*s,?_⟩
  calc
    t = t*(r*u+s*v) := by rw [he,mul_one]
    _ = t*r*u+t*s*v := by ring
    _ = v*b*r*u+u*a*s*v := congrArg₂ (· + ·) (by rw [← hb]) (by rw [← ha])
    _ = _ := by ring

lemma residues (he : r*u + s*v = 1) :
    ∃ e : (R ⧸ Ideal.span {u*v}) ≃+* (R ⧸ Ideal.span {u}) × (R ⧸ Ideal.span {v}),
      (∀ t, e (modBy (u*v) t) = (modBy u t,modBy v t)) ∧
      ∀ a b, e.symm (modBy u a,modBy v b) = modBy (u*v) (a*s*v + b*r*u) := by
  let φ := (modBy u).prod (modBy v)
  have f (a b : R) : φ (a*s*v+b*r*u) = (modBy u a,modBy v b) := by
    obtain ⟨hu,hv⟩ := formula he a b
    exact Prod.ext (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hu))
      (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hv))
  have onto : Function.Surjective φ := by
    rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨_,f x y⟩
  have ker : Ideal.span {u*v} = RingHom.ker φ := by
    ext t
    rw [Ideal.mem_span_singleton,both he,RingHom.mem_ker]
    change _ ↔ (modBy u t,modBy v t) = (0,0)
    rw [Prod.mk.injEq,modBy,modBy,Ideal.Quotient.eq_zero_iff_mem,
      Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  let e := (Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective onto)
  exact ⟨e,fun _ => rfl,fun a b => e.symm_apply_eq.mpr (f a b).symm⟩

/-- Adjoin a node by combining its linear factor with the product of all
previous factors, then reduce modulo the full product. -/
lemma interpolate {K : Type*} [Field K] (S : Finset K) (y : K → K) :
    ∃! p : K[X], p.degree < S.card ∧ ∀ x ∈ S, p.eval x = y x := by
  classical
  have existsValues (A : Finset K) : ∃ p : K[X], ∀ x ∈ A, p.eval x = y x := by
    induction A using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert x A hx ih =>
      obtain ⟨p,hp⟩ := ih
      let q := ∏ t ∈ A, (X - C t)
      have cp : IsCoprime q (X - C x) := IsCoprime.prod_left fun t ht =>
        isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (by rintro rfl; contradiction)).isUnit
      obtain ⟨r,s,he⟩ := cp
      obtain ⟨hl,hr⟩ := formula he p (C (y x))
      refine ⟨p*s*(X-C x)+C (y x)*r*q,?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with h|h
      · subst t
        simpa [sub_eq_zero,IsRoot] using dvd_iff_isRoot.mp hr
      · have hd : X-C t ∣ q := Finset.dvd_prod_of_mem _ h
        simpa [sub_eq_zero,IsRoot,hp t h] using dvd_iff_isRoot.mp (hd.trans hl)
  obtain ⟨p,hp⟩ := existsValues S
  let q := ∏ t ∈ S, (X - C t)
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => X_sub_C_ne_zero _
  have deg : q.degree = S.card := by
    unfold q
    rw [degree_prod_of_monic _ _ (fun t _ => monic_X_sub_C t)]
    simp
  have hv : ∀ t ∈ S, (p%q).eval t = y t := by
    intro t ht
    have hd : X-C t ∣ q := Finset.dvd_prod_of_mem _ ht
    have hz : q.eval t = 0 := dvd_iff_isRoot.mp hd
    have h := congrArg (eval t) (EuclideanDomain.mod_add_div p q)
    simpa [hz,hp t ht] using h
  have hd := (degree_mod_lt p hq).trans_eq deg
  refine ⟨p%q,⟨hd,hv⟩,?_⟩
  rintro g ⟨hg,he⟩
  exact Polynomial.eq_of_degrees_lt_of_eval_index_eq S (Set.injOn_id _) hg hd
    fun t ht => (he t ht).trans (hv t ht).symm

theorem zero_both (he : r*u + s*v = 1) (K : Type*) [Field K] :
    (∃ e : (R ⧸ Ideal.span {u*v}) ≃+* (R ⧸ Ideal.span {u}) × (R ⧸ Ideal.span {v}),
      (∀ t, e (modBy (u*v) t) = (modBy u t,modBy v t)) ∧
      ∀ a b, e.symm (modBy u a,modBy v b) = modBy (u*v) (a*s*v + b*r*u)) ∧
    (∀ a b t : ℤ, 35 ∣ t-(15*b-14*a) ↔ 5 ∣ t-a ∧ 7 ∣ t-b) ∧
    (∀ (S : Finset K) (y : K → K), ∃! p : K[X],
      p.degree < S.card ∧ ∀ x ∈ S, p.eval x = y x) := by
  refine ⟨residues he,?_,interpolate⟩
  intro a b t
  change 5*7 ∣ t-(15*b-14*a) ↔ _
  rw [both (r := 3) (s := -2) (by norm_num)]
  omega

end Arche.Lessons.Astra.TreatisesHalvesZero.Both
