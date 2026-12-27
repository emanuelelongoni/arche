import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearTwistOneForAll2.Where

abbrev S := Zsqrtd (-5)
def b : S := ⟨1,1⟩
def J : Ideal S := Ideal.span {3,b}
def P : Ideal S := Ideal.span {2,b}
noncomputable abbrev loc (n : S) := algebraMap S (Localization.Away n)
def enough (n : S) := J.map (loc n) = Ideal.span {loc n b}

lemma parity (z : S) : z ∈ P ↔ 2 ∣ z.re - z.im := by
  rw [P,Ideal.mem_span_pair]
  constructor
  · rintro ⟨x,y,rfl⟩
    simp only [b,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul,
      Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
    exact ⟨x.re-x.im-3*y.im,by push_cast; ring⟩
  · rintro ⟨k,hk⟩
    refine ⟨⟨k,0⟩,⟨z.im,0⟩,?_⟩
    ext <;> simp [b]; linarith

lemma prime : P.IsPrime := by
  let f : S →+* ZMod 2 := Zsqrtd.lift ⟨-1,by decide⟩
  have eq : P = RingHom.ker f := by
    ext z
    rw [parity,RingHom.mem_ker]
    change _ ↔ (z.re : ZMod 2) + z.im * (-1) = 0
    rw [mul_neg_one,← sub_eq_add_neg,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  rw [eq]
  exact RingHom.ker_isPrime _

lemma misses (n : S) (h : n ∉ P) :
    ¬ enough n ∧ ¬ IsUnit (loc n b) ∧ ¬ (loc n b ∣ loc n 3) := by
  have hd := (Ideal.disjoint_powers_iff_notMem n prime.isRadical).mpr h
  have e := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers n)
    (Localization.Away n) prime hd
  have m : loc n b ∈ P.map (loc n) :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
  have k : loc n 3 ∉ P.map (loc n) := by
    change (3:S) ∉ (P.map (loc n)).under S
    rw [e,parity]
    decide
  have q : ¬ (loc n b ∣ loc n 3) := by
    rintro ⟨x,hx⟩
    exact k (hx.symm ▸ Ideal.mul_mem_right x _ m)
  refine ⟨?_,fun u => q u.dvd,q⟩
  rw [enough,J,Ideal.map_span,Set.image_pair,Ideal.span_pair_eq_span_right_iff_dvd]
  exact q

theorem where_is_it_enough :
    (enough 2 ∧ ¬ enough 3 ∧ ¬ enough 5 ∧ J ≠ Ideal.span {b}) ∧
    (∃ u, loc 2 2 * u = 1 ∧ loc 2 3 = loc 2 b * (loc 2 ⟨1,-1⟩ * u)) ∧
    J.map (loc 3) = ⊤ ∧ ¬ IsUnit (loc 3 b) ∧ ¬ (loc 5 b ∣ loc 5 3) ∧
    P.IsPrime ∧ b ∈ P ∧ (3:S) ∉ P ∧ (5:S) ∉ P := by
  have t : (3:S) ∉ P := by rw [parity]; decide
  have v : (5:S) ∉ P := by rw [parity]; decide
  obtain ⟨u,hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (2:S))
    (2:S)).exists_right_inv
  have e : loc 2 3 = loc 2 b * (loc 2 ⟨1,-1⟩ * u) := by
    have q : (3:S)*2 = b * ⟨1,-1⟩ := rfl
    rw [← mul_assoc,← map_mul,← q,map_mul,mul_assoc,hu,mul_one]
  refine ⟨⟨?_,(misses _ t).1,(misses _ v).1,?_⟩,⟨u,hu,e⟩,?_,(misses _ t).2.1,
    (misses _ v).2.2,prime,Ideal.subset_span (by simp),t,v⟩
  · rw [enough,J,Ideal.map_span,Set.image_pair,Ideal.span_pair_eq_span_right_iff_dvd]
    exact ⟨_,e⟩
  · intro h
    apply (misses _ t).1
    rw [enough,h,Ideal.map_span,Set.image_singleton]
  · exact Ideal.eq_top_of_isUnit_mem _
      (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)))
      (IsLocalization.Away.algebraMap_isUnit (3:S))
end Arche.Lessons.Astra.ClaimsDevRingNearTwistOneForAll2.Where
