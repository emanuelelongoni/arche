import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement1.Maximal

abbrev R := Zsqrtd (-5)
def s : R := ⟨0,1⟩

def J (p : ℕ) (t : ℤ) : Ideal R := Ideal.span {(p:R), s - (t:R)}

def ev (p : ℕ) (t : ℤ) (ht : (t : ZMod p) * t = ((-5 : ℤ) : ZMod p)) :
    R →+* ZMod p := Zsqrtd.lift (d := -5) ⟨t,ht⟩

lemma ker (p : ℕ) (t : ℤ) (ht : (t : ZMod p) * t = ((-5 : ℤ) : ZMod p)) :
    J p t = RingHom.ker (ev p t ht) := by
  apply le_antisymm
  · rw [J, Ideal.span_le]
    have hs : ev p t ht s = t := by
      change ((0:ℤ) : ZMod p) + ((1:ℤ) : ZMod p) * t = _
      simp
    simp [Set.insert_subset_iff, RingHom.mem_ker, hs]
  · intro z hz
    rw [RingHom.mem_ker] at hz
    change (z.re : ZMod p) + z.im * (t : ZMod p) = 0 at hz
    have h : (p:ℤ) ∣ z.re + z.im * t := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact hz
    obtain ⟨k,hk⟩ := h
    rw [J,Ideal.mem_span_pair]
    refine ⟨(k:R),(z.im:R),?_⟩
    apply Zsqrtd.ext <;> simp [s]
    linarith

lemma maximal (p : ℕ) [Fact p.Prime] (t : ℤ)
    (ht : (t : ZMod p) * t = ((-5 : ℤ) : ZMod p)) : (J p t).IsMaximal := by
  rw [ker p t ht]
  apply RingHom.ker_isMaximal_of_surjective
  intro x
  exact ⟨↑x.val, by rw [map_natCast,ZMod.natCast_zmod_val]⟩

lemma finite (a : R) (ha : a ≠ 0) : Finite (R ⧸ Ideal.span {a}) := by
  have hpos := lt_of_le_of_ne (Zsqrtd.norm_nonneg (by decide) a)
    (Ne.symm (mt (Zsqrtd.norm_eq_zero_iff (by decide) a).mp ha))
  let f : Fin a.norm.toNat × Fin a.norm.toNat → R ⧸ Ideal.span {a} :=
    fun q => Ideal.Quotient.mk _ (⟨q.1.val,q.2.val⟩ : R)
  apply Finite.of_surjective f
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  let r (n : ℤ) : Fin a.norm.toNat :=
    ⟨(n % a.norm).toNat, by have := Int.emod_lt_of_pos n hpos; omega⟩
  have hr (n : ℤ) : ((r n).val : ℤ) = n % a.norm :=
    Int.toNat_of_nonneg (Int.emod_nonneg n hpos.ne')
  refine ⟨(r z.re,r z.im),Eq.symm ?_⟩
  unfold f
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
  apply dvd_trans (b := (a.norm : R))
  · rw [Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  refine ⟨⟨z.re / a.norm,z.im / a.norm⟩,?_⟩
  apply Zsqrtd.ext <;> simp [hr,Int.emod_def]

def A : Ideal R := Ideal.span {2, 1+s}
def B : Ideal R := Ideal.span {3, 1+s}
def C : Ideal R := Ideal.span {3, 1-s}

lemma JA : A = J 2 (-1) := by simp [A,J,add_comm]
lemma JB : B = J 3 (-1) := by simp [B,J,add_comm]
lemma JC : C = J 3 1 := by
  simp only [C,J, Nat.cast_ofNat, Int.cast_one]
  apply le_antisymm
  · rw [Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨Ideal.subset_span (by simp), by
      rw [← neg_sub s 1]
      exact Submodule.neg_mem _ (Ideal.subset_span (by simp))⟩
  · rw [Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨Ideal.subset_span (by simp), by
      rw [← neg_sub 1 s]
      exact Submodule.neg_mem _ (Ideal.subset_span (by simp))⟩

lemma distinct : A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  rw [JA, JB, JC, ker 2 (-1) (by decide), ker 3 (-1) (by decide), ker 3 1 (by decide)]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · apply_fun (fun I : Ideal R => (2:R) ∈ I) at h
    simp only [RingHom.mem_ker] at h
    revert h
    decide
  · apply_fun (fun I : Ideal R => (2:R) ∈ I) at h
    simp only [RingHom.mem_ker] at h
    revert h
    decide
  · apply_fun (fun I : Ideal R => (1+s:R) ∈ I) at h
    simp only [RingHom.mem_ker] at h
    revert h
    decide

lemma classify (I : Ideal R) :
    I.IsMaximal ∧ (6:R) ∈ I ↔ I = A ∨ I = B ∨ I = C := by
  have ma : A.IsMaximal := by rw [JA]; exact maximal _ _ (by decide)
  have mb : B.IsMaximal := by rw [JB]; exact maximal _ _ (by decide)
  have mc : C.IsMaximal := by rw [JC]; exact maximal _ _ (by decide)
  have prod : (1+s)*(1-s) = (6:R) := by decide
  have six : (2:R)*3 = 6 := by norm_num
  constructor
  · rintro ⟨hi,h6⟩
    have hp := hi.isPrime
    have hs := hp.mem_or_mem (prod.symm ▸ h6 : (1+s)*(1-s) ∈ I)
    rcases hp.mem_or_mem (six.symm ▸ h6 : (2:R)*3 ∈ I) with h2 | h3
    · left
      apply (ma.eq_of_le hi.ne_top ?_).symm
      rw [A,Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
      refine ⟨h2,hs.elim id (fun h => ?_)⟩
      rw [show (1+s) = 2-(1-s) by ring]
      exact I.sub_mem h2 h
    · right
      rcases hs with h | h
      · left
        apply (mb.eq_of_le hi.ne_top ?_).symm
        rw [B,Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
        exact ⟨h3,h⟩
      · right
        apply (mc.eq_of_le hi.ne_top ?_).symm
        rw [C,Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
        exact ⟨h3,h⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨ma, prod ▸ A.mul_mem_right _ (Ideal.subset_span (by simp))⟩
    · exact ⟨mb, prod ▸ B.mul_mem_right _ (Ideal.subset_span (by simp))⟩
    · exact ⟨mc, prod ▸ C.mul_mem_left _ (Ideal.subset_span (by simp))⟩

theorem certificate :
    (∀ I : Ideal R, I.IsMaximal ∧ (6:R) ∈ I ↔ I = A ∨ I = B ∨ I = C) ∧
    (A ≠ B ∧ A ≠ C ∧ B ≠ C) ∧
    (∀ a : R, a ≠ 0 → Finite (R ⧸ Ideal.span {a})) :=
  ⟨classify, distinct, finite⟩

end Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement1.Maximal
