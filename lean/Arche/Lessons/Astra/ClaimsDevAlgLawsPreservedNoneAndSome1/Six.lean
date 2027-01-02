import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAlgLawsPreservedNoneAndSome1.Six
abbrev R := ZMod 6
def P (a : R) := Ideal.span ({a} : Set R)

lemma both {k : ℕ} [Fact k.Prime] (a b : R) (f : R →+* ZMod k)
    (h : ∀ x : R, f x = 0 ↔ ∃ z : R, x = a*z)
    (hb : f b ≠ 0) (hz : b*a = 0) :
    (P a).IsMaximal ∧ ∀ _ : (P a).IsPrime,
      Nonempty (Localization.AtPrime (P a) ≃+* ZMod k) := by
  have ker : P a = RingHom.ker f := by
    ext x
    rw [P,Ideal.mem_span_singleton,RingHom.mem_ker,h]
    rfl
  have sur := ZMod.ringHom_surjective f
  refine ⟨ker.symm ▸ RingHom.ker_isMaximal_of_surjective f sur,?_⟩
  intro prime
  let := f.toAlgebra
  have inv (x : R) : x ∈ (P a).primeCompl ↔ f x ≠ 0 := by
    change x ∉ P a ↔ _
    rw [ker,RingHom.mem_ker]
  have : IsLocalization (P a).primeCompl (ZMod k) := by
    rw [isLocalization_iff]
    refine ⟨fun y => isUnit_iff_ne_zero.mpr ((inv _).mp y.2),?_,?_⟩
    · intro z
      obtain ⟨x,rfl⟩ := sur z
      exact ⟨(x,1),by change f x * f 1 = f x; simp⟩
    · intro x y eq
      change f x = f y at eq
      obtain ⟨w,hw⟩ := (h (x-y)).mp (by rw [map_sub,eq,sub_self])
      refine ⟨⟨b,(inv _).mpr hb⟩,?_⟩
      change b*x = b*y
      rw [← sub_eq_zero,← mul_sub,hw,← mul_assoc,hz,zero_mul]
  exact ⟨(IsLocalization.algEquiv (P a).primeCompl
    (Localization.AtPrime (P a)) (ZMod k)).toRingEquiv⟩

theorem certificate :
    Nonempty (R ≃+* ZMod 2 × ZMod 3) ∧ ¬ IsField R ∧
    P 2 ≠ P 3 ∧ (∀ I : Ideal R, I.IsPrime ↔ I = P 2 ∨ I = P 3) ∧
    IsField (ZMod 2) ∧ IsField (ZMod 3) ∧
    ∃ (_ : (P 2).IsPrime) (_ : (P 3).IsPrime),
      Nonempty (Localization.AtPrime (P 2) ≃+* ZMod 2) ∧
      Nonempty (Localization.AtPrime (P 3) ≃+* ZMod 3) := by
  obtain ⟨m,u⟩ := both 2 3 (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2))
    (by decide) (by decide) (by decide)
  obtain ⟨n,v⟩ := both 3 2 (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3))
    (by decide) (by decide) (by decide)
  refine ⟨⟨ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)⟩,?_,?_,?_,
    Field.toIsField _,Field.toIsField _,m.isPrime,n.isPrime,u _,v _⟩
  · intro f
    exact (by decide : ¬ ∃ b : R, 2*b = 1) (f.mul_inv_cancel (by decide))
  · intro eq
    have h : (2 : R) ∈ P 3 := eq ▸ (show (2 : R) ∈ P 2 from Ideal.subset_span (by simp))
    rw [P,Ideal.mem_span_singleton] at h
    exact (by decide : ¬ ∃ z : R, 2 = 3*z) h
  · intro I
    constructor
    · intro p
      rcases p.mem_or_mem (x := 2) (y := 3)
        (by rw [show (2:R)*3=0 by decide]; exact I.zero_mem) with h|h
      · exact Or.inl (m.eq_of_le p.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))).symm
      · exact Or.inr (n.eq_of_le p.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))).symm
    · rintro (rfl|rfl)
      · exact m.isPrime
      · exact n.isPrime

end Arche.Lessons.Astra.ClaimsDevAlgLawsPreservedNoneAndSome1.Six
