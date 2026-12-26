import Arche.Lessons.Next.N1Near.Squarefree
import Arche.Lessons.Next.N1Near.Sequences
import Mathlib.RingTheory.LocalProperties.Submodule

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution1.Local

open Arche.Lessons.Next.N1Near.Squarefree

private lemma reduced (a : ℤ) (b : ℕ) : ((a : ℚ) / b).den ∣ b := by
  have h := Rat.den_dvd a b
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.natCast_dvd_natCast] at h
  exact h

theorem m1 :
    (∀ x : ℚ, x ∈ M ↔ ∀ p : ℕ, p.Prime → ¬ p^2 ∣ x.den) ∧
    (∀ p : ℕ, p.Prime →
      {y : ℚ | ∃ x ∈ M, ∃ s : ℕ, ¬ p ∣ s ∧ y = x / s} =
      {y : ℚ | ∃ z : ℚ, ¬ p ∣ z.den ∧ y = 1 / p * z}) ∧ ¬ M.FG := by
  refine ⟨?_, ?_, not_fg⟩
  · intro x
    constructor
    · rintro ⟨a,b,hb,rfl⟩ p hp h
      exact hb.2 p hp (h.trans (reduced _ _))
    · exact fun h => ⟨x.num,x.den,⟨x.den_pos,h⟩,(Rat.num_div_den x).symm⟩
  · intro p hp
    rw [near_eq hp]
    ext y
    constructor
    · rintro ⟨a,s,hs,rfl⟩
      exact ⟨_, fun h => hs (h.trans (reduced a s)), rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.num,z.den,hz,by rw [Rat.num_div_den]⟩

theorem m3 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (x : M)
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      LocalizedModule.mk x (1 : P.primeCompl) ∈
        N.localized₀ P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl M)) : x ∈ N := by
  let I : Ideal R := N.comap (LinearMap.toSpanSingleton R M x)
  suffices hi : I = ⊤ by simpa [I] using I.eq_top_iff_one.mp hi
  by_contra hn
  obtain ⟨P,hP,hIP⟩ := I.exists_le_maximal hn
  obtain ⟨y,hy,s,he⟩ := h P
  change _ = LocalizedModule.mkLinearMap P.primeCompl M x at he
  rw [← IsLocalizedModule.mk'_one P.primeCompl, IsLocalizedModule.mk'_eq_mk'_iff] at he
  obtain ⟨u,hu⟩ := he
  simp_rw [smul_smul] at hu
  exact (u*s).property (hIP (by apply hu ▸ N.smul_mem _ hy))

open Arche.Lessons.Next.N1Near.Sequences in
theorem m4 :
    (∀ (P : Ideal Seq) [P.IsPrime], (∀ z : Localization.AtPrime P, z = 0 ∨ z = 1) ∧
      (0 : Localization.AtPrime P) ≠ 1) ∧
    (∀ x : Seq, x ∈ finiteOnes ↔ (Function.support x).Finite) ∧ ¬ finiteOnes.FG := by
  refine ⟨fun P _ => two_elements P, ?_, Arche.Lessons.Next.N1Near.Sequences.not_fg⟩
  intro x
  rw [mem_finiteOnes]
  have h : {n | x n = 1} = Function.support x := by
    ext n
    exact (by decide : ∀ z : ZMod 2, z = 1 ↔ z ≠ 0) (x n)
  rw [h]

end Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution1.Local
