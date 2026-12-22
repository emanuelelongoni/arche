import Arche.Lessons.Rings.ArtinianProducts
import Arche.Lessons.Rings.MaximalIdeals

namespace Arche.ArtinianProducts
open Arche.LocalCriteria Arche.Rings.MaximalIdeals

abbrev D := ZMod 12
abbrev M (d : D) : Ideal D := Ideal.span {d}

def TwelveIdeals : Prop :=
    (∀ I : Ideal D, I.IsMaximal ↔ I = M 2 ∨ I = M 3) ∧
    M 2 ^ 2 = M 4 ∧ M 3 ^ 2 = M 3 ∧ M 4 * M 3 = ⊥ ∧
    nilradical D ^ 2 = ⊥

theorem idealsTwelve : TwelveIdeals := by
  let : IsArtinianRing D := isArtinian_of_finite
  have two : (M 2).IsMaximal := (primeQuotient (n:=12) (p:=2) (by decide)
    (by decide) (by decide)).2
  have three : (M 3).IsMaximal := (primeQuotient (n:=12) (p:=3) (by decide)
    (by decide) (by decide)).2
  have left : M 2 ^ 2 = M 4 := by
    rw [M,Ideal.span_singleton_pow,show (2:D)^2 = 4 by decide]
  have right : M 3 ^ 2 = M 3 := by
    rw [M,Ideal.span_singleton_pow]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem];exact (Ideal.mem_span_singleton.mpr ⟨3,by decide⟩)
    rw [Ideal.span_singleton_le_iff_mem];exact (Ideal.mem_span_singleton.mpr ⟨3,by decide⟩)
  have van : M 4 * M 3 = ⊥ := by
    rw [M,M,Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_bot]
    decide
  refine ⟨fun I => ⟨fun h => ?_,?_⟩,left,right,van,?_⟩
  · obtain ⟨p,hp,hd,rfl⟩ := (residues (n:=12) (by decide) I).mp h
    have le := Nat.le_of_dvd (by decide : 0 < 12) hd
    have cases : ∀ n : Fin 13, n.val.Prime → n.val ∣ 12 → n.val = 2 ∨ n.val = 3 := by decide
    rcases cases ⟨p,by omega⟩ hp hd with h|h
    · change p = 2 at h
      subst p; exact Or.inl rfl
    change p = 3 at h
    subst p; exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact two
    exact three
  have le : M 4 ⊓ M 3 ≤ ⊥ := by
    have pair : IsCoprime (M 4) (M 3) := by
      rw [←left,←right]
      apply coprime two three
      intro h
      have hm : (2:D) ∈ M 3 := h ▸ (Ideal.subset_span (by simp) : (2:D) ∈ M 2)
      exact (by decide : ¬ ∃ x : D, 2 = 3*x) (Ideal.mem_span_singleton.mp hm)
    rw [← Ideal.mul_eq_inf_of_isCoprime pair,van]
  rw [IsArtinianRing.nilradical_pow_eq_iInf]
  apply le_bot_iff.mp
  apply le_trans _ le
  refine le_inf ?_ ?_
  · rw [←left]
    exact iInf_le _ (⟨M 2,two⟩ : MaximalSpectrum D)
  rw [←right]
  exact iInf_le _ (⟨M 3,three⟩ : MaximalSpectrum D)

def modPair (x : D) : ZMod 4 × ZMod 3 := (x.val,x.val)
def joinPair (x : ZMod 4 × ZMod 3) : D := 9*x.1.val + 4*x.2.val

def modFirst (x : D) : ZMod 2 × ZMod 3 := (x.val,x.val)

theorem lost :
    (∀ x : D, x ∈ nilradical D ↔ x = 0 ∨ x = 6) ∧ (6:D) ^ 2 = 0 ∧
    (6:D) ≠ 0 ∧ modFirst 6 = (0,0) ∧ modPair 6 = (2,0) := by
  let : IsArtinianRing D := isArtinian_of_finite
  have eq : nilradical D = M 2 ⊓ M 3 := by
    rw [IsArtinianRing.nilradical_eq_iInf]
    have h := idealsTwelve.1
    apply le_antisymm
    · exact le_inf (iInf_le _ (⟨M 2,(h _).mpr (.inl rfl)⟩ : MaximalSpectrum D))
        (iInf_le _ (⟨M 3,(h _).mpr (.inr rfl)⟩ : MaximalSpectrum D))
    refine le_iInf fun P => ?_
    rcases (h _).mp P.isMaximal with e|e
    · rw [e];exact inf_le_left
    rw [e];exact inf_le_right
  refine ⟨?_,by decide,by decide,by decide,by decide⟩
  rw [eq]
  simp only [Ideal.mem_inf,M,Ideal.mem_span_singleton,dvd_def]
  decide

theorem twelve :
    (∀ x : D, x ∈ nilradical D ↔ x = 0 ∨ x = 6) ∧ (6:D) ^ 2 = 0 ∧
    (6:D) ≠ 0 ∧ modFirst 6 = (0,0) ∧ modPair 6 = (2,0) ∧
    (∀ u v : ℤ, joinPair (u,v) = 9*(u:D)+4*(v:D)) ∧
    TwelveIdeals ∧ IsArtinianRing D ∧ nilradical D ^ 2 = ⊥ ∧
    (∀ M : MaximalSpectrum D, IsArtinianRing (D ⧸ M.asIdeal^2) ∧ Local (D ⧸ M.asIdeal^2)) ∧
    (∃ e : D ≃+* ZMod 4 × ZMod 3, (∀ x, e x = modPair x) ∧ ∀ x, e.symm x = joinPair x) ∧
    modPair 4 = (0,1) ∧ modPair 8 = (0,2) ∧ joinPair (1,2) = 5 ∧
    (4:D) ∣ 8 ∧ (8:D) ∣ 4 ∧ ¬ IsUnit (2:D) ∧ IsUnit (5:D) ∧ (8:D) = 5*4 := by
  let ar : IsArtinianRing D := isArtinian_of_finite
  have hz := idealsTwelve.2.2.2.2
  have fs := ((decomposition D).2.2.2 2 (by decide) hz).2
  let e : D ≃+* ZMod 4 × ZMod 3 := ZMod.chineseRemainder (m:=4) (n:=3) (by decide)
  have ev (x : D) : e x = modPair x := by
    calc
      _ = e (x.val : D) := by rw [ZMod.natCast_zmod_val]
      _ = _ := by rw [map_natCast];rfl
  have iv (x : ZMod 4 × ZMod 3) : e.symm x = joinPair x := by
    apply e.injective
    rw [e.apply_symm_apply,ev]
    exact (by decide : ∀ y, y = modPair (joinPair y)) x
  have anyRep (u v : ℤ) : joinPair (u,v) = 9*(u:D)+4*(v:D) := by
    rw [←iv]
    apply e.injective
    rw [e.apply_symm_apply,map_add,map_mul,map_mul,map_intCast,map_intCast,ev,ev]
    rw [show modPair 9 = (1,0) by decide,show modPair 4 = (0,1) by decide]
    ext <;> simp
  have unitPair : IsUnit ((1,2) : ZMod 4 × ZMod 3) :=
    IsUnit.of_mul_eq_one (1,2) (by decide)
  have unit : IsUnit (5:D) := by
    have hu := unitPair.map e.symm
    rw [iv,show joinPair (1,2) = 5 by decide] at hu
    exact hu
  have transferEq : (8:D) = 5*4 := by
    apply e.injective
    rw [map_mul,ev,ev,ev]
    decide
  obtain ⟨a,b,c,d,f⟩ := lost
  exact ⟨a,b,c,d,f,anyRep,idealsTwelve,ar,hz,fs,⟨e,ev,iv⟩,by decide,by decide,by decide,
    ⟨2,by decide⟩,⟨2,by decide⟩,mt (ZMod.isUnit_iff_coprime 2 12).mp (by decide),unit,transferEq⟩
end Arche.ArtinianProducts
