import Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement1.Game
import Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement1.Maximal

namespace Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement3.Answer
open Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement1
open Game Ideal

theorem generate {R : Type} [CommRing R] [IsDomain R] (I : Ideal R)
    (sq : I * I = Ideal.span {(2:R)}) (two : (2:R) ≠ 0) (a b : R)
    (ha : a ∈ I) (hb : b ∈ I) :
    Ideal.span {a,b} = I ↔ ¬ ∃ P : Ideal R, P.IsMaximal ∧ a ∈ P*I ∧ b ∈ P*I := by
  let J := Ideal.span ({a,b} : Set R)
  have pair (K : Ideal R) : J ≤ K ↔ a ∈ K ∧ b ∈ K := by
    simp [J, Ideal.span_le, Set.insert_subset_iff]
  have cancel (A B : Ideal R) (h : A * I ≤ B * I) : A ≤ B := by
    have hh : A * I * I ≤ B * I * I := Ideal.mul_mono h le_rfl
    rw [mul_assoc, mul_assoc, sq] at hh
    exact (Ideal.span_singleton_mul_left_mono two).mp hh
  constructor
  · rintro h ⟨P, hP, h₁, h₂⟩
    have hle := (pair (P * I)).mpr ⟨h₁, h₂⟩
    change J = I at h
    rw [h] at hle
    exact hP.ne_top (top_unique (cancel ⊤ P (by simpa using hle)))
  · intro hn
    have ji : J * I ≤ Ideal.span {(2:R)} := sq ▸ Ideal.mul_mono ((pair I).mpr ⟨ha,hb⟩) le_rfl
    let D : Ideal R := Submodule.comap (LinearMap.mul R R 2) (J * I)
    have eq : J * I = Ideal.span {(2:R)} * D := by
      apply (Ideal.eq_span_singleton_mul _ _).mpr
      refine ⟨?_, fun _ hz => hz⟩
      intro z hz
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (ji hz)
      exact ⟨y, show 2 * y ∈ J * I from hy ▸ hz, hy.symm⟩
    have fac : J = D * I := by
      rw [mul_comm _ D, ← sq, ← mul_assoc] at eq
      exact le_antisymm (cancel _ _ eq.le) (cancel _ _ eq.ge)
    have top : D = ⊤ := by
      by_contra h
      obtain ⟨P, hp, le⟩ := Ideal.exists_le_maximal D h
      exact hn ⟨P, hp, (pair (P * I)).mp (fac.le.trans (Ideal.mul_mono le le_rfl))⟩
    simpa [top, J] using fac


local instance : IsDomain R := by
  let : NoZeroDivisors R := ⟨by
    intro x y h
    have e := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero,
      Zsqrtd.norm_eq_zero_iff (by decide : (-5:ℤ) < 0),
      Zsqrtd.norm_eq_zero_iff (by decide : (-5:ℤ) < 0)] at e
    exact e⟩
  exact NoZeroDivisors.to_isDomain _

open Module

private def coords : R ≃+ (Fin 2 → ℤ) where
  toFun a := ![a.re, a.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' a b := by funext i; fin_cases i <;> rfl

private noncomputable def basis : Basis (Fin 2) ℤ R :=
  (Pi.basisFun ℤ (Fin 2)).map coords.toIntLinearEquiv.symm

theorem principal (a : R) (ha : a ≠ 0) : (Ideal.span {a}).toAddSubgroup.index = a.norm.natAbs := by
  rw [AddSubgroup.index_eq_natAbs_det basis _ (Ideal.basisSpanSingleton basis ha)]
  change (basis.det (fun i => (Ideal.basisSpanSingleton basis ha i : R))).natAbs = _
  simp_rw [Ideal.basisSpanSingleton_apply]
  rw [Basis.det_apply, Matrix.det_fin_two]
  have re (x : R) : basis.repr x 0 = x.re := by
    simp only [basis, Basis.map_repr, LinearEquiv.symm_symm]
    rfl
  have im (x : R) : basis.repr x 1 = x.im := by
    simp only [basis, Basis.map_repr, LinearEquiv.symm_symm]
    rfl
  have b0 : basis 0 = (⟨1,0⟩ : R) := by
    rw [basis, Basis.map_apply, Pi.basisFun_apply]
    change (⟨Pi.single (M := fun _ : Fin 2 => ℤ) (0 : Fin 2) (1:ℤ) 0,
      Pi.single (M := fun _ : Fin 2 => ℤ) (0 : Fin 2) (1:ℤ) 1⟩ : R) = _
    simp
  have b1 : basis 1 = (⟨0,1⟩ : R) := by
    rw [basis, Basis.map_apply, Pi.basisFun_apply]
    change (⟨Pi.single (M := fun _ : Fin 2 => ℤ) (1 : Fin 2) (1:ℤ) 0,
      Pi.single (M := fun _ : Fin 2 => ℤ) (1 : Fin 2) (1:ℤ) 1⟩ : R) = _
    simp
  simp only [Basis.toMatrix_apply, re, im, b0, b1]
  congr 1
  simp [Zsqrtd.norm_def]


lemma identify : I = Maximal.J 2 (-1) := by
  rw [← Maximal.JA]
  rfl

lemma index_two : I.toAddSubgroup.index = 2 := by
  rw [identify,Maximal.ker 2 (-1) (by decide)]
  let f := Maximal.ev 2 (-1) (by decide)
  have hs : Function.Surjective f := by
    intro x
    exact ⟨↑x.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  change Nat.card (R ⧸ RingHom.ker f) = 2
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, Nat.card_eq_fintype_card]
  decide

def s : R := ⟨0,1⟩

lemma ten : I.IsMaximal ∧ (span {s}).IsMaximal ∧ (10:R) ∈ I * I ∧
    (10:R) ∈ span {s} * I := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [identify]
    exact Maximal.maximal 2 (-1) (by decide)
  · have h : Maximal.J 5 0 = span {s} := by
      simp only [Maximal.J,Int.cast_zero,sub_zero,Nat.cast_ofNat]
      exact span_pair_eq_span_right_iff_dvd.mpr ⟨-s,by decide⟩
    rw [← h]
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact Maximal.maximal 5 0 (by decide)
  · rw [square]
    exact mem_span_singleton.mpr ⟨5,by decide⟩
  · have h : (2:R) ∈ I := subset_span (by simp)
    have e : (10:R) = s * (-s * 2) := by decide
    rw [e]
    exact mul_mem_mul (subset_span (by simp)) (I.mul_mem_left _ h)

theorem certificate (a b : R) (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ 0) :
    (span {a,b} = I ↔ ¬ ∃ P : Ideal R, P.IsMaximal ∧ a ∈ P*I ∧ b ∈ P*I) ∧
    (span {a}).toAddSubgroup.relIndex I.toAddSubgroup = a.norm.natAbs / 2 ∧
    2 * (span {a}).toAddSubgroup.relIndex I.toAddSubgroup = a.norm.natAbs ∧
    I.IsMaximal ∧ (span {s}).IsMaximal ∧ (10:R) ∈ I * I ∧
    (10:R) ∈ span {s} * I := by
  have h : (span {a}).toAddSubgroup ≤ I.toAddSubgroup := by
    change span {a} ≤ I
    rwa [span_singleton_le_iff_mem]
  have j := AddSubgroup.relIndex_mul_index h
  rw [index_two,principal a hne] at j
  exact ⟨generate I square (by decide) a b ha hb,by omega,by omega,ten⟩

end Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement3.Answer
