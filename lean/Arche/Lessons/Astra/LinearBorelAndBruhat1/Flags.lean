import Mathlib
import Arche.Lessons.Catalogue.Sylow.GeneralLinearByOrder
import Arche.Lessons.Catalogue.Sylow.GeneralLinearByFlags

namespace Arche.Lessons.Astra.LinearBorelAndBruhat1.Flags
open Arche.Lessons.Catalogue.Sylow Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Matrix Subgroup Module
noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

theorem index_quot [Finite F] : (B F n).index =
    ∏ i ∈ Finset.range n, (Nat.card F ^ (i+1) - 1) / (Nat.card F - 1) := by
  apply mul_right_cancel₀ (Nat.card_pos (α := B F n)).ne'
  rw [Subgroup.index_mul_card,GeneralLinearByOrder.card_GL,card_B,
    ← mul_assoc, mul_comm _ (Nat.card F ^ (n * (n - 1) / 2))]
  congr 1
  rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => (Nat.div_mul_cancel ?_).symm
  simpa using Nat.sub_dvd_pow_sub_pow (Nat.card F) 1 (i+1)

theorem index_B [Finite F] : (B F n).index =
    ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i+1), Nat.card F ^ j := by
  rw [index_quot]
  exact Finset.prod_congr rfl fun i _ => quotient_eq_sum i

abbrev Flag (F : Type*) [Field F] (n : ℕ) := CompleteFlag F (Fin n → F) n

def insertDiag : (Fin n → F)ˣ →* GL (Fin n) F :=
  Units.map (Matrix.diagonalRingHom (Fin n) F).toMonoidHom

def T (F : Type*) [Field F] (n : ℕ) := (insertDiag (F := F) (n := n)).range

lemma diag_upper (d : (Fin n → F)ˣ) : insertDiag d ∈ B F n :=
  fun _ _ h => diagonal_apply_ne _ h.ne'

lemma diag_read (d : (Fin n → F)ˣ) :
    SharedS08Flags.diagonal (⟨insertDiag d,diag_upper d⟩ : B F n) = d :=
  Units.ext (funext fun i => Matrix.diagonal_apply_eq _ i)

lemma diag_inj : Function.Injective (insertDiag (F := F) (n := n)) := by
  intro u v huv
  rw [← diag_read u,← diag_read v]
  exact congrArg SharedS08Flags.diagonal (Subtype.ext huv)

lemma factors (b : B F n) : ∃! p : U F n × T F n, p.1.val * p.2.val = b.val := by
  let d := SharedS08Flags.diagonal b
  let t : B F n := ⟨insertDiag d,diag_upper d⟩
  have hu : (b*t⁻¹).val ∈ U F n := by
    rw [← SharedS08Flags.diagonal_eq_one,map_mul,map_inv,show SharedS08Flags.diagonal t = d from diag_read d]
    exact mul_inv_cancel _
  refine ⟨(⟨_,hu⟩,⟨insertDiag d,d,rfl⟩),?_,?_⟩
  · exact congrArg Subtype.val (inv_mul_cancel_right b t)
  · rintro ⟨⟨u,h⟩,⟨_,e,rfl⟩⟩ he
    change u * insertDiag e = b.val at he
    let u' : B F n := ⟨u,U_le_B h⟩
    have eq : u' * (⟨insertDiag e,diag_upper e⟩ : B F n) = b := Subtype.ext he
    have hd := congrArg SharedS08Flags.diagonal eq
    rw [map_mul,SharedS08Flags.diagonal_eq_one.mpr h,diag_read,one_mul] at hd
    change e = d at hd
    subst e
    exact Prod.ext (Subtype.ext (eq_mul_inv_of_mul_eq he)) rfl

lemma lowering (g : GL (Fin n) F) (hg : g ∈ B F n) :
    g ∈ U F n ↔ ∀ k : Fin n, ∀ v ∈ stdSpace F n (k.val+1),
      (g.val - 1) *ᵥ v ∈ stdSpace F n k.val := by
  constructor
  · intro hu k v hv
    have strict := GeneralLinearByOrder.strict_iff.mpr ⟨g,hu,rfl⟩
    apply mem_stdSpace.mpr
    intro i hi
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ≤ i
    · exact mul_eq_zero_of_left (strict i j hj) _
    · exact mul_eq_zero_of_right _ (mem_stdSpace.mp hv j (by omega))
  · intro h
    refine ⟨hg,fun k => ?_⟩
    have H := mem_stdSpace.mp (h k _ (single_mem_stdSpace (i := k) (by omega))) k le_rfl
    rw [mulVec_single_one, col_apply,Matrix.sub_apply,Matrix.one_apply_eq,sub_eq_zero] at H
    exact H

theorem borel (F : Type*) [Field F] (n : ℕ) :
    (∀ g : GL (Fin n) F,
      (g ∈ B F n ↔ g • std F n = std F n) ∧
      (g ∈ B F n ↔ ∀ k : Fin (n+1), ∀ v ∈ stdSpace F n k.val, g.val *ᵥ v ∈ stdSpace F n k.val)) ∧
    (∀ g : GL (Fin n) F, g ∈ T F n ↔ ∀ i j, i ≠ j → g.val i j = 0) ∧
    U F n ≤ B F n ∧ T F n ≤ B F n ∧ ((U F n).subgroupOf (B F n)).Normal ∧
    (∀ b : B F n, ∃! p : U F n × T F n, p.1.val * p.2.val = b.val) ∧
    (∀ g ∈ B F n, g ∈ U F n ↔ ∀ k : Fin n, ∀ v ∈ stdSpace F n (k.val+1),
      (g.val - 1) *ᵥ v ∈ stdSpace F n k.val) ∧
    (∀ [Finite F], Nat.card (U F n) = Nat.card F ^ (n*(n-1)/2) ∧
      Nat.card (T F n) = (Nat.card F - 1)^n ∧
      Nat.card (B F n) = (Nat.card F - 1)^n * Nat.card F ^ (n*(n-1)/2)) := by
  refine ⟨fun g => ⟨smul_std_iff.symm,?_⟩,?_,U_le_B,?_,?_,factors,lowering,?_⟩
  · exact ⟨fun h k _ hv => mulVec_mem_of_smul_eq (smul_std_iff.mpr h) k hv,
      fun h => smul_std_iff.mp (smul_eq_of_le h)⟩
  · intro g
    constructor
    · rintro ⟨d,rfl⟩ i j hij
      exact Matrix.diagonal_apply_ne _ hij
    · intro h
      have hb : g ∈ B F n := fun i j hij => h i j hij.ne'
      refine ⟨SharedS08Flags.diagonal (⟨g,hb⟩ : B F n),Units.ext ?_⟩
      ext i j
      by_cases hij : i = j
      · subst j
        exact Matrix.diagonal_apply_eq _ _
      · exact (Matrix.diagonal_apply_ne _ hij).trans (h i j hij).symm
  · rintro _ ⟨d,rfl⟩
    exact diag_upper d
  · rw [← ker_diagonal]
    infer_instance
  · intro _
    refine ⟨card_U,?_,card_B⟩
    rw [T,← Nat.card_congr (MonoidHom.ofInjective diag_inj).toEquiv,card_diagonals]

lemma cosets : ∃ e : (GL (Fin n) F ⧸ B F n) ≃ Flag F n,
    (∀ g : GL (Fin n) F, e (QuotientGroup.mk g) = g • std F n) ∧
    ∀ g : GL (Fin n) F, ∀ x, e (g • x) = g • e x := by
  have eq : B F n = MulAction.stabilizer (GL (Fin n) F) (std F n) :=
    SetLike.ext fun _ => smul_std_iff.symm
  rw [eq]
  let f := MulAction.ofQuotientStabilizer (GL (Fin n) F) (std F n)
  have bij : Function.Bijective f := by
    refine ⟨MulAction.injective_ofQuotientStabilizer _ _,?_⟩
    intro W
    obtain ⟨g,hg⟩ := exists_smul_std W
    exact ⟨QuotientGroup.mk g,hg⟩
  exact ⟨Equiv.ofBijective f bij,fun _ => rfl,MulAction.ofQuotientStabilizer_smul _ _⟩

lemma special (hn : 1 ≤ n) (W : Flag F n) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) F, g.toGL • std F n = W := by
  obtain ⟨g,hg⟩ := exists_smul_std W
  let i : Fin n := ⟨0,hn⟩
  let d := GeneralLinearGroup.diagonal (Pi.mulSingle i g.det⁻¹)
  have hd : d ∈ B F n := by
    intro j k h
    exact Matrix.diagonal_apply_ne _ h.ne'
  have dd : d.val.det = ↑(g.det⁻¹) := by
    unfold d
    rw [GeneralLinearGroup.coe_diagonal_apply,
      det_diagonal,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      simp [Pi.mulSingle_eq_of_ne hj]
  have det : (g*d).val.det = 1 := by
    rw [Units.val_mul,det_mul,dd]
    exact g.det.mul_inv
  let u : Matrix.SpecialLinearGroup (Fin n) F := ⟨(g*d).val,det⟩
  refine ⟨u,?_⟩
  rw [show u.toGL = g*d from Units.ext rfl,mul_smul,smul_std_iff.mpr hd,hg]

theorem flag_action (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    (∀ W : Flag F n, ∃ g : GL (Fin n) F, g • std F n = W) ∧
    (∀ W : Flag F n, ∃ g : Matrix.SpecialLinearGroup (Fin n) F, g.toGL • std F n = W) ∧
    (∀ g h : GL (Fin n) F, h • (g • std F n) = g • std F n ↔ g⁻¹ * h * g ∈ B F n) ∧
    (∃ e : (GL (Fin n) F ⧸ B F n) ≃ Flag F n,
      (∀ g : GL (Fin n) F, e (QuotientGroup.mk g) = g • std F n) ∧
      ∀ g : GL (Fin n) F, ∀ x, e (g • x) = g • e x) ∧
    (∀ [Finite F], Nat.card (Flag F n) = (B F n).index ∧
      (B F n).index = (∏ i ∈ Finset.range n, (Nat.card F ^ (i+1) - 1) / (Nat.card F - 1)) ∧
      (B F n).index = ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i+1), Nat.card F ^ j) := by
  refine ⟨exists_smul_std,special hn,?_,cosets,?_⟩
  · intro g h
    rw [← smul_std_iff,mul_smul,mul_smul,inv_smul_eq_iff]
  · intro _
    obtain ⟨e,_⟩ := cosets (F := F) (n := n)
    exact ⟨Nat.card_congr e.symm,index_quot,index_B⟩

end
end Arche.Lessons.Astra.LinearBorelAndBruhat1.Flags
