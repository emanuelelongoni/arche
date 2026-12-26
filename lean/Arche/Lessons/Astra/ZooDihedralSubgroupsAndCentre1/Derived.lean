import Arche.Lessons.Astra.ZooDihedralGroups1.Presentation
import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Shared
namespace Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Derived
open Arche.Lessons.Astra.ZooDihedralGroups1.Presentation DihedralGroup Subgroup
open scoped commutatorElement
variable {n : ℕ}
local notation "D" => DihedralGroup n
local notation "a" => (r (1 : ZMod n))
local notation "b" => (sr (0 : ZMod n))


def R (m d : ℕ) := zpowers ((r 1 : DihedralGroup m)^d)

instance normal (d : ℕ) : (R n d).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨i,rfl⟩ g
  have h : g * (a^d) * g⁻¹ = a^d ∨ g * (a^d) * g⁻¹ = (a^d)⁻¹ := by
    cases g with
    | r j => left; rw [r_one_pow,inv_r,r_mul_r,r_mul_r]; congr 1; abel
    | sr j => right; rw [r_one_pow,inv_sr,sr_mul_r,sr_mul_sr,inv_r]; congr 1; abel
  change g * (a^d)^i * g⁻¹ ∈ R n d
  rw [← conj_zpow]
  rcases h with e|e
  · rw [e]; exact zpow_mem_zpowers _ _
  · rw [e,inv_zpow]; exact inv_mem (zpow_mem_zpowers _ _)

lemma size [NeZero n] {d : ℕ} (hd : d ∣ n) :
    Nat.card (R n d) = n/d ∧ Nat.card (D ⧸ R n d) = 2*d := by
  have h : Nat.card (R n d) = n/d := by
    rw [R,Nat.card_zpowers,orderOf_pow,orderOf_r_one,Nat.gcd_eq_right hd]
  refine ⟨h,?_⟩
  have t := (R n d).index_mul_card
  rw [index_eq_card,h,DihedralGroup.nat_card] at t
  apply mul_right_cancel₀ (Nat.ne_of_gt (Nat.div_pos
    (Nat.le_of_dvd (NeZero.pos n) hd) (Nat.pos_of_dvd_of_pos hd (NeZero.pos n))))
  rw [t,mul_assoc,Nat.mul_div_cancel' hd]

lemma quotient [NeZero n] {d : ℕ} (hd : d ∣ n) :
    ∃ e : (D ⧸ R n d) ≃* DihedralGroup d, e ↑a = r 1 ∧ e ↑b = sr 0 := by
  let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos n)).ne'⟩
  let q := QuotientGroup.mk' (R n d)
  have gen : Gen (q a) (q b) := by
    unfold Gen
    have le : (⊤ : Subgroup D) ≤ (closure {q a,q b}).comap q := by
      rw [← (polygon n).1,closure_le]
      rintro x hx
      change q x ∈ closure {q a,q b}
      apply Subgroup.subset_closure
      rcases hx with rfl|rfl <;> simp
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (R n d) y
    exact le (mem_top x)
  have h := (polygon n).2
  have laws : Laws d (q a) (q b) := by
    refine ⟨?_,?_,?_⟩
    · rw [← map_pow,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
      exact mem_zpowers _
    · rw [← map_pow,h.2.1,map_one]
    · rw [← map_mul,← map_mul,h.2.2,map_inv]
  obtain ⟨_,_,_,_,_,⟨f,hf,_,_,_,_,bij,_⟩,_⟩ := direct_result gen laws
  let e := MulEquiv.ofBijective f (bij.mp (size hd).2)
  exact ⟨e.symm,e.symm_apply_eq.mpr hf.1.symm,e.symm_apply_eq.mpr hf.2.symm⟩

lemma square_normal_form :
    R n 2 = R n (Nat.gcd 2 n) := by
  unfold R
  rw [← zpow_natCast,← zpow_natCast,Subgroup.zpowers_eq_zpowers_iff',orderOf_r_one]
  change Nat.gcd 2 n = Nat.gcd (Nat.gcd 2 n) n
  exact (Nat.gcd_eq_left (Nat.gcd_dvd_right _ _)).symm

lemma derived [NeZero n] :
    _root_.commutator D = R n 2 := by
  refine le_antisymm ?_ ?_
  · rw [square_normal_form]
    obtain ⟨e,_,_⟩ := quotient (Nat.gcd_dvd_right 2 n)
    have : NeZero (Nat.gcd 2 n) := ⟨(Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) (by decide)).ne'⟩
    have sm : Nat.gcd 2 n ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left _ _)
    refine Subgroup.commutator_le.mpr (fun x _ y _ => ?_)
    rw [← QuotientGroup.eq_one_iff,← QuotientGroup.mk'_apply]
    apply e.injective
    rw [map_one,map_commutatorElement,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact Shared.small sm _ _
  · have he : ⁅a,b⁆ = a^2 := by
      rw [commutatorElement_def,r_mul_sr,inv_r,inv_sr,sr_mul_r,sr_mul_sr,sq,r_mul_r]
      congr 1; abel
    rw [R,zpowers_le,← he]
    exact Subgroup.commutator_mem_commutator (mem_top _) (mem_top _)


local notation "C₂" => Multiplicative (ZMod 2)
local notation "V₄" => (C₂ × C₂)

lemma one : Nonempty (DihedralGroup 1 ≃* C₂) :=
  ⟨mulEquivOfPrimeCardEq (p := 2) DihedralGroup.nat_card (Nat.card_zmod 2)⟩

lemma four : Nonempty (DihedralGroup 2 ≃* V₄) := by
  let e : DihedralGroup 2 ≃ V₄ := {
    toFun := fun g => match g with
      | r i => (Multiplicative.ofAdd i,1)
      | sr i => (Multiplicative.ofAdd i,Multiplicative.ofAdd 1)
    invFun := fun p => if p.2 = 1 then r p.1.toAdd else sr p.1.toAdd
    left_inv := by rintro (i|i) <;> simp
    right_inv := by
      rintro ⟨i,j⟩
      rcases (show ∀ k : C₂, k = 1 ∨ k = Multiplicative.ofAdd 1 by decide) j with rfl|rfl <;>
        simp }
  refine ⟨{e with map_mul' := ?_}⟩
  rintro (i|i) (j|j) <;> revert i j <;> decide

lemma center_quotient [NeZero n] (hn : Even n) (h : 4 ≤ n) :
    Nonempty ((D ⧸ center D) ≃* DihedralGroup (n/2)) := by
  have he : center D = R n (n/2) := by
    rw [center_eq_closure_of_even_ne_two hn (by omega),R,r_one_pow]
  obtain ⟨e,_,_⟩ := quotient (show n/2 ∣ n by
    obtain ⟨k,hk⟩ := hn
    exact ⟨2,by omega⟩)
  exact ⟨(QuotientGroup.quotientMulEquivOfEq he).trans e⟩

lemma odd_case [NeZero n] (hn : Odd n) :
    _root_.commutator D = zpowers a ∧ Nonempty (Group.Abelianization D ≃* C₂) := by
  have h : _root_.commutator D = R n 1 := by
    rw [derived,square_normal_form,hn.coprime_two_left.gcd_eq_one]
  obtain ⟨e,_,_⟩ := quotient (one_dvd n)
  exact ⟨by simpa [R] using h,⟨((QuotientGroup.quotientMulEquivOfEq h).trans e).trans
    one.some⟩⟩

lemma even_case [NeZero n] (hn : Even n) :
    (_root_.commutator D).relIndex (zpowers a) = 2 ∧ Nonempty (Group.Abelianization D ≃* V₄) := by
  have hd := even_iff_two_dvd.mp hn
  obtain ⟨e,_,_⟩ := quotient hd
  refine ⟨?_,⟨((QuotientGroup.quotientMulEquivOfEq derived).trans e).trans four.some⟩⟩
  rw [derived,R,← zpow_natCast,Subgroup.relIndex_zpowers_zpow,orderOf_r_one]
  exact Nat.gcd_eq_left hd


theorem certificate [NeZero n] :
    (∀ d : ℕ, d ∣ n → (R n d).Normal ∧ Nat.card (R n d) = n/d ∧
      Nat.card (D ⧸ R n d) = 2*d ∧
      ∃ e : (D ⧸ R n d) ≃* DihedralGroup d, e ↑a = r 1 ∧ e ↑b = sr 0) ∧
    (R n 1 = zpowers a ∧ Nonempty ((D ⧸ R n 1) ≃* C₂)) ∧
    (Even n → 4 ≤ n → Nonempty ((D ⧸ center D) ≃* DihedralGroup (n/2))) ∧
    _root_.commutator D = zpowers (a^2) ∧
    (Odd n → _root_.commutator D = zpowers a ∧ Nonempty (Group.Abelianization D ≃* C₂)) ∧
    (Even n → (_root_.commutator D).relIndex (zpowers a) = 2 ∧
      Nonempty (Group.Abelianization D ≃* V₄)) := by
  obtain ⟨e,_,_⟩ := quotient (one_dvd n)
  exact ⟨fun d hd => ⟨normal d,(size hd).1,(size hd).2,quotient hd⟩,
    ⟨by simp [R],⟨e.trans one.some⟩⟩,center_quotient,derived,odd_case,even_case⟩

end Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Derived

