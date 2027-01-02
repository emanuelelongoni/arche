import Mathlib

namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Eight

open Equiv Equiv.Perm Subgroup

abbrev A := alternatingGroup (Fin 8)

def kind (t : Multiset ℕ) := Finset.univ.filter fun g : A => g.val.cycleType = t

lemma kinds (x : A) : orderOf x = 2 ↔
    x.val.cycleType = {2,2} ∨ x.val.cycleType = {2,2,2,2} := by
  have eq : orderOf x = x.val.cycleType.lcm :=
    (Subgroup.orderOf_mk _ _).trans (lcm_cycleType _).symm
  constructor
  · intro h
    have ho : orderOf x.val = 2 := (Subgroup.orderOf_mk _ _).symm.trans h
    obtain ⟨i,hi⟩ := cycleType_prime_order (σ := x.val) (by rw [ho]; decide)
    rw [ho] at hi
    have bound : x.val.cycleType.sum ≤ 8 := by
      rw [sum_cycleType]
      exact (Finset.card_le_univ _).trans (by simp)
    have signx := mem_alternatingGroup.mp x.property
    rw [sign_of_cycleType,hi] at signx
    rw [hi,Multiset.sum_replicate,smul_eq_mul] at bound
    rw [hi]
    have : i ≤ 3 := by omega
    interval_cases i
    · exact False.elim ((by decide : (-1 : ℤˣ)^3 ≠ 1) signx)
    · left; rfl
    · exact False.elim ((by decide : (-1 : ℤˣ)^9 ≠ 1) signx)
    · right; rfl
  · intro h
    rw [eq]
    rcases h with h | h <;> rw [h] <;> decide

lemma conjugacy (x y : A) (h : orderOf x = 2) :
    IsConj x y ↔ x.val.cycleType = y.val.cycleType := by
  refine ⟨fun e => isConj_iff_cycleType_eq.mp ?_,?_⟩
  · obtain ⟨g,hg⟩ := isConj_iff.mp e
    exact isConj_iff.mpr ⟨g.val,congrArg Subtype.val hg⟩
  intro eq
  obtain ⟨π,hπ⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr eq)
  rcases Int.units_eq_one_or (sign π) with e|e
  · exact isConj_iff.mpr ⟨⟨π,mem_alternatingGroup.mpr e⟩,Subtype.ext hπ⟩
  have nt : ¬ centralizer {x.val} ≤ alternatingGroup (Fin 8) := by
    intro c
    have odd := (centralizer_le_alternating_iff.mp c).1 2
    have mem : 2 ∈ x.val.cycleType := by
      rcases (kinds x).mp h with k|k <;> simp [k]
    exact (by decide : ¬Odd 2) (odd mem)
  obtain ⟨σ,hs,hn⟩ := Set.not_subset.mp nt
  have es := (Int.units_eq_one_or (sign σ)).resolve_left (mt mem_alternatingGroup.mpr hn)
  have he : σ * x.val = x.val * σ := (mem_centralizer_singleton_iff.mp hs).eq
  refine isConj_iff.mpr ⟨⟨π*σ,by rw [mem_alternatingGroup,map_mul,e,es,Int.units_mul_self]⟩,
    Subtype.ext ?_⟩
  change π*σ*x.val*(π*σ)⁻¹ = y.val
  rw [mul_assoc π σ,he,← mul_assoc,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,hπ]

lemma counts : (kind {2,2}).card = 210 ∧ (kind {2,2,2,2}).card = 105 := by
  unfold kind
  constructor <;> rw [AlternatingGroup.card_of_cycleType,Fintype.card_fin] <;> decide

theorem orders : (∃ x : A, orderOf x = 6) ∧ (∃ x : A, orderOf x = 15) := by
  have pos (t : Multiset ℕ) (n : ℕ) (h : 0 < (kind t).card) (ht : t.lcm = n) :
      ∃ x : A, orderOf x = n := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp h
    have e := (Finset.mem_filter.mp hx).2
    exact ⟨x,(Subgroup.orderOf_mk _ _).trans ((lcm_cycleType _).symm.trans (by rw [e,ht]))⟩
  exact ⟨pos {3,2,2} 6 (by unfold kind; rw [AlternatingGroup.card_of_cycleType,Fintype.card_fin]; decide)
    (by decide),pos {3,5} 15 (by unfold kind; rw [AlternatingGroup.card_of_cycleType,Fintype.card_fin]; decide)
    (by decide)⟩

def Result : Prop :=
  Nat.card A = 20160 ∧ Nat.card {x : A // orderOf x = 2} = 315 ∧
  ∃ x y : A, orderOf x = 2 ∧ orderOf y = 2 ∧ ¬IsConj x y ∧
    (∀ z : A, orderOf z = 2 ↔ IsConj x z ∨ IsConj y z) ∧
    Nat.card {z : A // IsConj x z} = 210 ∧ Nat.card {z : A // IsConj y z} = 105

theorem result : Result := by
  classical
  have mem (x : A) (t : Multiset ℕ) : x ∈ kind t ↔ x.val.cycleType = t := by simp [kind]
  have diff : ({2,2} : Multiset ℕ) ≠ {2,2,2,2} := by decide
  have dis : Disjoint (kind {2,2}) (kind {2,2,2,2}) :=
    Finset.disjoint_left.mpr fun {x} hx hy => diff (((mem x _).mp hx).symm.trans ((mem x _).mp hy))
  obtain ⟨x,mx⟩ := Finset.card_pos.mp (counts.1.symm ▸ (by decide : 0 < 210) :
    0 < (kind {2,2}).card)
  obtain ⟨y,my⟩ := Finset.card_pos.mp (counts.2.symm ▸ (by decide : 0 < 105) :
    0 < (kind {2,2,2,2}).card)
  have ex := (mem _ _).mp mx
  have ey := (mem _ _).mp my
  have hx := (kinds x).mpr (.inl ex)
  have hy := (kinds y).mpr (.inr ey)
  refine ⟨?_,?_,x,y,hx,hy,?_,?_,?_,?_⟩
  · rw [nat_card_alternatingGroup,Nat.card_fin]; decide
  · have eq : Finset.univ.filter (fun x : A => orderOf x = 2) = kind {2,2} ∪ kind {2,2,2,2} := by
      ext z; simp [mem,kinds]
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,eq,Finset.card_union_of_disjoint dis,counts.1,counts.2]
  · rw [conjugacy x y hx,ex,ey]; exact diff
  · intro z
    rw [kinds,conjugacy x z hx,conjugacy y z hy,ex,ey,eq_comm,eq_comm (a := z.val.cycleType)]
  · have eq : Finset.univ.filter (IsConj x) = kind {2,2} := by
      ext z; simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem,conjugacy x z hx,ex,eq_comm]
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,eq,counts.1]
  · have eq : Finset.univ.filter (IsConj y) = kind {2,2,2,2} := by
      ext z; simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem,conjugacy y z hy,ey,eq_comm]
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,eq,counts.2]

end Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Eight
