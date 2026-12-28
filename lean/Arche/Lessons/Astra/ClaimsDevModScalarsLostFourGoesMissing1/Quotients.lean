import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing1.Quotients
set_option autoImplicit false
open Submodule LinearMap


variable {B : Type} [AddCommGroup B]

/-- The submodule nB and the map induced by inclusion after reducing modulo n. -/
def multiples (B : Type) [AddCommGroup B] (n : ℕ) : Submodule ℤ B :=
  LinearMap.range (LinearMap.lsmul ℤ B (n : ℤ))

lemma mem_mult (n : ℕ) (b : B) : b ∈ multiples B n ↔ ∃ x : B, (n : ℤ) • x = b := Iff.rfl

def reduce (A : Submodule ℤ B) (n : ℕ) : (A ⧸ multiples A n) →ₗ[ℤ] (B ⧸ multiples B n) :=
  (multiples A n).mapQ (multiples B n) A.subtype (by
    intro a ha
    obtain ⟨x,rfl⟩ := (mem_mult n a).mp ha
    exact (mem_mult n _).mpr ⟨x.val,rfl⟩)

lemma killed (A : Submodule ℤ B) (n : ℕ) (a : A) :
    reduce A n (Submodule.Quotient.mk a) = 0 ↔ ∃ x : B, (n : ℤ) • x = a.val := by
  rw [reduce,mapQ_apply,Submodule.Quotient.mk_eq_zero,mem_mult]
  rfl

lemma criterion (A : Submodule ℤ B) (n : ℕ) :
    Function.Injective (reduce A n) ↔
    ∀ a : A, ∀ b : B, (n : ℤ) • b = a.val → ∃ x : A, (n : ℤ) • x = a := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h a b hb
    exact (mem_mult n _).mp ((Submodule.Quotient.mk_eq_zero _).mp
      (h _ ((killed A n a).mpr ⟨b,hb⟩)))
  · intro h z hz
    obtain ⟨a,rfl⟩ := (Submodule.Quotient.mk_surjective _ z)
    obtain ⟨b,hb⟩ := (killed A n a).mp hz
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_mult n _).mpr (h a b hb))

def pair : Submodule ℤ (ZMod 4) := LinearMap.ker (LinearMap.lsmul ℤ (ZMod 4) 2)

lemma pair_mem : ∀ x : ZMod 4, x ∈ pair ↔ x = 0 ∨ x = 2 := by
  change ∀ x : ZMod 4, (2:ℤ) • x = 0 ↔ x = 0 ∨ x = 2
  decide

def axis : Submodule ℤ (ℤ × ZMod 2) := LinearMap.ker (LinearMap.snd ℤ ℤ (ZMod 2))

lemma m5 :
    (∀ x : ZMod 4, x ∈ pair ↔ x = 0 ∨ x = 2) ∧
    ¬Function.Injective (reduce pair 2) ∧
    (∀ b : ℤ × ZMod 2, b ∈ axis ↔ b.2 = 0) ∧
    (∀ n : ℕ, 1 ≤ n → Function.Injective (reduce axis n)) ∧
    addOrderOf (Submodule.Quotient.mk (p := axis) (0,1)) = 2 := by
  refine ⟨pair_mem,?_,fun _ => Iff.rfl,?_,?_⟩
  · intro h
    let a : pair := ⟨2,(pair_mem 2).mpr (Or.inr rfl)⟩
    obtain ⟨x,hx⟩ := (criterion pair 2).mp h a 1 (by change (2:ℤ) • (1:ZMod 4) = 2; decide)
    have hzero : (2:ℤ) • x.val = 0 := x.property
    have H : (2:ℤ) • x.val = 2 := congrArg Subtype.val hx
    exact (by decide : (2:ZMod 4) ≠ 0) (H.symm.trans hzero)
  · intro n _
    rw [criterion]
    intro a b hb
    refine ⟨⟨(b.1,0),rfl⟩,Subtype.ext (Prod.ext (by have h := congrArg Prod.fst hb; exact h) ?_)⟩
    change (n:ℤ) • (0:ZMod 2) = a.val.2
    exact (smul_zero _).trans (show a.val.2 = 0 from a.property).symm
  · apply addOrderOf_eq_prime
    · rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero]
      change (2:ℕ) • (1:ZMod 2) = 0
      decide
    · rw [Ne,Submodule.Quotient.mk_eq_zero]
      exact one_ne_zero (α := ZMod 2)

end Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing1.Quotients

namespace Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing1.Quotients
set_option autoImplicit false
open Submodule

def line (c : ℤ) := Submodule.span ℤ ({(2,c)} : Set (ℤ × ℤ))

def point (c k : ℤ) : line c :=
  ⟨k • ((2:ℤ),c),mem_span_singleton.mpr ⟨k,rfl⟩⟩

lemma all_points (c : ℤ) (a : line c) : ∃ k : ℤ, a = point c k := by
  obtain ⟨k,hk⟩ := mem_span_singleton.mp a.property
  exact ⟨k,Subtype.ext hk.symm⟩

lemma coords (c k : ℤ) : (point c k).val = (k*2,k*c) := by
  simp [point,Prod.smul_mk]

lemma point_multiple (c j k : ℤ) (n : ℕ) :
    (n:ℤ) • point c j = point c k ↔ (n:ℤ)*j = k := by
  constructor
  · intro h
    have H := congrArg Subtype.val h
    change (n:ℤ) • (point c j).val = (point c k).val at H
    rw [coords,coords,Prod.smul_mk,smul_eq_mul,smul_eq_mul] at H
    exact mul_right_cancel₀ (by norm_num : (2:ℤ) ≠ 0)
      ((mul_assoc _ _ _).trans (congrArg Prod.fst H))
  · rintro rfl
    apply Subtype.ext
    exact (mul_smul (n:ℤ) j ((2:ℤ),c)).symm

def hour (n : ℕ) (k : ℤ) : (line 4 ⧸ multiples (line 4) n) :=
  Submodule.Quotient.mk (point 4 k)

lemma zero_hour (n : ℕ) (k : ℤ) : hour n k = 0 ↔ ∃ j : ℤ, (n:ℤ)*j = k := by
  rw [hour,Submodule.Quotient.mk_eq_zero,mem_mult]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨j,rfl⟩ := all_points 4 a
    exact ⟨j,(point_multiple _ _ _ _).mp h⟩
  · rintro ⟨j,h⟩
    exact ⟨point 4 j,(point_multiple _ _ _ _).mpr h⟩

lemma hour_add (n : ℕ) (k j : ℤ) : hour n (k+j) = hour n k + hour n j := by
  have H : point 4 (k+j) = point 4 k + point 4 j :=
    Subtype.ext (add_smul k j ((2:ℤ),4))
  rw [hour,H,Submodule.Quotient.mk_add]
  rfl

lemma lost_iff (n : ℕ) (k : ℤ) :
    reduce (line 4) n (hour n k) = 0 ↔ ∃ x : ℤ, (n:ℤ)*x = 2*k := by
  rw [hour,killed,coords]
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    refine ⟨x,?_⟩
    rw [mul_comm 2 k]
    have H := congrArg Prod.fst h
    exact H
  · rintro ⟨x,h⟩
    refine ⟨(x,2*x),?_⟩
    rw [Prod.smul_mk,smul_eq_mul,smul_eq_mul]
    exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

lemma primitive (n : ℕ) : Function.Injective (reduce (line 3) n) := by
  rw [criterion]
  intro a b hb
  obtain ⟨k,rfl⟩ := all_points 3 a
  obtain ⟨x,y⟩ := b
  rw [coords,Prod.smul_mk,smul_eq_mul,smul_eq_mul,Prod.mk.injEq] at hb
  exact ⟨point 3 (y-x),(point_multiple _ _ _ _).mpr (by linarith [hb.1,hb.2])⟩


lemma odd_case {n : ℕ} (h : Odd n) : Function.Injective (reduce (line 4) n) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨k,rfl⟩ := all_points 4 a
  obtain ⟨x,hx⟩ := (lost_iff n k).mp hz
  obtain ⟨m,hm⟩ := h
  have hn : (n:ℤ) = 2*m+1 := by exact_mod_cast hm
  apply (zero_hour n k).mpr
  refine ⟨k-m*x,?_⟩
  linear_combination k * hn - m * hx

lemma even_case {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    hour n (↑(n/2 : ℕ)) ≠ 0 ∧
    ∀ z, reduce (line 4) n z = 0 ↔ z = 0 ∨ z = hour n (↑(n/2 : ℕ)) := by
  have hn' : 0 < (n:ℤ) := by omega
  have H : (n:ℤ) = 2 * ↑(n/2 : ℕ) := by
    obtain ⟨m,hm⟩ := he
    omega
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (zero_hour _ _).mp h
    have H' : (n:ℤ) * (2*j) = (n:ℤ) * 1 := by linarith
    have := mul_left_cancel₀ hn'.ne' H'
    omega
  intro z
  constructor
  · intro hz
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨k,rfl⟩ := all_points 4 a
    obtain ⟨x,hx⟩ := (lost_iff n k).mp hz
    rcases Int.even_or_odd x with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact Or.inl ((zero_hour n k).mpr ⟨j,by linarith⟩)
    · right
      change hour n k = _
      have e : k = (n:ℤ)*j + ↑(n/2 : ℕ) := by linarith
      rw [e,hour_add,(zero_hour _ _).mpr ⟨j,rfl⟩,zero_add]
  · rintro (rfl|rfl)
    · exact map_zero _
    · exact (lost_iff n _).mpr ⟨1,by simpa using H⟩

theorem m4 (n : ℕ) (hn : 1 ≤ n) :
    (Function.Injective (reduce (line 4) n) ↔ Odd n) ∧
    (Even n → hour n (↑(n/2 : ℕ)) ≠ 0 ∧
      ∀ z, reduce (line 4) n z = 0 ↔ z = 0 ∨ z = hour n (↑(n/2 : ℕ))) ∧
    Function.Injective (reduce (line 3) n) := by
  refine ⟨⟨?_,odd_case⟩,even_case hn,primitive n⟩
  intro hi
  by_contra ho
  obtain ⟨h0,h⟩ := even_case hn (Nat.not_odd_iff_even.mp ho)
  exact h0 (hi (((h _).mpr (Or.inr rfl)).trans (map_zero _).symm))

end Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing1.Quotients
