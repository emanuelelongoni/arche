import Arche.Lessons.Astra.GrpCrystalPatterns1.Rows
import Arche.Lessons.Astra.GrpCrystalPatterns1.Residues

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Threes
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Point Rows Lattices Negative Residues Arche.Lessons.Astra.GrpCrystalPatterns1.Positive Arche.Lessons.Astra.GrpCrystalPatterns1.Linear

variable {A : Orth} {v : ℂ}

/-- The subgroup (1 - ω)L. -/
def J : AddSubgroup ℂ where
  carrier := {u | ∃ w ∈ L .hex, w - R 3 w = u}
  zero_mem' := ⟨0,zero_mem _,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ma,rfl⟩ ⟨b,mb,rfl⟩
    exact ⟨_,add_mem ma mb,by rw [map_add]; abel⟩
  neg_mem' := by
    rintro _ ⟨a,ma,rfl⟩
    exact ⟨_,neg_mem ma,by rw [map_neg]; abel⟩

lemma scalar3 (z : ℂ) : R 3 z = ω*z := rfl

lemma kappa_trivial (h : v ∈ L .hex) : κ v - v ∈ J := by
  obtain ⟨⟨a,b⟩,rfl⟩ := h
  refine ⟨_,neg_mem (mul_int heω b),?_⟩
  simp only [lc_apply,P,Q,κ_apply,map_add,map_mul,map_intCast,map_one,conj_ω,scalar3]
  linear_combination (b:ℂ)*square_ω

lemma rot_trivial (m : A ∈ C 3) (h : v ∈ L .hex) : v - A v ∈ J := by
  obtain ⟨i,rfl⟩ := as_pow (by decide) m
  clear m
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_app,← sub_add_sub_cancel v ((R 3 ^ i) v)]
    exact add_mem ih ⟨_,stable .three (pow_mem (Subgroup.mem_zpowers _) _) h,rfl⟩

lemma trivial (m : A ∈ pointGroup Row.p31m.group) (h : v ∈ L .hex) : A v - v ∈ J := by
  rcases two_halves (rev_point .hex 3 κ 0) κ_sign (row_point .p31m).1 m with m|⟨B,bm,rfl⟩
  · rw [← neg_sub]; exact neg_mem (rot_trivial m h)
  · rw [mul_app,← sub_add_sub_cancel (B (κ v)) (κ v) v,← neg_sub (κ v) (B (κ v))]
    exact add_mem (neg_mem (rot_trivial bm (kappa_mem _ v h))) (kappa_trivial h)

lemma nontrivial : τ 1 - 1 ∉ J := by
  intro t
  have j : (3:ℂ) ∈ J := by
    refine ⟨_,add_mem (add_mem he1 he1) heω,?_⟩
    rw [scalar3]; linear_combination -square_ω
  have one : (1:ℂ) ∈ J := by
    convert add_mem t j using 1
    rw [τ_apply,map_one]; ring
  obtain ⟨w,m,p⟩ := one
  rw [scalar3] at p
  have e : w = h₃ := by linear_combination h₃*p-w*inv3
  exact third_not (e ▸ m)

theorem sep : ¬Iso Row.p31m.group Row.p3m1.group := by
  rintro ⟨φ⟩
  obtain ⟨E⟩ := extension (row_crystal _) (row_crystal _) φ
  have lat (z : ℂ) : E.F z ∈ L .hex ↔ z ∈ L .hex := by
    have d := E.lat z
    rw [row_lattice,row_lattice] at d
    exact d
  obtain ⟨g,w⟩ := back φ (rev_point .hex 3 τ 0)
  obtain ⟨v,t⟩ := E.F.surjective 1
  obtain ⟨u,mu,e⟩ := trivial ⟨_,g.2,rfl⟩ ((lat v).mp (t.symm ▸ he1))
  let a : Row.p31m.group := ⟨ρ 3,base_le .hex 3 κ 0 (rot_base _ _)⟩
  have z : lin (a:Motion) = R 3 := lin_ρ _
  have mem : lin (φ a:Motion) ∈ C 3 := by
    rw [show C 3 = pointGroup (half Row.p3m1.group) from (row_point .p3m1).1.symm,rotation_half]
    exact ⟨⟨_,(φ a).2,rfl⟩,by rw [E.sign,z,R_sign]⟩
  have f := congrArg E.F e
  rw [map_sub,map_sub,← z,E.acts,E.acts,w,t] at f
  apply nontrivial
  rw [← f]
  exact rot_trivial mem ((lat u).mpr mu)

end Arche.Lessons.Astra.GrpCrystalPatterns1.Threes
