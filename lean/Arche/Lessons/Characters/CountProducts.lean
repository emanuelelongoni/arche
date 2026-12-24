import Mathlib
import Arche.Lessons.Characters.CentralCharacter
import Arche.Lessons.Characters.Shared

noncomputable section
namespace Arche.Lessons.Characters.CountProducts
open Representation Finset Module
open scoped Classical
open Shared (cl rep rep_eq same z deg_ne conjugate size_ne coeff expand)
open CentralCharacter (ω scalar pairs counts)

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]

open scoped ComplexConjugate
open scoped ComplexOrder

variable {W : (ConjClasses G) → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)] (R : ∀ i, Representation ℂ G (W i))
  [∀ i, IsIrreducible (R i)]
  (sep : ∀ i j, Nonempty (Representation.Equiv (R i) (R j)) → i = j)

lemma moment (C D : ConjClasses G) :
    ∑ x, ((pairs C D x).card : ℂ) * ρ.character x =
    (cl C).card * (cl D).card * ρ.character (rep C) * ρ.character (rep D) / ρ.character 1 := by
  have prod : z ρ C * z ρ D = ∑ x, ((pairs C D x).card : ℂ) • ρ x := by
    calc
      _ = ∑ p ∈ cl C ×ˢ cl D, ρ (p.1*p.2) := by
        simp [z, sum_product, sum_mul, mul_sum]
        exact sum_comm
      _ = ∑ x : G, ((pairs C D x).card : ℂ) • ρ x := by
        rw [← sum_fiberwise (cl C ×ˢ cl D) (fun p => p.1*p.2)]
        refine sum_congr rfl fun x _ => ?_
        unfold pairs
        rw [sum_congr rfl (g := fun _ => ρ x) (fun p hp => congrArg ρ (mem_filter.mp hp).2)]
        rw [sum_const, Nat.cast_smul_eq_nsmul]
  rw [scalar,scalar,smul_mul_assoc,mul_smul_comm,one_mul] at prod
  have tr := congrArg (LinearMap.trace ℂ V) prod.symm
  rw [map_sum,map_smul,map_smul] at tr
  simp only [map_smul,smul_eq_mul] at tr
  unfold character
  rw [tr, ω, ω, ← map_one ρ]
  change _ * (_ * ρ.character 1) = _ * ρ.character (rep D) / ρ.character 1
  have hn := deg_ne ρ
  unfold character at *
  field_simp

include sep in
set_option maxHeartbeats 600000 in
lemma column (w t : G) :
    ((cl (ConjClasses.mk t)).card : ℂ) * (∑ i, (R i).character w * conj ((R i).character t)) =
      if ConjClasses.mk w = ConjClasses.mk t then (Nat.card G : ℂ) else 0 := by
  let f (x : G) : ℂ := if ConjClasses.mk x = ConjClasses.mk t then 1 else 0
  have h := expand R sep f (by intro x y h; unfold f; rw [h]) w
  have e (i : ConjClasses G) : coeff R f i =
      (Nat.card G : ℂ)⁻¹ * ((cl (ConjClasses.mk t)).card * conj ((R i).character t)) := by
    unfold coeff f
    simp only [ite_mul,one_mul,zero_mul,← sum_filter]
    congr 1
    rw [sum_congr rfl (g := fun _ => conj ((R i).character t)) (fun x hx => by
      rw [← conjugate, same (R i) x t (mem_filter.mp hx).2])]
    simp [cl]
  simp_rw [e] at h
  calc
    _ = (Nat.card G : ℂ) * f w := by
      rw [h,mul_sum,mul_sum]
      apply sum_congr rfl
      intros
      have := size_ne (G := G)
      field_simp
    _ = _ := by simp [f]

set_option maxHeartbeats 800000 in
include sep in
/-- grp.chars.count-products.proof. Trace class sums and isolate one column. -/
theorem countProducts (c d t : G) :
    let C := ConjClasses.mk c
    let D := ConjClasses.mk d
    ((pairs C D t).card : ℂ) = (cl C).card * (cl D).card / (Nat.card G : ℂ) *
      ∑ i, (R i).character c * (R i).character d * conj ((R i).character t) / (R i).character 1 := by
  intro C D
  let T := ConjClasses.mk t
  let N (x : G) : ℂ := (pairs C D x).card
  have pos : ((cl T).card : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨t,by simp [cl,T]⟩).ne'
  apply mul_left_cancel₀ pos
  apply mul_left_cancel₀ (size_ne (G := G))
  calc
    _ = ∑ x ∈ cl T, (Nat.card G : ℂ) * N x := by
      rw [sum_congr rfl (g := fun _ => (Nat.card G : ℂ) * N t) (fun x hx => by
        unfold N; rw [counts C D x t (mem_filter.mp hx).2])]
      simp [N]; ring
    _ = ∑ x, N x * (if ConjClasses.mk x = T then (Nat.card G : ℂ) else 0) := by
      simp [cl,sum_filter,mul_comm]
    _ = ∑ i, ((cl T).card : ℂ) * ((∑ x, N x * (R i).character x) * conj ((R i).character t)) := by
      unfold T
      simp_rw [← column R sep,mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl; intros
      rw [mul_sum]
      apply sum_congr rfl; intros; ring
    _ = _ := by
      unfold N
      simp_rw [moment, same (R _) (rep C) c (rep_eq C), same (R _) (rep D) d (rep_eq D)]
      rw [mul_sum,mul_sum,mul_sum]
      apply sum_congr rfl
      intro i _
      have := size_ne (G := G)
      field_simp
