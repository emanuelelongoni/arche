import Mathlib
import Arche.Lessons.Characters.Shared

noncomputable section
namespace Arche.Lessons.Characters.Commutators
open Representation Finset Module
open scoped Classical
open Shared (deg_ne conjugate size_ne coeff expand)

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]

open scoped ComplexConjugate
open scoped ComplexOrder

variable {W : (ConjClasses G) → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)] (R : ∀ i, Representation ℂ G (W i))
  [∀ i, IsIrreducible (R i)]
  (sep : ∀ i j, Nonempty (Representation.Equiv (R i) (R j)) → i = j)

def word (p : G × G) := p.1 * (p.2 * p.1⁻¹ * p.2⁻¹)
def pairs (x : G) := univ.filter fun p => word p = x

lemma counts (x y : G) (h : ConjClasses.mk x = ConjClasses.mk y) :
    (pairs x).card = (pairs y).card := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  let f (g : G) (p : G × G) := (g*p.1*g⁻¹,g*p.2*g⁻¹)
  have aux (a b : G) (p : G × G) (hp : p ∈ pairs b) :
      f a p ∈ pairs (a*b*a⁻¹) := by
    rw [← (mem_filter.mp hp).2]
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold word f
    group
  refine card_bij' (fun p _ => f g p) (fun p _ => f g⁻¹ p)
    (aux g x) ?_ ?_ ?_
  · intro p hp
    convert aux g⁻¹ _ p hp using 2
    group
  all_goals intro p hp; ext <;> simp [f, mul_assoc]

lemma average (x : G) :
    ∑ y : G, ρ (y*x⁻¹*y⁻¹) =
      ((Nat.card G : ℂ) * ρ.character x⁻¹ / ρ.character 1) • (1 : End ℂ V) := by
  let S := ∑ y : G, ρ (y*x⁻¹*y⁻¹)
  have comm (g : G) : S * ρ g = ρ g * S := by
    unfold S
    rw [sum_mul,mul_sum]
    refine sum_bij' (fun y _ => g⁻¹*y) (fun y _ => g*y)
      (by simp) (by simp) (by simp) (by simp) ?_
    intro y _
    rw [← map_mul, ← map_mul]
    congr 1
    group
  let T : IntertwiningMap ρ ρ := ⟨S,comm⟩
  obtain ⟨a,ha⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 T
  have e : S = a • (1 : End ℂ V) := congrArg IntertwiningMap.toLinearMap ha.symm
  have tr : a * ρ.character 1 = (Nat.card G : ℂ) * ρ.character x⁻¹ := by
    rw [character, map_one, ← smul_eq_mul, ← map_smul, ← e]
    unfold S
    rw [map_sum]
    change ∑ y, ρ.character (y*x⁻¹*y⁻¹) = _
    simp [char_conj,Nat.card_eq_fintype_card]
  rw [← tr,mul_div_cancel_right₀ _ (deg_ne ρ)]
  exact e

lemma moment :
    ∑ g, ((pairs g).card : ℂ) * ρ.character g = (Nat.card G : ℂ)^2 / ρ.character 1 := by
  have hn := size_ne (G := G)
  let := invertibleOfNonzero hn
  have ho := char_orthonormal ρ ρ
  rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩, inv_mul_eq_one₀ hn] at ho
  calc
    _ = ∑ p : G × G, ρ.character (word p) := by
      rw [← sum_fiberwise univ word]
      refine sum_congr rfl fun g _ => ?_
      rw [sum_congr rfl (g := fun _ => ρ.character g) (fun p hp =>
        congrArg ρ.character (mem_filter.mp hp).2)]
      simp [pairs]
    _ = ∑ x, (Nat.card G : ℂ) / ρ.character 1 * (ρ.character x * ρ.character x⁻¹) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      unfold word character
      simp only [map_mul ρ x, ← map_sum, ← mul_sum]
      rw [average,mul_smul_comm,mul_one,map_smul,smul_eq_mul]
      unfold character; ring
    _ = _ := by rw [← mul_sum,ho]; ring

include sep in
/-- grp.chars.commutators.proof. Fourier inversion after averaging conjugates. -/
theorem commutators (g : G) :
    ((pairs g).card : ℂ) = (Nat.card G : ℂ) * ∑ i, (R i).character g / (R i).character 1 ∧
    ((∃ x y : G, x*y*x⁻¹*y⁻¹ = g) ↔ (∑ i, (R i).character g / (R i).character 1) ≠ 0) ∧
    (pairs (1:G)).card = Nat.card G * Nat.card (ConjClasses G) := by
  have hn := size_ne (G := G)
  have formula (t : G) : ((pairs t).card : ℂ) =
      (Nat.card G : ℂ) * ∑ i, (R i).character t / (R i).character 1 := by
    rw [expand R sep (fun x => ((pairs x).card : ℂ))
      (fun x y h => by rw [counts x y h]) t,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := congrArg (starRingEnd ℂ) (moment (R i))
    simp only [map_sum,map_mul,map_natCast,map_pow,map_div₀,conjugate,inv_one] at h
    unfold coeff
    rw [h]
    field_simp
  refine ⟨formula g,?_,?_⟩
  · rw [← mul_ne_zero_iff_left hn,← formula]
    simp only [Nat.cast_ne_zero,← Nat.pos_iff_ne_zero,card_pos,Finset.Nonempty,pairs,
      mem_filter,mem_univ,true_and,Prod.exists,word,mul_assoc]
  · have h := formula 1
    simp only [div_self (deg_ne (R _)),sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    rw [Nat.card_eq_fintype_card (α := ConjClasses G)]
    exact_mod_cast h
