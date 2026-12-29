import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Orders
import Arche.Lessons.Characters.CountProducts
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.LinearCharacters

/-! The trivial character, the degree bound, and restriction to the four group. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Degrees

open Function Subgroup Representation Module Finset
open scoped Classical ComplexConjugate
open Arche.Lessons.Characters
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared

open Arche.Lessons.Characters.Shared (cl same coeff expand conjugate size_ne deg_ne)

open Arche.Lessons.GroupProofs.ExtensionsCharacters2
open LinearCharacters (scalar scalar_character)
variable {G : Type*} [Group G] [Fintype G] {t : G}
variable {W : (ConjClasses G) → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)] (R : ∀ i, Representation ℂ G (W i))
  [∀ i, Representation.IsIrreducible (R i)]
  (sep : ∀ i j, Nonempty (Representation.Equiv (R i) (R j)) → i = j)

omit [∀ i, FiniteDimensional ℂ (W i)] in
include sep in
theorem complete {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    [Representation.IsIrreducible ρ] :
    ∃ i, Nonempty (Representation.Equiv (R i) ρ) := by
  let := invertibleOfNonzero (size_ne (G := G))
  by_contra h
  have missing (i) : ¬Nonempty (Representation.Equiv (R i) ρ) := fun hi => h ⟨i,hi⟩
  have e := expand R sep ρ.character (same ρ) 1
  have zero (i) : coeff R ρ.character i = 0 := by
    unfold coeff
    rw [char_orthonormal,ite_eq_right (missing i)]
  simp only [zero,zero_mul,sum_const_zero] at e
  have := ρ.asModuleEquiv.finiteDimensional
  exact deg_ne ρ e

include sep in
theorem trivial_index :
    ∃ j, (∀ x, (R j).character x = 1) ∧ finrank ℂ (W j) = 1 := by
  let ρ := scalar (1 : G →* ℂˣ)
  have : Representation.IsIrreducible ρ :=
    Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.irreducible_of_line
      (by simp : finrank ℂ ℂ = 1) ρ
  obtain ⟨j,⟨e⟩⟩ := complete R sep ρ
  have val (x) : (R j).character x = 1 := by
    rw [char_iso e]; exact scalar_character (1 : G →* ℂˣ) x
  exact ⟨j,val,(LinearCharacters.degree (R j)).mp (val 1)⟩

omit [∀ i, FiniteDimensional ℂ (W i)] [∀ i, Representation.IsIrreducible (R i)] in
include sep in
theorem unique [IsSimpleGroup G] (na : ¬ IsMulCommutative G) {i j : ConjClasses G}
    (hi : finrank ℂ (W i) = 1) (hj : finrank ℂ (W j) = 1) : i = j := by
  have comm : commutator G = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G)).resolve_left
      (fun h => na ((commutator_eq_bot_iff G).mp h))
  have card := LinearCharacters.count (G := G)
  rw [comm,index_top] at card
  have : Subsingleton {χ : G → ℂ // LinearCharacters.DegreeOne χ} :=
    (Nat.card_eq_one_iff_unique.mp card).1
  have d (k) (hk : finrank ℂ (W k) = 1) : LinearCharacters.DegreeOne (R k).character := by
    obtain ⟨l,hl⟩ := LinearCharacters.given hk (R k)
    exact (LinearCharacters.degreeOne_iff _).mpr ⟨l,funext fun x => (hl x).1⟩
  apply sep
  apply (LinearCharacters.iso_iff hi hj (R i) (R j)).mpr
  exact congrArg (fun c : {χ : G → ℂ // LinearCharacters.DegreeOne χ} => c.val)
    (Subsingleton.elim ⟨_,d i hi⟩ ⟨_,d j hj⟩)

include sep in
theorem bound (i) : 0 < finrank ℂ (W i) ∧ finrank ℂ (W i) ^ 2 ≤ Nat.card G := by
  have nz := deg_ne (R i)
  rw [char_one] at nz
  have pos : 0 < finrank ℂ (W i) := Nat.pos_of_ne_zero (fun e => nz (by simp [e]))
  have h := CountProducts.column R sep 1 1
  have cl1 : cl (ConjClasses.mk (1:G)) = {1} := by
    ext x; simp [cl,ConjClasses.mk_eq_mk_iff_isConj]
  simp only [cl1,card_singleton,Nat.cast_one,one_mul,char_one,map_natCast,ite_true,← sq] at h
  have eq : ∑ j, finrank ℂ (W j) ^ 2 = Nat.card G := by exact_mod_cast h
  refine ⟨pos,?_⟩
  rw [← eq]
  exact single_le_sum (f := fun j => finrank ℂ (W j) ^ 2) (fun j _ => Nat.zero_le _) (mem_univ i)

theorem restriction {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (sz : Nat.card (C t) = 4) (iso : Nonempty (C t ≃* Klein))
    (all : ∀ x : G, orderOf x = 2 → IsConj t x) {z : ℤ} (hz : (z : ℂ) = ρ.character t) :
    (4:ℤ) ∣ (finrank ℂ V : ℤ) + 3*z := by
  let φ : Representation ℂ (C t) V := ρ.comp (C t).subtype
  let := invertibleOfNonzero (size_ne (G := C t))
  have h := card_inv_mul_sum_char_eq_finrank φ
  have sum : ∑ y : C t, φ.character y = ρ.character 1 + 3 * ρ.character t := by
    rw [← add_sum_erase _ _ (mem_univ 1)]
    rw [sum_congr rfl (g := fun _ => ρ.character t) (fun y hy => by
      have ne : y.val ≠ 1 := fun e => (mem_erase.mp hy).1 (Subtype.ext e)
      exact same ρ y.val t (ConjClasses.mk_eq_mk_iff_isConj.mpr
        (all _ (Orders.in_S iso _ y.property ne)).symm))]
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_eq_nat_card,sz]
    norm_num
  rw [sum,sz,← hz,char_one] at h
  refine ⟨finrank ℂ (invariants φ),?_⟩
  have e : (finrank ℂ V : ℂ) + 3*z = 4*(finrank ℂ (invariants φ) : ℂ) := by
    norm_num at h
    linear_combination 4*h
  exact_mod_cast e

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Degrees
