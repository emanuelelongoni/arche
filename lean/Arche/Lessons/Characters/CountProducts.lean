import Mathlib

noncomputable section
namespace Arche.Lessons.Characters.CountProducts
open Representation Finset Module
open scoped Classical

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]

def cl (C : ConjClasses G) := univ.filter fun g => ConjClasses.mk g = C
def rep (C : ConjClasses G) : G := (ConjClasses.mk_surjective C).choose
omit [Fintype G] in
lemma rep_eq (C : ConjClasses G) : ConjClasses.mk (rep C) = C :=
  (ConjClasses.mk_surjective C).choose_spec
omit [Fintype G] in
lemma conjMk (h x : G) : ConjClasses.mk (h*x*h⁻¹) = ConjClasses.mk x :=
  (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h,rfl⟩)).symm

omit [Fintype G] [FiniteDimensional ℂ V] [IsIrreducible ρ] in
lemma same (x y : G) (h : ConjClasses.mk x = ConjClasses.mk y) :
    ρ.character x = ρ.character y := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  exact (ρ.char_conj x g).symm

def z (C : ConjClasses G) := ∑ x ∈ cl C, ρ x
omit [Fintype G] in
lemma deg_ne : ρ.character 1 ≠ 0 := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  rw [char_one]
  exact_mod_cast finrank_pos.ne'

open scoped ComplexConjugate
open scoped ComplexOrder
omit [IsIrreducible ρ] in
open Matrix in
lemma conjugate (x : G) : conj (ρ.character x) = ρ.character x⁻¹ := by
  let b := Module.finBasis ℂ V
  let A := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ
  let P := ∑ g : G, (A g)ᴴ * A g
  have unit : IsUnit P := by
    apply PosDef.isUnit
    apply posDef_sum Finset.univ_nonempty
    intro g _
    exact PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.mpr (Group.isUnit g |>.map A))
  have inv : (A x)ᴴ * P * A x = P := by
    unfold P
    rw [Finset.mul_sum, Finset.sum_mul]
    simpa [mul_assoc] using Equiv.sum_comp (Equiv.mulRight x) (fun g => (A g)ᴴ * A g)
  have commute : (A x)ᴴ * P = P * A x⁻¹ := by
    conv_rhs => rw [← inv]
    simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  unfold character
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  change conj (A x).trace = (A x⁻¹).trace
  change star (A x).trace = _
  rw [← trace_conjTranspose]
  obtain ⟨u,hu⟩ := unit
  rw [← hu] at commute
  calc
    _ = ((A x)ᴴ * u.val * (u⁻¹).val).trace := by simp [mul_assoc]
    _ = _ := by rw [commute, trace_mul_comm]; simp [← mul_assoc]

variable {W : (ConjClasses G) → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)] (R : ∀ i, Representation ℂ G (W i))
  [∀ i, IsIrreducible (R i)]
  (sep : ∀ i j, Nonempty (Representation.Equiv (R i) (R j)) → i = j)

lemma size_ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'

def coeff (f : G → ℂ) (i : (ConjClasses G)) :=
  (Nat.card G : ℂ)⁻¹ * ∑ x, f x * (R i).character x⁻¹

omit [∀ i, FiniteDimensional ℂ (W i)] in
include sep in
lemma recover (a : (ConjClasses G) → ℂ) (i : (ConjClasses G)) :
    coeff R (fun x => ∑ j, a j * (R j).character x) i = a i := by
  let := invertibleOfNonzero (size_ne (G := G))
  unfold coeff
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm, mul_sum]
  simp_rw [← mul_sum _ _ (a _), mul_left_comm (Nat.card G : ℂ)⁻¹ (a _), char_orthonormal]
  have eq (j : (ConjClasses G)) : Nonempty (Representation.Equiv (R i) (R j)) ↔ i = j :=
    ⟨sep i j, by rintro rfl; exact ⟨.refl _⟩⟩
  simp [eq]

omit [∀ i, FiniteDimensional ℂ (W i)] in
include sep in
lemma expand (f : G → ℂ) (hf : ∀ x y, ConjClasses.mk x = ConjClasses.mk y → f x = f y)
    (g : G) : f g = ∑ i, coeff R f i * (R i).character g := by
  let L : ((ConjClasses G) → ℂ) →ₗ[ℂ] ((ConjClasses G) → ℂ) :=
    { toFun := fun a C => ∑ i, a i * (R i).character (rep C)
      map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum,mul_assoc] }
  have val (a : (ConjClasses G) → ℂ) (x : G) :
      L a (ConjClasses.mk x) = ∑ i, a i * (R i).character x :=
    sum_congr rfl fun i _ => congrArg (a i * ·) (same (R i) _ _ (rep_eq _))
  have inj : Function.Injective L := by
    intro a b h
    funext i
    rw [← recover R sep a i, ← recover R sep b i]
    simp_rw [← val,h]
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective inj (fun C => f (rep C))
  have e (x : G) : f x = ∑ i, a i * (R i).character x := by
    rw [← val,ha]
    exact hf _ _ (rep_eq _).symm
  have ea : f = _ := funext e
  rw [ea]
  simp_rw [recover R sep]
def ω (C : ConjClasses G) := (cl C).card * ρ.character (rep C) / ρ.character 1
lemma scalar (C : ConjClasses G) : z ρ C = ω ρ C • (1 : End ℂ V) := by
  have comm (g : G) : z ρ C * ρ g = ρ g * z ρ C := by
    unfold z
    rw [sum_mul, mul_sum]
    refine sum_bij' (fun x _ => g⁻¹*x*(g⁻¹)⁻¹) (fun x _ => g*x*g⁻¹)
      ?_ ?_ (by intros; group) (by intros; group) ?_
    · simp [cl, conjMk, -inv_inv]
    · simp [cl, conjMk]
    · intro x _
      rw [← map_mul, ← map_mul]
      congr 1
      group
  let T : IntertwiningMap ρ ρ := ⟨z ρ C,comm⟩
  obtain ⟨a,ha⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 T
  have e : z ρ C = a • (1 : End ℂ V) := congrArg IntertwiningMap.toLinearMap ha.symm
  have tr : a * ρ.character 1 = (cl C).card * ρ.character (rep C) := by
    rw [character, map_one, ← smul_eq_mul, ← map_smul, ← e, z, map_sum]
    change ∑ x ∈ cl C, ρ.character x = _
    rw [sum_congr (s₁ := cl C) rfl (g := fun _ => ρ.character (rep C)) (fun x hx =>
      same ρ x _ ((mem_filter.mp hx).2.trans (rep_eq C).symm))]
    simp
  rw [e, ω, ← tr, mul_div_cancel_right₀ _ (deg_ne ρ)]

def pairs (C D : ConjClasses G) (x : G) :=
  (cl C ×ˢ cl D).filter fun p => p.1 * p.2 = x

lemma counts (C D : ConjClasses G) (x y : G) (h : ConjClasses.mk x = ConjClasses.mk y) :
    (pairs C D x).card = (pairs C D y).card := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  let f (g : G) (p : G × G) := (g*p.1*g⁻¹,g*p.2*g⁻¹)
  have aux (a b : G) (p : G × G) (hp : p ∈ pairs C D b) :
      f a p ∈ pairs C D (a*b*a⁻¹) := by
    simp [pairs, cl, f, conjMk] at hp ⊢
    exact ⟨hp.1, by rw [← hp.2]⟩
  refine card_bij' (fun p _ => f g p) (fun p _ => f g⁻¹ p)
    (aux g x) ?_ ?_ ?_
  · intro p hp
    convert aux g⁻¹ _ p hp using 2
    group
  all_goals intro p hp; ext <;> simp [f, mul_assoc]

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
