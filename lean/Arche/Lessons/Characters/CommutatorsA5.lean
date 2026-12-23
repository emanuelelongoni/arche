import Mathlib

noncomputable section
namespace Arche.Lessons.Characters.CommutatorsA5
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

def table (p : ℂ) : Fin 5 → Fin 5 → ℂ :=
  ![![1,1,1,1,1], ![3,-1,0,p,1-p], ![3,-1,0,1-p,p], ![4,0,1,-1,-1], ![5,1,-1,0,0]]

def answer : Fin 5 → ℕ := ![300,32,63,65,65]
def sizes : Fin 5 → ℕ := ![1,15,20,12,12]

lemma columns (p : ℂ) (j : Fin 5) :
    60 * ∑ i, table p i j / table p i 0 = (answer j : ℂ) := by
  fin_cases j <;> norm_num [Fin.sum_univ_succ,table,answer] <;> ring

include sep in
/-- x.grp.chars.commutators-a5.solution. Apply Frobenius to the five supplied columns. -/
theorem fiveCounts (order : Nat.card G = 60) (rows : Fin 5 ≃ ConjClasses G)
    (col : G → Fin 5) (idcol : col 1 = 0) (p : ℂ)
    (data : ∀ i g, (R (rows i)).character g = table p i (col g)) :
    (∀ g, (pairs g).card = answer (col g) ∧ ∃ x y : G, x*y*x⁻¹*y⁻¹ = g) ∧
    ∑ j, sizes j * answer j = Nat.card G ^ 2 := by
  constructor
  · intro g
    have h := (commutators R sep g).1
    rw [order, ← Equiv.sum_comp rows] at h
    simp only [data,idcol,Nat.cast_ofNat,columns] at h
    have n : (pairs g).card = answer (col g) := by exact_mod_cast h
    refine ⟨n,?_⟩
    have pos : 0 < (pairs g).card := by
      rw [n]; generalize col g = j; fin_cases j <;> decide
    obtain ⟨⟨x,y⟩,hp⟩ := card_pos.mp pos
    exact ⟨x,y,by simpa [word,mul_assoc] using (mem_filter.mp hp).2⟩
  · rw [order]; decide
