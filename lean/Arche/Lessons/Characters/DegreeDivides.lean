import Mathlib

noncomputable section
namespace Arche.Lessons.Characters.DegreeDivides
open Representation Finset Module
open scoped Classical

lemma integralEigen {I : Type*} [Fintype I] (M : Matrix I I ℤ) (v : I → ℂ)
    (a : ℂ) (hv : v ≠ 0) (h : ∀ i, ∑ j, (M i j : ℂ) * v j = a * v i) :
    IsIntegral ℤ a := by
  let L := (M.map (algebraMap ℤ ℂ)).toLin'
  have he : End.HasEigenvector L a v := by
    refine ⟨End.mem_eigenspace_iff.mpr ?_, hv⟩
    ext i : 1
    simpa [L, Matrix.mulVec, dotProduct] using h i
  have hr := (End.hasEigenvalue_iff_isRoot_charpoly L a).mp (End.hasEigenvalue_of_hasEigenvector he)
  refine ⟨M.charpoly, M.charpoly_monic, ?_⟩
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map,
    ← Matrix.charpoly_toLin']
  exact hr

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
def ω (C : ConjClasses G) := (cl C).card * ρ.character (rep C) / ρ.character 1

omit [Fintype G] in
lemma deg_ne : ρ.character 1 ≠ 0 := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  rw [char_one]
  exact_mod_cast finrank_pos.ne'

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

omit [FiniteDimensional ℂ V] [IsIrreducible ρ] in
lemma productZ (C D : ConjClasses G) :
    z ρ C * z ρ D = ∑ E : ConjClasses G, ((pairs C D (rep E)).card : ℂ) • z ρ E := by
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
    _ = _ := by
      rw [← sum_fiberwise univ ConjClasses.mk]
      refine sum_congr rfl fun E _ => ?_
      rw [z, smul_sum]
      exact sum_congr rfl fun x hx => by
        rw [counts C D x (rep E) (Eq.trans (mem_filter.mp hx).2 (rep_eq E).symm)]

lemma integralω (C : ConjClasses G) : IsIntegral ℤ (ω ρ C) := by
  have hn : ω ρ ≠ 0 := by
    have e : cl (ConjClasses.mk (1:G)) = {1} := by
      ext x
      simp [cl, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff, mul_inv_eq_one, mul_eq_left]
    intro h
    have hh := congrFun h (ConjClasses.mk (1:G))
    simp [ω,e,same ρ _ 1 (rep_eq _),-char_one,deg_ne ρ] at hh
  refine integralEigen (Matrix.of fun D E => ((pairs C D (rep E)).card : ℤ)) _ _ hn ?_
  intro D
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  apply smul_left_injective ℂ (one_ne_zero : (1 : End ℂ V) ≠ 0)
  simpa [scalar, smul_mul_assoc, mul_smul_comm, smul_smul, sum_smul, mul_comm (ω ρ D)] using (productZ ρ C D).symm

/-- grp.chars.central-character.proof. Class sums and their integral eigenvalues. -/
theorem centralCharacter (C : ConjClasses G) (c : G) (hc : ConjClasses.mk c = C) :
    let a := (cl C).card * ρ.character c / ρ.character 1
    (∑ g ∈ cl C, ρ g) = a • (1 : End ℂ V) ∧ IsIntegral ℤ a := by
  rw [same ρ c (rep C) (hc.trans (rep_eq C).symm)]
  exact ⟨scalar ρ C, integralω ρ C⟩

include ρ in
/-- grp.chars.degree-divides.proof. Group the orthogonality sum by classes. -/
theorem degreeDivides : finrank ℂ V ∣ Nat.card G := by
  have hcard : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard
  have ho := char_orthonormal ρ ρ
  rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩, inv_mul_eq_one₀ hcard] at ho
  have hi : IsIntegral ℤ ((Nat.card G : ℂ) / ρ.character 1) := by
    rw [ho, ← sum_fiberwise univ ConjClasses.mk, sum_div]
    refine IsIntegral.sum _ fun C _ => ?_
    have e (x : G) (hx : x ∈ cl C) :
        ρ.character x * ρ.character x⁻¹ = ρ.character (rep C) * ρ.character (rep C)⁻¹ := by
      obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        ((mem_filter.mp hx).2.trans (rep_eq C).symm))
      rw [← hg, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, char_conj, char_conj]
    unfold cl at e
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_right_comm]
    exact (integralω ρ C).mul (ρ.isIntegral_character _)
  have hn := deg_ne ρ
  rw [char_one] at hn hi
  have hq : IsIntegral ℤ ((Nat.card G : ℚ) / finrank ℂ V) :=
    (isIntegral_algebraMap_iff (B := ℂ)).mp (by simpa using hi)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hq
  rw [eq_div_iff (by exact_mod_cast hn)] at hm
  change (m : ℚ) * _ = _ at hm
  have hd : (finrank ℂ V : ℤ) ∣ Nat.card G := ⟨m, by
    rw [mul_comm]; exact_mod_cast hm.symm⟩
  exact_mod_cast hd
