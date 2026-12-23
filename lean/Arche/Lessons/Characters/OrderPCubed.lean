import Mathlib

noncomputable section
namespace Arche.Lessons.Characters.OrderPCubed
open Representation Finset Module
open scoped Classical

section Counts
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
open Subgroup
variable {p : ℕ} [hp : Fact p.Prime]

lemma centerOrder (h : Nat.card G = p^3) (na : ¬ IsMulCommutative G) :
    Nat.card (center G) = p ∧ commutator G = center G ∧ Nat.card (G ⧸ center G) = p^2 := by
  obtain ⟨k,hk,hz⟩ := IsPGroup.card_center_eq_prime_pow h (by decide)
  have hc := (center G).card_eq_card_quotient_mul_card_subgroup
  rw [h,hz] at hc
  have one : k = 1 := by
    by_contra hn
    have div : Nat.card (G ⧸ center G) ∣ p := by
      apply (mul_dvd_mul_iff_right (pow_ne_zero 2 hp.out.ne_zero)).mp
      rw [show p*p^2=p^3 by ring,hc]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow p (by omega))
    let := isCyclic_of_card_dvd_prime div
    exact na (isMulCommutative_of_isCyclic_quotient_center_self G)
  rw [one,pow_one] at hz hc
  have q : Nat.card (G ⧸ center G) = p^2 :=
    mul_right_cancel₀ hp.out.ne_zero (hc.symm.trans (by ring))
  have le : _root_.commutator G ≤ center G :=
    Normal.quotient_commutative_iff_commutator_le.mp (IsPGroup.isMulCommutative_of_card_eq_prime_sq q)
  refine ⟨hz,eq_of_le_of_card_ge le ?_,q⟩
  rw [hz]
  have dvd := card_dvd_of_le le
  rw [hz] at dvd
  rcases (Nat.dvd_prime hp.out).mp dvd with e|e
  · exact (na ((commutator_eq_bot_iff G).mp
      ((card_le_one_iff_eq_bot _).mp e.le))).elim
  · exact e.ge

include sep in
lemma regular (g : G) : (∑ i, (R i).character 1 * (R i).character g) =
    if g = 1 then (Nat.card G : ℂ) else 0 := by
  let f (x : G) : ℂ := if x = 1 then 1 else 0
  have hf (x y : G) (h : ConjClasses.mk x = ConjClasses.mk y) : f x = f y := by
    obtain ⟨a,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    simp [f,mul_inv_eq_one]
  have e := expand R sep f hf g
  have s (i) : coeff R f i = (Nat.card G : ℂ)⁻¹ * (R i).character 1 := by
    simp [coeff,f]
  simp_rw [s,mul_assoc,← mul_sum] at e
  rw [← mul_inv_cancel_left₀ (size_ne (G := G)) (∑ i, (R i).character 1 * (R i).character g), ← e]; simp [f]

omit [Fintype G] in
lemma scalarAction (x : G) (h : ∀ y, ρ x * ρ y = ρ y * ρ x) :
    ∃ a : ℂ, ρ x = a • (1 : End ℂ V) := by
  let T : IntertwiningMap ρ ρ := ⟨ρ x,h⟩
  obtain ⟨a,ha⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 T
  exact ⟨a,congrArg IntertwiningMap.toLinearMap ha.symm⟩

lemma scalarDegree (h : ∀ x y, ρ x * ρ y = ρ y * ρ x) : finrank ℂ V = 1 := by
  have hn := size_ne (G := G)
  let := invertibleOfNonzero hn
  have ho := char_orthonormal ρ ρ
  rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩, inv_mul_eq_one₀ hn] at ho
  have eq (x : G) : ρ.character x * ρ.character x⁻¹ = ρ.character 1 ^ 2 := by
    obtain ⟨a,ha⟩ := scalarAction ρ x (h x)
    have hx : a • ρ x⁻¹ = ρ 1 := by
      rw [← mul_inv_cancel x,map_mul,ha,smul_mul_assoc,one_mul]
    have tr := congrArg (LinearMap.trace ℂ V) hx
    rw [map_smul,smul_eq_mul] at tr
    unfold character
    rw [ha,map_smul,smul_eq_mul,mul_comm a,mul_assoc,tr,map_one ρ,sq]
  simp_rw [eq,char_one] at ho
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,eq_comm,mul_eq_left₀ hn] at ho
  have hs : finrank ℂ V ^ 2 = 1 := by exact_mod_cast ho
  nlinarith

open scoped commutatorElement
lemma abelianImage : _root_.commutator G ≤ ρ.ker ↔ finrank ℂ V = 1 := by
  have aux (x y : G) : ⁅x,y⁆ ∈ ρ.ker ↔ ρ x * ρ y = ρ y * ρ x := by
    rw [MonoidHom.mem_ker,commutatorElement_def,mul_assoc _ x⁻¹,← mul_inv_rev,
      show ρ (x*y*(y*x)⁻¹) = 1 ↔ ρ (x*y) = ρ (y*x) from by
        rw [← MonoidHom.mem_ker, MonoidHom.mem_ker, map_mul]
        constructor
        · intro e
          simpa [mul_assoc, ← map_mul] using congrArg (· * ρ (y*x)) e
        · intro e; rw [e,← map_mul,mul_inv_cancel,map_one],map_mul,map_mul]
  rw [_root_.commutator,Subgroup.commutator_le]
  simp only [mem_top,forall_const,aux]
  refine ⟨scalarDegree ρ,fun h x y => ?_⟩
  obtain ⟨a,ha,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h (ρ x)
  rw [ha,smul_mul_assoc,mul_smul_comm]
  rfl

lemma centerSum (hc : _root_.commutator G = center G) :
    (∑ x : center G, ρ.character x) =
    if finrank ℂ V = 1 then (Nat.card (center G) : ℂ) else 0 := by
  split_ifs with h
  · have le := (abelianImage ρ).mpr h
    rw [hc] at le
    have e (x : center G) : ρ.character x = 1 := by
      have a : ρ x = ρ 1 := (MonoidHom.mem_ker.mp (le x.property)).trans (map_one ρ).symm
      rw [character,a,← character,char_one,h,Nat.cast_one]
    simp [e,Nat.card_eq_fintype_card]
  · rw [← abelianImage ρ,hc] at h
    obtain ⟨x,hx,hn⟩ := Set.not_subset.mp h
    obtain ⟨a,ha⟩ := scalarAction ρ x (fun y => by
      rw [← map_mul,← map_mul,(Subgroup.mem_center_iff.mp hx y)])
    have ne : a ≠ 1 := by
      intro e; apply hn; change x ∈ ρ.ker; rw [MonoidHom.mem_ker,ha,e,one_smul]
    have eq := Equiv.sum_comp (Equiv.mulLeft (⟨x,hx⟩ : center G))
      (fun z : center G => ρ.character z)
    simp only [Equiv.coe_mulLeft,Subgroup.coe_mul,character,map_mul,ha,smul_mul_assoc,
      one_mul,map_smul,smul_eq_mul,← mul_sum] at eq
    apply (mul_eq_zero.mp (show (a-1) * (∑ z : center G, ρ.character z) = 0 by
      unfold character; rw [sub_mul,one_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr ne)

include sep in
/-- x.grp.chars.order-p-cubed.solution. Degree bounds, quotient characters and multiplicities. -/
theorem orderPCubed (h : Nat.card G = p^3) (na : ¬ IsMulCommutative G) :
    let d := fun i => finrank ℂ (W i)
    (∀ i, d i = 1 ∨ d i = p) ∧ (univ.filter fun i => d i = 1).card = p^2 ∧
    (univ.filter fun i => d i = p).card = p-1 ∧ Nat.card (ConjClasses G) = p^2+p-1 := by
  intro d
  have sqs : ∑ i, d i ^ 2 = p^3 := by
    have e := regular R sep 1
    simp only [char_one,ite_true,h,← sq] at e
    unfold d
    exact_mod_cast e
  have gt := hp.out.one_lt
  have bound (i) : d i = 1 ∨ d i = p := by
    have div : d i ∣ p^3 := h ▸ degreeDivides (R i)
    have le : d i ^ 2 ≤ p^3 := sqs ▸ single_le_sum (f := fun j => d j ^ 2)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow hp.out).mp div
    rw [e,← pow_mul] at le
    have := (Nat.pow_le_pow_iff_right gt).mp le
    interval_cases k <;> simp [e] <;> omega
  obtain ⟨hz,hc,hq⟩ := centerOrder h na
  have first : (univ.filter fun i => d i = 1).card = p^2 := by
    have e := sum_congr (s₁ := univ) rfl (fun x (_ : x ∈ (univ : Finset (center G))) =>
      regular R sep (x:G))
    rw [sum_comm] at e
    simp_rw [← mul_sum,centerSum _ hc,char_one,hz,mul_ite,mul_zero] at e
    have eq (i) : (finrank ℂ (W i) : ℂ) * (p : ℂ) = (p : ℂ) ∨ finrank ℂ (W i) ≠ 1 := by
      by_cases a : finrank ℂ (W i) = 1 <;> simp [a]
    rw [← sum_filter,sum_congr rfl (g := fun _ => (p : ℂ)) (fun i hi =>
      (eq i).resolve_right (not_not.mpr (mem_filter.mp hi).2))] at e
    rw [h] at e
    simp at e
    apply mul_right_cancel₀ hp.out.ne_zero
    rw [show p^2*p=p^3 by ring]
    unfold d
    exact_mod_cast e
  let m := (univ.filter fun i => d i = p).card
  have rest : p^2 + m * p^2 = p^3 := by
    have e (i) : d i ^ 2 = (if d i = 1 then 1 else 0) + (if d i = p then p^2 else 0) := by
      rcases bound i with a|a <;> simp [a,gt.ne,gt.ne']
    simp_rw [e] at sqs
    rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,first] at sqs
    simp only [smul_eq_mul,mul_one] at sqs
    exact sqs
  have num : m = p-1 := by
    have a : 1 + m = p := mul_right_cancel₀ (pow_ne_zero 2 hp.out.ne_zero)
      (by rw [add_mul,one_mul,rest]; ring)
    omega
  refine ⟨bound,first,num,?_⟩
  have eq (i) : (1:ℕ) = (if d i = 1 then 1 else 0) + (if d i = p then 1 else 0) := by
    rcases bound i with a|a <;> simp [a,gt.ne,gt.ne']
  have b := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  rw [sum_add_distrib,← sum_filter,← sum_filter] at b
  simp only [sum_const,card_univ,smul_eq_mul,mul_one,first] at b
  rw [Nat.card_eq_fintype_card,b]
  change p^2 + m = _
  omega
end Counts
namespace Enumeration
section Blocks
variable {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
variable {J : Type*} [Fintype J] (S : J → Submodule A A)
  [∀ i, IsSimpleModule A (S i)] (d : J → ℕ)

local instance fd (T : Submodule A A) : FiniteDimensional ℂ T :=
  Module.Finite.of_injective (T.subtype.restrictScalars ℂ) T.subtype_injective

def schur (T : Submodule A A) [IsSimpleModule A T] : ℂ ≃ₐ[ℂ] End A T :=
  AlgEquiv.ofBijective (Algebra.ofId ℂ _) (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ)

variable (e : A ≃ₗ[A] (∀ i, Fin (d i) → S i))
  (sep : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)

omit [Algebra ℂ A] [FiniteDimensional ℂ A] in
include e in
lemma exhaustive (V : Type*) [AddCommGroup V] [Module A V] [IsSimpleModule A V] :
    ∃ i, Nonempty (S i ≃ₗ[A] V) := by
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let f := (LinearMap.ringLmapEquivSelf A ℕ V).symm v
  let g := (LinearEquiv.congrLeft V ℕ e) f
  let l := LinearMap.lsum A (fun i => Fin (d i) → S i) ℕ (M := V)
  by_contra! h
  have hz : l.symm g = 0 := by
    funext i
    let m := LinearMap.lsum A (fun _ : Fin (d i) => S i) ℕ (M := V)
    apply m.symm.injective
    rw [Pi.zero_apply,map_zero]
    funext k
    exact (LinearMap.bijective_or_eq_zero _).resolve_left fun b =>
      (h i).false (LinearEquiv.ofBijective _ b)
  have hg := l.symm.map_eq_zero_iff.mp hz
  exact hv ((LinearMap.ringLmapEquivSelf A ℕ V).symm.map_eq_zero_iff.mp
    ((LinearEquiv.congrLeft V ℕ e).map_eq_zero_iff.mp hg))

include e sep in
lemma multiplicity (j : J) : finrank ℂ (S j) = d j := by
  let H (i : J) := (S i →ₗ[A] S j)
  have off (i : J) (hi : i ≠ j) : Subsingleton (H i) := by
    have z (f : H i) : f = 0 := (LinearMap.bijective_or_eq_zero f).resolve_left
      fun b => hi (sep i j ⟨LinearEquiv.ofBijective f b⟩)
    exact ⟨fun f g => (z f).trans (z g).symm⟩
  have hf (i : J) : FiniteDimensional ℂ (H i) := by
    by_cases h : i = j
    · subst i; exact (schur (S j)).toLinearEquiv.finiteDimensional
    · have := off i h; infer_instance
  let l : S j ≃ₗ[ℂ] (∀ i, Fin (d i) → H i) :=
    (LinearMap.ringLmapEquivSelf A ℂ (S j)).symm.trans <|
    (LinearEquiv.congrLeft (S j) ℂ e).trans <|
    (LinearMap.lsum A (fun i => Fin (d i) → S i) ℂ).symm.trans <|
    LinearEquiv.piCongrRight fun i => (LinearMap.lsum A (fun _ : Fin (d i) => S i) ℂ).symm
  rw [l.finrank_eq, finrank_pi_fintype, sum_eq_single j]
  · have one : finrank ℂ (H j) = 1 := (schur (S j)).symm.toLinearEquiv.finrank_eq.trans
      (CommSemiring.finrank_self ℂ)
    simp [finrank_pi_fintype,one]
  · intro i _ hi
    have := off i hi
    exact finrank_zero_of_subsingleton
  · simp

variable [IsSemisimpleRing A]

universe u
lemma blocks (A : Type u) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] [IsSemisimpleRing A] :
    ∃ (J : Type u) (_ : Fintype J) (S : J → Submodule A A) (d : J → ℕ),
      (∀ i, IsSimpleModule A (S i)) ∧ (∀ i, NeZero (d i)) ∧
      (∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) ∧
      Nonempty (A ≃ₗ[A] (∀ i, Fin (d i) → S i)) ∧
      Nonempty (End A A ≃ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) := by
  classical
  choose d pos S le simple eq using fun c : isotypicComponents A A =>
    (IsIsotypic.isotypicComponents c.property).submodule_linearEquiv_fun
  let J := ↥(isotypicComponents A A)
  let := Fintype.ofFinite J
  have sep (i j : J) (h : Nonempty (S i ≃ₗ[A] S j)) : i = j := by
    apply Subtype.ext
    rw [eq_isotypicComponent_of_le i.property (le i),eq_isotypicComponent_of_le j.property (le j)]
    exact h.some.isotypicComponent_eq
  let u := ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents A A)).linearEquiv
    ((sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents A A))
  have iso := (IsSemisimpleModule.endAlgEquiv ℂ A A).trans (AlgEquiv.piCongrRight fun i =>
    ((eq i).some.conjAlgEquiv ℂ).trans ((endVecAlgEquivMatrixEnd (Fin (d i)) ℂ A (S i)).trans
      (schur (S i)).symm.mapMatrix))
  exact ⟨J,Fintype.ofFinite J,S,d,simple,pos,sep,⟨u.symm.trans (DFinsupp.linearEquivFunOnFintype.trans
    (LinearEquiv.piCongrRight fun i => (eq i).some))⟩,⟨iso⟩⟩
end Blocks

open MonoidAlgebra
variable {G : Type*} [Group G] [Fintype G]

def coords : MonoidAlgebra ℂ G ≃ₗ[ℂ] G → ℂ :=
  (coeffLinearEquiv ℂ).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ G)

lemma classes : finrank ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) =
    Fintype.card (ConjClasses G) := by
  let f : (ConjClasses G → ℂ) →ₗ[ℂ] MonoidAlgebra ℂ G :=
    coords.symm.toLinearMap.comp (LinearMap.funLeft ℂ ℂ ConjClasses.mk)
  have val (u : ConjClasses G → ℂ) (g : G) : (f u).coeff g = u (ConjClasses.mk g) :=
    congrFun (coords.apply_symm_apply (fun x => u (ConjClasses.mk x))) g
  have cen (u : ConjClasses G → ℂ) : f u ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
    refine Subalgebra.mem_center_iff.mpr fun b => ?_
    induction b using MonoidAlgebra.induction_on with
    | of g =>
      apply MonoidAlgebra.ext
      ext h
      change (single g 1 * f u).coeff h = (f u * single g 1).coeff h
      rw [coeff_single_mul_apply,coeff_mul_single_apply,one_mul,mul_one,val,val]
      exact congrArg u (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g,by group⟩))
    | add x y hx hy => rw [add_mul,mul_add,hx,hy]
    | smul r x hx => rw [smul_mul_assoc,mul_smul_comm,hx]
  let F := f.codRestrict (Subalgebra.center ℂ _).toSubmodule cen
  have bij : Function.Bijective F := by
    constructor
    · intro u v h
      funext C
      obtain ⟨g,rfl⟩ := ConjClasses.mk_surjective C
      rw [← val u g, ← val v g, show f u = f v from congrArg Subtype.val h]
    · intro x
      choose r hr using (ConjClasses.mk_surjective (α := G))
      refine ⟨fun C => x.val.coeff (r C), Subtype.ext (MonoidAlgebra.ext ?_)⟩
      ext g
      change (f (fun C => x.val.coeff (r C))).coeff g = _
      rw [val]
      obtain ⟨h,hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hr (ConjClasses.mk g)))
      have eq := congrArg (fun y : MonoidAlgebra ℂ G => y.coeff (h * r (ConjClasses.mk g)))
        ((Subalgebra.mem_center_iff (R := ℂ)).mp x.property (single h 1))
      simpa [coeff_single_mul_apply,coeff_mul_single_apply,hh] using eq
  exact (LinearEquiv.ofBijective F bij).symm.finrank_eq.trans (finrank_pi ℂ)

lemma scalarCenter {J : Type*} [Fintype J] (d : J → ℕ) [∀ i, NeZero (d i)] :
    finrank ℂ (Subalgebra.center ℂ (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) =
      Fintype.card J := by
  let M (i : J) := Matrix (Fin (d i)) (Fin (d i)) ℂ
  let f : (J → ℂ) →ₗ[ℂ] (∀ i, M i) :=
    LinearMap.pi fun i => (Algebra.linearMap ℂ (M i)).comp (LinearMap.proj i)
  have cen (u : J → ℂ) : f u ∈ Subalgebra.center ℂ (∀ i, M i) := by
    rw [Subalgebra.center_pi, Subalgebra.mem_pi]
    exact fun i _ => Subalgebra.algebraMap_mem _ _
  let F := f.codRestrict (Subalgebra.center ℂ _).toSubmodule cen
  have bij : Function.Bijective F := by
    constructor
    · intro u v h
      funext i
      exact (algebraMap ℂ (M i)).injective (congrFun (congrArg Subtype.val h) i)
    · intro x
      have ex (i : J) : ∃ t, algebraMap ℂ (M i) t = x.val i := by
        have h : x.val ∈ Subalgebra.center ℂ (∀ i, M i) := x.property
        generalize x.val = y at h ⊢
        rw [Subalgebra.center_pi, Subalgebra.mem_pi] at h
        have hi := h i trivial
        rw [Algebra.IsCentral.center_eq_bot] at hi
        exact hi
      choose u hu using ex
      exact ⟨u,Subtype.ext (funext hu)⟩
  exact (LinearEquiv.ofBijective F bij).symm.finrank_eq.trans (finrank_pi ℂ)

universe v
/-- grp.chars.group-algebra.proof. Simple modules are indexed without repetition. -/
theorem groupAlgebra (G : Type v) [Group G] [Fintype G] :
    let A := MonoidAlgebra ℂ G
    ∃ (J : Type v) (_ : Fintype J) (S : J → Submodule A A) (d : J → ℕ),
      (∀ i, IsSimpleModule A (S i)) ∧ (∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) ∧
      (∀ (V : Type v) [AddCommGroup V] [Module A V] [IsSimpleModule A V],
        ∃ i, Nonempty (S i ≃ₗ[A] V)) ∧
      (∀ i, finrank ℂ (S i) = d i) ∧
      Nonempty (A ≃ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) ∧
      Fintype.card G = ∑ i, d i ^ 2 ∧ Fintype.card J = Fintype.card (ConjClasses G) := by
  let A := MonoidAlgebra ℂ G
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let right : Aᵐᵒᵖ ≃ₐ[ℂ] End A A := AlgEquiv.moduleEndSelf ℂ
  obtain ⟨J,ft,S,d,simple,pos,sep,⟨e⟩,⟨iso⟩⟩ := blocks A
  have sizes := multiplicity S d e sep
  let alg := (AlgEquiv.opOp ℂ A).trans (((right.trans iso).op).trans
    ((AlgEquiv.piMulOpposite ℂ (fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ)).trans (AlgEquiv.piCongrRight fun i =>
      (Matrix.transposeAlgEquiv (Fin (d i)) ℂ ℂ).symm)))
  refine ⟨J,ft,S,d,simple,sep,fun V _ _ _ => exhaustive S d e V,sizes,⟨alg⟩,?_,?_⟩
  · have eq := (coords.symm.trans alg.toLinearEquiv).finrank_eq
    simpa [finrank_pi,finrank_pi_fintype,finrank_matrix,sq] using eq
  · exact (scalarCenter d).symm.trans
      ((Subalgebra.centerCongr alg).symm.toLinearEquiv.finrank_eq.trans classes)

abbrev act (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (MonoidAlgebra ℂ G) M]
    [IsScalarTower ℂ (MonoidAlgebra ℂ G) M] : Representation ℂ G M :=
  ofModule' M

def moduleIso (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (MonoidAlgebra ℂ G) M]
    [IsScalarTower ℂ (MonoidAlgebra ℂ G) M] :
    (act (G := G) M).asModule ≃ₗ[MonoidAlgebra ℂ G] M := by
  let σ := act (G := G) M
  have e : σ.asAlgebraHom = Algebra.lsmul ℂ ℂ M (A := MonoidAlgebra ℂ G) := by
    unfold σ act ofModule' asAlgebraHom
    exact (MonoidAlgebra.lift ℂ _ G).apply_symm_apply _
  exact { σ.asModuleEquiv.toAddEquiv with
      map_smul' := by
        intro a x
        change σ.asModuleEquiv (a • x) = a • σ.asModuleEquiv x
        rw [asModuleEquiv_map_smul,e]; rfl }

universe w
variable {p : ℕ} [hp : Fact p.Prime]
/-- x.grp.chars.order-p-cubed.solution. Construct the exhaustive list as simple
group algebra modules, and count its degrees without assuming a character table. -/
theorem classify (H : Type w) [Group H] [Fintype H] (h : Nat.card H = p^3)
    (na : ¬ IsMulCommutative H) :
    let A := MonoidAlgebra ℂ H
    Nat.card (ConjClasses H) = p^2+p-1 ∧
    ∃ (S : ConjClasses H → Submodule A A),
      (∀ i, IsSimpleModule A (S i)) ∧ (∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) ∧
      (∀ (M : Type w) [AddCommGroup M] [Module A M] [IsSimpleModule A M],
        ∃ i, Nonempty (S i ≃ₗ[A] M)) ∧
      (∀ i, finrank ℂ (S i) = 1 ∨ finrank ℂ (S i) = p) ∧
      (univ.filter fun i => finrank ℂ (S i) = 1).card = p^2 ∧
      (univ.filter fun i => finrank ℂ (S i) = p).card = p-1 := by
  intro A
  obtain ⟨J,ft,T,d,simple,sep,all,_,_,_,card⟩ := groupAlgebra H
  let e := Fintype.equivOfCardEq card.symm
  let S := fun i => T (e i)
  let R (i) := act (G := H) (S i)
  have simpleS (i) : IsSimpleModule A (S i) := simple (e i)
  have fdS (i) : FiniteDimensional ℂ (S i) :=
    Module.Finite.of_injective ((S i).subtype.restrictScalars ℂ) (S i).subtype_injective
  have irr (i) : IsIrreducible (R i) := by
    rw [irreducible_iff_isSimpleModule_asModule]
    exact IsSimpleModule.congr (moduleIso (G := H) (S i))
  have distinct (i j) (u : Nonempty (Representation.Equiv (R i) (R j))) : i = j := by
    let L := IntertwiningMap.equivLinearMapAsModule (R i) (R j) u.some.toIntertwiningMap
    let E := LinearEquiv.ofBijective L (show Function.Bijective L from u.some.toLinearEquiv.bijective)
    exact e.injective (sep _ _ ⟨(moduleIso (G := H) (S i)).symm.trans
      (E.trans (moduleIso (G := H) (S j)))⟩)
  obtain ⟨b,l,m,c⟩ := orderPCubed R distinct h na
  refine ⟨c,S,simpleS,fun i j u => e.injective (sep _ _ u),?_,b,l,m⟩
  intro M _ _ _
  obtain ⟨i,hi⟩ := all M
  exact ⟨e.symm i, by unfold S; rw [e.apply_symm_apply]; exact hi⟩
