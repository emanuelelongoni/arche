import Mathlib
import Arche.Lessons.Characters.DegreeDivides
import Arche.Lessons.Characters.Shared
import Arche.Lessons.Characters.GroupAlgebra

noncomputable section
namespace Arche.Lessons.Characters.OrderPCubed
open Representation Finset Module
open scoped Classical
open Shared (size_ne coeff expand)
open DegreeDivides (degreeDivides)

section Counts

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]

variable {W : (ConjClasses G) → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)] (R : ∀ i, Representation ℂ G (W i))
  [∀ i, IsIrreducible (R i)]
  (sep : ∀ i j, Nonempty (Representation.Equiv (R i) (R j)) → i = j)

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
open Characters.GroupAlgebra (groupAlgebra)

open MonoidAlgebra
variable {G : Type*} [Group G] [Fintype G]

universe v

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
