import Mathlib

noncomputable section
namespace Arche.Lessons.Characters.SquareRoots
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
open LinearMap Polynomial
abbrev Forms (U : Type*) [AddCommGroup U] [Module ℂ U] := LinearMap.BilinForm ℂ U
abbrev action := linHom ρ ρ.dual
def swap : End ℂ (Forms V) := LinearMap.BilinForm.flipHom.toLinearMap

omit [Fintype G] [FiniteDimensional ℂ V] [IsIrreducible ρ] in
lemma act (g : G) (B : Forms V) (x y : V) :
    action ρ g B x y = B (ρ g⁻¹ x) (ρ g⁻¹ y) := rfl

omit [IsIrreducible ρ] in
lemma twisted (g : G) :
    trace ℂ (Forms V) (swap * action ρ g) = conj (ρ.character (g^2)) := by
  let T : End ℂ V := ρ g⁻¹
  have ss : T.IsSemisimple := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (X_pow_sub_one_separable_iff.mpr (size_ne (G := G))).squarefree ?_
    rw [map_sub,map_pow,aeval_X,map_one,show T = ρ g⁻¹ from rfl,← map_pow,pow_card_eq_one',map_one,sub_self]
  let E := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.eigenspaces_iSupIndep ss.iSup_eigenspace_eq_top
  let J := (μ : ℂ) × Fin (finrank ℂ (T.eigenspace μ))
  let b : Basis J ℂ V := E.collectedBasis fun μ => finBasis ℂ (T.eigenspace μ)
  let : Fintype J := FiniteDimensional.fintypeBasisIndex b
  have eig (i : J) : ρ g⁻¹ (b i) = i.1 • b i :=
    Module.End.mem_eigenspace_iff.mp (E.collectedBasis_mem _ i)
  let B := (Matrix.stdBasis ℂ J J).map (Matrix.toBilin b)
  have coord (F : Forms V) (i j : J) : B.repr F (i,j) = F (b i) (b j) := by
    let M := LinearMap.BilinForm.toMatrix b F
    simp only [B,Basis.map_repr,Matrix.toBilin,LinearEquiv.symm_symm]
    rw [← LinearMap.BilinForm.toMatrix_apply b]
    change (Matrix.stdBasis ℂ J J).repr M (i,j) = M i j
    conv_rhs => rw [← (Matrix.stdBasis ℂ J J).sum_repr M]
    simp [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.stdBasis_eq_single,Matrix.single_apply,
      ite_and]
  rw [conjugate,← inv_pow,character,map_pow,trace_eq_matrix_trace ℂ B,
    trace_eq_matrix_trace ℂ b,Matrix.trace,Matrix.trace,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,toMatrix_apply,sq,mul_apply_eq_comp,eig,map_smul,eig]
  simp only [Matrix.diag_apply,toMatrix_apply,coord,mul_apply_eq_comp]
  change ∑ j, action ρ g (B (i,j)) (b j) (b i) = _
  simp_rw [act,eig,map_smul,LinearMap.smul_apply,← coord]
  rw [sum_eq_single i]
  · simp [smul_eq_mul]
  · intro j _ h
    simp [h,h.symm]
  · simp

def fixed (ε : ℂ) : Submodule ℂ (Forms V) :=
  (action ρ).invariants ⊓ Module.End.eigenspace swap ε

def avg : End ℂ (Forms V) := (Nat.card G : ℂ)⁻¹ • ∑ g, action ρ g

omit [IsIrreducible ρ] [FiniteDimensional ℂ V] in
lemma projected (ε : ℂ) (he : ε * ε = 1) :
    IsProj (fixed ρ ε) ((2:ℂ)⁻¹ • (avg ρ + ε • (swap * avg ρ))) := by
  constructor
  · intro B
    have e (g : G) : action ρ g (avg ρ B) = avg ρ B := by
      unfold avg
      rw [LinearMap.smul_apply,map_smul,← mul_apply_eq_comp,mul_sum]
      simp_rw [← map_mul]
      have t := Equiv.sum_comp (Equiv.mulLeft g) (action ρ)
      simp only [Equiv.coe_mulLeft] at t
      rw [t]
    constructor
    · intro g
      have c (F : Forms V) : action ρ g (swap F) = swap (action ρ g F) := rfl
      simp only [LinearMap.smul_apply,LinearMap.add_apply,mul_apply_eq_comp,map_smul,map_add,c,e]
    · apply Module.End.mem_eigenspace_iff.mpr
      have s (F : Forms V) : swap (swap F) = F := rfl
      simp only [LinearMap.smul_apply,LinearMap.add_apply,mul_apply_eq_comp,map_smul,map_add,s]
      rw [smul_comm ε,smul_add ε,smul_smul ε ε,he,one_smul,add_comm]
  · intro B h
    have inv : ∀ g, action ρ g B = B := h.1
    have eig : swap B = ε • B := Module.End.mem_eigenspace_iff.mp h.2
    have a : avg ρ B = B := by
      unfold avg
      rw [LinearMap.smul_apply,LinearMap.sum_apply]
      simp_rw [inv]
      rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,← Nat.card_eq_fintype_card,
        inv_smul_smul₀ (size_ne (G := G))]
    simp only [LinearMap.smul_apply,LinearMap.add_apply,mul_apply_eq_comp,a,eig,smul_smul,he,one_smul]
    rw [← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

lemma traceProj {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (P : Submodule ℂ U) (f : End ℂ U) (hf : IsProj P f) :
    (finrank ℂ P : ℂ) = trace ℂ U f := hf.trace.symm

def nu := (Nat.card G : ℂ)⁻¹ * ∑ g, ρ.character (g^2)
def total := (Nat.card G : ℂ)⁻¹ * ∑ g, conj (ρ.character g) ^ 2

omit [IsIrreducible ρ] in
lemma dimensions (ε : ℂ) (he : ε * ε = 1) :
    (finrank ℂ (fixed ρ ε) : ℂ) = (2:ℂ)⁻¹ * (total ρ + ε * conj (nu ρ)) := by
  rw [traceProj _ _ (projected ρ ε he),avg,mul_smul_comm,mul_sum]
  simp only [map_smul,map_add,map_sum,smul_eq_mul,twisted,nu,map_mul,map_inv₀,map_natCast]
  have tr (g : G) : trace ℂ (Forms V) (action ρ g) = conj (ρ.character g)^2 := by
    change (linHom ρ ρ.dual).character g = _
    rw [char_linHom,char_dual,conjugate,sq]
  simp_rw [tr]
  rfl

omit [Fintype G] in
lemma dualSimple : IsIrreducible ρ.dual := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have nt : Nontrivial (Subrepresentation ρ.dual) :=
    ⟨⊥,⊤,fun h => (bot_ne_top : (⊥ : Submodule ℂ (Dual ℂ V)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)⟩
  refine { eq_bot_or_eq_top := fun U => ?_ }
  let P : Subrepresentation ρ := ⟨U.toSubmodule.dualCoannihilator,by
    intro g x hx
    rw [Submodule.mem_dualCoannihilator] at hx ⊢
    intro f hf
    have e := hx _ (U.apply_mem_toSubmodule g⁻¹ hf)
    change f (ρ (g⁻¹)⁻¹ x) = 0 at e
    simpa using e⟩
  have e : P.toSubmodule.dualAnnihilator = U.toSubmodule :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  rcases IsSimpleOrder.eq_bot_or_eq_top P with h|h
  · right
    apply Subrepresentation.toSubmodule_injective
    rw [← e,h]
    exact Submodule.dualAnnihilator_bot
  · left
    apply Subrepresentation.toSubmodule_injective
    rw [← e,h]
    exact Submodule.dualAnnihilator_top

lemma dichotomy (n : ℕ) (hn : (n : ℂ) = total ρ) :
    n ≤ 1 ∧ (n = 0 ↔ ∃ g, (ρ.character g).im ≠ 0) := by
  let := invertibleOfNonzero (size_ne (G := G))
  have := dualSimple ρ
  have e : total ρ = if Nonempty (Representation.Equiv ρ ρ.dual) then 1 else 0 := by
    simpa only [total,sq,conjugate,char_dual] using char_orthonormal ρ.dual ρ
  rw [e] at hn
  by_cases h : Nonempty (Representation.Equiv ρ ρ.dual)
  · rw [ite_eq_left h] at hn
    have one : n = 1 := by exact_mod_cast hn
    rw [one]
    have real (g) : (ρ.character g).im = 0 := by
      have q := congrFun (char_iso h.some) g
      rw [char_dual,← conjugate] at q
      have t := congrArg Complex.im q
      simp only [Complex.conj_im] at t
      linarith
    simp [real]
  · rw [ite_eq_right h] at hn
    have zero : n = 0 := by exact_mod_cast hn
    refine ⟨by omega,iff_of_true zero ?_⟩
    by_contra! real
    have r (g) : ρ.dual.character g = ρ.character g := by
      rw [char_dual,← conjugate]
      apply Complex.ext <;> simp [real]
    have ho := char_orthonormal ρ.dual ρ
    rw [ite_eq_right h] at ho
    simp_rw [r] at ho
    rw [char_orthonormal,ite_eq_left ⟨Representation.Equiv.refl ρ⟩] at ho
    exact one_ne_zero ho

lemma nonzero {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (P : Submodule ℂ U) : 0 < finrank ℂ P ↔ ∃ v : P, v ≠ 0 :=
  finrank_pos_iff_exists_ne_zero

def invariant (B : Forms V) := ∀ g x y, B (ρ g x) (ρ g y) = B x y

omit [IsIrreducible ρ] [Fintype G] in
lemma positive (ε : ℂ) : 0 < finrank ℂ (fixed ρ ε) ↔
    ∃ B : Forms V, B ≠ 0 ∧ invariant ρ B ∧ ∀ x y, B y x = ε * B x y := by
  rw [nonzero (fixed ρ ε)]
  constructor
  · rintro ⟨⟨B,h⟩,hne⟩
    refine ⟨B,fun e => hne (Subtype.ext e),?_,?_⟩
    · intro g x y
      have a : action ρ g⁻¹ B = B := h.1 g⁻¹
      simpa only [act,inv_inv] using congrArg (fun F : Forms V => F x y) a
    · intro x y
      have a : swap B = ε • B := Module.End.mem_eigenspace_iff.mp h.2
      exact congrArg (fun F : Forms V => F x y) a
  · rintro ⟨B,hn,hi,hs⟩
    have mem : B ∈ fixed ρ ε := by
      constructor
      · intro g
        ext x y
        exact hi g⁻¹ x y
      · apply Module.End.mem_eigenspace_iff.mpr
        ext x y
        exact hs x y
    exact ⟨⟨B,mem⟩,fun e => hn (congrArg Subtype.val e)⟩

/-- grp.chars.square-roots.proof (a,b). The two projections keep the sums and
differences of coordinate forms, respectively. -/
theorem indicator :
    (nu ρ = 1 ∨ nu ρ = 0 ∨ nu ρ = -1) ∧
    (nu ρ = 0 ↔ ∃ g, (ρ.character g).im ≠ 0) ∧
    (nu ρ = 1 ↔ ∃ B : Forms V, B ≠ 0 ∧ invariant ρ B ∧ ∀ x y, B y x = B x y) ∧
    (nu ρ = -1 ↔ ∃ B : Forms V, B ≠ 0 ∧ invariant ρ B ∧ ∀ x, B x x = 0) := by
  let s := finrank ℂ (fixed ρ 1)
  let a := finrank ℂ (fixed ρ (-1))
  have hs := dimensions ρ 1 (by norm_num)
  have ha := dimensions ρ (-1) (by norm_num)
  have sum : ((s+a:ℕ):ℂ) = total ρ := by
    unfold s a; rw [Nat.cast_add,hs,ha]; ring
  have diff : nu ρ = (s:ℂ) - a := by
    apply (starRingEnd ℂ).injective
    rw [map_sub,map_natCast,map_natCast]
    unfold s a; rw [hs,ha]; ring
  obtain ⟨le,zero⟩ := dichotomy ρ _ sum
  have sym : 0 < s ↔ ∃ B : Forms V, B ≠ 0 ∧ invariant ρ B ∧ ∀ x y, B y x = B x y := by
    simpa only [one_mul] using positive ρ 1
  have alt : 0 < a ↔ ∃ B : Forms V, B ≠ 0 ∧ invariant ρ B ∧ ∀ x, B x x = 0 := by
    rw [show a = _ from rfl,positive]
    apply exists_congr
    intro B
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro h x
      have t := h x x
      linear_combination t / 2
    · intro h x y
      have t := h (x+y)
      simp only [map_add,LinearMap.add_apply,h,zero_add,add_zero] at t
      linear_combination t
  rw [← sym,← alt,← zero,diff]
  have cases' : (s = 0 ∧ a = 0) ∨ (s = 1 ∧ a = 0) ∨ (s = 0 ∧ a = 1) := by omega
  rcases cases' with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;> norm_num [u,v]

def roots (g : G) := univ.filter fun x => x^2 = g

lemma constant (x y : G) (h : ConjClasses.mk x = ConjClasses.mk y) :
    (roots x).card = (roots y).card := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  refine card_bij' (fun t _ => g*t*g⁻¹) (fun t _ => g⁻¹*t*g) ?_ ?_ ?_ ?_
  · intro t ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← (mem_filter.mp ht).2]; simp only [sq]; group
  · intro t ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [show (g⁻¹*t*g)^2 = g⁻¹*t^2*g by simp only [sq]; group,(mem_filter.mp ht).2]
    group
  all_goals intros; group

include sep in
/-- grp.chars.square-roots.proof (c). Expand the root counts, including at the identity. -/
theorem squareRoots :
    (∀ g, ((roots g).card : ℂ) = ∑ i, nu (R i) * (R i).character g) ∧
    ((roots (1:G)).card : ℂ) = ∑ i, nu (R i) * (R i).character 1 := by
  have formula (g : G) : ((roots g).card : ℂ) = ∑ i, nu (R i) * (R i).character g := by
    rw [expand R sep (fun x => ((roots x).card : ℂ))
      (fun x y h => by rw [constant x y h]) g]
    refine sum_congr rfl fun i _ => ?_
    have real : conj (nu (R i)) = nu (R i) := by
      rcases (indicator (R i)).1 with h|h|h <;> simp [h]
    congr 1
    conv_rhs => rw [← real,nu,map_mul,map_inv₀,map_natCast,map_sum,← sum_fiberwise univ (fun x : G => x^2)]
    unfold coeff
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [sum_congr rfl (g := fun _ => conj ((R i).character t)) (fun x hx =>
      congrArg (fun y => conj ((R i).character y)) (mem_filter.mp hx).2)]
    simp [roots,conjugate]
  exact ⟨formula,formula 1⟩

