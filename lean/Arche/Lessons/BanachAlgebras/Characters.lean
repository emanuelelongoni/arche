import Arche.Lessons.BanachAlgebras.GelfandMazur
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Tactic

/-!
Characters of a commutative complex Banach algebra and its maximal ideals.

A character is a linear map `A → ℂ` with `χ (a b) = χ a χ b` and `χ 1 = 1`; this is
the same as an algebra homomorphism `A →ₐ[ℂ] ℂ`. No continuity is assumed.
-/

namespace Arche.Lessons.BanachAlgebras.Characters

open Filter Topology
open Arche.Lessons.BanachAlgebras.Algebra

/-- The set `X_A` of all characters. -/
def Char (A : Type*) [NormedCommRing A] [NormedAlgebra ℂ A] : Type _ := A →ₐ[ℂ] ℂ

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]

noncomputable instance : FunLike (Char A) A ℂ := inferInstanceAs (FunLike (A →ₐ[ℂ] ℂ) A ℂ)
noncomputable instance : AlgHomClass (Char A) ℂ A ℂ := inferInstanceAs (AlgHomClass (A →ₐ[ℂ] ℂ) ℂ A ℂ)

/-- The coarsest topology for which all functions `χ ↦ χ a` are continuous. -/
noncomputable instance : TopologicalSpace (Char A) :=
  ⨅ a : A, TopologicalSpace.induced (fun c : Char A => c a) inferInstance

/-- The characters are exactly the linear maps of the definition. -/
noncomputable def ofLinear (f : A →ₗ[ℂ] ℂ) (hmul : ∀ a b, f (a * b) = f a * f b) (h1 : f 1 = 1) : Char A :=
  AlgHom.ofLinearMap f h1 hmul

theorem apply_scalar (c : Char A) (l : ℂ) : c (algebraMap ℂ A l) = l := AlgHomClass.commutes c l

/-- The kernel of a character. -/
noncomputable def ker (c : Char A) : Ideal A := RingHom.ker (c : A →+* ℂ)

theorem mem_ker {c : Char A} {a : A} : a ∈ ker c ↔ c a = 0 := Iff.rfl

/-- Step 1. `χ a - a` lies in the kernel, so it is not invertible. -/
theorem value_mem (c : Char A) (a : A) : c a ∈ spectrum ℂ a := by
  intro h
  have h1 : IsUnit (c (algebraMap ℂ A (c a) - a)) := IsUnit.map c h
  rw [map_sub, apply_scalar, sub_self] at h1
  exact not_isUnit_zero h1

variable [CompleteSpace A] [NormOneClass A]

/-- Step 1. Part (a). -/
theorem bounds (c : Char A) : (∀ a : A, ‖c a‖ ≤ radius a ∧ radius a ≤ ‖a‖) ∧ Continuous c := by
  have h : ∀ a : A, ‖c a‖ ≤ radius a := fun a => spectrum_bound a (value_mem c a)
  refine ⟨fun a => ⟨h a, radius_le_norm a⟩, ?_⟩
  exact AddMonoidHomClass.continuous_of_bound c 1 fun a => by
    rw [one_mul]; exact (h a).trans (radius_le_norm a)

omit [CompleteSpace A] [NormOneClass A] in
/-- Step 2. The kernel of a character is a maximal ideal, since the quotient is `ℂ`. -/
theorem ker_maximal (c : Char A) : (ker c).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (c : A →+* ℂ) fun l => ⟨algebraMap ℂ A l, apply_scalar c l⟩

omit [CompleteSpace A] [NormOneClass A] in
/-- Step 2. The kernel determines `χ`, because `a - χ a` lies in it. -/
theorem ker_injective {c d : Char A} (h : ker c = ker d) : c = d := by
  refine DFunLike.ext _ _ fun a => ?_
  have h1 : a - algebraMap ℂ A (c a) ∈ ker c := by
    rw [mem_ker, map_sub, apply_scalar, sub_self]
  rw [h, mem_ker, map_sub, apply_scalar, sub_eq_zero] at h1
  exact h1.symm

omit [NormedAlgebra ℂ A] in
/-- Step 2. No element of a maximal ideal is invertible, so its elements have distance at
least `1` from `1`. -/
theorem far_from_one {I : Ideal A} (hI : I.IsMaximal) {x : A} (hx : x ∈ I) : 1 ≤ ‖1 - x‖ := by
  by_contra! h
  obtain ⟨-, h1, -⟩ := near_one h
  rw [sub_sub_cancel] at h1
  exact hI.ne_top ((Ideal.eq_top_iff_one I).2 (h1 ▸ I.mul_mem_right _ hx))

omit [NormedAlgebra ℂ A] in
/-- Step 2. A maximal ideal is closed: its closure is an ideal that does not contain `1`. -/
theorem maximal_closed {I : Ideal A} (hI : I.IsMaximal) : IsClosed (I : Set A) := by
  have hne : I.closure ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ closure (I : Set A) := by
      rw [← Ideal.coe_closure, htop]; trivial
    have hcl : IsClosed {x : A | 1 ≤ ‖1 - x‖} :=
      isClosed_le continuous_const (continuous_const.sub continuous_id).norm
    have h2 : (1 : A) ∈ {x : A | 1 ≤ ‖1 - x‖} :=
      closure_minimal (fun x hx => far_from_one hI hx) hcl h1
    norm_num at h2
  have heq : I = I.closure := hI.eq_of_le hne fun x hx => subset_closure hx
  rw [heq, Ideal.coe_closure]
  exact isClosed_closure

/-- Step 2. Each maximal ideal is the kernel of a character: the quotient is a Banach
algebra and a field, so it is `ℂ`. -/
theorem exists_char {I : Ideal A} (hI : I.IsMaximal) : ∃ c : Char A, ker c = I := by
  have hcl : IsClosed (I : Set A) := maximal_closed hI
  have hcomplete : CompleteSpace (A ⧸ I) := inferInstance
  have hnorm : NormOneClass (A ⧸ I) := ⟨by
    apply le_antisymm
    · simpa using Ideal.Quotient.norm_mk_le I (1 : A)
    · refine le_of_forall_pos_le_add fun e he => ?_
      obtain ⟨s, hs, hlt⟩ := Ideal.Quotient.norm_mk_lt (I := I) (1 : A ⧸ I) he
      have hmem : 1 - s ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hs, sub_self]
      have := far_from_one hI hmem
      rw [sub_sub_cancel] at this
      exact this.trans hlt.le⟩
  have hdiv : ∀ x : A ⧸ I, x ≠ 0 → IsUnit x := by
    intro x hx
    obtain ⟨y, hy⟩ := Ideal.Quotient.exists_inv (I := I) hx
    exact IsUnit.of_mul_eq_one y hy
  have hbij : Function.Bijective (Algebra.ofId ℂ (A ⧸ I)) := by
    have : Nontrivial (A ⧸ I) := NormOneClass.nontrivial
    refine ⟨(algebraMap ℂ (A ⧸ I)).injective, fun x => ?_⟩
    obtain ⟨l, hl⟩ := GelfandMazur.gelfandMazur hdiv x
    exact ⟨l, by rw [hl, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]⟩
  let e := AlgEquiv.ofBijective _ hbij
  let c : A →ₐ[ℂ] ℂ := (e.symm : (A ⧸ I) →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ I)
  refine ⟨c, ?_⟩
  ext x
  change e.symm (Ideal.Quotient.mk I x) = 0 ↔ x ∈ I
  rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Step 3. Part (c): the spectral values are the values of the characters. -/
theorem spectrum_eq (a : A) : spectrum ℂ a = Set.range fun c : Char A => c a := by
  ext l
  constructor
  · intro hl
    have h1 : Ideal.span {algebraMap ℂ A l - a} ≠ ⊤ := fun h =>
      hl (Ideal.span_singleton_eq_top.1 h)
    obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ h1
    obtain ⟨c, hc⟩ := exists_char hI
    refine ⟨c, ?_⟩
    have h2 : algebraMap ℂ A l - a ∈ ker c := by
      rw [hc]; exact hle (Ideal.subset_span rfl)
    rw [mem_ker, map_sub, apply_scalar, sub_eq_zero] at h2
    exact h2.symm
  · rintro ⟨c, rfl⟩
    exact value_mem c a

/-- Step 3. `r(a)` is the largest of the numbers `|χ a|`, by the formula for the spectrum. -/
theorem radius_greatest (a : A) : IsGreatest (Set.range fun c : Char A => ‖c a‖) (radius a) := by
  obtain ⟨l, hl, hr⟩ := (SpectrumRoots.byRoots a).1
  rw [spectrum_eq] at hl
  obtain ⟨c, rfl⟩ := hl
  refine ⟨⟨c, hr⟩, ?_⟩
  rintro _ ⟨d, rfl⟩
  exact ((bounds d).1 a).1

omit [CompleteSpace A] [NormOneClass A] in
/-- Step 4. The topology is the one of the product of copies of `ℂ`. -/
theorem inducing : IsInducing fun (c : Char A) (a : A) => c a := by
  refine ⟨?_⟩
  simp only [Pi.topologicalSpace, induced_iInf, induced_compose]
  rfl

/-- Step 4. The four families of conditions that single out the characters. -/
def conditions (A : Type*) [NormedCommRing A] [NormedAlgebra ℂ A] : Set (A → ℂ) :=
  {f | (∀ a b, f (a + b) = f a + f b) ∧ (∀ (l : ℂ) a, f (l • a) = l * f a) ∧
    (∀ a b, f (a * b) = f a * f b) ∧ f 1 = 1}

omit [CompleteSpace A] [NormOneClass A] in
theorem conditions_closed : IsClosed (conditions A) := by
  have h1 : IsClosed {f : A → ℂ | ∀ a b, f (a + b) = f a + f b} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).add (continuous_apply b))
  have h2 : IsClosed {f : A → ℂ | ∀ (l : ℂ) a, f (l • a) = l * f a} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun a =>
      isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply a))
  have h3 : IsClosed {f : A → ℂ | ∀ a b, f (a * b) = f a * f b} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
  have h4 : IsClosed {f : A → ℂ | f 1 = 1} := isClosed_eq (continuous_apply _) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- Step 4. The image of `X_A` is a closed subset of the product of the discs `|z| ≤ ‖a‖`. -/
theorem range_eq : (Set.range fun (c : Char A) (a : A) => c a) =
    (Set.univ.pi fun a : A => Metric.closedBall (0 : ℂ) ‖a‖) ∩ conditions A := by
  ext f
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun a _ => mem_closedBall_zero_iff.2 (((bounds c).1 a).1.trans ((bounds c).1 a).2),
      map_add c, fun l a => ?_, map_mul c, map_one c⟩
    exact map_smul c l a
  · rintro ⟨-, h1, h2, h3, h4⟩
    exact ⟨ofLinear ⟨⟨f, h1⟩, h2⟩ h3 h4, rfl⟩

/-- Step 4. `X_A` is compact, by Tychonoff's theorem for the product of the discs. -/
theorem compact : CompactSpace (Char A) := by
  refine ⟨inducing.isCompact_iff.2 ?_⟩
  rw [Set.image_univ, range_eq]
  exact (isCompact_univ_pi fun a : A => isCompact_closedBall (0 : ℂ) ‖a‖).inter_right
    conditions_closed

omit [CompleteSpace A] [NormOneClass A] in
theorem hausdorff : T2Space (Char A) :=
  T2Space.of_injective_continuous (f := fun (c : Char A) (a : A) => c a)
    (fun _ _ h => DFunLike.coe_injective h) inducing.continuous

/-- Step 4. The Gelfand transform `a ↦ (χ ↦ χ a)`, a homomorphism of algebras. -/
noncomputable def transform (A : Type*) [NormedCommRing A] [NormedAlgebra ℂ A] : A →ₐ[ℂ] C(Char A, ℂ) where
  toFun a := ⟨fun c => c a, (continuous_apply a).comp inducing.continuous⟩
  map_one' := by ext c; exact map_one c
  map_mul' a b := by ext c; exact map_mul c a b
  map_zero' := by ext c; exact map_zero c
  map_add' a b := by ext c; exact map_add c a b
  commutes' l := by ext c; exact apply_scalar c l

theorem transform_kernel (a : A) : transform A a = 0 ↔ radius a = 0 := by
  obtain ⟨⟨c, hc⟩, hle⟩ := radius_greatest a
  constructor
  · intro h
    have h1 : c a = 0 := congrArg (fun f : C(Char A, ℂ) => f c) h
    rw [← hc]
    simp [h1]
  · intro h
    ext d
    have h1 : ‖d a‖ ≤ 0 := h ▸ hle ⟨d, rfl⟩
    exact norm_le_zero_iff.1 h1

variable (A) in
/-- ana.banach-algebras.characters.proof. Parts (a), (b), (c), (d). -/
theorem characters :
    (∀ c : Char A, (∀ a : A, ‖c a‖ ≤ radius a ∧ radius a ≤ ‖a‖) ∧ Continuous c) ∧
    Function.Bijective (fun c : Char A =>
      (⟨ker c, ker_maximal c⟩ : {I : Ideal A // I.IsMaximal})) ∧
    (∀ a : A, spectrum ℂ a = (Set.range fun c : Char A => c a) ∧
      ⨆ c : Char A, ‖c a‖ = radius a) ∧
    CompactSpace (Char A) ∧ T2Space (Char A) ∧
    ∃ G : A →ₐ[ℂ] C(Char A, ℂ), (∀ (a : A) (c : Char A), G a c = c a) ∧
      ∀ a : A, G a = 0 ↔ radius a = 0 :=
  ⟨bounds, ⟨fun _ _ h => ker_injective (congrArg Subtype.val h),
      fun I => (exists_char I.2).imp fun _ hc => Subtype.ext hc⟩,
    fun a => ⟨spectrum_eq a, (radius_greatest a).csSup_eq⟩, compact, hausdorff,
    transform A, fun _ _ => rfl, transform_kernel⟩

end Arche.Lessons.BanachAlgebras.Characters
