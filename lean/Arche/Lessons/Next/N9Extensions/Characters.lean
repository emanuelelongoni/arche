import Arche.Lessons.Next.N9Extensions.Six
import Arche.Lessons.Next.N9Lost.DivisibleInjective
import Mathlib

/-!
# Extensions by the integers are characters

Certificate for `mod.glue.characters.proof`. The group `ℚ/ℤ` is Mathlib's `AddCircle (1 : ℚ)`, the
quotient of `ℚ` by the multiples of `1`, and homomorphisms of abelian groups are `ℤ`-linear maps.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.Characters

open Function Six
open Arche.Lessons.ExactSequences
open Arche.Lessons.ExactSequences.Extensions (restrictions represents)

/-- The group `ℚ/ℤ`. -/
abbrev Circle := AddCircle (1 : ℚ)

/-- The inclusion of `ℤ` in `ℚ`. -/
def ints : ℤ →ₗ[ℤ] ℚ := (Int.castAddHom ℚ).toIntLinearMap

/-- The projection of `ℚ` to `ℚ/ℤ`. -/
def frac : ℚ →ₗ[ℤ] Circle := (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap

theorem ints_apply (n : ℤ) : ints n = (n : ℚ) := rfl

theorem frac_apply (q : ℚ) : frac q = (q : Circle) := rfl

theorem ints_injective : Injective ints := fun _ _ h => Int.cast_injective (α := ℚ) h

theorem frac_surjective : Surjective frac := QuotientAddGroup.mk_surjective

theorem frac_eq_zero (q : ℚ) : frac q = 0 ↔ ∃ n : ℤ, (n : ℚ) = q := by
  rw [frac_apply, AddCircle.coe_eq_zero_iff]
  exact exists_congr fun n => by rw [zsmul_eq_mul, mul_one]

theorem ints_frac : Exact ints frac := fun q => frac_eq_zero q

variable {C : Type*} [AddCommGroup C]

/-- `E_χ = {(q,c) ∈ ℚ ⊕ C : q lies over χ c}`. -/
abbrev middle (χ : C →ₗ[ℤ] Circle) : Submodule ℤ (ℚ × C) := pairs frac χ

theorem mem_middle (χ : C →ₗ[ℤ] Circle) (z : ℚ × C) : z ∈ middle χ ↔ (z.1 : Circle) = χ z.2 :=
  Iff.rfl

/-- The inclusion `n ↦ (n,0)` of `ℤ` in `E_χ`. -/
abbrev incl (χ : C →ₗ[ℤ] Circle) : ℤ →ₗ[ℤ] middle χ := inl ints frac ints_frac χ

/-- The projection `(q,c) ↦ c` of `E_χ` to `C`. -/
abbrev proj (χ : C →ₗ[ℤ] Circle) : middle χ →ₗ[ℤ] C := snd frac χ

theorem incl_val (χ : C →ₗ[ℤ] Circle) (n : ℤ) : (incl χ n).val = ((n : ℚ), 0) := rfl

theorem proj_apply (χ : C →ₗ[ℤ] Circle) (z : middle χ) : proj χ z = z.val.2 := rfl

/-! ### Step 1 -/

/-- Only `0` has a finite order in `ℚ`. -/
theorem rat_order {q : ℚ} (h : IsOfFinAddOrder q) : q = 0 := by
  obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  rw [nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- A homomorphism from a group of elements of finite order to `ℚ` is `0`. -/
theorem to_rat (hC : ∀ c : C, IsOfFinAddOrder c) (v : C →ₗ[ℤ] ℚ) : v = 0 :=
  LinearMap.ext fun c => rat_order (v.toAddMonoidHom.isOfFinAddOrder (hC c))

universe v

section Presentation

variable {K P : Type v} [AddCommGroup K] [AddCommGroup P] (k : K →ₗ[ℤ] P) (π : P →ₗ[ℤ] C)

/-- Every homomorphism `K → ℚ` can be extended to `P`, as `ℚ` is injective. -/
theorem extend (ik : Injective k) (u : K →ₗ[ℤ] ℚ) : ∃ w : P →ₗ[ℤ] ℚ, w.comp k = u := by
  obtain ⟨w, hw⟩ := N9Lost.DivisibleInjective.injective_of_divisible.{0, 0, v}
    N9Lost.DivisibleInjective.rat_divisible P k.range
    (u.comp (LinearEquiv.ofInjective k ik).symm.toLinearMap)
  refine ⟨w, LinearMap.ext fun z => ?_⟩
  have h := hw (LinearEquiv.ofInjective k ik z)
  simpa using h

/-- `Ext(C,ℚ) = 0`. -/
theorem ext_rat (ik : Injective k) (z : Ext k ℚ) : z = 0 := by
  obtain ⟨u, rfl⟩ := (restrictions k ℚ).mkQ_surjective z
  obtain ⟨w, rfl⟩ := extend k ik u
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩

/-- Step 1. The connecting map is an isomorphism, and its value at `χ` is the class of `E_χ`. -/
theorem connecting [Module.Projective ℤ P] (hC : ∀ c : C, IsOfFinAddOrder c)
    (ik : Injective k) (ep : Exact k π) (sp : Surjective π) :
    ∃ δ : (C →ₗ[ℤ] Circle) ≃+ Ext k ℤ,
      ∀ χ, (∃ u, represents k π (incl χ) (proj χ) u) ∧
        ∀ u, represents k π (incl χ) (proj χ) u → δ χ = cls k u := by
  obtain ⟨-, ⟨δ, some, value, -, -, e₂, e₃, -⟩, -⟩ :=
    six k π ints frac ik ep sp ints_injective ints_frac frac_surjective
  have inj : Injective δ := (injective_iff_map_eq_zero δ).mpr fun χ h => by
    obtain ⟨v, rfl⟩ := (e₂ χ).mp h
    rw [to_rat hC v, map_zero]
  have sur : Surjective δ := fun z => (e₃ z).mp (ext_rat k ik _)
  exact ⟨AddEquiv.ofBijective δ.toAddMonoidHom ⟨inj, sur⟩, fun χ => ⟨some χ, value χ⟩⟩

end Presentation

/-! ### Step 2 -/

/-- The elements of finite order in `E_χ` are the `(0,c)` with `χ c = 0`. -/
theorem finite_order (hC : ∀ c : C, IsOfFinAddOrder c) (χ : C →ₗ[ℤ] Circle) (z : middle χ) :
    IsOfFinAddOrder z ↔ ∃ c, χ c = 0 ∧ z.val = (0, c) := by
  constructor
  · intro h
    have q0 : z.val.1 = 0 := rat_order
      (((LinearMap.fst ℤ ℚ C).comp (middle χ).subtype).toAddMonoidHom.isOfFinAddOrder h)
    refine ⟨z.val.2, ?_, Prod.ext q0 rfl⟩
    rw [← (mem_middle χ z.val).mp z.property, q0]
    rfl
  · rintro ⟨c, -, hz⟩
    obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hC c)
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext ?_⟩
    change n • z.val = 0
    rw [hz, Prod.smul_mk, smul_zero, h]
    rfl

/-! ### Step 3 -/

/-- The projection `(q,c) ↦ q`. -/
def height (χ : C →ₗ[ℤ] Circle) : middle χ →ₗ[ℤ] ℚ := LinearMap.fst ℤ ℚ C ∘ₗ (middle χ).subtype

/-- The map `c ↦ (0,c)` from the kernel of `χ`. -/
def flat (χ : C →ₗ[ℤ] Circle) : χ.ker →ₗ[ℤ] middle χ :=
  (LinearMap.inr ℤ ℚ C ∘ₗ χ.ker.subtype).codRestrict _ fun c => by
    change frac 0 = χ c.val
    rw [map_zero, LinearMap.mem_ker.mp c.property]

theorem flat_height (χ : C →ₗ[ℤ] Circle) : Exact (flat χ) (height χ).rangeRestrict := by
  intro z
  constructor
  · intro h
    have q0 : z.val.1 = 0 := congrArg Subtype.val h
    refine ⟨⟨z.val.2, ?_⟩, Subtype.ext (Prod.ext q0.symm rfl)⟩
    rw [LinearMap.mem_ker, ← (mem_middle χ z.val).mp z.property, q0]
    rfl
  · rintro ⟨c, rfl⟩
    rfl

/-- If `C` is finite, then `E_χ` is finitely generated: `ℤ` and `C` are. -/
theorem middle_finite [Finite C] (χ : C →ₗ[ℤ] Circle) : Module.Finite ℤ (middle χ) := by
  have e := pairs_extension ints frac ints_injective ints_frac frac_surjective χ
  have : Module.Finite ℤ C := Module.Finite.of_finite
  have : Module.Finite ℤ (proj χ).ker := by
    rw [e.2.1.linearMap_ker_eq]
    infer_instance
  have : Module.Finite ℤ (middle χ ⧸ (proj χ).ker) :=
    Module.Finite.equiv ((proj χ).quotKerEquivOfSurjective e.2.2).symm
  exact Module.Finite.of_submodule_quotient (proj χ).ker

/-- A finitely generated subgroup of `ℚ` other than `0` has a basis with one element. -/
theorem subgroup_rat (G : Submodule ℤ ℚ) [Module.Finite ℤ G] (hG : ∃ q ∈ G, q ≠ 0) :
    Nonempty (G ≃ₗ[ℤ] ℤ) := by
  -- It has a basis, since only `0` has a finite order in it.
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := G)
  -- Any two elements of `ℚ` are dependent over `ℤ`.
  have one : Subsingleton (Fin n) := by
    refine ⟨fun s t => by_contra fun hst => ?_⟩
    let x := (b s : ℚ)
    let y := (b t : ℚ)
    have dep : (y.num * x.den) • b s - (x.num * y.den) • b t = 0 := by
      refine Subtype.ext ?_
      change (y.num * x.den : ℤ) • x - (x.num * y.den : ℤ) • y = 0
      rw [zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      have hx := Rat.mul_den_eq_num x
      have hy := Rat.mul_den_eq_num y
      rw [← hx, ← hy]
      ring
    have coord := congrArg (fun z => b.repr z t) dep
    simp [hst] at coord
    have hx : x ≠ 0 := fun h => b.ne_zero s (Subtype.ext h)
    exact hx coord
  obtain ⟨q, hq, q0⟩ := hG
  have some : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := b.repr.toEquiv.subsingleton
    exact q0 (congrArg Subtype.val (Subsingleton.elim (⟨q, hq⟩ : G) 0))
  have := uniqueOfSubsingleton some.some
  exact ⟨b.equivFun.trans (LinearEquiv.funUnique (Fin n) ℤ ℤ)⟩

/-- Step 3. If `C` is finite, then `E_χ ≅ ℤ ⊕ ker χ`. -/
theorem splitting [Finite C] (χ : C →ₗ[ℤ] Circle) : Nonempty (middle χ ≃+ ℤ × χ.ker) := by
  have := middle_finite χ
  let G := (height χ).range
  -- The image contains `ℤ`.
  obtain ⟨e⟩ := subgroup_rat G ⟨1, ⟨incl χ 1, by simp [height, incl_val]⟩, one_ne_zero⟩
  -- Over a group with a basis a surjection has a section.
  have : Module.Projective ℤ G := Module.Projective.of_equiv e.symm
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property (height χ).rangeRestrict LinearMap.id
    (height χ).surjective_rangeRestrict
  have inj : Injective (flat χ) := fun c d h =>
    Subtype.ext (congrArg (fun z => z.val.2) h)
  let s := ((flat_height χ).splitSurjectiveEquiv inj ⟨sec, hsec⟩).val
  exact ⟨((s.trans (LinearEquiv.prodComm ℤ _ _)).trans
    (e.prodCongr (LinearEquiv.refl ℤ _))).toAddEquiv⟩

/-- `mod.glue.characters.proof`. Let every element of the abelian group `C` have a finite order. For
`χ : C → ℚ/ℤ` the pairs `E_χ` form an extension of `C` by `ℤ`.
(a) For every exact sequence `0 → K → P → C → 0` with `P` projective, `χ ↦ E_χ` gives an isomorphism
of the group `Hom(C,ℚ/ℤ)` to `Ext(C,ℤ) = Hom(K,ℤ)/{v|_K}`: its value at `χ` is the class of `E_χ`.
In particular every extension of `C` by `ℤ` is equivalent to `E_χ` for exactly one `χ`.
(b) The elements of finite order in `E_χ` are the `(0,c)` with `c ∈ ker χ`.
(c) If `C` is finite, then `E_χ ≅ ℤ ⊕ ker χ`. -/
theorem characters (hC : ∀ c : C, IsOfFinAddOrder c) :
    (∀ χ : C →ₗ[ℤ] Circle,
      Injective (incl χ) ∧ Exact (incl χ) (proj χ) ∧ Surjective (proj χ)) ∧
    (∀ (K P : Type v) [AddCommGroup K] [AddCommGroup P] [Module.Projective ℤ P]
      (k : K →ₗ[ℤ] P) (π : P →ₗ[ℤ] C), Injective k → Exact k π → Surjective π →
      (∃ δ : (C →ₗ[ℤ] Circle) ≃+ Ext k ℤ,
        ∀ χ, (∃ u, represents k π (incl χ) (proj χ) u) ∧
          ∀ u, represents k π (incl χ) (proj χ) u → δ χ = cls k u) ∧
      ∀ (E : Type v) [AddCommGroup E] (i : ℤ →ₗ[ℤ] E) (q : E →ₗ[ℤ] C),
        Injective i → Exact i q → Surjective q →
        ∃! χ : C →ₗ[ℤ] Circle, ∃ h : E ≃ₗ[ℤ] middle χ,
          (∀ n, h (i n) = incl χ n) ∧ ∀ x, proj χ (h x) = q x) ∧
    (∀ (χ : C →ₗ[ℤ] Circle) (z : middle χ),
      IsOfFinAddOrder z ↔ ∃ c, χ c = 0 ∧ z.val = (0, c)) ∧
    (Finite C → ∀ χ : C →ₗ[ℤ] Circle, Nonempty (middle χ ≃+ ℤ × χ.ker)) := by
  have ext (χ : C →ₗ[ℤ] Circle) :=
    pairs_extension ints frac ints_injective ints_frac frac_surjective χ
  refine ⟨ext, fun K P _ _ _ k π ik ep sp => ?_, finite_order hC, fun _ => splitting⟩
  obtain ⟨δ, hδ⟩ := connecting k π hC ik ep sp
  refine ⟨⟨δ, hδ⟩, fun E _ i q hi ex sq => ?_⟩
  obtain ⟨u, hu⟩ := Extensions.lift k π ep i q hi ex sq
  have same (χ) : (∃ h : E ≃ₗ[ℤ] middle χ, (∀ n, h (i n) = incl χ n) ∧ ∀ x, proj χ (h x) = q x) ↔
      δ χ = cls k u := by
    obtain ⟨v, hv⟩ := (hδ χ).1
    rw [(hδ χ).2 v hv]
    exact (Extensions.classify k π ik ep sp i q _ _ hi ex (ext χ).1 (ext χ).2.1 hu hv).trans eq_comm
  refine ⟨δ.symm (cls k u), (same _).mpr (δ.apply_symm_apply _), fun χ h => ?_⟩
  exact (δ.eq_symm_apply).mpr ((same χ).mp h)

end Arche.Lessons.Next.N9Extensions.Characters
