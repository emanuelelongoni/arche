import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic

/-!
# The automorphism group of a group with trivial centre

Conjugation by `g` is `MulAut.conj g`, and `MulAut G` is the group of the automorphisms of `G`, with
composition as product.
-/

namespace Arche.Lessons.Next.N2Self.Centreless

open Subgroup

variable {G : Type*} [Group G]

/-- The subgroup of the inner automorphisms of `G`. -/
abbrev Inn (G : Type*) [Group G] : Subgroup (MulAut G) := (MulAut.conj : G →* MulAut G).range

/-- A group is complete if its centre is trivial and every automorphism of it is a conjugation. -/
def Complete (A : Type*) [Group A] : Prop :=
  center A = ⊥ ∧ ∀ β : MulAut A, ∃ a : A, β = MulAut.conj a

/-! ## The facts taken from the theorem on inner automorphisms -/

/-- `f c_g f⁻¹ = c_{f(g)}`. -/
theorem conj_conj (f : MulAut G) (g : G) : f * MulAut.conj g * f⁻¹ = MulAut.conj (f g) := by
  ext x
  simp [MulAut.mul_apply]

/-- `I` is normal in `A`. -/
theorem inn_normal : (Inn G).Normal :=
  ⟨by rintro _ ⟨g, rfl⟩ f; exact ⟨f g, (conj_conj f g).symm⟩⟩

/-- As the centre is trivial, `g ↦ c_g` is injective. -/
theorem conj_injective (hZ : center G = ⊥) :
    Function.Injective (MulAut.conj : G →* MulAut G) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hc : g ∈ center G := by
    rw [mem_center_iff]
    intro x
    have h := DFunLike.congr_fun hg x
    simp only [MulAut.conj_apply, MulAut.one_apply] at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  rwa [hZ, mem_bot] at hc

/-- The isomorphism `g ↦ c_g` from `G` to `I`. -/
noncomputable def toInn (hZ : center G = ⊥) : G ≃* Inn G :=
  MonoidHom.ofInjective (conj_injective hZ)

theorem toInn_coe (hZ : center G = ⊥) (g : G) : (toInn hZ g : MulAut G) = MulAut.conj g := rfl

/-! ## Step 1 -/

/-- Step 1. Only the identity commutes with all conjugations. -/
theorem step1 (hZ : center G = ⊥) (f : MulAut G)
    (hf : ∀ g : G, f * MulAut.conj g = MulAut.conj g * f) : f = 1 := by
  ext g
  have h : MulAut.conj (f g) = MulAut.conj g := by
    rw [← conj_conj, hf g, mul_inv_cancel_right]
  exact conj_injective hZ h

/-- The second sentence of (a). -/
theorem center_aut (hZ : center G = ⊥) : center (MulAut G) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  exact mem_bot.mpr (step1 hZ f fun g => (mem_center_iff.mp hf (MulAut.conj g)).symm)

/-! ## Step 2 -/

/-- Step 2. If `A` is complete, then `I` is characteristic: a conjugation keeps a normal subgroup. -/
theorem step2 (h : Complete (MulAut G)) : (Inn G).Characteristic := by
  rw [characteristic_iff_map_le]
  rintro β _ ⟨x, hx, rfl⟩
  obtain ⟨a, rfl⟩ := h.2 β
  exact inn_normal.conj_mem x hx a

/-! ## Step 3 -/

/-- The automorphism `α` of `G` with `β(c_g) = c_{α(g)}`: go to `I`, apply `β`, and come back. -/
theorem exists_alpha (hZ : center G = ⊥) (β : MulAut (MulAut G))
    (hβ : (Inn G).map β.toMonoidHom = Inn G) :
    ∃ α : MulAut G, ∀ g : G, β (MulAut.conj g) = MulAut.conj (α g) := by
  let r : Inn G ≃* Inn G := (β.subgroupMap (Inn G)).trans (MulEquiv.subgroupCongr hβ)
  refine ⟨((toInn hZ).trans r).trans (toInn hZ).symm, fun g => ?_⟩
  have h : toInn hZ ((toInn hZ).symm (r (toInn hZ g))) = r (toInn hZ g) :=
    (toInn hZ).apply_symm_apply _
  exact (congrArg (Subtype.val) h).symm

/-- Step 3. If `I` is characteristic in `A`, then `A` is complete. -/
theorem step3 (hZ : center G = ⊥) (hI : (Inn G).Characteristic) : Complete (MulAut G) := by
  refine ⟨center_aut hZ, fun β => ?_⟩
  obtain ⟨α, hα⟩ := exists_alpha hZ β (characteristic_iff_map_eq.mp hI β)
  refine ⟨α, ?_⟩
  -- `γ(f) = α⁻¹ β(f) α`
  let γ : MulAut (MulAut G) := MulAut.conj α⁻¹ * β
  have γ_apply (f : MulAut G) : γ f = α⁻¹ * β f * α := by
    simp [γ, MulAut.mul_apply]
  have γ_conj (g : G) : γ (MulAut.conj g) = MulAut.conj g := by
    rw [γ_apply, hα, ← conj_conj]
    group
  have γ_id (f : MulAut G) : γ f = f := by
    have key (g : G) : γ f * MulAut.conj g * (γ f)⁻¹ = f * MulAut.conj g * f⁻¹ := by
      have h := congrArg γ (conj_conj f g)
      rw [map_mul, map_mul, map_inv, γ_conj, γ_conj] at h
      rw [h, conj_conj]
    have h1 : f⁻¹ * γ f = 1 := step1 hZ _ fun g => by
      calc f⁻¹ * γ f * MulAut.conj g
          = f⁻¹ * (γ f * MulAut.conj g * (γ f)⁻¹) * γ f := by group
        _ = f⁻¹ * (f * MulAut.conj g * f⁻¹) * γ f := by rw [key g]
        _ = MulAut.conj g * (f⁻¹ * γ f) := by group
    exact (inv_mul_eq_one.mp h1).symm
  refine MulEquiv.ext fun f => ?_
  rw [MulAut.conj_apply]
  calc β f = α * (α⁻¹ * β f * α) * α⁻¹ := by group
    _ = α * f * α⁻¹ := by rw [← γ_apply, γ_id]

/-! ## Step 4 -/

/-- The centre of a simple group that is not abelian is trivial. -/
theorem center_simple [IsSimpleGroup G] (hG : ¬ ∀ x y : G, x * y = y * x) : center G = ⊥ := by
  refine (inferInstance : (center G).Normal).eq_bot_or_eq_top.resolve_right fun h => hG fun x y => ?_
  exact (mem_center_iff.mp (h ▸ mem_top x : x ∈ center G) y).symm

/-- A copy `K` of a simple group has only two normal subgroups. Here `K` is the image of `φ`, and `D` is
a subgroup of `K` that is normal in the group around it. -/
theorem copy_simple [IsSimpleGroup G] {A : Type*} [Group A] (φ : G →* A) (D : Subgroup A)
    (hD : D.Normal) (hle : D ≤ φ.range) : D = ⊥ ∨ D = φ.range := by
  rcases (hD.comap φ).eq_bot_or_eq_top with h | h
  · left
    rw [eq_bot_iff]
    intro d hd
    obtain ⟨g, rfl⟩ := hle hd
    have hg : g ∈ D.comap φ := hd
    rw [h, mem_bot] at hg
    simp [hg]
  · right
    refine le_antisymm hle ?_
    rintro _ ⟨g, rfl⟩
    exact (h ▸ mem_top g : g ∈ D.comap φ)

/-- Step 4. For a simple group that is not abelian every automorphism of `A` keeps `I`. -/
theorem step4 [IsSimpleGroup G] (hZ : center G = ⊥) : (Inn G).Characteristic := by
  rw [characteristic_iff_map_eq]
  intro β
  have hN : (Inn G).Normal := inn_normal
  -- `β(I)` is the image of `g ↦ β(c_g)`
  let φ : G →* MulAut G := β.toMonoidHom.comp MulAut.conj
  have hφ : (Inn G).map β.toMonoidHom = φ.range := MonoidHom.map_range _ _
  have hN' : φ.range.Normal := by
    rw [← hφ]
    exact hN.map _ β.surjective
  rw [hφ]
  have hD : (Inn G ⊓ φ.range).Normal := normal_inf_normal _ _
  have hD_ne : Inn G ⊓ φ.range ≠ ⊥ := by
    intro hbot
    -- then `β(I)` commutes with `I`
    have hcomm (x : MulAut G) (hx : x ∈ Inn G) (y : MulAut G) (hy : y ∈ φ.range) :
        x * y * x⁻¹ * y⁻¹ = 1 := by
      rw [← mem_bot, ← hbot, mem_inf]
      constructor
      · have := (Inn G).mul_mem hx (hN.conj_mem x⁻¹ ((Inn G).inv_mem hx) y)
        simpa only [mul_assoc] using this
      · exact φ.range.mul_mem (hN'.conj_mem y hy x) (φ.range.inv_mem hy)
    -- so it is trivial by Step 1
    have htriv (g : G) : g = 1 := by
      have h1 : φ g = 1 := step1 hZ _ fun a =>
        (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (hcomm _ ⟨a, rfl⟩ _ ⟨g, rfl⟩))).symm
      exact conj_injective hZ ((β.injective (h1.trans (map_one β).symm)).trans (map_one _).symm)
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact hg (htriv g)
  have h1 := (copy_simple MulAut.conj _ hD inf_le_left).resolve_left hD_ne
  have h2 := (copy_simple φ _ hD inf_le_right).resolve_left hD_ne
  exact h2.symm.trans h1

/-- Certifies `grp.self.centreless.proof`. For a group `G` with trivial centre: (a) only the identity of
`Aut G` commutes with all inner automorphisms, and the centre of `Aut G` is trivial; (b) `Aut G` is
complete exactly if the inner automorphisms are a characteristic subgroup. (c) If `G` is simple and not
abelian, then `Aut G` is complete. The trivial centre is not assumed in (c) but proved. -/
theorem centreless (G : Type*) [Group G] :
    (center G = ⊥ →
      (∀ f : MulAut G, (∀ i ∈ Inn G, f * i = i * f) → f = 1) ∧
      center (MulAut G) = ⊥ ∧
      (Complete (MulAut G) ↔ (Inn G).Characteristic)) ∧
    (IsSimpleGroup G → (¬ ∀ x y : G, x * y = y * x) → Complete (MulAut G)) := by
  refine ⟨fun hZ => ⟨fun f hf => step1 hZ f fun g => hf _ ⟨g, rfl⟩, center_aut hZ, step2, step3 hZ⟩, ?_⟩
  intro _ hG
  have hZ := center_simple hG
  exact step3 hZ (step4 hZ)

end Arche.Lessons.Next.N2Self.Centreless
