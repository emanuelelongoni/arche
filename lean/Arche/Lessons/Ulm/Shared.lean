import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic

/-!
# The Ulm filtration and the Ulm invariants of an abelian `p`-group
-/

namespace Arche.Lessons.Ulm.Shared

universe u

open Ordinal

variable (p : ℕ) (A : Type u) [AddCommGroup A]

/-- `A_0 = A`, `A_{σ+1} = pA_σ`, and `A_σ` is the intersection of the `A_ϱ` for `ϱ < σ` if `σ` is
a limit ordinal. -/
noncomputable def D (σ : Ordinal.{u}) : AddSubgroup A :=
  Ordinal.limitRecOn σ ⊤ (fun _ H => H.map (nsmulAddMonoidHom p)) (fun o _ H => ⨅ ρ : Set.Iio o, H ρ ρ.2)

/-- `A_σ[p]`. -/
noncomputable def T (σ : Ordinal.{u}) : AddSubgroup A := D p A σ ⊓ (nsmulAddMonoidHom p : A →+ A).ker

/-- The group `A_σ[p] / A_{σ+1}[p]`. -/
abbrev F (σ : Ordinal.{u}) := T p A σ ⧸ (T p A (σ + 1)).addSubgroupOf (T p A σ)

noncomputable instance (σ : Ordinal.{u}) : Module (ZMod p) (F p A σ) :=
  AddCommGroup.zmodModule fun x => by
    induction x using QuotientAddGroup.induction_on with
    | H a => rw [← QuotientAddGroup.mk_nsmul, show p • a = 0 from Subtype.ext a.2.2]; rfl

/-- The Ulm invariant `f_σ(A) = dim A_σ[p] / A_{σ+1}[p]`. -/
noncomputable def ulm (σ : Ordinal.{u}) : Cardinal.{u} := Module.rank (ZMod p) (F p A σ)

/-- An abelian group is reduced if `0` is its only divisible subgroup. -/
def Reduced : Prop :=
  ∀ H : AddSubgroup A, (∀ n : ℕ, n ≠ 0 → ∀ a ∈ H, ∃ b ∈ H, n • b = a) → H = ⊥

variable {p A}

@[simp] theorem D_zero : D p A 0 = ⊤ := Ordinal.limitRecOn_zero _ _ _

theorem D_succ (σ : Ordinal.{u}) : D p A (σ + 1) = (D p A σ).map (nsmulAddMonoidHom p) :=
  Ordinal.limitRecOn_add_one _ _ _ _

theorem mem_D_succ {σ : Ordinal.{u}} {x : A} :
    x ∈ D p A (σ + 1) ↔ ∃ y ∈ D p A σ, p • y = x := by rw [D_succ]; rfl

theorem D_limit {σ : Ordinal.{u}} (h : Order.IsSuccLimit σ) : D p A σ = ⨅ ρ : Set.Iio σ, D p A ρ :=
  Ordinal.limitRecOn_limit _ _ _ _ h

theorem mem_D_limit {σ : Ordinal.{u}} (h : Order.IsSuccLimit σ) {x : A} :
    x ∈ D p A σ ↔ ∀ ρ < σ, x ∈ D p A ρ := by
  rw [D_limit h, AddSubgroup.mem_iInf]
  exact ⟨fun h ρ hρ => h ⟨ρ, hρ⟩, fun h ρ => h ρ ρ.2⟩

theorem nsmul_mem_succ {σ : Ordinal.{u}} {x : A} (h : x ∈ D p A σ) :
    p • x ∈ D p A (σ + 1) := mem_D_succ.2 ⟨x, h, rfl⟩

/-- The subgroups `A_σ` decrease. -/
theorem D_anti {ρ σ : Ordinal.{u}} (h : ρ ≤ σ) : D p A σ ≤ D p A ρ := by
  have hs (σ : Ordinal.{u}) : D p A (σ + 1) ≤ D p A σ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_D_succ.1 hx
    exact nsmul_mem hy p
  induction σ using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.1 h]
  | add_one σ ih =>
    rcases h.lt_or_eq with h | rfl
    · exact (hs σ).trans (ih (Order.lt_add_one_iff.1 h))
    · exact le_rfl
  | limit σ hσ ih =>
    rcases h.lt_or_eq with h | rfl
    · exact fun x hx => (mem_D_limit hσ).1 hx ρ h
    · exact le_rfl

/-- Multiplication by an integer that is not divisible by `p` preserves the heights in an abelian
`p`-group. -/
theorem zsmul_mem_iff (hA : ∀ a : A, ∃ n, p ^ n • a = 0) (H : AddSubgroup A) {l : ℤ}
    (hl : IsCoprime l p) (x : A) : l • x ∈ H ↔ x ∈ H := by
  refine ⟨fun h => ?_, fun h => H.zsmul_mem h l⟩
  obtain ⟨n, hn⟩ := hA x
  obtain ⟨a, b, hab⟩ := hl.pow_right (n := n)
  have : x = a • l • x := by
    conv_lhs => rw [← one_smul ℤ x, ← hab, add_smul, mul_smul, mul_smul, ← Nat.cast_pow,
      natCast_zsmul, hn, smul_zero, add_zero]
  rw [this]
  exact H.zsmul_mem h a

/-- An element that lies in all `A_σ` is `0`, if `A` is reduced: the subgroups become constant, and
then they are divisible. -/
theorem eq_zero_of_forall [hp : Fact p.Prime] (hA : ∀ a : A, ∃ n, p ^ n • a = 0) (hr : Reduced A)
    {x : A} (hx : ∀ σ, x ∈ D p A σ) : x = 0 := by
  obtain ⟨σ, ρ, hlt, he⟩ : ∃ σ ρ : Ordinal.{u}, σ < ρ ∧ D p A σ = D p A ρ := by
    have := not_injective_of_ordinal (D p A)
    simp only [Function.Injective, not_forall] at this
    obtain ⟨σ, ρ, h, hne⟩ := this
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨σ, ρ, h1, h⟩
    · exact ⟨ρ, σ, h1, h.symm⟩
  have hs : D p A σ ≤ D p A (σ + 1) := he.trans_le (D_anti (Order.add_one_le_of_lt hlt))
  have hpow (n : ℕ) : ∀ a ∈ D p A σ, ∃ b ∈ D p A σ, p ^ n • b = a := by
    induction n with
    | zero => exact fun a ha => ⟨a, ha, by simp⟩
    | succ n ih =>
      intro a ha
      obtain ⟨b, hb, rfl⟩ := ih a ha
      obtain ⟨c, hc, rfl⟩ := mem_D_succ.1 (hs hb)
      exact ⟨c, hc, by rw [pow_succ, mul_smul]⟩
  have hbot := hr (D p A σ) fun n hn a ha => by
    obtain ⟨m, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
    obtain ⟨b, hb, rfl⟩ := hpow m a ha
    obtain ⟨i, hi⟩ := hA b
    have hc : IsCoprime (k : ℤ) ((p ^ i : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.2 (((Nat.Prime.coprime_iff_not_dvd hp.out).2 hk).symm.pow_right i)
    obtain ⟨u, v, huv⟩ := hc
    refine ⟨u • b, zsmul_mem hb u, ?_⟩
    have : k • u • b = b := by
      conv_rhs => rw [← one_smul ℤ b, ← huv, add_smul, mul_smul v, natCast_zsmul, hi, smul_zero,
        add_zero, mul_comm, mul_smul, natCast_zsmul]
    rw [mul_smul, this]
  have := hx σ
  rwa [hbot, AddSubgroup.mem_bot] at this

/-- The height `σ` of an element `x ≠ 0` of a reduced group: `x ∈ A_σ` and `x ∉ A_{σ+1}`. -/
theorem exists_height [Fact p.Prime] (hA : ∀ a : A, ∃ n, p ^ n • a = 0) (hr : Reduced A)
    {x : A} (hx : x ≠ 0) : ∃ σ, x ∈ D p A σ ∧ x ∉ D p A (σ + 1) := by
  by_contra! h
  refine hx (eq_zero_of_forall hA hr fun σ => ?_)
  induction σ using Ordinal.limitRecOn with
  | zero => simp
  | add_one σ ih => exact h σ ih
  | limit σ hσ ih => exact (mem_D_limit hσ).2 ih

/-- The subgroups `A_σ` are defined without choices, and so an isomorphism preserves them. -/
theorem map_mem_D {B : Type u} [AddCommGroup B] (e : A ≃+ B) (σ : Ordinal.{u}) :
    ∀ x : A, e x ∈ D p B σ ↔ x ∈ D p A σ := by
  induction σ using Ordinal.limitRecOn with
  | zero => simp
  | add_one σ ih =>
    intro x
    rw [mem_D_succ, mem_D_succ]
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨e.symm y, (ih _).1 (by simpa using hy), e.injective ?_⟩
      rw [map_nsmul, e.apply_symm_apply, h]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e y, (ih y).2 hy, (map_nsmul e p y).symm⟩
  | limit σ hσ ih =>
    intro x
    rw [mem_D_limit hσ, mem_D_limit hσ]
    exact forall₂_congr fun ρ hρ => ih ρ hρ x

/-- Isomorphic groups have the same Ulm invariants. -/
theorem ulm_congr {B : Type u} [AddCommGroup B] (e : A ≃+ B) (σ : Ordinal.{u}) :
    ulm p A σ = ulm p B σ := by
  have hT (σ : Ordinal.{u}) : (T p A σ).map e.toAddMonoidHom = T p B σ := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      refine ⟨(map_mem_D e σ x).2 hx, ?_⟩
      change p • e x = 0
      rw [← map_nsmul, show p • x = 0 from hx', map_zero]
    · rintro ⟨hy, hy'⟩
      refine ⟨e.symm y, ⟨(map_mem_D e σ _).1 (by simpa using hy), ?_⟩, e.apply_symm_apply y⟩
      change p • e.symm y = 0
      rw [← map_nsmul, show p • y = 0 from hy', map_zero]
  let E : T p A σ ≃+ T p B σ := (e.addSubgroupMap (T p A σ)).trans (AddEquiv.addSubgroupCongr (hT σ))
  have hE (x : T p A σ) : (E x : B) = e x := rfl
  let q : F p A σ ≃+ F p B σ := QuotientAddGroup.congr _ _ E (by
    ext y
    rw [AddSubgroup.mem_addSubgroupOf, ← hT (σ + 1)]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, h⟩
      refine ⟨⟨x, ⟨D_anti (le_self_add) hx.1, hx.2⟩⟩, hx, Subtype.ext h⟩)
  exact (LinearEquiv.ofBijective (q.toAddMonoidHom.toZModLinearMap p) q.bijective).rank_eq

end Arche.Lessons.Ulm.Shared
