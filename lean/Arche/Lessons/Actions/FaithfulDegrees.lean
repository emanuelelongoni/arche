import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic

namespace Arche.Lessons.Actions.FaithfulDegrees
open MulAction
variable {G : Type*} [Group G]
open Equiv

universe u
def Has (G : Type u) [Group G] (n : ℕ) :=
  ∃ (X : Type u) (_ : MulAction G X), Nat.card X = n ∧
    IsPretransitive G X ∧ (toPermHom G X).ker = ⊥

lemma s1 (H : Subgroup G) (core : H.normalCore = ⊥) :
    IsPretransitive G (G ⧸ H) ∧ (toPermHom G (G ⧸ H)).ker = ⊥ :=
  ⟨inferInstance,H.normalCore_eq_ker.symm.trans core⟩

lemma s2 (G : Type*) [Group G] {X : Type*} [MulAction G X] [IsPretransitive G X]
    (x : X) (faith : (toPermHom G X).ker = ⊥) :
    (stabilizer G x).index = Nat.card X ∧ (stabilizer G x).normalCore = ⊥ ∧
    Function.Bijective (ofQuotientStabilizer G x) ∧
    ∀ g : G, ∀ q, ofQuotientStabilizer G x (g • q) = g • ofQuotientStabilizer G x q := by
  have bij : Function.Bijective (ofQuotientStabilizer G x) := by
    refine ⟨injective_ofQuotientStabilizer G x,fun y => ?_⟩
    obtain ⟨g,rfl⟩ := exists_smul_eq G x y
    exact ⟨↑g,rfl⟩
  have e : (stabilizer G x).normalCore = (toPermHom G X).ker := by
    ext g
    rw [MonoidHom.mem_ker, Perm.ext_iff]
    change g ∈ (stabilizer G x).normalCore ↔ ∀ y : X, g • y = y
    constructor
    · intro h y
      obtain ⟨a,rfl⟩ := exists_smul_eq G x y
      have e : (a⁻¹*g*(a⁻¹)⁻¹) • x = x := h a⁻¹
      simpa [mul_smul] using congrArg (a • ·) e
    · intro h b
      change (b*g*b⁻¹) • x = x
      rw [mul_smul, mul_smul, h, smul_inv_smul]
  exact ⟨Nat.card_congr (Equiv.ofBijective _ bij),e.trans faith,bij,ofQuotientStabilizer_smul G x⟩

theorem s3 (G : Type u) [Group G] (n : ℕ) (hn : 0 < n) :
    Has G n ↔ ∃ H : Subgroup G, H.index = n ∧ H.normalCore = ⊥ := by
  constructor
  · rintro ⟨X,act,h,tr,f⟩
    have ne : Nonempty X := (Nat.card_pos_iff.mp (h.symm ▸ hn)).1
    obtain ⟨x⟩ := ne
    exact ⟨_,(s2 G x f).1.trans h,(s2 G x f).2.1⟩
  · rintro ⟨H,h,c⟩
    exact ⟨G ⧸ H,inferInstance,h,s1 H c⟩

def AnyAction (G : Type u) [Group G] (n : ℕ) :=
  ∃ (X : Type u) (_ : MulAction G X), Nat.card X = n ∧ (toPermHom G X).ker = ⊥

def Family (G : Type u) [Group G] (n : ℕ) :=
  ∃ (I : Type u) (_ : Fintype I) (_ : Nonempty I) (H : I → Subgroup G),
    (∀ i, Finite (G ⧸ H i)) ∧ (∑ i, (H i).index) = n ∧
    (⨅ i, (H i).normalCore) = ⊥

lemma s4 (G : Type u) [Group G] [Finite G] :
    Has G (Nat.card G) ∧ Function.Injective (toPermHom G G) ∧
    ∀ g a : G, QuotientGroup.quotientBot (g • (a : G ⧸ (⊥ : Subgroup G))) = g*a := by
  have h := s1 (⊥ : Subgroup G) (bot_unique (Subgroup.normalCore_le _))
  refine ⟨⟨G ⧸ (⊥ : Subgroup G),inferInstance,Subgroup.index_bot,h⟩,?_,fun _ _ => rfl⟩
  intro g k eq
  apply (MonoidHom.ker_eq_bot_iff _).mp h.2
  apply Equiv.ext
  intro q
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
  have e : g*a = k*a := DFunLike.congr_fun eq a
  exact congrArg (QuotientGroup.mk (s := (⊥ : Subgroup G))) e

lemma s5 {G : Type u} [Group G] {n : ℕ} (h : Family G n) : AnyAction G n := by
  obtain ⟨I,fi,ne,H,fin,count,core⟩ := h
  let X := Σ i, G ⧸ H i
  let act : MulAction G X := {
    smul g x := ⟨x.1,g • x.2⟩
    one_smul := by rintro ⟨i,x⟩; exact congrArg (Sigma.mk i) (one_smul G x)
    mul_smul := by rintro g k ⟨i,x⟩; exact congrArg (Sigma.mk i) (mul_smul g k x) }
  refine ⟨X,act,(Nat.card_sigma).trans count,bot_unique ?_⟩
  intro g hg
  rw [← core, Subgroup.mem_iInf]
  intro i
  rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]
  apply Equiv.ext
  intro q
  have e : (Sigma.mk i (g • q) : X) = ⟨i,q⟩ :=
    DFunLike.congr_fun (show toPermHom G X g = 1 from hg) (⟨i,q⟩ : X)
  exact eq_of_heq (Sigma.mk.inj e).2

lemma s6 {G : Type u} [Group G] {n : ℕ} (hn : 0 < n) (h : AnyAction G n) : Family G n := by
  classical
  obtain ⟨X,act,hx,faith⟩ := h
  have pos : 0 < Nat.card X := hx.symm ▸ hn
  obtain ⟨ne,fin⟩ := Nat.card_pos_iff.mp pos
  let I := orbitRel.Quotient G X
  let H : I → Subgroup G := fun i => stabilizer G i.out
  let fi : Fintype I := Fintype.ofFinite I
  have small (i : I) : Finite (G ⧸ H i) :=
    Finite.of_injective _ (injective_ofQuotientStabilizer G i.out)
  refine ⟨I,fi,⟨Quotient.mk _ (Classical.choice ne)⟩,H,small,?_,?_⟩
  · have eq := Nat.card_congr (selfEquivSigmaOrbitsQuotientStabilizer G X)
    exact (Nat.card_sigma (β := fun i => G ⧸ H i)).symm.trans (eq.symm.trans hx)
  · apply bot_unique
    intro g hg
    rw [← faith, MonoidHom.mem_ker]
    apply Equiv.ext
    intro x
    let i : I := Quotient.mk _ x
    have mem : x ∈ orbit G i.out := (orbitRel_apply).mp (Quotient.exact i.out_eq.symm)
    obtain ⟨a,ha⟩ := mem
    have c := Subgroup.mem_iInf.mp hg i
    have e : (a⁻¹*g*(a⁻¹)⁻¹) • i.out = i.out := c a⁻¹
    change g • x = x
    rw [← ha]
    simpa [mul_smul] using congrArg (a • ·) e

abbrev C := Multiplicative (ZMod 6)
def c : C := Multiplicative.ofAdd 1
def A : Finset C := {1,c^2,c^4}
def B : Finset C := {1,c^3}
def subgroup (T : Finset C) (h : 1 ∈ T)
    (m : ∀ x ∈ T, ∀ y ∈ T, x*y ∈ T) (v : ∀ x ∈ T, x⁻¹ ∈ T) : Subgroup C where
  carrier := ↑T
  one_mem' := h
  mul_mem' := fun {x y} hx hy => m x hx y hy
  inv_mem' := fun {x} hx => v x hx

def U := subgroup A (by decide) (by decide) (by decide)
def V := subgroup B (by decide) (by decide) (by decide)

lemma sixTransitive {X : Type*} [MulAction C X] [IsPretransitive C X]
    (x : X) (f : (toPermHom C X).ker = ⊥) : Nat.card X = 6 := by
  obtain ⟨idx,core,_⟩ := s2 C x f
  rw [Subgroup.normalCore_eq_self] at core
  rw [← idx,core,Subgroup.index_bot]
  change Nat.card (ZMod 6) = 6
  rw [Nat.card_eq_fintype_card, ZMod.card]

lemma s7 : U.index = 2 ∧ V.index = 3 ∧ AnyAction C 5 ∧
    ∀ n, 0 < n → Has C n → n = 6 := by
  have size : Nat.card C = 6 := by
    change Nat.card (ZMod 6) = 6
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have : Finite C := Nat.finite_of_card_ne_zero (size.trans_ne (by decide))
  have u3 : Nat.card U = 3 := by
    change Nat.card ↥A = 3
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    decide
  have v2 : Nat.card V = 2 := by
    change Nat.card ↥B = 2
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    decide
  have ui := U.card_mul_index
  have vi := V.card_mul_index
  rw [size,u3] at ui
  rw [size,v2] at vi
  have iu : U.index = 2 := by omega
  have iv : V.index = 3 := by omega
  refine ⟨iu,iv,s5 ?_,?_⟩
  · let H : Bool → Subgroup C := fun i => if i then V else U
    refine ⟨Bool,inferInstance,inferInstance,H,fun i => Finite.of_surjective _ (QuotientGroup.mk_surjective (s := H i)),?_,bot_unique ?_⟩
    · simp [H,iu,iv]
    intro x h
    have hu : x ∈ U := U.normalCore_le (Subgroup.mem_iInf.mp h false)
    have hv : x ∈ V := V.normalCore_le (Subgroup.mem_iInf.mp h true)
    exact (by decide : ∀ x ∈ A, x ∈ B → x = 1) x hu hv
  · intro n hn h
    obtain ⟨H,idx,core⟩ := (s3 C n hn).mp h
    rw [Subgroup.normalCore_eq_self] at core
    rw [← idx,core,Subgroup.index_bot,size]

theorem certificate (G : Type u) [Group G] (n : ℕ) (hn : 0 < n) :
    (∀ H : Subgroup G, H.index = n → H.normalCore = ⊥ →
      IsPretransitive G (G ⧸ H) ∧ (toPermHom G (G ⧸ H)).ker = ⊥) ∧
    (∀ (X : Type u) [MulAction G X] [IsPretransitive G X], Nat.card X = n →
      ∀ x : X, (toPermHom G X).ker = ⊥ →
        (stabilizer G x).index = n ∧ (stabilizer G x).normalCore = ⊥ ∧
        Function.Bijective (ofQuotientStabilizer G x) ∧
        ∀ g : G, ∀ q, ofQuotientStabilizer G x (g • q) = g • ofQuotientStabilizer G x q) ∧
    (Has G n ↔ ∃ H : Subgroup G, H.index = n ∧ H.normalCore = ⊥) ∧
    (Finite G → Has G (Nat.card G) ∧ Function.Injective (toPermHom G G) ∧
      ∀ g a : G, QuotientGroup.quotientBot (g • (a : G ⧸ (⊥ : Subgroup G))) = g*a) ∧
    (AnyAction G n ↔ Family G n) ∧
    (U.index = 2 ∧ V.index = 3 ∧ AnyAction C 5 ∧ ∀ m, 0 < m → Has C m → m = 6) :=
  ⟨fun H _ => s1 H, fun _X _ _ hx x f =>
    ⟨(s2 G x f).1.trans hx,(s2 G x f).2⟩,s3 G n hn,fun _ => s4 G,⟨s6 hn,s5⟩,s7⟩

end Arche.Lessons.Actions.FaithfulDegrees
