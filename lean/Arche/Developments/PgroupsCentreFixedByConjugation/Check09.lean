import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.PgroupsCentreFixedByConjugation.Check09

open SemidirectProduct Multiplicative
noncomputable section

abbrev A (p : ℕ) := Multiplicative (ℕ →₀ ZMod p)
abbrev B (p : ℕ) := Multiplicative (A p →₀ ZMod p)

def shift (p : ℕ) : A p →* MulAut (B p) where
  toFun a := AddEquiv.toMultiplicative (Finsupp.domCongr (Equiv.mulLeft a))
  map_one' := by
    apply MulEquiv.ext
    intro f
    apply toAdd.injective
    apply Finsupp.ext
    intro x
    change f.toAdd (1⁻¹ * x) = f.toAdd x
    simp
  map_mul' a b := by
    apply MulEquiv.ext
    intro f
    apply toAdd.injective
    apply Finsupp.ext
    intro x
    change f.toAdd ((a*b)⁻¹ * x) = f.toAdd (b⁻¹ * (a⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

abbrev W (p : ℕ) := SemidirectProduct (B p) (A p) (shift p)
def lamp {p : ℕ} (a : A p) : B p := ofAdd (Finsupp.single a 1)

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma move (a : A p) : shift p a (lamp 1) = lamp a := by
  apply toAdd.injective
  change Finsupp.equivMapDomain (Equiv.mulLeft a) (Finsupp.single 1 (1 : ZMod p)) =
    Finsupp.single a 1
  rw [Finsupp.equivMapDomain_single]
  simp

lemma lamps : Function.Injective (lamp (p := p)) := by
  intro a b h
  exact Finsupp.single_left_injective (one_ne_zero (α := ZMod p)) (ofAdd.injective h)

omit [Fact p.Prime] in
lemma exponent (w : W p) : w ^ (p^2) = 1 := by
  have kill {ι : Type} (f : Multiplicative (ι →₀ ZMod p)) : f ^ p = 1 := by
    apply toAdd.injective
    change (f ^ p).toAdd = 0
    rw [toAdd_pow]
    ext x
    rw [Finsupp.smul_apply, ZModModule.char_nsmul_eq_zero p]
    rfl
  have hr : (w^p).right = 1 := (map_pow rightHom w p).trans (kill w.right)
  have he : w^p = inl (w^p).left := SemidirectProduct.ext rfl hr
  rw [sq, pow_mul, he, ← map_pow, kill, map_one]

lemma central (w : W p) (hw : w ∈ Subgroup.center (W p)) : w = 1 := by
  have comm := Subgroup.mem_center_iff.mp hw
  have fixed (a : A p) : shift p a w.left = w.left := by
    simpa using congrArg SemidirectProduct.left (comm (inr a))
  have hl : w.left = 1 := by
    apply toAdd.injective
    apply Finsupp.ext
    intro x
    change w.left.toAdd x = 0
    by_contra hx
    obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset w.left.toAdd.support
    have e := congrArg (fun f : B p => f.toAdd x) (fixed (x*y⁻¹))
    change w.left.toAdd ((x*y⁻¹)⁻¹ * x) = w.left.toAdd x at e
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at e
    exact hy (Finsupp.mem_support_iff.mpr (e.symm ▸ hx))
  have he := congrArg SemidirectProduct.left (comm (inl (lamp 1)))
  simp only [mul_left, left_inl, right_inl, map_one, hl, mul_one,
    one_mul, move] at he
  exact SemidirectProduct.ext hl (lamps he.symm)

theorem certificate (p : ℕ) [Fact p.Prime] :
    (∀ w : W p, w ^ (p^2) = 1 ∧ (orderOf w = 1 ∨ orderOf w = p ∨ orderOf w = p^2)) ∧
    MulAction.fixedPoints (ConjAct (W p)) (W p) = ↑(Subgroup.center (W p)) ∧
    Infinite (W p) ∧ Infinite (ConjClasses.mk (inl (lamp 1) : W p)).carrier ∧
    (∀ w : W p, w ∈ Subgroup.center (W p) ↔ w = 1) := by
  refine ⟨?_, ConjAct.fixedPoints_eq_center, Infinite.of_injective _ inr_injective, ?_,
    fun w => ⟨central w, fun e => e.symm ▸ (Subgroup.center (W p)).one_mem⟩⟩
  · intro w
    refine ⟨exponent w, ?_⟩
    obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
      (orderOf_dvd_of_pow_eq_one (exponent w))
    rw [h]
    interval_cases k <;> simp
  · rw [← ConjAct.orbit_eq_carrier_conjClasses]
    let f : A p → MulAction.orbit (ConjAct (W p)) (inl (lamp 1) : W p) :=
      fun a => ⟨inl (lamp a), ConjAct.toConjAct (inr a), by
        change (inr a : W p) * inl (lamp 1) * (inr a)⁻¹ = inl (lamp a)
        rw [← map_inv, ← inl_aut, move]⟩
    exact Infinite.of_injective f fun _ _ e => lamps (inl_injective (congrArg Subtype.val e))

end

#print axioms certificate

end Arche.Developments.PgroupsCentreFixedByConjugation.Check09
