import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.PgroupsCentreFixedByConjugation.Check04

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

-- Evaluate the actual centre by filtering the finite group.
def count (G : Type) [Group G] [Fintype G] [DecidableEq G] :=
  (Finset.univ.filter fun x : G => ∀ y : G, y*x = x*y).card

lemma count_eq (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (Subgroup.center G) = count G := by
  classical
  change Nat.card (Subgroup.center G : Set G) = _
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (Subgroup.center G : Set G)]
  unfold count
  congr 1
  ext x
  simp [Subgroup.mem_center_iff]

abbrev D := DihedralGroup 4
abbrev T := DihedralGroup 3
abbrev C := Multiplicative (ZMod 4)

theorem certificate :
    (∀ (q : ℕ) [Fact q.Prime] (G : Type*) [Group G] [Finite G] [Nontrivial G],
      IsPGroup q G → q ∣ Nat.card (Subgroup.center G) ∧ q ≤ Nat.card (Subgroup.center G)) ∧
    (Nat.card T = 6 ∧ 2 ∣ Nat.card T ∧ ¬ 2 ∣ Nat.card (Subgroup.center T)) ∧
    (Infinite (W 2) ∧ IsPGroup 2 (W 2) ∧ ¬ 2 ∣ Nat.card (Subgroup.center (W 2))) ∧
    (Nat.card C = 2^2 ∧ 2 ≠ Nat.card (Subgroup.center C)) ∧
    (Nat.card D = 2^3 ∧ 2 ∣ Nat.card (Subgroup.center D) ∧
      Nat.card (Subgroup.center D) < 2+1 ∧ Nat.card (Subgroup.center D) < 2^2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q _ G _ _ _ hg
    obtain ⟨n,hn,e⟩ := hg.nontrivial_iff_card.mp inferInstance
    obtain ⟨k,hk,h⟩ := IsPGroup.card_center_eq_prime_pow e hn
    have d : q ∣ Nat.card (Subgroup.center G) := h.symm ▸ dvd_pow_self q hk.ne'
    exact ⟨d,Nat.le_of_dvd Nat.card_pos d⟩
  · rw [count_eq, Nat.card_eq_fintype_card]
    decide +kernel
  · have : Subsingleton (Subgroup.center (W 2)) :=
      ⟨fun x y => Subtype.ext ((central (p := 2) x.val x.property).trans (central (p := 2) y.val y.property).symm)⟩
    refine ⟨Infinite.of_injective _ inr_injective, fun w => ⟨2, exponent w⟩, ?_⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨this, inferInstance⟩]
    decide
  · rw [count_eq, Nat.card_eq_fintype_card]
    decide +kernel
  · rw [count_eq, Nat.card_eq_fintype_card]
    decide +kernel

end

#print axioms certificate

end Arche.Developments.PgroupsCentreFixedByConjugation.Check04
