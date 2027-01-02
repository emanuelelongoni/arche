import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # No group has exactly three automorphisms

Certificate for `grp.self.no-three.proof`. -/

namespace Arche.Lessons.Next.N2Self.NoThree

variable {G : Type*} [Group G]

/-- Step 1. If `Aut(G)` is cyclic, then its subgroup `Inn(G)` is cyclic, so `G` is abelian. -/
theorem abelian [IsCyclic (MulAut G)] (a b : G) : a * b = b * a := by
  have inner : IsCyclic (MulAut.conj (G := G)).range := inferInstance
  refine (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
    (MulAut.conj (G := G)).rangeRestrict ?_).is_comm.comm a b
  intro x hx
  rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hx
  rw [Subgroup.mem_center_iff]
  intro y
  have h : x * y * x⁻¹ = y := by simpa using DFunLike.congr_fun hx y
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

section Shear

variable {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]

/-- In a vector space over the field with two elements, `x + x = 0`. -/
theorem double (x : A) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- Step 3, the map `α(x) = x + φ(x) u`, where `φ(u) = 0`. It is its own inverse. -/
def shear (φ : A →ₗ[ZMod 2] ZMod 2) (u : A) (hu : φ u = 0) : A ≃+ A :=
  have twice : ∀ x, (x + φ x • u) + φ (x + φ x • u) • u = x := by
    intro x
    have same : φ (x + φ x • u) = φ x := by rw [map_add, map_smul, hu, smul_zero, add_zero]
    rw [same, add_assoc, double, add_zero]
  { toFun := fun x => x + φ x • u
    invFun := fun x => x + φ x • u
    left_inv := twice
    right_inv := twice
    map_add' := fun x y => by rw [map_add, add_smul]; abel }

/-- Step 3. If some automorphism is not the identity, a basis has two different elements `u` and `v`,
and the shear has order two. -/
theorem exists_shear (f : A ≃+ A) (hf : ∃ x, f x ≠ x) :
    ∃ α : A ≃+ A, (∀ x, α (α x) = x) ∧ ∃ x, α x ≠ x := by
  -- a basis
  let b := Module.Basis.ofVectorSpace (ZMod 2) A
  -- it has more than one element: otherwise there are at most two elements, `0` and one more
  have two : ∃ i j, i ≠ j ∧ b i ≠ b j := by
    by_contra h
    push Not at h
    have one : ∀ i j, i = j := fun i j => by
      by_contra ne
      exact ne (b.injective (h i j ne))
    obtain ⟨x, hx⟩ := hf
    have zero : x ≠ 0 := by rintro rfl; exact hx (map_zero f)
    -- a vector is zero or the basis vector
    have small : ∀ y : A, y ≠ 0 → ∀ i, y = b i := by
      intro y hy i
      have only : y = b.repr y i • b i := by
        apply b.ext_elem
        intro j
        rw [one j i]
        simp
      have : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      rcases this (b.repr y i) with c | c
      · rw [c, zero_smul] at only; exact (hy only).elim
      · rwa [c, one_smul] at only
    have ex : ∃ i : Module.Basis.ofVectorSpaceIndex (ZMod 2) A, True := by
      by_contra none
      push Not at none
      exact zero (b.ext_elem fun i => (none i).elim)
    obtain ⟨i, -⟩ := ex
    have fzero : f x ≠ 0 := fun e => zero (f.injective (e.trans (map_zero f).symm))
    exact hx ((small _ fzero i).trans (small _ zero i).symm)
  obtain ⟨i, j, ij, -⟩ := two
  -- `φ` is the coefficient of `v = b j`, and `u = b i`
  have hu : b.coord j (b i) = 0 := by simp [Module.Basis.coord_apply, ij]
  have hv : b.coord j (b j) = 1 := by simp [Module.Basis.coord_apply]
  let α := shear (b.coord j) (b i) hu
  refine ⟨α, α.left_inv, b j, ?_⟩
  change b j + b.coord j (b j) • b i ≠ b j
  rw [hv, one_smul]
  intro e
  exact b.ne_zero i (add_eq_left.mp e)

end Shear

/-- Steps 2 and 3. A group that is abelian and has more than one automorphism has an automorphism of
order two. -/
theorem exists_involution (comm : ∀ a b : G, a * b = b * a) [Nontrivial (MulAut G)] :
    ∃ α : MulAut G, orderOf α = 2 := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := comm }
  suffices h : ∃ α : MulAut G, (∀ x, α (α x) = x) ∧ ∃ x, α x ≠ x by
    obtain ⟨α, sq, x, hx⟩ := h
    refine ⟨α, orderOf_eq_prime (MulEquiv.ext fun y => ?_) fun e => hx (by rw [e]; rfl)⟩
    rw [pow_two]
    exact sq y
  -- Step 2: the inversion
  by_cases inv : ∃ x : G, x⁻¹ ≠ x
  · exact ⟨MulEquiv.inv G, fun x => inv_inv x, inv⟩
  -- Step 3: the inversion is the identity
  · push Not at inv
    let _ : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule fun x => by
      rw [two_nsmul]
      have h := inv x.toMul
      exact congrArg Additive.ofMul (show x.toMul * x.toMul = 1 by
        nth_rewrite 1 [← h]; exact inv_mul_cancel _)
    obtain ⟨f, hf⟩ := exists_ne (1 : MulAut G)
    have moved : ∃ x, f x ≠ x := by
      by_contra h
      push Not at h
      exact hf (MulEquiv.ext h)
    obtain ⟨α, sq, x, hx⟩ := exists_shear (MulEquiv.toAdditive f) moved
    exact ⟨MulEquiv.toAdditive.symm α, sq, x, hx⟩

/-- Step 4. An infinite cyclic group has no element of order two. -/
theorem no_involution {C : Type*} [Group C] [IsCyclic C] [Infinite C] (x : C) : orderOf x ≠ 2 := by
  intro h
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  have free : Function.Injective fun k : ℤ => g ^ k := by
    rw [injective_zpow_iff_not_isOfFinOrder, ← orderOf_eq_zero_iff]
    exact Infinite.orderOf_eq_zero_of_forall_mem_zpowers hg
  have sq : (g ^ n) ^ 2 = 1 := h ▸ pow_orderOf_eq_one (g ^ n)
  have : n * 2 = 0 := free (by
    change g ^ (n * 2) = g ^ (0 : ℤ)
    rw [zpow_mul, zpow_zero]; exact_mod_cast sq)
  have zero : n = 0 := by omega
  rw [zero, zpow_zero, orderOf_one] at h
  exact absurd h (by decide)

/-- `grp.self.no-three.proof`, proving `grp.self.no-three`. If `Aut(G)` is cyclic and not trivial,
then it is finite and its order is even. So `Aut(G)` never has `p` elements for an odd prime `p`, and
it is never isomorphic to the integers. -/
theorem no_three (G : Type*) [Group G] :
    (IsCyclic (MulAut G) → Nontrivial (MulAut G) →
      Finite (MulAut G) ∧ Even (Nat.card (MulAut G))) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → Nat.card (MulAut G) ≠ p) ∧
    IsEmpty (MulAut G ≃* Multiplicative ℤ) := by
  have main : IsCyclic (MulAut G) → Nontrivial (MulAut G) →
      Finite (MulAut G) ∧ Even (Nat.card (MulAut G)) := by
    intro cyc non
    obtain ⟨α, hα⟩ := exists_involution (abelian (G := G))
    have fin : Finite (MulAut G) := by
      by_contra inf
      rw [not_finite_iff_infinite] at inf
      exact no_involution α hα
    exact ⟨fin, even_iff_two_dvd.mpr (hα ▸ orderOf_dvd_natCard α)⟩
  refine ⟨main, ?_, ⟨fun f => ?_⟩⟩
  · intro p hp odd card
    have : Fact p.Prime := ⟨hp⟩
    have cyc : IsCyclic (MulAut G) := isCyclic_of_prime_card card
    have fin : Finite (MulAut G) := Nat.finite_of_card_ne_zero (card ▸ hp.ne_zero)
    have non : Nontrivial (MulAut G) := Finite.one_lt_card_iff_nontrivial.mp (card ▸ hp.one_lt)
    have even := (main cyc non).2
    rw [card] at even
    exact odd (hp.even_iff.mp even)
  · have cyc : IsCyclic (MulAut G) := isCyclic_of_surjective f.symm f.symm.surjective
    have non : Nontrivial (MulAut G) := f.toEquiv.nontrivial
    have fin := (main cyc non).1
    have : Finite (Multiplicative ℤ) := Finite.of_equiv _ f.toEquiv
    exact not_finite (Multiplicative ℤ)

end Arche.Lessons.Next.N2Self.NoThree
