import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A group in which every coset of a normal subgroup passes the order test, although the subgroup
has no complement. -/

set_option autoImplicit false

namespace Arche.Developments.ProductsComplementHomomorphicSection.Claim1

/-- The triples of residues modulo `3`. -/
@[ext] structure Triple where
  /-- The first entry. -/
  a : ZMod 3
  /-- The second entry. -/
  b : ZMod 3
  /-- The third entry. -/
  c : ZMod 3

/-- The product `(a, b, c)(a', b', c') = (a + a', b + b', c + c' + ab')`. -/
instance : Mul Triple := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩

instance : One Triple := ⟨⟨0, 0, 0⟩⟩

instance : Inv Triple := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

theorem mul_def (x y : Triple) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl

theorem one_def : (1 : Triple) = ⟨0, 0, 0⟩ := rfl

theorem inv_def (x : Triple) : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ := rfl

/-- The triples form a group. -/
instance : Group Triple := Group.ofLeftAxioms
  (fun x y z => by ext <;> simp only [mul_def] <;> ring)
  (fun x => by ext <;> simp [mul_def, one_def])
  (fun x => by ext <;> simp [mul_def, one_def, inv_def])

/-- The triples `(0, 0, c)`. -/
def N : Subgroup Triple where
  carrier := {x | x.a = 0 ∧ x.b = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩; simp [mul_def, h1, h2, h3, h4]
  inv_mem' := by rintro x ⟨h1, h2⟩; simp [inv_def, h1, h2]

theorem mem_N (x : Triple) : x ∈ N ↔ x.a = 0 ∧ x.b = 0 := Iff.rfl

theorem N_le_center : N ≤ Subgroup.center Triple := by
  rintro x ⟨h1, h2⟩
  rw [Subgroup.mem_center_iff]
  intro g
  ext <;> simp [mul_def, h1, h2, add_comm]

instance : N.Normal := ⟨fun n hn g => by
  rw [Subgroup.mem_center_iff.1 (N_le_center hn) g, mul_inv_cancel_right]; exact hn⟩

theorem cube (x : Triple) : x ^ 3 = 1 := by
  have key : ∀ a b c : ZMod 3, a + a + a = 0 ∧ c + c + a * b + c + (a + a) * b = 0 := by decide
  rw [pow_succ, pow_two]
  ext
  · exact (key x.a x.b x.c).1
  · exact (key x.b x.b x.c).1
  · exact (key x.a x.b x.c).2

/-- The triples of residues modulo `3` with the product
`(a, b, c)(a', b', c') = (a + a', b + b', c + c' + ab')` form a group that is not abelian. The
triples `(0, 0, c)` form a central, normal subgroup `N`. Every element has third power the identity,
and every coset other than `N` has order `3`, as have all its elements. So every coset of `N`
contains an element of its own order. But `N` has no complement. -/
theorem certificate :
    (∀ a b c a' b' c' : ZMod 3, (⟨a, b, c⟩ * ⟨a', b', c'⟩ : Triple) =
      ⟨a + a', b + b', c + c' + a * b'⟩) ∧
    (⟨1, 0, 0⟩ * ⟨0, 1, 0⟩ : Triple) = ⟨1, 1, 1⟩ ∧
    (⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ : Triple) = ⟨1, 1, 0⟩ ∧
    (¬ ∀ x y : Triple, x * y = y * x) ∧
    (∀ x : Triple, x ∈ N ↔ ∃ c : ZMod 3, x = ⟨0, 0, c⟩) ∧
    N ≤ Subgroup.center Triple ∧ N.Normal ∧
    (∀ x : Triple, x ^ 3 = 1) ∧
    (∀ x : Triple ⧸ N, x ≠ 1 → orderOf x = 3 ∧ ∀ g : Triple, (g : Triple ⧸ N) = x → orderOf g = 3) ∧
    (∀ x : Triple ⧸ N, ∃ g : Triple, (g : Triple ⧸ N) = x ∧ orderOf g = orderOf x) ∧
    ¬ ∃ H : Subgroup Triple, H ⊓ N = ⊥ ∧ N ⊔ H = ⊤ := by
  have p1 : (⟨1, 0, 0⟩ * ⟨0, 1, 0⟩ : Triple) = ⟨1, 1, 1⟩ := by ext <;> simp [mul_def]
  have p2 : (⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ : Triple) = ⟨1, 1, 0⟩ := by ext <;> simp [mul_def]
  have nc : ¬ ∀ x y : Triple, x * y = y * x := fun h => by
    have := h ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
    rw [p1, p2] at this
    exact absurd (congrArg Triple.c this) (by decide)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ord : ∀ x : Triple ⧸ N, x ≠ 1 →
      orderOf x = 3 ∧ ∀ g : Triple, (g : Triple ⧸ N) = x → orderOf g = 3 := by
    refine fun x hx => ⟨?_, ?_⟩
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact orderOf_eq_prime (by rw [← QuotientGroup.mk_pow, cube, QuotientGroup.mk_one]) hx
    · rintro g rfl
      exact orderOf_eq_prime (cube g) (by rintro rfl; exact hx (QuotientGroup.mk_one N))
  refine ⟨fun _ _ _ _ _ _ => rfl, p1, p2, nc, ?_, N_le_center, inferInstance, cube, ord, ?_, ?_⟩
  · refine fun x => ⟨fun h => ⟨x.c, Triple.ext h.1 h.2 rfl⟩, ?_⟩
    rintro ⟨c, rfl⟩
    exact ⟨rfl, rfl⟩
  · intro x
    by_cases hx : x = 1
    · exact ⟨1, by rw [hx, QuotientGroup.mk_one], by rw [hx, orderOf_one, orderOf_one]⟩
    · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x
      exact ⟨g, hg, by rw [(ord x hx).1, (ord x hx).2 g hg]⟩
  · rintro ⟨H, disj, top⟩
    have HH : H ≤ Subgroup.centralizer (H : Set Triple) := by
      intro h hh
      rw [Subgroup.mem_centralizer_iff]
      intro k hk
      have m : (k * h) * (h * k)⁻¹ ∈ H ⊓ N :=
        ⟨H.mul_mem (H.mul_mem hk hh) (H.inv_mem (H.mul_mem hh hk)), by
          refine (mem_N _).2 ⟨?_, ?_⟩ <;> simp only [mul_def, inv_def] <;> ring⟩
      rw [disj, Subgroup.mem_bot] at m
      exact mul_inv_eq_one.1 m
    have all : ∀ g, g ∈ Subgroup.centralizer (H : Set Triple) := fun g =>
      (sup_le (N_le_center.trans (Subgroup.center_le_centralizer _)) HH) (top ▸ Subgroup.mem_top g)
    have Hc : H ≤ Subgroup.center Triple := fun h hh =>
      Subgroup.mem_center_iff.2 fun g => (Subgroup.mem_centralizer_iff.1 (all g) h hh).symm
    exact nc fun x y => (Subgroup.mem_center_iff.1
      ((sup_le N_le_center Hc) (top ▸ Subgroup.mem_top y)) x)

end Arche.Developments.ProductsComplementHomomorphicSection.Claim1
