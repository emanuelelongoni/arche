import Mathlib
import Arche.Lessons.CertFour.LinIwasawa.Shared
import Arche.Lessons.CertFour.LinIwasawa.Blocks

namespace Arche.Lessons.CertFour.LinIwasawa.NormalSubgroups

open MulAction Shared
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

/-- `g(N·x) = N·(g·x)`. -/
theorem carry (N : Subgroup G) [hN : N.Normal] (g : G) (x : X) :
    g • orbit N x = orbit N (g • x) := by
  ext y
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨⟨g * n * g⁻¹, hN.conj_mem n n.2 g⟩, ?_⟩
    change (g * n * g⁻¹) • g • x = g • (n : G) • x
    simp [smul_smul]
  · rintro ⟨n, rfl⟩
    refine ⟨_, ⟨⟨g⁻¹ * n * g, by simpa using hN.conj_mem n n.2 g⁻¹⟩, rfl⟩, ?_⟩
    change g • (g⁻¹ * n * g) • x = (n : G) • g • x
    simp [smul_smul, mul_assoc]

/-- In a transitive action the orbits of a normal subgroup are blocks. -/
theorem orbit_block (N : Subgroup G) [N.Normal] (x : X) : Block G (orbit N x) := by
  refine ⟨⟨x, mem_orbit_self x⟩, fun g => ?_⟩
  rw [carry]
  -- two orbits are equal or disjoint
  rcases orbit.eq_or_disjoint (G := N) (g • x) x with h | h
  · exact Or.inl h
  · exact Or.inr h.inter_eq

/-- Source:
grp.linear.normal-subgroups-of-primitive-groups.proof-orbits-of-a-normal-subgroup-are-blocks. -/
theorem byOrbits (N : Subgroup G) [N.Normal] :
    (∀ (g : G) (x : X), g • orbit N x = orbit N (g • x)) ∧
    (Transitive G X → ∀ x : X, Block G (orbit N x)) ∧
    (Primitive G X → N ≤ kernel G X ∨ SubTransitive N X) := by
  refine ⟨carry N, fun _ x => orbit_block N x, fun hp => ?_⟩
  obtain ⟨x, -⟩ := hp.two
  rcases (hp.blocks _).1 (orbit_block (G := G) N x) with ⟨y, hy⟩ | hy
  · left
    have hxy : x = y := by
      have := mem_orbit_self (M := N) x
      rw [hy] at this
      exact this
    subst hxy
    intro n hn
    refine mem_kernel.2 fun z => ?_
    obtain ⟨g, rfl⟩ := hp.trans x z
    have h1 : orbit N (g • x) = {g • x} := by rw [← carry, hy, Set.smul_set_singleton]
    have h2 : n • g • x ∈ orbit N (g • x) := ⟨⟨n, hn⟩, rfl⟩
    rw [h1] at h2
    exact h2
  · right
    intro a b
    have ha : a ∈ orbit N x := hy ▸ Set.mem_univ a
    have hb : b ∈ orbit N x := hy ▸ Set.mem_univ b
    rw [← orbit_eq_iff.2 ha] at hb
    obtain ⟨n, hn⟩ := hb
    exact ⟨n, n.2, hn⟩

/-- Source: grp.linear.normal-subgroups-of-primitive-groups.proof-stabiliser-is-maximal. -/
theorem byMaximalStabiliser (hp : Primitive G X) (N : Subgroup G) [hN : N.Normal] :
    N ≤ kernel G X ∨ SubTransitive N X := by
  obtain ⟨x, -⟩ := hp.two
  have hm : IsCoatom (stabilizer G x) :=
    ((Blocks.blocksAreOrbitsOfOvergroups hp.trans x).2.2.2 hp.two).1 hp
  -- `N G_x` is a subgroup above `G_x`; as a set it is the product
  rcases hm.le_iff.1 (le_sup_right : stabilizer G x ≤ N ⊔ stabilizer G x) with h | h
  · right
    -- `X = N·x`
    have hx : ∀ y : X, ∃ n ∈ N, n • x = y := by
      intro y
      obtain ⟨g, rfl⟩ := hp.trans x y
      obtain ⟨n, hn, s, hs, rfl⟩ :=
        Subgroup.mem_sup_of_normal_left.1 (h ▸ Subgroup.mem_top g : g ∈ N ⊔ stabilizer G x)
      exact ⟨n, hn, by rw [mul_smul, mem_stabilizer_iff.1 hs]⟩
    intro a b
    obtain ⟨n, hn, rfl⟩ := hx a
    obtain ⟨m, hm, rfl⟩ := hx b
    exact ⟨m * n⁻¹, N.mul_mem hm (N.inv_mem hn), by simp [mul_smul]⟩
  · left
    have hle : N ≤ stabilizer G x := h ▸ le_sup_left
    intro n hn
    refine mem_kernel.2 fun y => ?_
    obtain ⟨g, rfl⟩ := hp.trans x y
    -- `N = g N g⁻¹` lies in the stabiliser of `g·x`
    have h1 : g⁻¹ * n * g ∈ stabilizer G x := hle (by simpa using hN.conj_mem n hn g⁻¹)
    have h2 : (g⁻¹ * n * g) • x = x := h1
    calc n • g • x = g • ((g⁻¹ * n * g) • x) := by simp [smul_smul, mul_assoc]
      _ = g • x := by rw [h2]

end Arche.Lessons.CertFour.LinIwasawa.NormalSubgroups
