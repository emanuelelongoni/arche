import Mathlib
import Arche.Lessons.CertFour.LinIwasawa.Shared

namespace Arche.Lessons.CertFour.LinIwasawa.Blocks

open MulAction Shared
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

/-- An element of `H` keeps the orbit `H·x` in place. -/
theorem smul_orbit_of_mem {H : Subgroup G} {g : G} (hg : g ∈ H) (x : X) :
    g • orbit H x = orbit H x := by
  ext y
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨⟨g, hg⟩ * h, mul_smul (⟨g, hg⟩ : H) h x⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, ⟨⟨g, hg⟩⁻¹ * h, rfl⟩, by
      change g • ((g⁻¹ * (h : G)) • x) = (h : G) • x
      rw [smul_smul, mul_inv_cancel_left]⟩

/-- Statement 1. -/
theorem orbit_block {x : X} {H : Subgroup G} (hH : stabilizer G x ≤ H) :
    Block G (orbit H x) ∧ x ∈ orbit H x := by
  refine ⟨⟨⟨x, mem_orbit_self x⟩, fun g => ?_⟩, mem_orbit_self x⟩
  by_cases hne : (g • orbit H x) ∩ orbit H x = ∅
  · exact Or.inr hne
  obtain ⟨y, hy, ⟨h', hh'⟩⟩ := Set.ne_empty_iff_nonempty.1 hne
  obtain ⟨_, ⟨h, rfl⟩, hgh⟩ := Set.mem_smul_set.1 hy
  have hh' : (h' : G) • x = y := hh'
  have hgh : g • (h : G) • x = y := hgh
  -- `h'⁻¹ g h` fixes `x`
  have hfix : (h' : G)⁻¹ * g * h ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, hgh, ← hh', inv_smul_smul]
  have hg : g ∈ H := by
    have := H.mul_mem (H.mul_mem h'.2 (hH hfix)) (H.inv_mem h.2)
    simpa [mul_assoc] using this
  exact Or.inl (smul_orbit_of_mem hg x)

/-- Statement 2: the setwise stabiliser `G_B` contains `G_x`. -/
theorem le_setStabiliser {x : X} {B : Set X} (hB : Block G B) (hx : x ∈ B) :
    stabilizer G x ≤ stabilizer G B := fun _ hg =>
  mem_stabilizer_iff.2 (hB.eq_of_mem (Set.mem_smul_set.2 ⟨x, hx, hg⟩) hx)

/-- Statement 3, first half. -/
theorem setStabiliser_orbit {x : X} {H : Subgroup G} (hH : stabilizer G x ≤ H) :
    stabilizer G (orbit H x) = H := by
  ext g
  constructor
  · intro hg
    have h1 : g • x ∈ orbit H x := by
      rw [← mem_stabilizer_iff.1 hg]
      exact Set.smul_mem_smul_set (mem_orbit_self x)
    obtain ⟨h, hh⟩ := h1
    have hh : (h : G) • x = g • x := hh
    have : (h : G)⁻¹ * g ∈ stabilizer G x := by
      rw [mem_stabilizer_iff, mul_smul, ← hh, inv_smul_smul]
    simpa using H.mul_mem h.2 (hH this)
  · exact fun hg => mem_stabilizer_iff.2 (smul_orbit_of_mem hg x)

/-- Statement 3, second half. -/
theorem orbit_setStabiliser (ht : Transitive G X) {x : X} {B : Set X} (hB : Block G B)
    (hx : x ∈ B) : orbit (stabilizer G B) x = B := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    have := Set.smul_mem_smul_set (a := (g : G)) hx
    rw [mem_stabilizer_iff.1 g.2] at this
    exact this
  · intro hy
    obtain ⟨g, rfl⟩ := ht x y
    exact ⟨⟨g, mem_stabilizer_iff.2 (hB.eq_of_mem (Set.smul_mem_smul_set hx) hy)⟩, rfl⟩

theorem orbit_stabiliser (x : X) : orbit (stabilizer G x) x = {x} := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    exact g.2
  · rintro rfl
    exact mem_orbit_self _

theorem orbit_top (ht : Transitive G X) (x : X) : orbit (⊤ : Subgroup G) x = Set.univ :=
  Set.eq_univ_of_forall fun y => (ht x y).elim fun g hg => ⟨⟨g, trivial⟩, hg⟩

/-- The translate of a block is a block. -/
theorem Block.translate {B : Set X} (hB : Block G B) (g : G) : Block G (g • B) := by
  refine ⟨hB.1.smul_set, fun h => ?_⟩
  by_cases hne : (h • g • B) ∩ (g • B) = ∅
  · exact Or.inr hne
  obtain ⟨y, hy, hy'⟩ := Set.ne_empty_iff_nonempty.1 hne
  have h1 : g⁻¹ • y ∈ (g⁻¹ * h * g) • B := by
    rw [mul_smul, mul_smul]; exact Set.smul_mem_smul_set hy
  have h2 : g⁻¹ • y ∈ B := Set.mem_smul_set_iff_inv_smul_mem.1 hy'
  have h3 := hB.eq_of_mem h1 h2
  left
  calc h • g • B = g • ((g⁻¹ * h * g) • B) := by simp only [smul_smul]; congr 1; group
    _ = g • B := by rw [h3]

/-- Statement 4. -/
theorem primitive_iff (h2 : ∃ x y : X, x ≠ y) (ht : Transitive G X) (x : X) :
    Primitive G X ↔ IsCoatom (stabilizer G x) := by
  have hne : stabilizer G x ≠ ⊤ := by
    obtain ⟨a, b, hab⟩ := h2
    obtain ⟨y, hy⟩ : ∃ y, y ≠ x := by
      by_cases h : a = x
      · exact ⟨b, fun hb => hab (h.trans hb.symm)⟩
      · exact ⟨a, h⟩
    obtain ⟨g, hg⟩ := ht x y
    exact fun h => hy (hg ▸ mem_stabilizer_iff.1 (h ▸ Subgroup.mem_top g))
  constructor
  · intro hp
    refine ⟨hne, fun H hlt => ?_⟩
    rcases (hp.blocks _).1 (orbit_block hlt.le).1 with ⟨y, hy⟩ | hy
    · have hxy : x = y := by
        have := mem_orbit_self (M := H) x
        rw [hy] at this
        exact this
      subst hxy
      refine absurd (fun g hg => ?_) (not_le_of_gt hlt)
      have : g • x ∈ orbit H x := ⟨⟨g, hg⟩, rfl⟩
      rw [hy] at this
      exact this
    · rw [← setStabiliser_orbit hlt.le, hy, ← orbit_top ht x]
      exact setStabiliser_orbit le_top
  · intro hm
    have : Nonempty X := ⟨x⟩
    refine ⟨h2, ht, fun B => ⟨fun hB => ?_, block_trivial G⟩⟩
    obtain ⟨b, hb⟩ := hB.1
    obtain ⟨g, hg⟩ := ht b x
    have hB' := Block.translate hB g
    have hx : x ∈ g • B := Set.mem_smul_set.2 ⟨b, hb, hg⟩
    have key := orbit_setStabiliser ht hB' hx
    have back : B = g⁻¹ • g • B := (inv_smul_smul g B).symm
    rcases hm.le_iff.1 (le_setStabiliser hB' hx) with h | h
    · right
      rw [h, orbit_top ht] at key
      rw [back, ← key, Set.smul_set_univ]
    · left
      rw [h, orbit_stabiliser] at key
      exact ⟨g⁻¹ • x, by rw [back, ← key, Set.smul_set_singleton]⟩

/-- Source: grp.linear.primitive-iff-maximal-stabiliser.proof-blocks-are-orbits-of-overgroups. -/
theorem blocksAreOrbitsOfOvergroups (ht : Transitive G X) (x : X) :
    (∀ H : Subgroup G, stabilizer G x ≤ H → Block G (orbit H x) ∧ x ∈ orbit H x) ∧
    (∀ B : Set X, Block G B → x ∈ B →
      ∃ S : Subgroup G, (S : Set G) = {g : G | g • B = B} ∧ stabilizer G x ≤ S) ∧
    ((∀ H : Subgroup G, stabilizer G x ≤ H → stabilizer G (orbit H x) = H) ∧
      (∀ B : Set X, Block G B → x ∈ B → orbit (stabilizer G B) x = B) ∧
      orbit (stabilizer G x) x = {x} ∧ stabilizer G ({x} : Set X) = stabilizer G x ∧
      orbit (⊤ : Subgroup G) x = Set.univ ∧ stabilizer G (Set.univ : Set X) = ⊤) ∧
    ((∃ y z : X, y ≠ z) → (Primitive G X ↔ IsCoatom (stabilizer G x))) := by
  refine ⟨fun H => orbit_block, fun B hB hx => ⟨stabilizer G B, rfl, le_setStabiliser hB hx⟩,
    ⟨fun H => setStabiliser_orbit, fun B => orbit_setStabiliser ht, orbit_stabiliser x, ?_,
      orbit_top ht x, ?_⟩, fun h2 => primitive_iff h2 ht x⟩
  · conv_lhs => rw [← orbit_stabiliser (G := G) x]
    exact setStabiliser_orbit le_rfl
  · rw [← orbit_top ht x]
    exact setStabiliser_orbit le_top

end Arche.Lessons.CertFour.LinIwasawa.Blocks
