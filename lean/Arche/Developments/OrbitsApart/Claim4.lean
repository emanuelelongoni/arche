import Arche.Developments.OrbitsApart.Claim2
import Arche.Lessons.First.W4Topology.RationalShifts

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.OrbitsApart.Claim4

/-!
Certificate for the claim `m4` of `dev.top.built.orbit-space.when-orbits-stay-apart`, stated in the
section "When are orbits kept apart?" and its pause. `OrbitSpaces.E G X` is the set of all pairs
`(x, gx)`.
-/

open Arche.Lessons.First.W4Topology.OrbitSpaces
open Arche.Developments.OrbitsApart.Claim2

/-- The integers as a group of real numbers. -/
def ints : AddSubgroup ℝ := (Int.castAddHom ℝ).range

/-- The rational numbers as a group of real numbers. -/
noncomputable def rats : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range

theorem mem_ints (x : ℝ) : x ∈ ints ↔ ∃ n : ℤ, (n : ℝ) = x := Iff.rfl

theorem mem_rats (x : ℝ) : x ∈ rats ↔ ∃ r : ℚ, (r : ℝ) = x := Iff.rfl

theorem mem_E_shifts (H : AddSubgroup ℝ) (p : ℝ × ℝ) :
    p ∈ E (Shifts H) ℝ ↔ ∃ h ∈ H, p.2 = p.1 + h := by
  rw [← shifts_iff, q_eq_iff]

theorem E_ints : E (Shifts ints) ℝ = {p : ℝ × ℝ | ∃ n : ℤ, p.2 = p.1 + n} := by
  ext p
  rw [mem_E_shifts]
  exact ⟨fun ⟨_, ⟨n, hn⟩, h⟩ => ⟨n, h.trans (congrArg _ hn.symm)⟩, fun ⟨n, h⟩ => ⟨n, ⟨n, rfl⟩, h⟩⟩

theorem E_rats : E (Shifts rats) ℝ = {p : ℝ × ℝ | ∃ r : ℚ, p.2 = p.1 + r} := by
  ext p
  rw [mem_E_shifts]
  exact ⟨fun ⟨_, ⟨n, hn⟩, h⟩ => ⟨n, h.trans (congrArg _ hn.symm)⟩, fun ⟨n, h⟩ => ⟨n, ⟨n, rfl⟩, h⟩⟩

theorem isClosed_ints : IsClosed {p : ℝ × ℝ | ∃ n : ℤ, p.2 = p.1 + n} := by
  have h : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  have : {p : ℝ × ℝ | ∃ n : ℤ, p.2 = p.1 + n} = (fun p => p.2 - p.1) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext p
    exact exists_congr fun n => by constructor <;> intro h <;> linarith
  rw [this]
  exact h.preimage (continuous_snd.sub continuous_fst)

theorem dense_rats : Dense {p : ℝ × ℝ | ∃ r : ℚ, p.2 = p.1 + r} := by
  rw [dense_iff_inter_open]
  rintro W hW ⟨⟨x, y⟩, hp⟩
  obtain ⟨U, U', -, hU', hx, hy, hsub⟩ := isOpen_prod_iff.1 hW x y hp
  obtain ⟨r, hr⟩ := Arche.Lessons.First.W4Topology.RationalShifts.meets hU' ⟨y, hy⟩ x
  exact ⟨(x, x + r), hsub ⟨hx, hr⟩, r, rfl⟩

theorem not_isClosed_rats : ¬ IsClosed {p : ℝ × ℝ | ∃ r : ℚ, p.2 = p.1 + r} := by
  intro h
  have hu := h.closure_eq ▸ dense_rats.closure_eq
  obtain ⟨r, hr⟩ : ((0 : ℝ), √2) ∈ {p : ℝ × ℝ | ∃ r : ℚ, p.2 = p.1 + r} := hu ▸ mem_univ _
  exact irrational_sqrt_two ⟨r, by simpa using hr.symm⟩

/-- The claim `m4`. -/
theorem certificate :
    (∀ (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X],
      (∀ g : G, Continuous fun x : X => g • x) →
      -- the space of orbits is a Hausdorff space exactly if `E` is closed
      (T2Space (Orbits G X) ↔ IsClosed {p : X × X | ∃ g : G, p.2 = g • p.1}) ∧
      -- a finite group on a Hausdorff space: each `E_g` is closed, `E` is closed, and the space of
      -- orbits is a Hausdorff space
      (T2Space X → ∀ g : G, IsClosed {p : X × X | p.2 = g • p.1}) ∧
      (Finite G → T2Space X →
        IsClosed {p : X × X | ∃ g : G, p.2 = g • p.1} ∧ T2Space (Orbits G X))) ∧
    -- the shifts by integers: `E` consists of the lines `y = x + n`, and it is closed
    E (Shifts ints) ℝ = {p : ℝ × ℝ | ∃ n : ℤ, p.2 = p.1 + n} ∧ IsClosed (E (Shifts ints) ℝ) ∧
    -- the shifts by rational numbers: `E` consists of the lines `y = x + r`; it is dense in the
    -- plane and not closed
    E (Shifts rats) ℝ = {p : ℝ × ℝ | ∃ r : ℚ, p.2 = p.1 + r} ∧ Dense (E (Shifts rats) ℝ) ∧
    ¬ IsClosed (E (Shifts rats) ℝ) ∧
    -- so the first space of orbits is a Hausdorff space and the second is not
    T2Space (Orbits (Shifts ints) ℝ) ∧ ¬ T2Space (Orbits (Shifts rats) ℝ) := by
  have h1 : IsClosed (E (Shifts ints) ℝ) := E_ints ▸ isClosed_ints
  have h2 : ¬ IsClosed (E (Shifts rats) ℝ) := E_rats ▸ not_isClosed_rats
  refine ⟨fun G X _ _ _ hc => ⟨(orbit_space G hc).2.1, fun _ g => isClosed_graph G hc g,
    fun _ _ => ⟨isClosed_of_finite G hc, (orbit_space G hc).2.2 inferInstance inferInstance⟩⟩,
    E_ints, h1, E_rats, E_rats ▸ dense_rats, h2,
    hausdorff_of_isClosed _ (shifts_continuous _) h1, fun _ => h2 (isClosed_of_hausdorff _)⟩

end Arche.Developments.OrbitsApart.Claim4
