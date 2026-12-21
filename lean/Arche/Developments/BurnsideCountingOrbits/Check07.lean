import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.GroupAction.Quotient
import Arche.Lessons.Actions.DoubleCosetCount

set_option autoImplicit false

namespace Arche.Developments.BurnsideCountingOrbits.Check07

/-!
Certificate for the check `dev.grp.actions.burnside.counting-orbits.check-07`.

For subgroups `H`, `K` of a group `G`, `h ∈ H` and `g ∈ G`, with `G` acting on `G ⧸ K` by left
multiplication (so `H` acts by restriction):

* (A) `h • gK = gK` exactly when `g⁻¹ h g ∈ K`;
* (B) `g⁻¹ h g ∈ K` exactly when `h = g k g⁻¹` for some `k ∈ K`, that is `h ∈ gKg⁻¹`;
* (C) so the elements of `H` fixing `gK` are those of `H ∩ gKg⁻¹`.

In `S₃ = Equiv.Perm (Fin 3)` with `H = ⊤`, `K = {e, (1 2)}` and `g = (1 2 3)`, each wrong option
fails: blank 1 options `g h g⁻¹`, `h`, `h g`, and blank 2 options `K`, `g⁻¹ K g`, `g K`.
Also `g K g⁻¹ = {e, (2 3)}` and the elements fixing `gK` are exactly `e` and `(2 3)`.
Zero-based: `(1 2) = swap 0 1`, `(1 3) = swap 0 2`, `(2 3) = swap 1 2`, `(1 2 3) = finRotate 3`.
-/

/-- (A), general form. -/
theorem fix_iff {G : Type*} [Group G] (K : Subgroup G) (h g : G) :
    h • (g : G ⧸ K) = (g : G ⧸ K) ↔ g⁻¹ * h * g ∈ K := by
  rw [eq_comm]
  change (g : G ⧸ K) = ((h * g : G) : G ⧸ K) ↔ _
  rw [QuotientGroup.eq, mul_assoc]

/-- (A), the equivalent form with the quotient map applied to `h * g`. -/
theorem fix_iff' {G : Type*} [Group G] (K : Subgroup G) (h g : G) :
    ((h * g : G) : G ⧸ K) = (g : G ⧸ K) ↔ g⁻¹ * h * g ∈ K :=
  fix_iff K h g

/-- (B) -/
theorem conj_mem_iff {G : Type*} [Group G] (K : Subgroup G) (h g : G) :
    g⁻¹ * h * g ∈ K ↔ ∃ k ∈ K, h = g * k * g⁻¹ := by
  constructor
  · intro hk
    exact ⟨_, hk, by group⟩
  · rintro ⟨k, hk, rfl⟩
    simpa [mul_assoc] using hk

/-- (C) -/
theorem stabiliser_iff {G : Type*} [Group G] (H K : Subgroup G) (h g : G) :
    (h ∈ H ∧ h • (g : G ⧸ K) = (g : G ⧸ K)) ↔ (h ∈ H ∧ ∃ k ∈ K, h = g * k * g⁻¹) := by
  rw [fix_iff, conj_mem_iff]

abbrev S3 := Equiv.Perm (Fin 3)

/-- The subgroup `{e, (1 2)}`. -/
def K : Subgroup S3 where
  carrier := {x | x = 1 ∨ x = Equiv.swap 0 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · simp
    · simp
    · simp
    · exact Or.inl (by decide)
  inv_mem' := by
    rintro a (rfl | rfl)
    · simp
    · exact Or.inr (by decide)

theorem mem_K (x : S3) : x ∈ K ↔ x = 1 ∨ x = Equiv.swap 0 1 := Iff.rfl

/-- `g = (1 2 3)`. -/
abbrev g₀ : S3 := finRotate 3

/-- The elements of `S₃` fixing `gK` are exactly `e` and `(2 3)`. -/
theorem fixers (x : S3) :
    x • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K) ↔ x = 1 ∨ x = Equiv.swap 1 2 := by
  rw [fix_iff, mem_K]
  revert x
  decide

/-- `g (1 2) g⁻¹ = (2 3)`. -/
theorem conj_swap : g₀ * Equiv.swap 0 1 * g₀⁻¹ = Equiv.swap 1 2 := by decide

/-- `gKg⁻¹ = {e, (2 3)}`. -/
theorem conj_K (x : S3) :
    (∃ k ∈ K, x = g₀ * k * g₀⁻¹) ↔ x = 1 ∨ x = Equiv.swap 1 2 := by
  rw [← conj_mem_iff, mem_K]
  revert x
  decide

/-- The stabiliser claim in the S₃ example, as an instance of (C) with `H = ⊤`. -/
theorem fixers_conj (x : S3) :
    (x ∈ (⊤ : Subgroup S3) ∧ x • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K)) ↔
      (x ∈ (⊤ : Subgroup S3) ∧ (x = 1 ∨ x = Equiv.swap 1 2)) := by
  rw [stabiliser_iff, conj_K]

/-- Blank 1, option `g h g⁻¹`. -/
theorem blank1_conj : ∃ h : S3, g₀ * h * g₀⁻¹ ∈ K ∧ ¬ h • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K) :=
  ⟨Equiv.swap 0 2, by rw [mem_K]; decide, by rw [fixers]; decide⟩

/-- Blank 1, option `h`. -/
theorem blank1_h : ∃ h : S3, h ∈ K ∧ ¬ h • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K) :=
  ⟨Equiv.swap 0 1, (mem_K _).2 (Or.inr rfl), by rw [fixers]; decide⟩

/-- Blank 1, option `h g`. -/
theorem blank1_hg : ∃ h : S3, h • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K) ∧ h * g₀ ∉ K :=
  ⟨1, by rw [fixers]; decide, by rw [mem_K]; decide⟩

/-- Blank 2, option `K`. -/
theorem blank2_K :
    (Equiv.swap (0 : Fin 3) 1 ∈ K ∧ ¬ (Equiv.swap 0 1 : S3) • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K)) ∧
    (Equiv.swap (1 : Fin 3) 2 • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K) ∧ Equiv.swap (1 : Fin 3) 2 ∉ K) :=
  ⟨⟨(mem_K _).2 (Or.inr rfl), by rw [fixers]; decide⟩,
   by rw [fixers]; decide, by rw [mem_K]; decide⟩

/-- Blank 2, option `g⁻¹Kg`. -/
theorem blank2_conj_inv :
    Equiv.swap (0 : Fin 3) 2 = g₀⁻¹ * Equiv.swap 0 1 * g₀ ∧
    (∃ k ∈ K, Equiv.swap (0 : Fin 3) 2 = g₀⁻¹ * k * g₀) ∧
    ¬ Equiv.swap (0 : Fin 3) 2 • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K) :=
  ⟨by decide, ⟨Equiv.swap 0 1, (mem_K _).2 (Or.inr rfl), by decide⟩,
   by rw [fixers]; decide⟩

/-- Blank 2, option `gK`. -/
theorem blank2_gK :
    (1 : S3) • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K) ∧ g₀⁻¹ * 1 ∉ K := by
  refine ⟨by rw [fixers]; decide, ?_⟩
  rw [mem_K]; decide

universe u

/-- All claims. -/
theorem certificate :
    (∀ (G : Type u) [Group G] (K : Subgroup G) (h g : G),
      (h • (g : G ⧸ K) = (g : G ⧸ K) ↔ g⁻¹ * h * g ∈ K) ∧
      (((h * g : G) : G ⧸ K) = (g : G ⧸ K) ↔ g⁻¹ * h * g ∈ K)) ∧
    (∀ (G : Type u) [Group G] (K : Subgroup G) (h g : G),
      g⁻¹ * h * g ∈ K ↔ ∃ k ∈ K, h = g * k * g⁻¹) ∧
    (∀ (G : Type u) [Group G] (H K : Subgroup G) (h g : G),
      (h ∈ H ∧ h • (g : G ⧸ K) = (g : G ⧸ K)) ↔ (h ∈ H ∧ ∃ k ∈ K, h = g * k * g⁻¹)) ∧
    (∀ x : S3, x ∈ K ↔ x = 1 ∨ x = Equiv.swap 0 1) ∧
    (g₀ * Equiv.swap 0 1 * g₀⁻¹ = Equiv.swap 1 2) ∧
    (∀ x : S3, (∃ k ∈ K, x = g₀ * k * g₀⁻¹) ↔ x = 1 ∨ x = Equiv.swap 1 2) ∧
    (∀ x : S3, x • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K) ↔ x = 1 ∨ x = Equiv.swap 1 2) ∧
    (∃ h : S3, g₀ * h * g₀⁻¹ ∈ K ∧ ¬ h • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K)) ∧
    (∃ h : S3, h ∈ K ∧ ¬ h • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K)) ∧
    (∃ h : S3, h • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K) ∧ h * g₀ ∉ K) ∧
    ((Equiv.swap (0 : Fin 3) 1 ∈ K ∧
        ¬ (Equiv.swap 0 1 : S3) • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K)) ∧
      (Equiv.swap (1 : Fin 3) 2 • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K) ∧
        Equiv.swap (1 : Fin 3) 2 ∉ K)) ∧
    (Equiv.swap (0 : Fin 3) 2 = g₀⁻¹ * Equiv.swap 0 1 * g₀ ∧
      (∃ k ∈ K, Equiv.swap (0 : Fin 3) 2 = g₀⁻¹ * k * g₀) ∧
      ¬ Equiv.swap (0 : Fin 3) 2 • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K)) ∧
    ((1 : S3) • (g₀ : S3 ⧸ K) = (g₀ : S3 ⧸ K) ∧ g₀⁻¹ * 1 ∉ K) :=
  ⟨fun _ _ K h g => ⟨fix_iff K h g, fix_iff' K h g⟩,
   fun _ _ K h g => conj_mem_iff K h g,
   fun _ _ H K h g => stabiliser_iff H K h g,
   mem_K, conj_swap, conj_K, fixers, blank1_conj, blank1_h, blank1_hg, blank2_K,
   blank2_conj_inv, blank2_gK⟩

end Arche.Developments.BurnsideCountingOrbits.Check07
