import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace Arche.Developments.DoubleCosetsCount.Check05

/-!
Certificate for the check `dev.grp.cosets.double-cosets.count.check-05`.

For the action `(h, k) · x = h x k⁻¹` of `H × K` on `G`, the stabiliser of `g` is
`{(x, g⁻¹ x g) : x ∈ H ∩ gKg⁻¹}` (stated with `x ∈ H` and `g⁻¹ x g ∈ K`), and
`x ↦ (x, g⁻¹ x g)` is injective, onto it, and multiplicative. The three other options are
refuted by instances in `S₃`.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The stabiliser of `g` for `(h, k) · x = h x k⁻¹`. -/
def S {G : Type} [Group G] (H K : Subgroup G) (g : G) : Set (G × G) :=
  {p | p.1 ∈ H ∧ p.2 ∈ K ∧ p.1 * g * p.2⁻¹ = g}

/-- Option 1 is the stabiliser. -/
theorem stabiliser_eq {G : Type} [Group G] (H K : Subgroup G) (g : G) :
    S H K g = {p : G × G | p.1 ∈ H ∧ g⁻¹ * p.1 * g ∈ K ∧ p.2 = g⁻¹ * p.1 * g} := by
  ext p
  simp only [S, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : p.1 * g = g * p.2 := by rwa [mul_inv_eq_iff_eq_mul] at h3
    have h5 : p.2 = g⁻¹ * p.1 * g := by
      calc p.2 = g⁻¹ * (g * p.2) := by group
        _ = g⁻¹ * (p.1 * g) := by rw [h4]
        _ = g⁻¹ * p.1 * g := by group
    exact ⟨h1, h5 ▸ h2, h5⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h3 ▸ h2, ?_⟩
    rw [h3]; group

/-- `x ↦ (x, g⁻¹ x g)` is injective. -/
theorem inj {G : Type} [Group G] (g : G) : Function.Injective (fun x : G => (x, g⁻¹ * x * g)) := by
  intro a b h
  exact (Prod.mk.inj h).1

/-- The map sends the overlap onto the stabiliser. -/
theorem image_eq {G : Type} [Group G] (H K : Subgroup G) (g : G) :
    (fun x : G => (x, g⁻¹ * x * g)) '' {x | x ∈ H ∧ g⁻¹ * x * g ∈ K} = S H K g := by
  rw [stabiliser_eq]
  ext p
  constructor
  · rintro ⟨x, ⟨hx, hxK⟩, rfl⟩
    exact ⟨hx, hxK, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨p.1, ⟨h1, h2⟩, Prod.ext rfl h3.symm⟩

/-- The map preserves products. -/
theorem map_mul' {G : Type} [Group G] (g x y : G) :
    (x * y, g⁻¹ * (x * y) * g) = (x, g⁻¹ * x * g) * (y, g⁻¹ * y * g) := by
  ext
  · rfl
  · simp only [Prod.snd_mul]; group

/-- Option 2 is not the stabiliser in general. -/
theorem option2_wrong :
    ∃ (H K : Subgroup S3) (g : S3), S H K g ≠ {p | p.1 ∈ H ∧ p.1 ∈ K ∧ p.2 = p.1} := by
  refine ⟨⊤, ⊤, Equiv.swap 0 1, ?_⟩
  intro hEq
  have hmem : (finRotate 3, (Equiv.swap (0 : Fin 3) 1)⁻¹ * finRotate 3 * Equiv.swap 0 1) ∈
      S (⊤ : Subgroup S3) ⊤ (Equiv.swap 0 1) := ⟨trivial, trivial, by decide⟩
  rw [hEq] at hmem
  have h := hmem.2.2
  revert h
  decide

/-- Option 3 is not the stabiliser in general. -/
theorem option3_wrong :
    ∃ (H K : Subgroup S3) (g : S3),
      S H K g ≠ {p | p.1 ∈ H ∧ g * p.1 * g⁻¹ ∈ K ∧ p.2 = g * p.1 * g⁻¹} := by
  refine ⟨⊤, Subgroup.zpowers (Equiv.swap 0 1), finRotate 3, ?_⟩
  intro hEq
  have hK : (Equiv.swap (0 : Fin 3) 1) ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :=
    Subgroup.mem_zpowers _
  have hmem : (Equiv.swap (1 : Fin 3) 2, Equiv.swap (0 : Fin 3) 1) ∈
      S (⊤ : Subgroup S3) (Subgroup.zpowers (Equiv.swap 0 1)) (finRotate 3) :=
    ⟨trivial, hK, by decide⟩
  rw [hEq] at hmem
  have h := hmem.2.2
  revert h
  decide

/-- Option 4 is not the stabiliser in general. -/
theorem option4_wrong :
    ∃ (H K : Subgroup S3) (g : S3),
      S H K g ≠ {p | p.1 ∈ H ∧ g⁻¹ * p.1 * g ∈ K ∧ p.2 = g⁻¹ * p.1⁻¹ * g} := by
  refine ⟨⊤, ⊤, 1, ?_⟩
  intro hEq
  have hmem : (finRotate 3, finRotate 3) ∈ S (⊤ : Subgroup S3) ⊤ 1 :=
    ⟨trivial, trivial, by decide⟩
  rw [hEq] at hmem
  have h := hmem.2.2
  revert h
  decide

/-- The certificate for check 05. -/
theorem certificate :
    (∀ (G : Type) [Group G] (H K : Subgroup G) (g : G),
      S H K g = {p : G × G | p.1 ∈ H ∧ g⁻¹ * p.1 * g ∈ K ∧ p.2 = g⁻¹ * p.1 * g}) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G) (g : G),
      Function.Injective (fun x : G => (x, g⁻¹ * x * g)) ∧
      (fun x : G => (x, g⁻¹ * x * g)) '' {x | x ∈ H ∧ g⁻¹ * x * g ∈ K} = S H K g ∧
      ∀ x y : G, (x * y, g⁻¹ * (x * y) * g) = (x, g⁻¹ * x * g) * (y, g⁻¹ * y * g)) ∧
    (∃ (H K : Subgroup S3) (g : S3), S H K g ≠ {p | p.1 ∈ H ∧ p.1 ∈ K ∧ p.2 = p.1}) ∧
    (∃ (H K : Subgroup S3) (g : S3),
      S H K g ≠ {p | p.1 ∈ H ∧ g * p.1 * g⁻¹ ∈ K ∧ p.2 = g * p.1 * g⁻¹}) ∧
    (∃ (H K : Subgroup S3) (g : S3),
      S H K g ≠ {p | p.1 ∈ H ∧ g⁻¹ * p.1 * g ∈ K ∧ p.2 = g⁻¹ * p.1⁻¹ * g}) :=
  ⟨fun _ _ H K g => stabiliser_eq H K g,
    fun _ _ H K g => ⟨inj g, image_eq H K g, fun x y => map_mul' g x y⟩,
    option2_wrong, option3_wrong, option4_wrong⟩

end Arche.Developments.DoubleCosetsCount.Check05
