import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaAmbiguity.Check06

/-!
Certificate for the check `dev.grp.cosets.product-formula.ambiguity.check-06`.

Applying `J (h, k) = (h, k⁻¹)` to the fibre of `μ (h, k) = h k` through `(h, k)` on `H × K`
gives the left coset `(h, k⁻¹) · D` of the diagonal `D = {(x, x) : x ∈ H ∩ K}`, that is
`{(h x, k⁻¹ x)}`. The right coset, the coset `(h, k) · D` and `D` itself are not the answer.
-/

/-- The diagonal over `H ⊓ K`. -/
def D {G : Type} [Group G] (H K : Subgroup G) : Set (G × G) :=
  {p | ∃ x ∈ H ⊓ K, p = (x, x)}

/-- The fibre of `μ` through a point with product `g`. -/
def fibre {G : Type} [Group G] (H K : Subgroup G) (g : G) : Set (G × G) :=
  {p | p.1 ∈ H ∧ p.2 ∈ K ∧ p.1 * p.2 = g}

/-- The involution `J (a, b) = (a, b⁻¹)`. -/
def J {G : Type} [Group G] (p : G × G) : G × G := (p.1, p.2⁻¹)

/-- `μ = π ∘ J`. -/
theorem mu_eq_pi_comp_J {G : Type} [Group G] (p : G × G) :
    p.1 * p.2 = (J p).1 * ((J p).2)⁻¹ := by
  simp [J]

/-- The correct option (a): `J` carries the fibre onto the left coset `(h, k⁻¹) · D`. -/
theorem option_a {G : Type} [Group G] (H K : Subgroup G) (h k : G) (hh : h ∈ H) (hk : k ∈ K) :
    J '' fibre H K (h * k) = {p | ∃ x ∈ H ⊓ K, p = (h * x, k⁻¹ * x)} := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hJ⟩
    simp only [J, Prod.mk.injEq] at hJ
    obtain ⟨rfl, rfl⟩ := hJ
    simp only at ha hb hab
    have e : h⁻¹ * a = k * b⁻¹ := by
      have h1 : h⁻¹ * (a * b) = k := by rw [hab]; group
      calc h⁻¹ * a = h⁻¹ * (a * b) * b⁻¹ := by group
        _ = k * b⁻¹ := by rw [h1]
    refine ⟨h⁻¹ * a, ⟨H.mul_mem (H.inv_mem hh) ha, ?_⟩, ?_⟩
    · rw [e]; exact K.mul_mem hk (K.inv_mem hb)
    · ext
      · simp only
        group
      · simp only
        rw [e]; group
  · rintro ⟨x, ⟨hxH, hxK⟩, hp⟩
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨(h * x, x⁻¹ * k), ⟨H.mul_mem hh hxH, K.mul_mem (K.inv_mem hxK) hk, ?_⟩, ?_⟩
    · simp [mul_assoc]
    · simp [J]

abbrev S3 := Equiv.Perm (Fin 3)

/-- Option (b) is wrong: `J` of the fibre is not the right coset `D · (h, k⁻¹)` in `S₃`,
with `H = K = ⊤`, `h = (1 2)`, `k = 1`. -/
theorem option_b_wrong :
    ∃ (H K : Subgroup S3) (h k : S3), h ∈ H ∧ k ∈ K ∧
      J '' fibre H K (h * k) ≠ {p | ∃ x ∈ H ⊓ K, p = (x * h, x * k⁻¹)} := by
  refine ⟨⊤, ⊤, Equiv.swap 0 1, 1, trivial, trivial, ?_⟩
  intro hEq
  have hmem : ((Equiv.swap (0 : Fin 3) 2), (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 0 2) ∈
      J '' fibre (⊤ : Subgroup S3) ⊤ (Equiv.swap 0 1 * 1) := by
    refine ⟨(Equiv.swap 0 2, (Equiv.swap 0 2)⁻¹ * Equiv.swap 0 1), ⟨trivial, trivial, ?_⟩, ?_⟩
    · simp
    · simp [J]
  rw [hEq] at hmem
  obtain ⟨x, -, hx⟩ := hmem
  have : ∀ x : S3, (Equiv.swap (0 : Fin 3) 2, Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) ≠
      (x * Equiv.swap 0 1, x * (1 : S3)⁻¹) := by decide
  exact this x hx

/-- Option (c) is wrong: `J` of the fibre is not the left coset `(h, k) · D` in `A₃`,
with `h = 1`, `k = (1 2 3)`. -/
theorem option_c_wrong :
    ∃ (H K : Subgroup S3) (h k : S3), h ∈ H ∧ k ∈ K ∧
      J '' fibre H K (h * k) ≠ {p | ∃ x ∈ H ⊓ K, p = (h * x, k * x)} := by
  have hk : finRotate 3 ∈ alternatingGroup (Fin 3) := by rw [Equiv.Perm.mem_alternatingGroup]; decide
  refine ⟨alternatingGroup (Fin 3), alternatingGroup (Fin 3), 1, finRotate 3,
    Subgroup.one_mem _, hk, ?_⟩
  intro hEq
  have hmem : ((1 : S3), (finRotate 3)⁻¹) ∈
      J '' fibre (alternatingGroup (Fin 3)) (alternatingGroup (Fin 3)) (1 * finRotate 3) := by
    refine ⟨(1, finRotate 3), ⟨Subgroup.one_mem _, hk, ?_⟩, ?_⟩
    · simp
    · simp [J]
  rw [hEq] at hmem
  obtain ⟨x, -, hx⟩ := hmem
  have : ∀ x : S3, ((1 : S3), (finRotate 3)⁻¹) ≠ (1 * x, finRotate 3 * x) := by decide
  exact this x hx

/-- Option (d) is wrong: `J` of the fibre is not the diagonal `D` in `A₃`,
with `h = (1 2 3)`, `k = 1`. -/
theorem option_d_wrong :
    ∃ (H K : Subgroup S3) (h k : S3), h ∈ H ∧ k ∈ K ∧
      J '' fibre H K (h * k) ≠ D H K := by
  have hh : finRotate 3 ∈ alternatingGroup (Fin 3) := by rw [Equiv.Perm.mem_alternatingGroup]; decide
  refine ⟨alternatingGroup (Fin 3), alternatingGroup (Fin 3), finRotate 3, 1,
    hh, Subgroup.one_mem _, ?_⟩
  intro hEq
  have hmem : (finRotate 3, (1 : S3)) ∈
      J '' fibre (alternatingGroup (Fin 3)) (alternatingGroup (Fin 3)) (finRotate 3 * 1) := by
    refine ⟨(finRotate 3, 1), ⟨hh, Subgroup.one_mem _, ?_⟩, ?_⟩
    · simp
    · simp [J]
  rw [hEq] at hmem
  obtain ⟨x, -, hx⟩ := hmem
  have : ∀ x : S3, (finRotate 3, (1 : S3)) ≠ (x, x) := by decide
  exact this x hx

/-- The certificate for check 06. -/
theorem certificate :
    (∀ (G : Type) [Group G] (p : G × G), p.1 * p.2 = (J p).1 * ((J p).2)⁻¹) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G) (h k : G), h ∈ H → k ∈ K →
      J '' fibre H K (h * k) = {p | ∃ x ∈ H ⊓ K, p = (h * x, k⁻¹ * x)}) ∧
    (∃ (H K : Subgroup S3) (h k : S3), h ∈ H ∧ k ∈ K ∧
      J '' fibre H K (h * k) ≠ {p | ∃ x ∈ H ⊓ K, p = (x * h, x * k⁻¹)}) ∧
    (∃ (H K : Subgroup S3) (h k : S3), h ∈ H ∧ k ∈ K ∧
      J '' fibre H K (h * k) ≠ {p | ∃ x ∈ H ⊓ K, p = (h * x, k * x)}) ∧
    (∃ (H K : Subgroup S3) (h k : S3), h ∈ H ∧ k ∈ K ∧
      J '' fibre H K (h * k) ≠ D H K) :=
  ⟨fun _ _ p => mu_eq_pi_comp_J p, fun _ _ H K h k hh hk => option_a H K h k hh hk,
    option_b_wrong, option_c_wrong, option_d_wrong⟩

end Arche.Developments.ProductFormulaAmbiguity.Check06
