import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option autoImplicit false

namespace Arche.Developments.TorsorFibreOfMultiplication.Check09

/-!
Certificate for the check `dev.grp.actions.torsors.fibre-of-multiplication.check-09`.

In S3, for H = {e, (1 2)}, K = {e, (1 3)} and for H = K = A3, let HK be the set of
products hk and μ : H × K → HK the multiplication map. A section of μ chooses, for each
g in HK, a pair (h, k) with h in H, k in K and hk = g. Claim: the numbers of sections
are 1 and 27, that is |H ∩ K| ^ |HK| = 1 ^ 4 and 3 ^ 3.

Conventions: S3 is `Equiv.Perm (Fin 3)` with points 0 1 2 for 1 2 3, so (1 2) is `swap 0 1`,
(1 3) is `swap 0 2` and (1 2 3) is `finRotate 3`. The subgroups are given as explicit
`Finset`s together with a proof of what they are (A₃ equals `alternatingGroup (Fin 3)`,
the other two are closed under products and inverses).

The sections are formalised as the dependent function type `Sections H K`, whose
`Fintype.card` is computed through `Fintype.card_pi` as the product over g in HK of the
fibre sizes; no brute-force decision is made on the function space itself.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The subgroup {e, (1 2)}. -/
def H₁ : Finset S3 := {1, Equiv.swap 0 1}

/-- The subgroup {e, (1 3)}. -/
def K₁ : Finset S3 := {1, Equiv.swap 0 2}

/-- The subgroup A3 = {e, (1 2 3), (1 3 2)}. -/
def A₃ : Finset S3 := {1, finRotate 3, (finRotate 3)⁻¹}

/-- The set HK of products hk. -/
def prod (H K : Finset S3) : Finset S3 :=
  (H ×ˢ K).image (fun p => p.1 * p.2)

/-- The expressions of `g` as hk with h in H, k in K (the fibre of μ over g). -/
def fibre (H K : Finset S3) (g : S3) : Finset (S3 × S3) :=
  (H ×ˢ K).filter (fun p => p.1 * p.2 = g)

/-- The type of sections of μ : H × K → HK: one expression (h, k) of g for each g in HK. -/
def Sections (H K : Finset S3) : Type :=
  (g : {g : S3 // g ∈ prod H K}) →
    {p : S3 × S3 // p.1 ∈ H ∧ p.2 ∈ K ∧ p.1 * p.2 = g.1}

instance (H K : Finset S3) : Fintype (Sections H K) := by
  unfold Sections; infer_instance

/-- The number of sections is the product over g in HK of the fibre sizes. -/
theorem card_sections (H K : Finset S3) :
    Fintype.card (Sections H K) = ∏ g ∈ prod H K, (fibre H K g).card := by
  unfold Sections
  rw [Fintype.card_pi]
  rw [← Finset.prod_coe_sort (prod H K)]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [Fintype.card_subtype]
  unfold fibre
  congr 1
  ext p
  simp [Finset.mem_filter, Finset.mem_product, and_assoc]

/-- The sets are the named subgroups. -/
theorem the_sets_are_the_named_subgroups :
    (∀ σ : S3, σ ∈ A₃ ↔ σ ∈ alternatingGroup (Fin 3)) ∧
    (∀ a ∈ H₁, ∀ b ∈ H₁, a * b ∈ H₁ ∧ a⁻¹ ∈ H₁) ∧
    (∀ a ∈ K₁, ∀ b ∈ K₁, a * b ∈ K₁ ∧ a⁻¹ ∈ K₁) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ
    simp only [Equiv.Perm.mem_alternatingGroup]
    revert σ
    decide
  · decide
  · decide

/-- Case 1: |H ∩ K| = 1, |HK| = 4, every fibre has one element. -/
theorem case1_facts :
    (H₁ ∩ K₁).card = 1 ∧ (prod H₁ K₁).card = 4 ∧
      ∀ g ∈ prod H₁ K₁, (fibre H₁ K₁ g).card = 1 := by
  unfold prod fibre H₁ K₁
  decide

/-- Case 2: |H ∩ K| = 3, |HK| = 3, every fibre has three elements. -/
theorem case2_facts :
    (A₃ ∩ A₃).card = 3 ∧ (prod A₃ A₃).card = 3 ∧
      ∀ g ∈ prod A₃ A₃, (fibre A₃ A₃ g).card = 3 := by
  unfold prod fibre A₃
  decide

theorem case1_sections : Fintype.card (Sections H₁ K₁) = 1 := by
  rw [card_sections]
  obtain ⟨-, -, h⟩ := case1_facts
  rw [Finset.prod_congr rfl h]
  simp

theorem case2_sections : Fintype.card (Sections A₃ A₃) = 27 := by
  rw [card_sections]
  obtain ⟨-, h3, h⟩ := case2_facts
  rw [Finset.prod_congr rfl h]
  simp [h3]

/-- The counts are |H ∩ K| ^ |HK|. -/
theorem exponent_counts : (1 : ℕ) ^ 4 = 1 ∧ (3 : ℕ) ^ 3 = 27 := by
  decide

/-- The whole check. -/
theorem certificate :
    ((∀ σ : S3, σ ∈ A₃ ↔ σ ∈ alternatingGroup (Fin 3)) ∧
      (∀ a ∈ H₁, ∀ b ∈ H₁, a * b ∈ H₁ ∧ a⁻¹ ∈ H₁) ∧
      (∀ a ∈ K₁, ∀ b ∈ K₁, a * b ∈ K₁ ∧ a⁻¹ ∈ K₁)) ∧
    ((H₁ ∩ K₁).card = 1 ∧ (prod H₁ K₁).card = 4 ∧
      ∀ g ∈ prod H₁ K₁, (fibre H₁ K₁ g).card = 1) ∧
    ((A₃ ∩ A₃).card = 3 ∧ (prod A₃ A₃).card = 3 ∧
      ∀ g ∈ prod A₃ A₃, (fibre A₃ A₃ g).card = 3) ∧
    ((1 : ℕ) ^ 4 = 1 ∧ (3 : ℕ) ^ 3 = 27) ∧
    Fintype.card (Sections H₁ K₁) = 1 ∧
    Fintype.card (Sections A₃ A₃) = 27 :=
  ⟨the_sets_are_the_named_subgroups, case1_facts, case2_facts, exponent_counts,
    case1_sections, case2_sections⟩

end Arche.Developments.TorsorFibreOfMultiplication.Check09
