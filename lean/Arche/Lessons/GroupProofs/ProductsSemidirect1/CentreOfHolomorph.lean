import Arche.Lessons.Products.Holomorph

/-!
The centre of the holomorph, by two proofs. `holFixedByAllAutomorphisms G` is the subgroup `F` of
the elements that every automorphism of `G` fixes; the other names are explained in
`RegularCentraliser`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect1.CentreOfHolomorph

open Arche.Lessons.Products.Holomorph Arche.Lessons.Products.SemidirectProducts

section
variable (G : Type*) [Group G]

local notation "Fix" => holFixedByAllAutomorphisms G
local notation "lam" => holLeftTranslation G
local notation "rho" => holRightTranslation G
local notation "theta" => holAffineRepresentation G

/-- The inner automorphisms are among the automorphisms, so `F ≤ Z(G)`. -/
theorem fixed_le_center : Fix ≤ Subgroup.center G := fun _ hg =>
  Subgroup.mem_center_iff.2 fun x => mul_inv_eq_iff_eq_mul.1 (hg (MulAut.conj x))

/-- Proof A: the three conditions for a central pair force `g ∈ F` and `a = id`. -/
theorem center_by_conditions :
    Subgroup.center (HolomorphGroup G) = (Fix).map SemidirectProduct.inl := by
  ext ⟨g, a⟩
  rw [semidirectCentreByTestingFactors]
  constructor
  · rintro ⟨-, h2, h3⟩
    have hg : g ∈ Subgroup.center G := fixed_le_center G h2
    have ha : a = 1 := MulEquiv.ext fun m => by
      have h : a m = g⁻¹ * m * g := h3 m
      rw [h, mul_assoc, Subgroup.mem_center_iff.1 hg m, inv_mul_cancel_left, MulAut.one_apply]
    exact ⟨g, h2, by rw [ha]; rfl⟩
  · rintro ⟨g', hg', e⟩
    obtain rfl : g' = g := congrArg SemidirectProduct.left e
    obtain rfl : 1 = a := congrArg SemidirectProduct.right e
    refine ⟨one_mem _, hg', fun m => ?_⟩
    change m = g'⁻¹ * m * g'
    rw [mul_assoc, Subgroup.mem_center_iff.1 (fixed_le_center G hg') m, inv_mul_cancel_left]

theorem theta_base (g : G) : theta (SemidirectProduct.inl g) = lam g := by ext x; rfl

theorem theta_aut (a : MulAut G) : theta (SemidirectProduct.inr a) = MulAut.toPerm G a := by
  ext x; exact one_mul _

/-- The centre of the image `N = L Aut(G)` of `Hol(G)` in `Sym(G)` is `λ(F)`. -/
theorem center_of_image (σ : Equiv.Perm G) :
    (σ ∈ (theta).range ∧ ∀ τ ∈ (theta).range, τ * σ = σ * τ) ↔ ∃ g ∈ Fix, lam g = σ := by
  constructor
  · rintro ⟨-, h⟩
    have hL : σ ∈ Subgroup.centralizer (HolLeftTranslations G : Set (Equiv.Perm G)) := by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨x, rfl⟩
      exact h _ ⟨_, theta_base G x⟩
    rw [holLeftCentraliserByValue] at hL
    obtain ⟨k, rfl⟩ := hL
    have hk : k ∈ Fix := fun a => by
      apply holRightTranslationInjective G
      rw [← holAutConjugatesRight, mul_inv_eq_iff_eq_mul]
      exact h _ ⟨_, theta_aut G a⟩
    refine ⟨k⁻¹, inv_mem hk, ?_⟩
    ext x
    exact (Subgroup.mem_center_iff.1 (inv_mem (fixed_le_center G hk)) x).symm
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨_, theta_base G g⟩, ?_⟩
    rintro _ ⟨⟨x, a⟩, rfl⟩
    have split : theta ⟨x, a⟩ = lam x * MulAut.toPerm G a := rfl
    have hx : lam x * lam g = lam g * lam x := by
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 (fixed_le_center G hg) x]
    have ha : MulAut.toPerm G a * lam g = lam g * MulAut.toPerm G a := by
      rw [← mul_inv_eq_iff_eq_mul, holAutConjugatesLeft, hg a]
    rw [split, mul_assoc, ha, ← mul_assoc, hx, mul_assoc]

/-- Proof B: carry the centre through the isomorphism of `Hol(G)` with its image. -/
theorem center_by_translations :
    Subgroup.center (HolomorphGroup G) = (Fix).map SemidirectProduct.inl := by
  ext u
  have transfer : u ∈ Subgroup.center (HolomorphGroup G) ↔
      theta u ∈ (theta).range ∧ ∀ τ ∈ (theta).range, τ * theta u = theta u * τ := by
    rw [Subgroup.mem_center_iff]
    constructor
    · rintro h
      refine ⟨⟨u, rfl⟩, ?_⟩
      rintro _ ⟨v, rfl⟩
      rw [← map_mul, h v, map_mul]
    · rintro ⟨-, h⟩ v
      apply holAffineRepresentationInjective G
      rw [map_mul, map_mul, h _ ⟨v, rfl⟩]
  rw [transfer, center_of_image]
  refine exists_congr fun g => and_congr_right fun _ => ?_
  rw [← theta_base]
  exact (holAffineRepresentationInjective G).eq_iff

/-- The theorem on the centre of the holomorph. -/
structure Statement : Prop where
  mem_fixed : ∀ g : G, g ∈ Fix ↔ ∀ a : MulAut G, a g = g
  fixed_le_center : Fix ≤ Subgroup.center G
  center_eq : Subgroup.center (HolomorphGroup G) = (Fix).map SemidirectProduct.inl
  trivial_iff : Subgroup.center (HolomorphGroup G) = ⊥ ↔
    ∀ g : G, (∀ a : MulAut G, a g = g) → g = 1
  trivial_of_center : Subgroup.center G = ⊥ → Subgroup.center (HolomorphGroup G) = ⊥

/-- The last sentence of the theorem follows from the description of the centre. -/
theorem statement_of_center_eq
    (h : Subgroup.center (HolomorphGroup G) = (Fix).map SemidirectProduct.inl) : Statement G where
  mem_fixed _ := Iff.rfl
  fixed_le_center := fixed_le_center G
  center_eq := h
  trivial_iff := by
    rw [h, Subgroup.map_eq_bot_iff_of_injective _ SemidirectProduct.inl_injective,
      Subgroup.eq_bot_iff_forall]
    exact Iff.rfl
  trivial_of_center hz := by
    rw [h, Subgroup.map_eq_bot_iff_of_injective _ SemidirectProduct.inl_injective]
    exact le_bot_iff.1 (hz ▸ fixed_le_center G)

end

/-- For the group of order two every automorphism fixes both elements. -/
theorem two_fixed : ¬ ∀ g : Multiplicative (ZMod 2), (∀ a : MulAut (Multiplicative (ZMod 2)),
    a g = g) → g = 1 := by
  intro h
  have only : ∀ x : Multiplicative (ZMod 2), x ≠ 1 → x = Multiplicative.ofAdd 1 := by decide
  have ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  exact ne (h _ fun a => only _ fun e => ne (a.injective (e.trans (map_one a).symm)))

/-- Certifies `grp.products.centre-of-holomorph.proof-read-off-the-three-conditions`. The second
part says that the centre need not be trivial. -/
theorem readOffTheThreeConditions (G : Type*) [Group G] :
    Statement G ∧ Subgroup.center (HolomorphGroup (Multiplicative (ZMod 2))) ≠ ⊥ :=
  ⟨statement_of_center_eq G (center_by_conditions G), fun h =>
    two_fixed ((statement_of_center_eq _ (center_by_conditions _)).trivial_iff.1 h)⟩

/-- Certifies
`grp.products.centre-of-holomorph.proof-central-means-in-the-centraliser-of-the-translations`. The
second part says that the centre need not be trivial. -/
theorem centralInTheCentraliserOfTheTranslations (G : Type*) [Group G] :
    Statement G ∧ Subgroup.center (HolomorphGroup (Multiplicative (ZMod 2))) ≠ ⊥ :=
  ⟨statement_of_center_eq G (center_by_translations G), fun h =>
    two_fixed ((statement_of_center_eq _ (center_by_translations _)).trivial_iff.1 h)⟩

end Arche.Lessons.GroupProofs.ProductsSemidirect1.CentreOfHolomorph
