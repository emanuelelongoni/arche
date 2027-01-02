import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-!
# Quotients of direct products, and short exact sequences

The quotient of `H₁ × H₂` by `N₁ × N₂` is identified twice: by a map on cosets checked by hand, and
by a surjection defined on the product. A short exact sequence is a normal subgroup with its
quotient.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.ProductsAndExactSequences

open Subgroup

section Products

variable {H₁ H₂ : Type*} [Group H₁] [Group H₂]

/-- `N₁ × N₂` is normal in `H₁ × H₂`, and the coset of `(h₁, h₂)` ↦ `(h₁ N₁, h₂ N₂)` is an
isomorphism from the quotient onto the product of the quotients. -/
def QuotientOfProductClaim (N₁ : Subgroup H₁) (N₂ : Subgroup H₂) [N₁.Normal] [N₂.Normal] : Prop :=
  ∃ _ : (N₁.prod N₂).Normal, ∃ φ : (H₁ × H₂) ⧸ N₁.prod N₂ ≃* (H₁ ⧸ N₁) × (H₂ ⧸ N₂),
    ∀ (h₁ : H₁) (h₂ : H₂), φ (QuotientGroup.mk (h₁, h₂)) = (QuotientGroup.mk h₁, QuotientGroup.mk h₂)

/-- Atom `grp.homs.quotient-of-product.proof-map-on-cosets`. Normality by conjugating coordinate by
coordinate; one chain of equivalences shows that the map on cosets is well defined and injective. -/
theorem quotient_of_product_on_cosets (N₁ : Subgroup H₁) (N₂ : Subgroup H₂)
    [hN₁ : N₁.Normal] [hN₂ : N₂.Normal] : QuotientOfProductClaim N₁ N₂ := by
  have hN : (N₁.prod N₂).Normal := by
    refine ⟨fun n hn h => mem_prod.mpr ⟨?_, ?_⟩⟩
    · exact hN₁.conj_mem n.1 (mem_prod.mp hn).1 h.1
    · exact hN₂.conj_mem n.2 (mem_prod.mp hn).2 h.2
  have chain : ∀ x y : H₁ × H₂,
      (QuotientGroup.mk x : (H₁ × H₂) ⧸ N₁.prod N₂) = QuotientGroup.mk y ↔
        ((QuotientGroup.mk x.1 : H₁ ⧸ N₁), (QuotientGroup.mk x.2 : H₂ ⧸ N₂)) =
          (QuotientGroup.mk y.1, QuotientGroup.mk y.2) := by
    intro x y
    rw [QuotientGroup.eq, mem_prod, Prod.mk.injEq, QuotientGroup.eq, QuotientGroup.eq]
    rfl
  let Φ : (H₁ × H₂) ⧸ N₁.prod N₂ → (H₁ ⧸ N₁) × (H₂ ⧸ N₂) := fun q =>
    Quotient.liftOn' q (fun x => (QuotientGroup.mk x.1, QuotientGroup.mk x.2))
      fun x y h => (chain x y).mp (Quotient.sound' h)
  have hmul : ∀ q r, Φ (q * r) = Φ q * Φ r := by
    intro q r
    induction q using QuotientGroup.induction_on
    induction r using QuotientGroup.induction_on
    rfl
  have hinj : Function.Injective Φ := by
    intro q r h
    induction q using QuotientGroup.induction_on
    induction r using QuotientGroup.induction_on
    exact (chain _ _).mpr h
  have hsurj : Function.Surjective Φ := by
    rintro ⟨q, r⟩
    induction q using QuotientGroup.induction_on with | _ h₁ => ?_
    induction r using QuotientGroup.induction_on with | _ h₂ => ?_
    exact ⟨QuotientGroup.mk (h₁, h₂), rfl⟩
  exact ⟨hN, MulEquiv.ofBijective (MonoidHom.mk' Φ hmul) ⟨hinj, hsurj⟩, fun _ _ => rfl⟩

/-- Atom `grp.homs.quotient-of-product.proof-surjection-onto-the-product`. The homomorphism
`p (h₁, h₂) = (h₁ N₁, h₂ N₂)` on `H₁ × H₂` is surjective with kernel `N₁ × N₂`; the first isomorphism
theorem does the rest. -/
theorem quotient_of_product_by_surjection (N₁ : Subgroup H₁) (N₂ : Subgroup H₂)
    [N₁.Normal] [N₂.Normal] : QuotientOfProductClaim N₁ N₂ := by
  let p : H₁ × H₂ →* (H₁ ⧸ N₁) × (H₂ ⧸ N₂) :=
    MonoidHom.mk' (fun h => (QuotientGroup.mk h.1, QuotientGroup.mk h.2)) fun _ _ => rfl
  have hsurj : Function.Surjective p := by
    rintro ⟨q, r⟩
    induction q using QuotientGroup.induction_on with | _ h₁ => ?_
    induction r using QuotientGroup.induction_on with | _ h₂ => ?_
    exact ⟨(h₁, h₂), rfl⟩
  have hker : p.ker = N₁.prod N₂ := by
    ext h
    rw [MonoidHom.mem_ker, mem_prod, ← QuotientGroup.eq_one_iff, ← QuotientGroup.eq_one_iff]
    exact Prod.ext_iff
  have hN : (N₁.prod N₂).Normal := hker ▸ p.normal_ker
  exact ⟨hN, (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective p hsurj), fun _ _ => rfl⟩

end Products

section Sequences

/-- `1 → N → G → Q → 1` is exact: `ι` is injective, `π` is surjective, and the image of `ι` is the
kernel of `π`. -/
def IsShortExact {N G Q : Type*} [Group N] [Group G] [Group Q] (ι : N →* G) (π : G →* Q) : Prop :=
  Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker

/-- Atom `grp.homs.short-exact-sequence.proof-kernel-and-first-isomorphism`. The image of `ι` is a
kernel, hence normal, and the first isomorphism theorem identifies the quotient. Conversely the
inclusion and the projection of a normal subgroup form a short exact sequence. -/
theorem short_exact_sequences {G : Type*} [Group G] :
    (∀ {N Q : Type*} [Group N] [Group Q] (ι : N →* G) (π : G →* Q), IsShortExact ι π →
      ∃ _ : ι.range.Normal,
        (∃ e : N ≃* ι.range, ∀ n, (e n : G) = ι n) ∧
        ∃ φ : G ⧸ ι.range ≃* Q, ∀ g : G, φ (QuotientGroup.mk g) = π g) ∧
    (∀ (K : Subgroup G) [K.Normal], IsShortExact K.subtype (QuotientGroup.mk' K)) := by
  constructor
  · rintro N Q _ _ ι π ⟨hι, hπ, hex⟩
    have hN : ι.range.Normal := hex ▸ π.normal_ker
    exact ⟨hN, ⟨MonoidHom.ofInjective hι, fun _ => rfl⟩,
      (QuotientGroup.quotientMulEquivOfEq hex).trans
        (QuotientGroup.quotientKerEquivOfSurjective π hπ), fun _ => rfl⟩
  · intro K _
    exact ⟨K.subtype_injective, QuotientGroup.mk'_surjective K, by
      rw [K.range_subtype, QuotientGroup.ker_mk']⟩

end Sequences

end Arche.Lessons.GroupProofs.Homomorphisms.ProductsAndExactSequences
