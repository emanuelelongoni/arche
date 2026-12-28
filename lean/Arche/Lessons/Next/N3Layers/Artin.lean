import Arche.Lessons.Next.N3Layers.RingsOfMaps
import Arche.Lessons.Galois.Independence

/-! Artin's theorem on fixed fields by the ring of maps that a finite group of automorphisms
generates. -/

open Module Finset

namespace Arche.Lessons.Next.N3Layers.Artin

open RingsOfMaps

variable {L : Type*} [Field L] (G : Subgroup (L ≃+* L))

/-- An automorphism as an additive map. -/
def toEnd (σ : L ≃+* L) : AddMonoid.End L := σ.toAddEquiv.toAddMonoidHom

@[simp] theorem toEnd_apply (σ : L ≃+* L) (y : L) : toEnd σ y = σ y := rfl

/-- The space of all sums `∑ c_σ σ`. -/
def sums : Submodule L (L → L) := Submodule.span L (Set.range fun σ : G => (σ.1 : L → L))

/-- The sums, written out. -/
theorem mem_sums [Fintype G] {f : L → L} : f ∈ sums G ↔ ∃ c : G → L, ∀ y, f y = ∑ σ, c σ * σ.1 y := by
  rw [sums, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c => ?_
  rw [funext_iff]
  refine forall_congr' fun y => ?_
  rw [Finset.sum_apply, eq_comm]
  rfl

/-- Step 1: `(cσ) ∘ (dτ) = c σ(d) στ`, so the composition of two sums is a sum. -/
theorem comp_mem {S T : AddMonoid.End L} (hS : ⇑S ∈ sums G) (hT : ⇑T ∈ sums G) :
    ⇑(S * T) ∈ sums G := by
  have h1 : ∀ σ ∈ G, ∀ g ∈ sums G, (fun y => σ (g y)) ∈ sums G := fun σ hσ g hg => by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨τ, rfl⟩ := hg
      exact Submodule.subset_span ⟨⟨σ * τ.1, G.mul_mem hσ τ.2⟩, rfl⟩
    | zero => convert (sums G).zero_mem using 1; exact funext fun _ => map_zero σ
    | add f g _ _ hf hg => convert add_mem hf hg using 1; exact funext fun _ => map_add σ _ _
    | smul d g _ hg =>
      convert Submodule.smul_mem _ (σ d) hg using 1; exact funext fun _ => map_mul σ _ _
  have h2 : ∀ f ∈ sums G, (fun y => f (T y)) ∈ sums G := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨σ, rfl⟩ := hf; exact h1 σ.1 σ.2 _ hT
    | zero => exact (sums G).zero_mem
    | add f g _ _ hf hg => exact add_mem hf hg
    | smul c f _ hf => exact Submodule.smul_mem _ c hf
  exact h2 _ hS

/-- Step 1: the ring `A` of all sums `∑ c_σ σ`. -/
def ring : Subring (AddMonoid.End L) where
  carrier := {T | ⇑T ∈ sums G}
  mul_mem' := comp_mem G
  one_mem' := Submodule.subset_span ⟨1, rfl⟩
  add_mem' := (sums G).add_mem
  zero_mem' := (sums G).zero_mem
  neg_mem' := (sums G).neg_mem

/-- Step 1: `A` contains all multiplications. -/
theorem contains : Contains (ring G) := fun a =>
  (sums G).smul_mem a (Submodule.subset_span ⟨1, rfl⟩ : ((1 : L ≃+* L) : L → L) ∈ sums G)

theorem space_eq : space (ring G) (contains G) = sums G := by
  refine le_antisymm (fun f ⟨T, hT, h⟩ => h ▸ hT) (Submodule.span_le.2 ?_)
  rintro _ ⟨σ, rfl⟩
  exact ⟨toEnd σ.1, Submodule.subset_span ⟨σ, rfl⟩, rfl⟩

/-- The elements of `G` are independent over `L`, by `fld.galois.independence`. -/
theorem independent : LinearIndependent L fun σ : G => (σ.1 : L → L) :=
  Galois.Independence.automorphisms.comp _ Subtype.val_injective

/-- Step 1: the dimension of `A` over `L` is `|G|`. -/
theorem dimension [Finite G] : FiniteDimensional L (space (ring G) (contains G)) ∧
    finrank L (space (ring G) (contains G)) = Nat.card G := by
  have := Fintype.ofFinite G
  rw [space_eq, Nat.card_eq_fintype_card]
  exact ⟨FiniteDimensional.span_of_finite L (Set.finite_range _), finrank_span_eq_card (independent G)⟩

/-- Step 2: the field that belongs to `A` is `L^G`. -/
theorem fieldOf_ring : fieldOf (ring G) = FixedPoints.subfield G L := by
  ext m
  rw [mem_fieldOf]
  constructor
  · intro h σ
    have := h (toEnd σ.1) (Submodule.subset_span ⟨σ, rfl⟩) 1
    rw [mul_one, toEnd_apply, toEnd_apply, map_one, mul_one] at this
    exact this
  · intro h T hT y
    have key : ∀ f ∈ sums G, f (m * y) = m * f y := fun f hf => by
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨σ, rfl⟩ := hf
        exact (map_mul σ.1 m y).trans (congrArg (· * σ.1 y) (h σ))
      | zero => exact (mul_zero m).symm
      | add f g _ _ hf hg => rw [Pi.add_apply, Pi.add_apply, hf, hg, mul_add]
      | smul c f _ hf => rw [Pi.smul_apply, Pi.smul_apply, hf]; exact mul_left_comm c m _
    exact key _ hT

/-- `fld.galois.artin.proof-by-rings`. For a finite group `G` of automorphisms of `L` and `K = L^G`
the degree `[L : K]` is `|G|`, and the automorphisms of `L` that fix `K` are the elements of `G`. -/
theorem artin [Finite G] :
    FiniteDimensional (FixedPoints.subfield G L) L ∧
    finrank (FixedPoints.subfield G L) L = Nat.card G ∧
    ∀ τ : L ≃+* L, (∀ x ∈ FixedPoints.subfield G L, τ x = x) ↔ τ ∈ G := by
  obtain ⟨hf, hd⟩ := dimension G
  obtain ⟨-, h1, h2, h3⟩ := (ringsOfMaps L).1 (ring G) (contains G) hf
  rw [hd] at h2
  refine ⟨fieldOf_ring G ▸ h1, fieldOf_ring G ▸ h2, fun τ => ⟨fun hτ => ?_, fun hτ x hx => hx ⟨τ, hτ⟩⟩⟩
  -- Step 3: `τ` is linear over `K`, so it is in `A`.
  have hA : toEnd τ ∈ ring G := (h3 _).2 ⟨{ toFun := τ
                                            map_add' := map_add τ
                                            map_smul' := fun m y => by
                                              have hm : m.1 ∈ FixedPoints.subfield G L :=
                                                fieldOf_ring G ▸ m.2
                                              exact (map_mul τ m.1 y).trans
                                                (congrArg (· * τ y) (hτ _ hm)) }, fun _ => rfl⟩
  -- So `τ` is a combination of the elements of `G`, and by independence it is one of them.
  by_contra hG
  refine Galois.Independence.automorphisms.notMem_span_image (s := (G : Set (L ≃+* L))) hG ?_
  have hA' : (τ : L → L) ∈ sums G := hA
  rwa [sums, Set.range_comp' (fun σ : L ≃+* L => (σ : L → L)) Subtype.val, Subtype.range_coe] at hA'

end Arche.Lessons.Next.N3Layers.Artin
