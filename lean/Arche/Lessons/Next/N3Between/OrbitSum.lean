import Arche.Lessons.Galois.Independence

set_option autoImplicit false

/-!
Certificate for `fld.between.orbit-sum.proof`.

`G` is a finite subgroup of the group `L ≃+* L` of all automorphisms of the field `L`, and the fixed
field `K = L^G` is Mathlib's `FixedPoints.subfield G L`.
-/

namespace Arche.Lessons.Next.N3Between.OrbitSum

variable {L : Type*} [Field L] (G : Subgroup (L ≃+* L)) [Fintype G]

/-- The sum of the images of `a` under all elements of `G`. -/
def T (a : L) : L := ∑ σ : G, (σ : L ≃+* L) a

omit [Fintype G] in
/-- The fixed field: `c` is in `K` exactly if every `σ` in `G` fixes `c`. -/
theorem mem_K (c : L) : c ∈ FixedPoints.subfield G L ↔ ∀ σ ∈ G, σ c = c :=
  ⟨fun h σ hσ => h ⟨σ, hσ⟩, fun h σ => h σ σ.2⟩

/-- Step 1: `T` is additive. -/
theorem T_add (a b : L) : T G (a + b) = T G a + T G b := by
  simp only [T, map_add, Finset.sum_add_distrib]

/-- Step 1: `T (c a) = c T(a)` for `c` in `K`, because `σ (c a) = c σ(a)`. -/
theorem T_mul {c : L} (hc : c ∈ FixedPoints.subfield G L) (a : L) : T G (c * a) = c * T G a := by
  rw [T, T, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul, (mem_K G c).1 hc σ σ.2]

/-- Step 1: `T(a)` is in `K`, because `τ σ` runs through `G` when `σ` does. -/
theorem T_mem (a : L) : T G a ∈ FixedPoints.subfield G L := by
  refine (mem_K G _).2 fun τ hτ => ?_
  rw [T, map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨τ, hτ⟩ : G)) _ _ fun σ => rfl

/-- Step 1: `T` as a linear map over `K`. -/
def TLin : L →ₗ[FixedPoints.subfield G L] L where
  toFun := T G
  map_add' := T_add G
  map_smul' c a := T_mul G c.2 a

/-- Step 2: the different automorphisms are independent, so `T` is not the zero map. -/
theorem exists_ne_zero : ∃ a, T G a ≠ 0 := by
  by_contra! h
  have ind := (Arche.Lessons.Galois.Independence.automorphisms (L := L)).comp
    (Subtype.val : G → L ≃+* L) Subtype.val_injective
  have := Fintype.linearIndependent_iff.1 ind (fun _ => 1)
    (by ext a; simpa [T, Finset.sum_apply] using h a) 1
  exact one_ne_zero this

/-- Step 2: the image of `T` is `K`. The nonzero value `T(a)` spans `K` over `K`. -/
theorem exists_eq {c : L} (hc : c ∈ FixedPoints.subfield G L) : ∃ a, T G a = c := by
  obtain ⟨a, ha⟩ := exists_ne_zero G
  refine ⟨c * (T G a)⁻¹ * a, ?_⟩
  rw [T_mul G (mul_mem hc (inv_mem (T_mem G a))), mul_assoc, inv_mul_cancel₀ ha, mul_one]

/-- Certifies `fld.between.orbit-sum.proof`. (a) `T` is linear over `K` with the image `K`.
(b) If `B` spans `L` over a subfield `k` of `K`, then the elements `T(b)` span `K` over `k`. -/
theorem orbit_sum :
    (∃ f : L →ₗ[FixedPoints.subfield G L] L, (∀ a, f a = ∑ σ : G, (σ : L ≃+* L) a) ∧
      (LinearMap.range f : Set L) = FixedPoints.subfield G L) ∧
    ∀ k : Subfield L, k ≤ FixedPoints.subfield G L → ∀ B : Set L, Submodule.span k B = ⊤ →
      (Submodule.span k ((fun b => ∑ σ : G, (σ : L ≃+* L) b) '' B) : Set L) =
        FixedPoints.subfield G L := by
  refine ⟨⟨TLin G, fun _ => rfl, ?_⟩, fun k hk B hB => ?_⟩
  · ext c
    exact ⟨fun ⟨a, ha⟩ => ha ▸ T_mem G a, fun hc => exists_eq G hc⟩
  -- Step 3
  let Tk : L →ₗ[k] L :=
    { toFun := T G, map_add' := T_add G, map_smul' := fun c a => T_mul G (hk c.2) a }
  change (Submodule.span k (Tk '' B) : Set L) = _
  ext c
  constructor
  · intro hc
    rw [← Submodule.map_span] at hc
    obtain ⟨a, -, rfl⟩ := hc
    exact T_mem G a
  · intro hc
    obtain ⟨a, rfl⟩ := exists_eq G hc
    -- `a = ∑ kᵢ bᵢ` is a finite combination of elements of `B`
    have ha : a ∈ Submodule.span k B := hB ▸ Submodule.mem_top
    obtain ⟨n, κ, b, rfl⟩ := Submodule.mem_span_set'.1 ha
    change Tk _ ∈ Submodule.span k (Tk '' B)
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b i, (b i).2, rfl⟩)

/-- The remarks of `fld.between.orbit-sum.proof`: `T(c) = |G| c` for `c` in `K`; if `|G|` is not `0`
in `L`, then `c = T(c / |G|)`; and for a group of order `2` in characteristic `2` one has `T(1) = 0`
(the field with four elements is in `FixedFunctions`). -/
theorem remarks {c : L} (hc : c ∈ FixedPoints.subfield G L) :
    T G c = Fintype.card G * c ∧
    ((Fintype.card G : L) ≠ 0 → T G (c * (Fintype.card G : L)⁻¹) = c) ∧
    (Fintype.card G = 2 → (2 : L) = 0 → T G 1 = 0) := by
  have key : ∀ d ∈ FixedPoints.subfield G L, T G d = Fintype.card G * d := by
    intro d hd
    have : ∀ σ : G, (σ : L ≃+* L) d = d := fun σ => (mem_K G d).1 hd σ σ.2
    simp [T, this]
  refine ⟨key c hc, fun h => ?_, fun h h2 => ?_⟩
  · rw [key _ (mul_mem hc (inv_mem (natCast_mem _ _)))]
    field_simp
  · rw [key 1 (one_mem _), h]
    simpa using h2

end Arche.Lessons.Next.N3Between.OrbitSum
