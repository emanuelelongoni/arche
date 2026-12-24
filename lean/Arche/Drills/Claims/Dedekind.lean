import Arche.Drills.Items.Dedekind

/-! Certificates for `library/pages/grp.cosets.dedekind-law.mathematics.yaml`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Claims.Dedekind

open Arche.Drills.Items.Dedekind (law inf_eq add_eq)

/-- The claim `three-lines`: for any three different lines `H`, `K`, `L` through the origin of the
plane, `H + (K ∩ L) = H`, `(H + K) ∩ L = L`, `H + K` is the whole plane, and `H` is not `L`. Such
lines exist. -/
theorem three_lines :
    (∀ H K L : Submodule ℝ (ℝ × ℝ), Module.finrank ℝ H = 1 → Module.finrank ℝ K = 1 →
      Module.finrank ℝ L = 1 → H ≠ K → K ≠ L → H ≠ L →
        K ⊓ L = ⊥ ∧
        (H : Set (ℝ × ℝ)) + ((K : Set (ℝ × ℝ)) ∩ L) = H ∧
        ((H : Set (ℝ × ℝ)) + (K : Set (ℝ × ℝ))) ∩ L = L ∧
        (H : Set (ℝ × ℝ)) + (K : Set (ℝ × ℝ)) = Set.univ ∧ (H : Set (ℝ × ℝ)) ≠ L) ∧
    (∃ H K L : Submodule ℝ (ℝ × ℝ), Module.finrank ℝ H = 1 ∧ Module.finrank ℝ K = 1 ∧
      Module.finrank ℝ L = 1 ∧ H ≠ K ∧ K ≠ L ∧ H ≠ L) :=
  ⟨Arche.Drills.Items.Dedekind.three_lines, Arche.Drills.Items.Dedekind.lines_exist⟩

/-- The claim `twenty-six-four`: `6ℤ ∩ 4ℤ = 12ℤ`, `20ℤ + 12ℤ = 4ℤ`, `20ℤ + 6ℤ = 2ℤ`, and
`2ℤ ∩ 4ℤ = 4ℤ`; besides, `20ℤ ≤ 4ℤ`. -/
theorem twenty_six_four :
    AddSubgroup.zmultiples (6 : ℤ) ⊓ AddSubgroup.zmultiples 4 = AddSubgroup.zmultiples 12 ∧
    (AddSubgroup.zmultiples (20 : ℤ) : Set ℤ) + (AddSubgroup.zmultiples (12 : ℤ) : Set ℤ) =
      AddSubgroup.zmultiples (4 : ℤ) ∧
    (AddSubgroup.zmultiples (20 : ℤ) : Set ℤ) + (AddSubgroup.zmultiples (6 : ℤ) : Set ℤ) =
      AddSubgroup.zmultiples (2 : ℤ) ∧
    AddSubgroup.zmultiples (2 : ℤ) ⊓ AddSubgroup.zmultiples 4 = AddSubgroup.zmultiples 4 ∧
    AddSubgroup.zmultiples (20 : ℤ) ≤ AddSubgroup.zmultiples 4 := by
  refine ⟨inf_eq 6 4 12 (by omega), add_eq 20 12 4 (-1) 2 (by decide) (by decide) (by decide),
    add_eq 20 6 2 1 (-3) (by decide) (by decide) (by decide), inf_eq 2 4 4 (by omega), ?_⟩
  intro x
  simp only [Int.mem_zmultiples_iff]; omega

/-- The claim `any-subsets`: the law holds for a subgroup `L`, any subset `H` of `L` and any subset
`K` of `G`. -/
theorem any_subsets {G : Type*} [Group G] (H K : Set G) (L : Subgroup G) (hHL : H ⊆ L) :
    H * (K ∩ L) = H * K ∩ L :=
  law H K L hHL

/-- The claim `l-must-be-a-subgroup`: with `H = {1}`, `K = {0, 1}`, `L = {1, 2}` in `ℤ` the sides
are `{2}` and `{1, 2}`, which are different, although `H ⊆ L`. -/
theorem l_must_be_a_subgroup :
    ({1} : Set ℤ) + (({0, 1} : Set ℤ) ∩ {1, 2}) = {2} ∧
    (({1} : Set ℤ) + {0, 1}) ∩ {1, 2} = {1, 2} ∧
    ({2} : Set ℤ) ≠ {1, 2} ∧ ({1} : Set ℤ) ⊆ {1, 2} := by
  refine ⟨?_, ?_, ?_, by simp⟩
  · ext x
    simp only [Set.singleton_add, Set.mem_image, Set.mem_inter_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, h, rfl⟩; omega
    · rintro rfl; exact ⟨1, by omega, by norm_num⟩
  · ext x
    simp only [Set.singleton_add, Set.mem_image, Set.mem_inter_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨⟨x - 1, by omega, by ring⟩, h⟩
  · intro h
    have : (1 : ℤ) ∈ ({2} : Set ℤ) := h ▸ Or.inl rfl
    simp at this

/-- The claim `cancel`: if `H ≤ L`, `H ∩ K = L ∩ K` and `HK = LK`, then `H = L`. -/
theorem cancel {G : Type*} [Group G] (H K L : Subgroup G) (hHL : H ≤ L)
    (meet : H ⊓ K = L ⊓ K) (prod : (H : Set G) * (K : Set G) = (L : Set G) * (K : Set G)) :
    H = L := by
  refine le_antisymm hHL fun l hl => ?_
  have h1 : l ∈ (H : Set G) * (K : Set G) ∩ L :=
    ⟨by rw [prod]; exact ⟨l, hl, 1, K.one_mem, mul_one l⟩, hl⟩
  rw [← law (H : Set G) K L hHL] at h1
  obtain ⟨h, hh, k, ⟨hk, hk'⟩, rfl⟩ := h1
  have : k ∈ H ⊓ K := by rw [meet]; exact ⟨hk', hk⟩
  exact H.mul_mem hh this.1

/-- The claim `one-inclusion-always`: `H(K ∩ L) ⊆ HK ∩ HL` for any three subgroups, and `HL = L`
when `H ≤ L`. -/
theorem one_inclusion_always {G : Type*} [Group G] (H K L : Subgroup G) :
    (H : Set G) * ((K : Set G) ∩ L) ⊆ (H : Set G) * (K : Set G) ∩ ((H : Set G) * (L : Set G)) ∧
    (H ≤ L → (H : Set G) * (L : Set G) = L) := by
  refine ⟨Arche.Drills.Items.Dedekind.always_true.1 G H K L, fun hHL => ?_⟩
  ext x
  constructor
  · rintro ⟨h, hh, l, hl, rfl⟩; exact L.mul_mem (hHL hh) hl
  · intro hx; exact ⟨1, H.one_mem, x, hx, one_mul x⟩

/-- The claim `subspaces`: for submodules `U ⊆ W` and `V` of a module over any ring,
`U + (V ∩ W) = (U + V) ∩ W`, for sums of sets and for sums of submodules. The same holds for ideals
of a commutative ring. -/
theorem subspaces :
    (∀ (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (U V W : Submodule R M), U ≤ W →
      (U : Set M) + ((V : Set M) ∩ W) = ((U : Set M) + (V : Set M)) ∩ W ∧
      U ⊔ V ⊓ W = (U ⊔ V) ⊓ W) ∧
    (∀ (R : Type*) [CommRing R] (U V W : Ideal R), U ≤ W →
      (U : Set R) + ((V : Set R) ∩ W) = ((U : Set R) + (V : Set R)) ∩ W ∧
      U + V ⊓ W = (U + V) ⊓ W) := by
  have main : ∀ (R M : Type _) [Ring R] [AddCommGroup M] [Module R M] (U V W : Submodule R M),
      U ≤ W → (U : Set M) + ((V : Set M) ∩ W) = ((U : Set M) + (V : Set M)) ∩ W ∧
      U ⊔ V ⊓ W = (U ⊔ V) ⊓ W := by
    intro R M _ _ _ U V W h
    have s : (U : Set M) + ((V : Set M) ∩ W) = ((U : Set M) + (V : Set M)) ∩ W :=
      law (G := Multiplicative M) (U : Set M) (V : Set M) W.toAddSubgroup.toSubgroup h
    refine ⟨s, SetLike.coe_injective ?_⟩
    rw [Submodule.coe_sup, Submodule.coe_inf, Submodule.coe_inf, Submodule.coe_sup]
    exact s
  refine ⟨main, fun R _ U V W h => ?_⟩
  have s : (U : Set R) + ((V : Set R) ∩ W) = ((U : Set R) + (V : Set R)) ∩ W :=
    law (G := Multiplicative R) (U : Set R) (V : Set R)
      (Submodule.toAddSubgroup W).toSubgroup h
  refine ⟨s, SetLike.coe_injective ?_⟩
  rw [Submodule.add_eq_sup, Submodule.add_eq_sup, Submodule.coe_sup, Submodule.coe_inf,
    Submodule.coe_inf, Submodule.coe_sup]
  exact s

end Arche.Drills.Claims.Dedekind
