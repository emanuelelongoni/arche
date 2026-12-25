import Arche.Drills.Claims.IndexOfIntersection

/-! Certificates for the fixed drills of `dev.grp.cosets.product-formula.without-finiteness`. The index
`[H : H ∩ K]` is `(H ⊓ K).relIndex H`. An index is `0` in Lean when it is infinite. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.WithoutFiniteness

open Arche.Drills.Claims.IndexOfIntersection

/-! ### As many as, and all -/

/-- `dev.grp.cosets.product-formula.without-finiteness/both-seven`: if `[H : H ∩ K]` and `[G : K]` are both
`7`, then `HK = G`, whether `G` is infinite or not. For `h, h'` in `H` the cosets `hK` and `h'K` are
equal exactly when `h` and `h'` lie in one coset of `H ∩ K`; so `7` cosets of `K` have the form `hK`, and
these are all. The same holds with any other finite number. In an infinite `G` the subgroup `K` is
infinite as well, but `H` may be infinite or finite: both occur. -/
theorem both_seven :
    (∀ (G : Type*) [Group G] [Infinite G] (H K : Subgroup G), (H ⊓ K).relIndex H = 7 → K.index = 7 →
      (H : Set G) * (K : Set G) = Set.univ ∧
      {q : G ⧸ K | ∃ h ∈ H, (h : G ⧸ K) = q}.ncard = 7 ∧
      (∀ q : G ⧸ K, ∃ h ∈ H, (h : G ⧸ K) = q) ∧ Infinite K) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (∀ h ∈ H, ∀ h' ∈ H, (h : G ⧸ K) = h' ↔ h⁻¹ * h' ∈ H ⊓ K) ∧
      (K.index ≠ 0 → (H ⊓ K).relIndex H = K.index → (H : Set G) * (K : Set G) = Set.univ)) ∧
    (∃ H K : Subgroup (Multiplicative ℤ × Multiplicative (ZMod 7)),
      (H ⊓ K).relIndex H = 7 ∧ K.index = 7 ∧ Infinite H) ∧
    (∃ H K : Subgroup (Multiplicative ℤ × Multiplicative (ZMod 7)),
      (H ⊓ K).relIndex H = 7 ∧ K.index = 7 ∧ Finite H) := by
  have c7 : Nat.card (Multiplicative (ZMod 7)) = 7 := by simp
  have iK : ((⊤ : Subgroup (Multiplicative ℤ)).prod (⊥ : Subgroup (Multiplicative (ZMod 7)))).index
      = 7 := by
    rw [Subgroup.index_prod, Subgroup.index_top, Subgroup.index_bot, c7]
  refine ⟨fun G _ _ H K hH hK => ?_, fun G _ H K => ⟨fun h hh h' hh' => ?_, fun n e =>
    (bound H K n).2.2.mp e⟩, ⟨⊤, _, ?_, iK, ?_⟩, ⟨(⊥ : Subgroup (Multiplicative ℤ)).prod ⊤, _, ?_, iK,
    ?_⟩⟩
  · have all := (bound H K (by omega)).2.2.mp (hH.trans hK.symm)
    refine ⟨all, by rw [← seen, hH], fun q => ?_, ?_⟩
    · induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨h, hh, k, hk, rfl⟩ := all.symm ▸ Set.mem_univ g
        exact ⟨h, hh, QuotientGroup.eq.mpr (by simpa using hk)⟩
    · by_contra fin
      have : Finite K := not_infinite_iff_finite.mp fin
      have p := K.card_mul_index
      rw [hK, Nat.card_eq_zero_of_infinite (α := G)] at p
      have : 0 < Nat.card K := Nat.card_pos
      omega
  · rw [QuotientGroup.eq]
    exact ⟨fun k => ⟨H.mul_mem (H.inv_mem hh) hh', k⟩, fun k => k.2⟩
  · rw [top_inf_eq, Subgroup.relIndex_top_right, iK]
  · exact Infinite.of_injective
      (fun n : Multiplicative ℤ × Multiplicative (ZMod 7) => ⟨n, Subgroup.mem_top n⟩)
      fun _ _ h => Subtype.ext_iff.mp h
  · have b : (⊥ : Subgroup (Multiplicative ℤ)).prod (⊤ : Subgroup (Multiplicative (ZMod 7))) ⊓
        (⊤ : Subgroup (Multiplicative ℤ)).prod ⊥ = ⊥ := by
      ext ⟨x, y⟩
      simp [Subgroup.mem_prod, Prod.ext_iff]
    rw [b, Subgroup.relIndex_bot_left, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,
      Nat.card_prod]
    simp
  · exact Finite.of_equiv _ (Subgroup.prodEquiv _ _).symm.toEquiv

/-! ### Cells that are filled -/

/-- The filled cells of the table: the pairs `(gH, gK)`. A row is a left coset of `H`, a column a left
coset of `K`. -/
def filled {G : Type*} [Group G] (H K : Subgroup G) : Set ((G ⧸ H) × (G ⧸ K)) :=
  Set.range fun g : G => ((g : G ⧸ H), (g : G ⧸ K))

/-- `g` and `g'` stand in the same cell exactly when they lie in the same left coset of `H ∩ K`. -/
theorem same_cell {G : Type*} [Group G] (H K : Subgroup G) (g g' : G) :
    ((g : G ⧸ H), (g : G ⧸ K)) = ((g' : G ⧸ H), (g' : G ⧸ K)) ↔ g⁻¹ * g' ∈ H ⊓ K := by
  rw [Prod.mk.injEq, QuotientGroup.eq, QuotientGroup.eq, Subgroup.mem_inf]

/-- There are as many filled cells as cosets of `H ∩ K`. -/
theorem card_filled {G : Type*} [Group G] (H K : Subgroup G) :
    (filled H K).ncard = (H ⊓ K).index := by
  let f : G ⧸ (H ⊓ K) → (G ⧸ H) × (G ⧸ K) := fun q =>
    Quotient.liftOn' q (fun g => ((g : G ⧸ H), (g : G ⧸ K))) fun a b h =>
      (same_cell H K a b).mpr (QuotientGroup.leftRel_apply.mp h)
  have inj : Function.Injective f := by
    intro p q h
    induction p using QuotientGroup.induction_on with
    | H a =>
      induction q using QuotientGroup.induction_on with
      | H b => exact QuotientGroup.eq.mpr ((same_cell H K a b).mp h)
  have r : filled H K = f '' Set.univ := by
    ext c
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨(g : G ⧸ (H ⊓ K)), trivial, rfl⟩
    · rintro ⟨q, -, rfl⟩
      induction q using QuotientGroup.induction_on with
      | H g => exact ⟨g, rfl⟩
  rw [r, Set.ncard_image_of_injective _ inj, Set.ncard_univ]
  rfl

/-- In each row `[H : H ∩ K]` cells are filled. -/
theorem card_row {G : Type*} [Group G] (H K : Subgroup G) (r : G ⧸ H) :
    {c : G ⧸ K | (r, c) ∈ filled H K}.ncard = (H ⊓ K).relIndex H := by
  induction r using QuotientGroup.induction_on with
  | H a =>
    have e : {c : G ⧸ K | ((a : G ⧸ H), c) ∈ filled H K} =
        (fun q : G ⧸ K => a • q) '' {q | ∃ h ∈ H, (h : G ⧸ K) = q} := by
      ext c
      constructor
      · rintro ⟨g, hg⟩
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hg
        refine ⟨((a⁻¹ * g : G) : G ⧸ K), ⟨_, QuotientGroup.eq.mp h1.symm, rfl⟩, Eq.trans ?_ h2⟩
        change ((a * (a⁻¹ * g) : G) : G ⧸ K) = (g : G ⧸ K)
        rw [mul_inv_cancel_left]
      · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
        exact ⟨a * h, Prod.ext (QuotientGroup.eq.mpr (by simpa using H.inv_mem hh)) rfl⟩
    rw [e, Set.ncard_image_of_injective _ (MulAction.injective a), seen]

/-- In each column `[K : H ∩ K]` cells are filled. -/
theorem card_column {G : Type*} [Group G] (H K : Subgroup G) (c : G ⧸ K) :
    {r : G ⧸ H | (r, c) ∈ filled H K}.ncard = (H ⊓ K).relIndex K := by
  rw [inf_comm, ← card_row K H c]
  congr 1
  ext r
  constructor <;> rintro ⟨g, hg⟩ <;> obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hg <;>
    exact ⟨g, Prod.ext h2 h1⟩

/-- `dev.grp.cosets.product-formula.without-finiteness/filled-cells`: for `[G : H] = 4`, `[G : K] = 6` and
`[G : H ∩ K] = 12` the table has `24` cells, `12` of them are filled, `3` in every row and `2` in every
column. Two elements stand in one cell exactly when they lie in one left coset of `H ∩ K`. The indices
occur for the multiples of `4` and of `6` in the integers. -/
theorem filled_cells :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 4 → K.index = 6 →
      (H ⊓ K).index = 12 →
      ((filled H K).ncard = 12 ∧
        (∀ r : G ⧸ H, {c : G ⧸ K | (r, c) ∈ filled H K}.ncard = 3) ∧
        (∀ c : G ⧸ K, {r : G ⧸ H | (r, c) ∈ filled H K}.ncard = 2)) ∧
      Nat.card ((G ⧸ H) × (G ⧸ K)) = 24 ∧
      (H ⊓ K).relIndex H = 3 ∧ (H ⊓ K).relIndex K = 2) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (g g' : G),
      ((g : G ⧸ H), (g : G ⧸ K)) = ((g' : G ⧸ H), (g' : G ⧸ K)) ↔ g⁻¹ * g' ∈ H ⊓ K) ∧
    (∃ H K : Subgroup (Multiplicative ℤ), H = AddSubgroup.toSubgroup (AddSubgroup.zmultiples 4) ∧
      K = AddSubgroup.toSubgroup (AddSubgroup.zmultiples 6) ∧
      H.index = 4 ∧ K.index = 6 ∧ (H ⊓ K).index = 12) := by
  refine ⟨fun G _ H K hH hK hI => ?_, fun G _ H K => same_cell H K, _, _, rfl, rfl, ?_, ?_, ?_⟩
  · have t := tower H K
    have t' := tower K H
    rw [inf_comm K H] at t'
    rw [hI, hH] at t
    rw [hI, hK] at t'
    have a : (H ⊓ K).relIndex H = 3 := by omega
    have b : (H ⊓ K).relIndex K = 2 := by omega
    refine ⟨⟨(card_filled H K).trans hI, fun r => (card_row H K r).trans a,
      fun c => (card_column H K c).trans b⟩, ?_, a, b⟩
    rw [Nat.card_prod]
    exact congrArg₂ (· * ·) hH hK
  · exact Int.index_zmultiples 4
  · exact Int.index_zmultiples 6
  · have e : (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples 6).index = 12 := by
      rw [inter]; exact Int.index_zmultiples 12
    exact e

end Arche.Drills.Items.WithoutFiniteness
