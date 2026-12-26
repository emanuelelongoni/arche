import Arche.Lessons.GroupSeries.InducedSeries
import Mathlib.Logic.Equiv.Fin.Basic

/-!
Schreier's refinement theorem, with two proofs: by the butterfly grid, and by induction, refining
against one normal subgroup at a time.
-/

namespace Arche.Lessons.GroupSeries.SchreierRefinement

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools

universe u

/-- grp.series.schreier-refinement: the claim of the theorem, for two series of one group. -/
def Claim {G : Type u} [Group G] (S T : Series G) : Prop :=
  (∃ S' T' : Series G, S'.IsSubnormal ∧ T'.IsSubnormal ∧ S'.Refines S ∧ T'.Refines T ∧
    S'.Equivalent T') ∧
  (S.Strict → T.Strict → ∃ S' T' : Series G, S'.IsSubnormal ∧ T'.IsSubnormal ∧ S'.Refines S ∧
    T'.Refines T ∧ S'.Equivalent T' ∧ S'.Strict ∧ T'.Strict)

section Common

variable {G : Type u} [Group G]

/-- Part 2 follows from part 1: delete the repeated terms of both refinements. -/
theorem claim_of_refinements {S T S' T' : Series G} (h1 : S'.IsSubnormal) (h2 : T'.IsSubnormal)
    (h3 : S'.Refines S) (h4 : T'.Refines T) (h5 : S'.Equivalent T') : Claim S T :=
  ⟨⟨S', T', h1, h2, h3, h4, h5⟩, fun hS hT => ⟨reduced S', reduced T', reduced_isSubnormal h1,
    reduced_isSubnormal h2, reduced_refines hS h3, reduced_refines hT h4, reduced_equivalent h5,
    reduced_strict S', reduced_strict T'⟩⟩

/-- Let `M ⊴ A` and `L' ⊴ L ≤ A`. Then `ML' ⊴ ML`. -/
theorem lift_normal {A M L L' : Subgroup G} (hM : (M.subgroupOf A).Normal) (hMA : M ≤ A)
    (hL : L ≤ A) (hL' : L' ≤ L) (hn : (L'.subgroupOf L).Normal) :
    ((M ⊔ L').subgroupOf (M ⊔ L)).Normal := by
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer (sup_le_sup_left hL' M)]
  refine sup_le (le_sup_left.trans Subgroup.le_normalizer) fun g hg => ?_
  have key : ∀ g ∈ L, ∀ x ∈ M ⊔ L', g * x * g⁻¹ ∈ M ⊔ L' := by
    intro g hg x hx
    obtain ⟨y, hy, l, hl, rfl⟩ := (mem_sup_of_normal hM hMA (hL'.trans hL)).1 hx
    have e : g * (y * l) * g⁻¹ = (g * y * g⁻¹) * (g * l * g⁻¹) := by group
    rw [e]
    exact mul_mem (Subgroup.mem_sup_left (normalIn_iff.1 hM g (hL hg) y hy (hMA hy)))
      (Subgroup.mem_sup_right (normalIn_iff.1 hn g hg l hl (hL' hl)))
  refine Subgroup.mem_normalizer_iff.2 fun x => ⟨key g hg x, fun hx => ?_⟩
  simpa [mul_assoc] using key g⁻¹ (inv_mem hg) _ hx

/-- Let `M ⊴ A` and `L' ⊴ L ≤ A`. Then `L / (M ∩ L)L' ≅ ML / ML'`, by the second isomorphism theorem
and Dedekind's law. -/
theorem lift_factor {A M L L' : Subgroup G} (hM : (M.subgroupOf A).Normal) (hMA : M ≤ A)
    (hL : L ≤ A) (hL' : L' ≤ L) (hn : (L'.subgroupOf L).Normal) :
    FactorIso L (M ⊓ L ⊔ L') (M ⊔ L) (M ⊔ L') := by
  have h := factorIso_second (L := L) (lift_normal hM hMA hL hL' hn) (sup_le_sup_left hL' M)
    le_sup_right (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  have e : L ⊓ (M ⊔ L') = M ⊓ L ⊔ L' := by
    refine le_antisymm ?_ (sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left))
      (le_inf hL' le_sup_right))
    rintro x ⟨hx, hx'⟩
    obtain ⟨y, hy, l, hl, rfl⟩ := (mem_sup_of_normal hM hMA (hL'.trans hL)).1 hx'
    exact mul_mem (Subgroup.mem_sup_left ⟨hy, (mul_mem_cancel_right (hL' hl)).1 hx⟩)
      (Subgroup.mem_sup_right hl)
  rwa [e] at h

/-- On the hypothesis of the theorem: a series of a non-trivial group has length at least `1`. -/
theorem one_le_length [Nontrivial G] (S : Series G) : 1 ≤ S.length := by
  by_contra h
  have := tm_of_le S (show S.length ≤ 0 by omega)
  rw [tm_zero] at this
  exact top_ne_bot this

/-- On the hypothesis of the theorem: a series of length `0` and one of positive length have no
equivalent refinements. -/
theorem no_equivalent_refinements {S T : Series G} (hS : S.length = 0) (hT : 1 ≤ T.length) :
    ¬ ∃ S' T' : Series G, S'.Refines S ∧ T'.Refines T ∧ S'.Equivalent T' := by
  rintro ⟨S', T', h, h', e⟩
  obtain ⟨j, h0, hl, _⟩ := refines_iff.1 h
  obtain ⟨j', _, hl', hs, _⟩ := refines_iff.1 h'
  have := length_eq_of_equivalent e
  have h1 : ∀ i ≤ T.length, i ≤ j' i := fun i => by
    induction i with
    | zero => omega
    | succ i ih => intro hi; have := hs i hi; have := ih (by omega); omega
  have := h1 _ le_rfl
  rw [hS, h0] at hl
  omega

end Common

section ProofA

variable {G : Type u} [Group G]

/-- `Hᵢⱼ = Hᵢ₊₁(Hᵢ ∩ Kⱼ)`. -/
def cell (S T : Series G) (i j : ℕ) : Subgroup G := tm S (i + 1) ⊔ tm S i ⊓ tm T j

theorem cell_zero (S T : Series G) (i : ℕ) : cell S T i 0 = tm S i := by
  rw [cell, tm_zero, inf_top_eq, sup_eq_right]; exact tm_antitone S i.le_succ

theorem cell_last (S T : Series G) (i : ℕ) : cell S T i T.length = tm S (i + 1) := by
  rw [cell, tm_length, inf_bot_eq, sup_bot_eq]

theorem cell_antitone (S T : Series G) (i : ℕ) : Antitone (cell S T i) := fun _ _ h =>
  sup_le_sup_left (inf_le_inf_left _ (tm_antitone T h)) _

/-- The term of the grid at position `in + j`, also for `j = n`. -/
theorem cell_position (S T : Series G) (hT : 1 ≤ T.length) (i : ℕ) {j : ℕ} (hj : j ≤ T.length) :
    cell S T ((j + T.length * i) / T.length) ((j + T.length * i) % T.length) = cell S T i j := by
  rcases hj.lt_or_eq with hj | rfl
  · rw [Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hj, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hj]
  · rw [Nat.add_mul_div_left _ _ hT, Nat.div_self hT, Nat.add_mul_mod_self_left, Nat.mod_self,
      cell_zero, cell_last, add_comm]

/-- The refinement `ℋ*` of `S` by `T`, of length `mn`. -/
def grid (S T : Series G) (hT : 1 ≤ T.length) : Series G :=
  mkSeries (S.length * T.length) (fun p => cell S T (p / T.length) (p % T.length))
    (by rw [Nat.zero_div, Nat.zero_mod, cell_zero, tm_zero])
    (by rw [Nat.mul_div_cancel _ hT, Nat.mul_mod_left, cell_zero, tm_length])
    fun p _ => by
      have h := Nat.mod_add_div p T.length
      have hlt := Nat.mod_lt p hT
      have e := cell_position S T hT (p / T.length) (Nat.succ_le_of_lt hlt)
      rw [show (p % T.length).succ + T.length * (p / T.length) = p + 1 by omega] at e
      rw [e]
      exact cell_antitone S T _ (Nat.le_succ _)

theorem tm_grid (S T : Series G) (hT : 1 ≤ T.length) {i j : ℕ} (hi : i < S.length)
    (hj : j ≤ T.length) : tm (grid S T hT) (j + T.length * i) = cell S T i j := by
  refine (tm_mkSeries ?_).trans (cell_position S T hT i hj)
  calc j + T.length * i ≤ T.length + T.length * i := by omega
    _ = (i + 1) * T.length := by ring
    _ ≤ S.length * T.length := Nat.mul_le_mul_right _ hi

/-- One butterfly: the `(i, j)` factor of `ℋ*` is isomorphic to `Xᵢⱼ / Yᵢⱼ`, where
`Xᵢⱼ = Hᵢ ∩ Kⱼ` and `Yᵢⱼ = (Hᵢ₊₁ ∩ Kⱼ)(Hᵢ ∩ Kⱼ₊₁)`. -/
theorem cell_factor {S T : Series G} (hS : S.IsSubnormal) (hT : T.IsSubnormal) {i j : ℕ}
    (hi : i < S.length) (hj : j < T.length) :
    FactorIso (tm S i ⊓ tm T j) (tm S (i + 1) ⊓ tm T j ⊔ tm S i ⊓ tm T (j + 1))
      (cell S T i j) (cell S T i (j + 1)) := by
  have hle := tm_antitone S i.le_succ
  have h := lift_factor (isSubnormal_iff.1 hS i hi) hle (L := tm S i ⊓ tm T j)
    (L' := tm S i ⊓ tm T (j + 1)) inf_le_left
    (inf_le_inf_left _ (tm_antitone T j.le_succ)) (normalIn_iff.2 fun g hg k hk hk' =>
      ⟨(tm S i).mul_mem ((tm S i).mul_mem hg.1 hk.1) ((tm S i).inv_mem hg.1),
        normalIn_iff.1 (isSubnormal_iff.1 hT j hj) g hg.2 k hk.2 hk'.2⟩)
  rwa [← inf_assoc, inf_eq_left.2 hle] at h

/-- The factor of `ℋ*` at `(i, j)` and the factor of `𝒦*` at `(j, i)` are the two wings of one
butterfly. -/
theorem cell_swap {S T : Series G} (hS : S.IsSubnormal) (hT : T.IsSubnormal) {i j : ℕ}
    (hi : i < S.length) (hj : j < T.length) :
    FactorIso (cell S T i j) (cell S T i (j + 1)) (cell T S j i) (cell T S j (i + 1)) := by
  have h := cell_factor hT hS hj hi
  rw [inf_comm (tm T j), inf_comm (tm T j), inf_comm (tm T (j + 1)), sup_comm] at h
  exact factorIso_trans (factorIso_symm (cell_factor hS hT hi hj)) h

theorem grid_isSubnormal {S T : Series G} (hS : S.IsSubnormal) (hT : T.IsSubnormal)
    (h : 1 ≤ T.length) : (grid S T h).IsSubnormal := isSubnormal_iff.2 fun p hp => by
  have e := Nat.mod_add_div p T.length
  have hj := Nat.mod_lt p h
  have hi : p / T.length < S.length := (Nat.div_lt_iff_lt_mul h).2 hp
  have h1 := tm_grid S T h hi hj.le
  have h2 := tm_grid S T h hi (Nat.succ_le_of_lt hj)
  rw [e] at h1
  rw [show (p % T.length).succ + T.length * (p / T.length) = p + 1 by omega] at h2
  rw [h1, h2]
  exact (cell_swap hS hT hi hj).1

theorem grid_refines {S T : Series G} (h : 1 ≤ T.length) : (grid S T h).Refines S := by
  refine refines_iff.2 ⟨fun i => T.length * i, by simp, Nat.mul_comm _ _, fun i _ => ?_,
    fun i hi => ?_⟩
  · dsimp only; rw [Nat.mul_succ]; omega
  · rcases hi.lt_or_eq with hi | rfl
    · have := tm_grid S T h hi (Nat.zero_le _)
      rw [zero_add, cell_zero] at this
      exact this.symm
    · rw [tm_length, tm_of_le _ (show (grid S T h).length ≤ _ from (Nat.mul_comm _ _).le)]

/-- The swap `(i, j) ↦ (j, i)` of the cells is the bijection of the positions. -/
theorem grid_equivalent {S T : Series G} (hS : S.IsSubnormal) (hT : T.IsSubnormal)
    (h : 1 ≤ S.length) (h' : 1 ≤ T.length) : (grid S T h').Equivalent (grid T S h) := by
  refine equivalent_of_param (S := grid S T h') (T := grid T S h)
    (finProdFinEquiv (m := S.length) (n := T.length))
    ((Equiv.prodComm _ _).trans (finProdFinEquiv (m := T.length) (n := S.length))) ?_
  rintro ⟨i, j⟩
  change FactorIso (tm _ (j + T.length * i)) (tm _ (j + T.length * i + 1))
    (tm _ (i + S.length * j)) (tm _ (i + S.length * j + 1))
  rw [add_right_comm, add_right_comm (i : ℕ), tm_grid S T h' i.2 j.2.le, tm_grid S T h' i.2 j.2,
    tm_grid T S h j.2 i.2.le, tm_grid T S h j.2 i.2]
  exact cell_swap hS hT i.2 j.2

/-- grp.series.schreier-refinement.proof-butterfly-grid -/
theorem schreier_by_grid (S T : Series G) (hS : S.IsSubnormal) (hT : T.IsSubnormal)
    (h : 1 ≤ S.length) (h' : 1 ≤ T.length) : Claim S T :=
  claim_of_refinements (grid_isSubnormal hS hT h') (grid_isSubnormal hT hS h) (grid_refines h')
    (grid_refines h) (grid_equivalent hS hT h h')

end ProofA

section ProofB

variable {G : Type u} [Group G]

/-- The positions `t₀ < t₁ < ⋯ < tₘ` of the terms `Hᵢ ∩ N` in a refinement `U` of their series. -/
structure Positions (S : Series G) (N : Subgroup G) (U : Series N) (t : ℕ → ℕ) : Prop where
  zero : t 0 = 0
  last : t S.length = U.length
  lt : ∀ i < S.length, t i < t (i + 1)
  term : ∀ i ≤ S.length, (tm U (t i)).map N.subtype = tm S i ⊓ N

variable {S : Series G} {N : Subgroup G} {U : Series N} {t : ℕ → ℕ}

theorem Positions.mono (ht : Positions S N U t) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.length) :
    t i ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (ht.lt j hj).le

/-- The block `i` in which the position `p` of the refined series lies. -/
def block (S : Series G) (t : ℕ → ℕ) (p : ℕ) : ℕ := Nat.findGreatest (fun i => i + t i ≤ p) S.length

theorem block_eq (ht : Positions S N U t) {i p : ℕ} (hi : i ≤ S.length) (h : i + t i ≤ p)
    (h' : i < S.length → p < i + 1 + t (i + 1)) : block S t p = i := by
  refine Nat.findGreatest_eq_iff.2 ⟨hi, fun _ => h, fun k hk hk' hp => ?_⟩
  have := ht.mono (show i + 1 ≤ k from hk) hk'
  have := h' (by omega)
  omega

/-- The terms of `ℋ⁺`: `Hᵢ` at the position `i + tᵢ`, and `Hᵢ₊₁T'ₖ` at the position `i + 1 + k` for
`tᵢ ≤ k ≤ tᵢ₊₁`. -/
def insertTerm (S : Series G) (N : Subgroup G) (U : Series N) (t : ℕ → ℕ) (p : ℕ) : Subgroup G :=
  if p = block S t p + t (block S t p) then tm S (block S t p) else
    tm S (block S t p + 1) ⊔ (tm U (p - block S t p - 1)).map N.subtype

theorem insertTerm_start (ht : Positions S N U t) {i : ℕ} (hi : i ≤ S.length) :
    insertTerm S N U t (i + t i) = tm S i := by
  have := block_eq ht hi le_rfl fun h => by have := ht.lt i h; omega
  rw [insertTerm, this, ite_eq_left rfl]

theorem insertTerm_mid (ht : Positions S N U t) {i k : ℕ} (hi : i < S.length) (h : t i ≤ k)
    (h' : k ≤ t (i + 1)) :
    insertTerm S N U t (i + 1 + k) = tm S (i + 1) ⊔ (tm U k).map N.subtype := by
  rcases h'.lt_or_eq with h' | rfl
  · have := block_eq (p := i + 1 + k) ht hi.le (by omega) fun _ => by omega
    rw [insertTerm, this, ite_eq_right (by omega), show i + 1 + k - i - 1 = k by omega]
  · rw [insertTerm_start ht hi, ht.term _ hi, sup_inf_self]

/-- Every position before the last is the first of a block or a later one. -/
theorem position_cases (ht : Positions S N U t) {p : ℕ} (hp : p < S.length + U.length) :
    ∃ i < S.length, p = i + t i ∨ ∃ k, t i ≤ k ∧ k < t (i + 1) ∧ p = i + 1 + k := by
  have h0 : block S t p + t (block S t p) ≤ p :=
    Nat.findGreatest_spec (P := fun i => i + t i ≤ p) (Nat.zero_le _) (by simp [ht.zero])
  have hle : block S t p ≤ S.length := Nat.findGreatest_le _
  have hlt : block S t p < S.length := lt_of_le_of_ne hle fun e => by
    rw [e, ht.last] at h0; omega
  have h1 : ¬ block S t p + 1 + t (block S t p + 1) ≤ p :=
    Nat.findGreatest_is_greatest (P := fun i => i + t i ≤ p) (Nat.lt_succ_self _) hlt
  refine ⟨_, hlt, ?_⟩
  rcases h0.eq_or_lt with h | h
  · exact Or.inl h.symm
  · exact Or.inr ⟨p - block S t p - 1, by omega, by omega, by omega⟩

/-- The first step of a block: `Hᵢ / Hᵢ₊₁(Hᵢ ∩ N) ≅ HᵢN / Hᵢ₊₁N`. -/
theorem first_step (hS : S.IsSubnormal) (hN : N.Normal) {i : ℕ} (hi : i < S.length) :
    FactorIso (tm S i) (tm S (i + 1) ⊔ tm S i ⊓ N) (tm S i ⊔ N) (tm S (i + 1) ⊔ N) :=
  factorIso_symm ((InducedSeries.induced_by_isomorphism_theorems S hS).quotient_factor N i hi).2.1

/-- The later steps of a block: `Hᵢ₊₁T'ₖ / Hᵢ₊₁T'ₖ₊₁ ≅ T'ₖ / T'ₖ₊₁`. -/
theorem later_step (ht : Positions S N U t) (hS : S.IsSubnormal) (hU : U.IsSubnormal) {i k : ℕ}
    (hi : i < S.length) (h : t i ≤ k) (h' : k < t (i + 1)) :
    FactorIso (tm S (i + 1) ⊔ (tm U k).map N.subtype) (tm S (i + 1) ⊔ (tm U (k + 1)).map N.subtype)
      (tm U k) (tm U (k + 1)) := by
  have hk : k < U.length := by have := ht.mono (show i + 1 ≤ S.length from hi) le_rfl
                               rw [ht.last] at this; omega
  have hf := factorIso_map_injective N.subtype_injective (isSubnormal_iff.1 hU k hk)
  have hle : (tm U k).map N.subtype ≤ tm S i ⊓ N :=
    ht.term i hi.le ▸ Subgroup.map_mono (tm_antitone U h)
  have hge : tm S (i + 1) ⊓ N ≤ (tm U (k + 1)).map N.subtype :=
    ht.term (i + 1) hi ▸ Subgroup.map_mono (tm_antitone U h')
  have hl := lift_factor (isSubnormal_iff.1 hS i hi) (tm_antitone S i.le_succ)
    (hle.trans inf_le_left) (Subgroup.map_mono (tm_antitone U k.le_succ)) hf.2.1
  rw [sup_eq_right.2 ((inf_le_inf_left _ (hle.trans inf_le_right)).trans hge)] at hl
  exact factorIso_symm (factorIso_trans hf hl)

/-- The refinement `ℋ⁺` of `ℋ`. -/
def insertSeries (ht : Positions S N U t) : Series G :=
  mkSeries (S.length + U.length) (insertTerm S N U t)
    (by have := insertTerm_start ht (Nat.zero_le _); rwa [ht.zero, tm_zero] at this)
    (by have := insertTerm_start ht le_rfl; rwa [ht.last, tm_length] at this)
    fun p hp => by
      obtain ⟨i, hi, rfl | ⟨k, h, h', rfl⟩⟩ := position_cases ht hp
      · rw [add_right_comm, insertTerm_start ht hi.le, insertTerm_mid ht hi le_rfl (ht.lt i hi).le,
          ht.term i hi.le]
        exact sup_le (tm_antitone S i.le_succ) inf_le_left
      · rw [add_assoc, insertTerm_mid ht hi h h'.le, insertTerm_mid ht hi (by omega) h']
        exact sup_le_sup_left (Subgroup.map_mono (tm_antitone U k.le_succ)) _

theorem insertSeries_first (ht : Positions S N U t) (hS : S.IsSubnormal) (hN : N.Normal) {i : ℕ}
    (hi : i < S.length) : FactorIso (tm (insertSeries ht) (i + t i))
      (tm (insertSeries ht) (i + t i + 1)) (tm S i ⊔ N) (tm S (i + 1) ⊔ N) := by
  have hle : t (i + 1) ≤ U.length := ht.last ▸ ht.mono (show i + 1 ≤ S.length from hi) le_rfl
  have hlt := ht.lt i hi
  rw [insertSeries, tm_mkSeries (by omega), tm_mkSeries (by omega), add_right_comm,
    insertTerm_start ht hi.le, insertTerm_mid ht hi le_rfl hlt.le, ht.term i hi.le]
  exact first_step hS hN hi

theorem insertSeries_later (ht : Positions S N U t) (hS : S.IsSubnormal) (hU : U.IsSubnormal)
    {i k : ℕ} (hi : i < S.length) (h : t i ≤ k) (h' : k < t (i + 1)) :
    FactorIso (tm (insertSeries ht) (i + 1 + k)) (tm (insertSeries ht) (i + 1 + k + 1))
      (tm U k) (tm U (k + 1)) := by
  have hle : t (i + 1) ≤ U.length := ht.last ▸ ht.mono (show i + 1 ≤ S.length from hi) le_rfl
  rw [insertSeries, tm_mkSeries (by omega), tm_mkSeries (by omega), add_assoc _ k,
    insertTerm_mid ht hi h h'.le, insertTerm_mid ht hi (by omega) h']
  exact later_step ht hS hU hi h h'

theorem insertSeries_isSubnormal (ht : Positions S N U t) (hS : S.IsSubnormal) (hN : N.Normal)
    (hU : U.IsSubnormal) : (insertSeries ht).IsSubnormal := isSubnormal_iff.2 fun p hp => by
  obtain ⟨i, hi, rfl | ⟨k, h, h', rfl⟩⟩ := position_cases ht hp
  · exact (insertSeries_first ht hS hN hi).1
  · exact (insertSeries_later ht hS hU hi h h').1

theorem insertSeries_refines (ht : Positions S N U t) : (insertSeries ht).Refines S := by
  refine refines_iff.2 ⟨fun i => i + t i, by simp [ht.zero], congrArg (S.length + ·) ht.last,
    fun i hi => ?_, fun i hi => ?_⟩
  · have := ht.lt i hi; dsimp only; omega
  · have : t i ≤ U.length := ht.last ▸ ht.mono hi le_rfl
    dsimp only
    rw [insertSeries, tm_mkSeries (by omega), insertTerm_start ht hi]

/-- The block of the factor `k` of `𝒯'`. -/
theorem exists_block (ht : Positions S N U t) (k : Fin U.length) :
    ∃ i < S.length, t i ≤ k ∧ (k : ℕ) < t (i + 1) := by
  have h : ∃ i, (k : ℕ) < t i := ⟨S.length, by rw [ht.last]; exact k.2⟩
  classical
  have h0 : Nat.find h ≠ 0 := fun e => by have := Nat.find_spec h; rw [e, ht.zero] at this; omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h1 : Nat.find h ≤ S.length := Nat.find_min' h (by rw [ht.last]; exact k.2)
  exact ⟨i, by omega, not_lt.1 (Nat.find_min h (by omega)), by
    have := Nat.find_spec h; rwa [hi] at this⟩

/-- The positions of `ℋ⁺`: one for each `i < m` and one for each factor of `𝒯'`. -/
theorem exists_position_equiv (ht : Positions S N U t) :
    ∃ e : Fin S.length ⊕ Fin U.length ≃ Fin (insertSeries ht).length,
      (∀ i, (e (Sum.inl i) : ℕ) = i + t i) ∧
      ∀ k : Fin U.length, ∃ i < S.length, t i ≤ k ∧ (k : ℕ) < t (i + 1) ∧ (e (Sum.inr k) : ℕ) = i + 1 + k := by
  choose b hb hb1 hb2 using exists_block ht
  have hle : ∀ i < S.length, t (i + 1) ≤ U.length := fun i hi =>
    ht.last ▸ ht.mono (show i + 1 ≤ S.length from hi) le_rfl
  let f : Fin S.length ⊕ Fin U.length → Fin (insertSeries ht).length := Sum.elim
    (fun i => ⟨i + t i, by
      have := hle i i.2; have := ht.lt i i.2; have := i.2
      change _ < S.length + U.length; omega⟩)
    (fun k => ⟨b k + 1 + k, by
      have := hb k; have := k.2; change _ < S.length + U.length; omega⟩)
  have hf : Function.Surjective f := by
    rintro ⟨p, hp⟩
    obtain ⟨i, hi, h | ⟨k, h, h', h''⟩⟩ := position_cases ht hp
    · exact ⟨Sum.inl ⟨i, hi⟩, Fin.ext h.symm⟩
    · have hk : k < U.length := h'.trans_le (hle i hi)
      have e : b ⟨k, hk⟩ = i := by
        have h1 := hb1 ⟨k, hk⟩
        have h2 := hb2 ⟨k, hk⟩
        have h3 := hb ⟨k, hk⟩
        rcases lt_trichotomy (b ⟨k, hk⟩) i with hl | hl | hl
        · have := ht.mono (Nat.succ_le_of_lt hl) hi.le
          simp only [Nat.succ_eq_add_one] at this h2; omega
        · exact hl
        · have := ht.mono (Nat.succ_le_of_lt hl) h3.le
          simp only [Nat.succ_eq_add_one] at this h1; omega
      exact ⟨Sum.inr ⟨k, hk⟩, Fin.ext (by change b ⟨k, hk⟩ + 1 + k = p; rw [e, h''])⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).2
    ⟨hf, by
      change _ = Fintype.card (Fin (S.length + U.length))
      simp⟩
  exact ⟨Equiv.ofBijective f hbij, fun _ => rfl,
    fun k => ⟨b k, hb k, hb1 k, hb2 k, rfl⟩⟩

/-- Part (b): `HᵢN` followed by a refinement of the tail of `𝒦` is a refinement of `𝒦`. -/
theorem splice_refines {T : Series G} [hN : (tm T 1).Normal] {Q : Series (G ⧸ tm T 1)}
    {V : Series (tm T 1)} (hQ : 1 ≤ Q.length) (hT : 1 ≤ T.length) (hV : V.Refines (tail T)) :
    (splice Q V).Refines T := by
  obtain ⟨j, h0, hl, hlt, h⟩ := refines_iff.1 hV
  change j (T.length - 1) = V.length at hl
  change ∀ i < T.length - 1, _ at hlt
  change ∀ i ≤ T.length - 1, _ at h
  refine refines_iff.2 ⟨fun i => if i = 0 then 0 else Q.length + j (i - 1), rfl, ?_, ?_, ?_⟩
  · dsimp only
    rw [ite_eq_right (by omega), hl]; rfl
  · rintro (_ | i) hi
    · simp only [zero_add, one_ne_zero, ↓reduceIte, Nat.sub_self, h0]; omega
    · have := hlt i (by omega)
      simpa using this
  · rintro (_ | i) hi
    · simp
    · have := h i (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [tm_splice_right, ← this, tm_tail, Subgroup.subgroupOf_map_subtype]
      exact (inf_eq_left.2 (tm_antitone T (by omega))).symm

/-- The statement `P(n)` of Proof B, by induction on the length `n` of `𝒦`, for all groups at
once. -/
theorem refine_one_at_a_time (n : ℕ) : ∀ (G : Type u) [Group G] (S T : Series G), S.IsSubnormal →
    T.IsSubnormal → 1 ≤ S.length → T.length = n + 1 → ∃ S' T' : Series G, S'.IsSubnormal ∧
      T'.IsSubnormal ∧ S'.Refines S ∧ T'.Refines T ∧ S'.Equivalent T' := by
  induction n with
  | zero =>
    intro G _ S T hS _ h1 hl
    refine ⟨S, S, hS, hS, refines_refl S, refines_iff.2
      ⟨fun i => if i = 0 then 0 else S.length, rfl, by simp [hl], ?_, ?_⟩, equivalent_refl hS⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      simpa using Nat.lt_of_succ_le h1
    · intro i hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp
      · simp [tm_of_le T (show T.length ≤ 1 by omega)]
  | succ n ih =>
    intro G _ S T hS hT h1 hl
    have hN : (tm T 1).Normal := by
      have := isSubnormal_iff.1 hT 0 (by omega)
      rw [tm_zero] at this
      exact ⟨fun k hk g => normalIn_iff.1 this g trivial k hk trivial⟩
    -- (a) two series of `N`
    obtain ⟨U, V, hU, hV, hUr, hVr, σ, hσ⟩ := ih (tm T 1) (restrict S (tm T 1)) (tail T)
      (restrict_isSubnormal hS _) (tail_isSubnormal hT) h1
      (show T.length - 1 = n + 1 by omega)
    obtain ⟨t, t0, tl, tlt, tt⟩ := refines_iff.1 hUr
    have ht : Positions S (tm T 1) U t := ⟨t0, tl, tlt, fun i hi => by
      rw [← tt i hi, tm_restrict, Subgroup.subgroupOf_map_subtype]⟩
    -- (b) the refinement of `𝒦`, (c) the refinement of `ℋ`
    let Q := image S (QuotientGroup.mk' (tm T 1)) (QuotientGroup.mk'_surjective _)
    have hQ : Q.IsSubnormal := image_isSubnormal hS _
    refine ⟨insertSeries ht, splice Q V, insertSeries_isSubnormal ht hS hN hU,
      splice_isSubnormal hQ hV, insertSeries_refines ht, splice_refines h1 (by omega) hVr, ?_⟩
    -- (d) the matching
    obtain ⟨e, he, he'⟩ := exists_position_equiv ht
    refine equivalent_of_param (T := splice Q V) e
      ((Equiv.sumCongr (Equiv.refl (Fin Q.length)) σ).trans finSumFinEquiv) ?_
    rintro (i | k)
    · rw [he]
      exact factorIso_trans (insertSeries_first ht hS hN i.2) (factorIso_symm
        (factorIso_trans (splice_factor_left hQ V i.2) (image_quotient_factor hS (tm T 1) i.2)))
    · obtain ⟨i, hi, h, h', hk⟩ := he' k
      rw [hk]
      have := hσ k
      simp only [term_succ, term_castSucc] at this
      exact factorIso_trans (insertSeries_later ht hS hU hi h h') (factorIso_trans this
        (factorIso_symm (splice_factor_right Q hV (σ k).2)))

/-- grp.series.schreier-refinement.proof-one-normal-subgroup-at-a-time -/
theorem schreier_one_at_a_time (S T : Series G) (hS : S.IsSubnormal) (hT : T.IsSubnormal)
    (h : 1 ≤ S.length) (h' : 1 ≤ T.length) : Claim S T := by
  obtain ⟨S', T', h1, h2, h3, h4, h5⟩ :=
    refine_one_at_a_time (T.length - 1) G S T hS hT h (by omega)
  exact claim_of_refinements h1 h2 h3 h4 h5

end ProofB

end Arche.Lessons.GroupSeries.SchreierRefinement
