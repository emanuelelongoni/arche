import Arche.Lessons.Nilpotent.UpperAndLowerSeries
import Mathlib.Tactic

/-!
# The lower central series against the upper one, and Grün's lemma

`Z_i` is `upperCentralSeries G i`, `gamma G i` is the lower series numbered from `γ_1 = G`,
`rcomm a b = a⁻¹ b⁻¹ a b` and `cj a g = g⁻¹ a g`. Subtraction of natural numbers stops at `0`, and
`Z_0 = 1`, so `upperCentralSeries G (j - i)` is `Z_{j-i}` with the convention `Z_m = 1` for `m ≤ 0`.
-/

namespace Arche.Lessons.Nilpotent.LowerSeriesAgainstUpper

open Subgroup CommutatorSubgroupBasics CommutatorsOfSeriesTerms UpperAndLowerSeries

variable {G : Type*} [Group G]

/-- `[Z_m, G] ≤ Z_{m-1}`, for `m = 0` too. -/
theorem upper_step (m : ℕ) :
    ⁅upperCentralSeries G m, (⊤ : Subgroup G)⁆ ≤ upperCentralSeries G (m - 1) := by
  cases m with
  | zero =>
    rw [upperCentralSeries_zero, le_bot_iff, eq_bot_iff_commute]
    rintro _ rfl g _
    exact Commute.one_left g
  | succ m => exact commutator_upperCentralSeries_top_le G m

/-- The element criterion with the prose's commutator. -/
theorem mem_upper_iff {i : ℕ} {x : G} :
    x ∈ upperCentralSeries G (i + 1) ↔ ∀ g, rcomm x g ∈ upperCentralSeries G i := by
  constructor
  · exact fun hx g => commutator_upperCentralSeries_top_le G i (comm_mem hx (mem_top g))
  · intro h
    rw [← inv_mem_iff, mem_upperCentralSeries_succ_iff]
    intro y
    simpa [comm_eq] using h y⁻¹

/-- `Z_i(G / Z_k) = Z_{i+k} / Z_k`. -/
theorem mem_upper_quotient (k i : ℕ) (x : G) :
    x ∈ upperCentralSeries G (i + k) ↔
      (x : G ⧸ upperCentralSeries G k) ∈ upperCentralSeries (G ⧸ upperCentralSeries G k) i := by
  induction i generalizing x with
  | zero => rw [zero_add, upperCentralSeries_zero, mem_bot, QuotientGroup.eq_one_iff]
  | succ i ih =>
    rw [show i + 1 + k = i + k + 1 by omega, mem_upper_iff, mem_upper_iff]
    constructor
    · intro h y
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      exact (ih _).1 (h y)
    · exact fun h y => (ih _).2 (h y)

/-- Stalling: once two consecutive terms of the upper series agree, it is constant. -/
theorem upper_stalls {k : ℕ} (h : upperCentralSeries G (k + 1) = upperCentralSeries G k) :
    ∀ i, k ≤ i → upperCentralSeries G i = upperCentralSeries G k := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i _ ih =>
    rw [← h]
    ext x
    rw [mem_upper_iff, mem_upper_iff, ih]

/-- The induction on `i`, for all `j` at once. -/
theorem against (i : ℕ) (hi : 1 ≤ i) (j : ℕ) :
    ⁅gamma G i, upperCentralSeries G j⁆ ≤ upperCentralSeries G (j - i) := by
  induction i, hi using Nat.le_induction generalizing j with
  | base => rw [gamma_one, commutator_symm]; exact upper_step j
  | succ i hi ih =>
    rw [gamma_succ hi]
    refine (three_normal_subgroups (gamma G i) ⊤ (upperCentralSeries G j)).trans (sup_le ?_ ?_)
    · -- `[G, Z_j, γ_i] ≤ [Z_{j-1}, γ_i]`
      have h : ⁅(⊤ : Subgroup G), upperCentralSeries G j⁆ ≤ upperCentralSeries G (j - 1) := by
        rw [commutator_symm]; exact upper_step j
      refine (mono h le_rfl).trans ?_
      rw [commutator_symm, show j - (i + 1) = j - 1 - i by omega]
      exact ih (j - 1)
    · -- `[Z_j, γ_i, G] ≤ [Z_{j-i}, G]`
      have h : ⁅upperCentralSeries G j, gamma G i⁆ ≤ upperCentralSeries G (j - i) := by
        rw [commutator_symm]; exact ih j
      refine (mono h le_rfl).trans ?_
      rw [show j - (i + 1) = j - i - 1 by omega]
      exact upper_step (j - i)

/-- Certifies `grp.nilpotent.lower-against-upper.proof-induct-with-three-subgroups`. -/
theorem induct_with_three_subgroups (G : Type*) [Group G] :
    (∀ i j : ℕ, 1 ≤ i →
      (i ≤ j → ⁅gamma G i, upperCentralSeries G j⁆ ≤ upperCentralSeries G (j - i)) ∧
      (j ≤ i → ⁅gamma G i, upperCentralSeries G j⁆ = ⊥)) ∧
    (∀ i : ℕ, 1 ≤ i → ⁅gamma G i, upperCentralSeries G i⁆ = ⊥) ∧
    ∀ x ∈ upperCentralSeries G 2, ∀ c ∈ commutator G, Commute x c := by
  have small (i j : ℕ) (hi : 1 ≤ i) (h : j ≤ i) : ⁅gamma G i, upperCentralSeries G j⁆ = ⊥ := by
    have := against (G := G) i hi j
    rwa [Nat.sub_eq_zero_of_le h, upperCentralSeries_zero, le_bot_iff] at this
  refine ⟨fun i j hi => ⟨fun _ => against i hi j, small i j hi⟩, fun i hi => small i i hi le_rfl,
    fun x hx c hc => ?_⟩
  exact ((eq_bot_iff_commute _ _).1 (small 2 2 (by omega) le_rfl) c hc x hx).symm

universe u

/-- Certifies `grp.nilpotent.lower-centralises-upper.proof-induct-through-the-centre`. -/
theorem induct_through_the_centre (G : Type u) [Group G] :
    (∀ i : ℕ, 1 ≤ i → (∀ a ∈ gamma G i, ∀ z ∈ upperCentralSeries G i, Commute a z) ∧
      ⁅gamma G i, upperCentralSeries G i⁆ = ⊥) ∧
    ∀ i j : ℕ, 1 ≤ i → i ≤ j →
      ⁅gamma G i, upperCentralSeries G j⁆ ≤ upperCentralSeries G (j - i) := by
  refine ⟨fun i hi => ⟨lower_centralises_upper i hi G,
    (eq_bot_iff_commute _ _).2 (lower_centralises_upper i hi G)⟩, fun i j hi hij => ?_⟩
  -- the first part, applied to `G / Z_{j-i}`
  refine commutator_le_iff.2 fun a ha z hz => ?_
  have hz' := (mem_upper_quotient (j - i) i z).1 (by rwa [Nat.add_sub_cancel' hij])
  have ha' : (a : G ⧸ upperCentralSeries G (j - i)) ∈
      gamma (G ⧸ upperCentralSeries G (j - i)) i :=
    map_gamma (upperCentralSeries G (j - i)) i ▸ mem_map_of_mem (QuotientGroup.mk' _) ha
  rw [← QuotientGroup.eq_one_iff]
  exact (map_comm (QuotientGroup.mk' (upperCentralSeries G (j - i))) a z).trans
    ((comm_eq_one_iff _ _).2 (lower_centralises_upper i hi _ _ ha' _ hz'))

/-! ### Grün's lemma -/

/-- What `Z_2 ≤ Z` gives: the three forms of the conclusion. -/
theorem conclusion (h : upperCentralSeries G 2 ≤ center G) :
    upperCentralSeries G 2 = center G ∧ center (G ⧸ center G) = ⊥ ∧
      ∀ i, 1 ≤ i → upperCentralSeries G i = center G := by
  have two : upperCentralSeries G 2 = center G :=
    le_antisymm h (upperCentralSeries_one G ▸ upperCentralSeries_mono G one_le_two)
  refine ⟨two, ?_, fun i hi => ?_⟩
  · refine eq_bot_iff.2 fun y hy => ?_
    rw [← upperCentralSeries_one (G ⧸ center G)] at hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact (QuotientGroup.eq_one_iff x).2 (h (mem_upper_succ.2 hy))
  · rw [← upperCentralSeries_one G]
    exact upper_stalls (two.trans (upperCentralSeries_one G).symm) i hi

/-- For `x ∈ Z_2`, the homomorphism `g ↦ [x, g]` from `G` to the centre. -/
def commHom (x : G) (hx : x ∈ upperCentralSeries G 2) : G →* center G :=
  MonoidHom.mk' (fun g => ⟨rcomm x g, upperCentralSeries_one G ▸ mem_upper_iff.1 hx g⟩)
    fun g h => by
      have hg : rcomm x g ∈ center G := upperCentralSeries_one G ▸ mem_upper_iff.1 hx g
      have fix : cj (rcomm x g) h = rcomm x g := by
        rw [cj, mul_assoc, ← mem_center_iff.1 hg h, inv_mul_cancel_left]
      apply Subtype.ext
      change rcomm x (g * h) = rcomm x g * rcomm x h
      rw [comm_mul_right, fix, mem_center_iff.1 hg]

/-- Certifies `grp.nilpotent.grun-lemma.proof-commutator-map-is-a-homomorphism`. -/
theorem commutator_map_is_a_homomorphism (G : Type*) [Group G] (perfect : commutator G = ⊤) :
    upperCentralSeries G 2 = center G ∧ center (G ⧸ center G) = ⊥ ∧
      ∀ i, 1 ≤ i → upperCentralSeries G i = center G := by
  refine conclusion fun x hx => ?_
  -- the kernel contains `G'`, because the image is abelian
  have ker : commutator G ≤ (commHom x hx).ker := by
    rw [commutator_def, commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Subtype.ext (mem_center_iff.1 (commHom x hx b).2 _)
  refine mem_center_iff.2 fun g => ?_
  have hg : commHom x hx g = 1 := ker (perfect ▸ mem_top g)
  exact ((comm_eq_one_iff x g).1 (congrArg Subtype.val hg)).eq.symm

/-- Certifies `grp.nilpotent.grun-lemma.proof-centralise-the-derived-subgroup`. -/
theorem centralise_the_derived_subgroup (G : Type*) [Group G] (perfect : commutator G = ⊤) :
    upperCentralSeries G 2 = center G ∧ center (G ⧸ center G) = ⊥ ∧
      ∀ i, 1 ≤ i → upperCentralSeries G i = center G := by
  refine conclusion fun x hx => mem_center_iff.2 fun g => ?_
  have hg : g ∈ gamma G 2 := by
    change g ∈ commutator G
    exact perfect ▸ mem_top g
  exact ((induct_through_the_centre G).1 2 one_le_two).1 g hg x hx

end Arche.Lessons.Nilpotent.LowerSeriesAgainstUpper
