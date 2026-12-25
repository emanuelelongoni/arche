import Arche.Lessons.Next.N12Independence.Shared

/-!
# What learning an event does to the weights
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Independence.Conditioning
open Shared
open scoped ENNReal

variable {Ω : Type} (p : Space Ω)

/-- The conditions of part (a): the event `B` is certain under `Q`, and inside `B` the weights of
`Q` have the proportions of the weights of `p`. -/
def Keeps (B : Set Ω) (Q : Space Ω) : Prop :=
  P Q B = 1 ∧ ∀ ω ∈ B, ∀ ω' ∈ B, Q.w ω * p.w ω' = Q.w ω' * p.w ω

/-- Step 1. The weights of such a `Q` are known. -/
theorem at_most_one {B : Set Ω} (hB : 0 < P p B) {Q : Space Ω} (h : Keeps p B Q) :
    (∀ ω ∈ B, Q.w ω = p.w ω / P p B) ∧ ∀ ω ∉ B, Q.w ω = 0 := by
  classical
  constructor
  · intro ω hω
    -- add the equations over all `ω'` in `B`
    have add : Q.w ω * P p B = P Q B * p.w ω := by
      rw [P, P, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun ω' => ?_
      by_cases h' : ω' ∈ B
      · simpa [h'] using h.2 ω hω ω' h'
      · simp [h']
    rw [h.1, one_mul] at add
    exact (ENNReal.eq_div_iff hB.ne' (P_ne_top p B)).mpr (by rw [mul_comm, add])
  · intro ω hω
    -- outside `B` the weights have the sum `0`
    have rest : P Q Bᶜ = 0 := by
      have := P_compl Q B
      rw [h.1] at this
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (this.trans (add_zero 1).symm)
    have le : Q.w ω ≤ P Q Bᶜ := by
      rw [← P_single Q ω]
      exact P_mono Q (Set.singleton_subset_iff.mpr hω)
    exact le_antisymm (rest ▸ le) zero_le

theorem sum_inside (B A : Set Ω) :
    ∑' ω, A.indicator (fun ω => B.indicator p.w ω / P p B) ω = Shared.cond p A B := by
  classical
  rw [Shared.cond, div_eq_mul_inv, show P p (A ∩ B) = ∑' ω, (A ∩ B).indicator p.w ω from rfl,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ω => ?_
  by_cases a : ω ∈ A <;> by_cases b : ω ∈ B <;> simp [a, b, div_eq_mul_inv]

/-- The weights of the first step. -/
def given (B : Set Ω) (hB : 0 < P p B) : Space Ω where
  w ω := B.indicator p.w ω / P p B
  total := by
    have := sum_inside p B Set.univ
    rw [Set.indicator_univ] at this
    rw [this, Shared.cond, Set.univ_inter]
    exact ENNReal.div_self hB.ne' (P_ne_top p B)

/-- Step 2. These weights do what is wanted, and give the conditional chances. -/
theorem exists_one {B : Set Ω} (hB : 0 < P p B) :
    Keeps p B (given p B hB) ∧ ∀ A, P (given p B hB) A = Shared.cond p A B := by
  have chance (A : Set Ω) : P (given p B hB) A = Shared.cond p A B := sum_inside p B A
  refine ⟨⟨?_, fun ω hω ω' hω' => ?_⟩, chance⟩
  · rw [chance, Shared.cond, Set.inter_self]
    exact ENNReal.div_self hB.ne' (P_ne_top p B)
  · simp only [given, Set.indicator_of_mem hω, Set.indicator_of_mem hω', div_eq_mul_inv]
    ring

theorem part_a {B : Set Ω} (hB : 0 < P p B) :
    ∃ Q : Space Ω, Keeps p B Q ∧ (∀ Q', Keeps p B Q' → Q' = Q) ∧ ∀ A, P Q A = Shared.cond p A B := by
  refine ⟨given p B hB, (exists_one p hB).1, fun Q' h => ?_, (exists_one p hB).2⟩
  have hw : Q'.w = (given p B hB).w := by
    funext ω
    by_cases hω : ω ∈ B
    · rw [(at_most_one p hB h).1 ω hω, (at_most_one p hB (exists_one p hB).1).1 ω hω]
    · rw [(at_most_one p hB h).2 ω hω, (at_most_one p hB (exists_one p hB).1).2 ω hω]
  cases Q'
  cases hg : given p B hB
  rw [hg] at hw
  simp only at hw
  subst hw
  rfl

/-- `P(B) E(X | B)` is the sum of `X ω * p ω` over `B`; also `E(X | B)` converges absolutely. -/
theorem group {B : Set Ω} (hB : 0 < P p B) {X : Ω → ℝ} (hX : HasMean p X) :
    (Summable fun ω => X ω * (Shared.cond p {ω} B).toReal) ∧
    (P p B).toReal * condE p X B = ∑' ω, B.indicator (fun ω => X ω * weight p ω) ω := by
  classical
  have hr : (P p B).toReal ≠ 0 := (ENNReal.toReal_pos hB.ne' (P_ne_top p B)).ne'
  have term (ω : Ω) : X ω * (Shared.cond p {ω} B).toReal =
      (P p B).toReal⁻¹ * B.indicator (fun ω => X ω * weight p ω) ω := by
    have w := (exists_one p hB).2 {ω}
    rw [← w, P_single]
    by_cases hω : ω ∈ B
    · simp only [given, Set.indicator_of_mem hω, ENNReal.toReal_div, weight]
      ring
    · simp [given, hω]
  simp only [condE, term]
  refine ⟨(Summable.indicator hX B).mul_left _, ?_⟩
  rw [tsum_mul_left, mul_inv_cancel_left₀ hr]

/-- Step 3, the sum in groups. -/
theorem part_b {J : Type*} (B : J → Set Ω) (pos : ∀ j, 0 < P p (B j))
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (all : ⋃ j, B j = Set.univ)
    {X : Ω → ℝ} (hX : HasMean p X) :
    HasSum (fun j => (P p (B j)).toReal * condE p X (B j)) (E p X) := by
  -- each outcome lies in exactly one `B j`
  have mem (ω : Ω) : ∃ j, ω ∈ B j := Set.mem_iUnion.mp (all ▸ Set.mem_univ ω)
  choose Z hZ using mem
  have piece (j : J) : {ω | Z ω = j} = B j := by
    ext ω
    refine ⟨fun h => h ▸ hZ ω, fun h => ?_⟩
    by_contra n
    exact Set.disjoint_left.mp (disj _ _ n) (hZ ω) h
  convert E_pieces p Z hX using 2 with j
  rw [piece, (group p (pos j) hX).2]

/-- `prob.independence.conditioning.proof`. -/
theorem conditioning :
    (∀ B : Set Ω, 0 < P p B →
      ∃ Q : Space Ω, Keeps p B Q ∧ (∀ Q', Keeps p B Q' → Q' = Q) ∧ ∀ A, P Q A = Shared.cond p A B) ∧
    ∀ (J : Type) [Countable J] (B : J → Set Ω), (∀ j, 0 < P p (B j)) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) → ⋃ j, B j = Set.univ →
      ∀ X : Ω → ℝ, HasMean p X →
        (∀ j, Summable fun ω => X ω * (Shared.cond p {ω} (B j)).toReal) ∧
        HasSum (fun j => (P p (B j)).toReal * condE p X (B j)) (E p X) :=
  ⟨fun _ hB => part_a p hB, fun _ _ B pos disj all _ hX =>
    ⟨fun j => (group p (pos j) hX).1, part_b p B pos disj all hX⟩⟩

end Arche.Lessons.Next.N12Independence.Conditioning
