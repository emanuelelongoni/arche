import Arche.Lessons.NetworkFlows.GlobalCut

/-! The circle with `n = m + 3` points has `n(n-1)/2` smallest cuts, and the whole theorem on the
number of smallest cuts. -/

namespace Arche.Lessons.NetworkFlows.GlobalCutCircle
open Finset Arche.Lessons.NetworkFlows.Uncrossing Arche.Lessons.NetworkFlows.GlobalCut
open Arche.Lessons.Matchings.Flow (cap)

variable {m : ℕ}

/-- Capacity one for neighbours on the circle, zero for all other pairs. -/
def circle (m : ℕ) (x y : Fin (m + 3)) : ℝ := if y = x + 1 ∨ x = y + 1 then 1 else 0

open Fin.CommRing in
/-- Going round the circle reaches every point. -/
lemma around {K : Fin (m + 3) → Prop} (h : ∀ i, K i → K (i + 1)) {x : Fin (m + 3)} (hx : K x)
    (y : Fin (m + 3)) : K y := by
  have go (k : ℕ) : K (x + (k : Fin (m + 3))) := by
    induction k with
    | zero => simpa using hx
    | succ k ih => simpa [add_assoc] using h _ ih
  simpa using go (y - x).val

/-- The connections `i, i+1` that are divided by `S`. -/
def border (S : Finset (Fin (m + 3))) : Finset (Fin (m + 3)) :=
  univ.filter fun i => ¬ (i ∈ S ↔ i + 1 ∈ S)

/-- Connections where one leaves `S`. -/
def leaves (S : Finset (Fin (m + 3))) : Finset (Fin (m + 3)) :=
  univ.filter fun i => i ∈ S ∧ i + 1 ∉ S

/-- Connections where one enters `S`. -/
def enters (S : Finset (Fin (m + 3))) : Finset (Fin (m + 3)) :=
  univ.filter fun i => i ∉ S ∧ i + 1 ∈ S

lemma border_card (S : Finset (Fin (m + 3))) :
    (border S).card = (leaves S).card + (enters S).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [border, leaves, enters, mem_filter, mem_univ, true_and, mem_union]
    tauto
  · rw [disjoint_left]
    intro i h k
    exact (mem_filter.mp k).2.1 (mem_filter.mp h).2.1

/-- One enters `S` as often as one leaves it. -/
lemma leaves_eq_enters (S : Finset (Fin (m + 3))) : (leaves S).card = (enters S).card := by
  let N := univ.filter fun i : Fin (m + 3) => i + 1 ∈ S
  have shift : N.card = S.card := by
    refine card_bij (fun i _ => i + 1) (fun i hi => (mem_filter.mp hi).2)
      (fun _ _ _ _ e => add_right_cancel e) fun j hj => ⟨j - 1, by simp [N, hj], by simp⟩
  have a : leaves S = S \ N := by ext; simp [leaves, N]
  have b : enters S = N \ S := by ext; simp [enters, N, and_comm]
  have := card_sdiff_add_card_inter S N
  have := card_sdiff_add_card_inter N S
  rw [inter_comm] at this
  rw [a, b]
  omega

/-- The two neighbours of a point are different, as there are at least three points. -/
lemma one_way (x y : Fin (m + 3)) (h : y = x + 1) : x ≠ y + 1 := by
  rintro e
  rw [h, add_assoc] at e
  have : (1 + 1 : Fin (m + 3)) = 0 := by simpa using e.symm
  have := congrArg Fin.val this
  simp [Fin.val_add, Nat.mod_eq_of_lt] at this

/-- `d(S)` is the number of the divided connections. -/
lemma value (S : Finset (Fin (m + 3))) : cap (circle m) S = ((border S).card : ℝ) := by
  have split (x y : Fin (m + 3)) : (if x ∈ S ∧ y ∉ S then circle m x y else 0) =
      (if y = x + 1 then if x ∈ S ∧ x + 1 ∉ S then (1 : ℝ) else 0 else 0) +
        if x = y + 1 then if y ∉ S ∧ y + 1 ∈ S then 1 else 0 else 0 := by
    unfold circle
    by_cases h : y = x + 1
    · have := one_way x y h
      simp only [h, true_or, ite_true]
      rw [h] at this
      simp [this]
    · by_cases k : x = y + 1
      · subst k
        have h' : y ≠ y + 1 + 1 := h
        simp [h', and_comm]
      · simp [h, k]
  rw [cap_count, border_card]
  simp only [split, sum_add_distrib]
  rw [sum_comm (f := fun x y => if x = y + 1 then if y ∉ S ∧ y + 1 ∈ S then (1 : ℝ) else 0 else 0)]
  simp [leaves, enters]

lemma leaves_nonempty {S : Finset (Fin (m + 3))} (hS : S.Nonempty) (hS' : S ≠ univ) :
    (leaves S).Nonempty := by
  by_contra h
  obtain ⟨x, hx⟩ := hS
  refine hS' (eq_univ_iff_forall.mpr (around (fun i hi => ?_) hx))
  by_contra k
  exact h ⟨i, by simp [leaves, hi, k]⟩

/-- The number of the divided connections is even and positive, so at least two. -/
lemma at_least_two {S : Finset (Fin (m + 3))} (hS : S.Nonempty) (hS' : S ≠ univ) :
    2 ≤ (border S).card := by
  have := card_pos.mpr (leaves_nonempty hS hS')
  rw [border_card, ← leaves_eq_enters]
  omega

lemma border_compl (S : Finset (Fin (m + 3))) : border Sᶜ = border S := by
  ext i
  simp [border, not_iff_not]

/-- The divided connections determine the division. -/
lemma border_inj {S T : Finset (Fin (m + 3))} (h : border S = border T) : T = S ∨ T = Sᶜ := by
  have step (i : Fin (m + 3)) : (i ∈ S ↔ i ∈ T) ↔ (i + 1 ∈ S ↔ i + 1 ∈ T) := by
    have := congrArg (i ∈ ·) h
    simp only [border, mem_filter, mem_univ, true_and, eq_iff_iff] at this
    tauto
  by_cases k : (0 ∈ S ↔ 0 ∈ T)
  · left
    ext y
    exact (around (K := fun i => i ∈ S ↔ i ∈ T) (fun i => (step i).mp) k y).symm
  · right
    ext y
    have := around (K := fun i => ¬ (i ∈ S ↔ i ∈ T)) (fun i => mt (step i).mpr) k y
    rw [mem_compl]
    tauto

/-- Take away the connections `i` and `j`: the points after `i` up to `j` are one of the pieces. -/
lemma pieces {i j : Fin (m + 3)} (h : i < j) :
    ∃ S : Finset (Fin (m + 3)), S.Nonempty ∧ S ≠ univ ∧ border S = {i, j} := by
  have hj : j.val < m + 3 := j.2
  refine ⟨univ.filter fun x => i < x ∧ x ≤ j, ⟨j, by simp [h]⟩, fun e => ?_, ?_⟩
  · have := e ▸ mem_univ i
    simp at this
  · ext x
    have next : (x + 1).val = if x.val = m + 2 then 0 else x.val + 1 := by
      rw [Fin.val_add_one]
      simp [Fin.ext_iff, Fin.val_last]
    simp only [border, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.lt_def,
      Fin.le_def, Fin.ext_iff, next] at h ⊢
    split_ifs <;> omega

lemma pieces' {i j : Fin (m + 3)} (h : i ≠ j) :
    ∃ S : Finset (Fin (m + 3)), S.Nonempty ∧ S ≠ univ ∧ border S = {i, j} := by
  rcases lt_or_gt_of_ne h with h | h
  · exact pieces h
  · rw [pair_comm]; exact pieces h

theorem circle_network (m : ℕ) : Network (circle m) where
  nonneg x y := by unfold circle; split_ifs <;> norm_num
  symm x y := by simp only [circle, or_comm]
  connected S hS hS' := by
    rw [value]
    exact_mod_cast (two_pos.trans_le (at_least_two hS hS'))

/-- The smallest cuts are the divisions with two divided connections. -/
lemma smallest_iff (Q : Finset (Finset (Fin (m + 3)))) : SmallestCut (circle m) Q ↔
    ∃ S : Finset (Fin (m + 3)), S.Nonempty ∧ S ≠ univ ∧ Q = {S, Sᶜ} ∧ (border S).card = 2 := by
  constructor
  · rintro ⟨S, hS, hS', rfl, least⟩
    refine ⟨S, hS, hS', rfl, le_antisymm ?_ (at_least_two hS hS')⟩
    obtain ⟨T, hT, hT', e⟩ := pieces' (i := (0 : Fin (m + 3))) (j := 1) (by simp)
    have := least T hT hT'
    rw [value, value, e, card_pair (by simp)] at this
    exact_mod_cast this
  · rintro ⟨S, hS, hS', rfl, two⟩
    refine ⟨S, hS, hS', rfl, fun T hT hT' => ?_⟩
    rw [value, value, two]
    exact_mod_cast at_least_two hT hT'

/-- Step 5. Smallest cuts correspond to the choices of two connections. -/
theorem circle_count (m : ℕ) :
    {Q | SmallestCut (circle m) Q}.ncard = (m + 3) * (m + 3 - 1) / 2 := by
  let b : Finset (Finset (Fin (m + 3))) → Finset (Fin (m + 3)) := fun Q => Q.biUnion border
  have hb (S : Finset (Fin (m + 3))) : b {S, Sᶜ} = border S := by
    simp [b, biUnion_insert, border_compl]
  have inj : Set.InjOn b {Q | SmallestCut (circle m) Q} := by
    intro Q hQ R hR e
    obtain ⟨S, -, -, rfl, -⟩ := (smallest_iff Q).mp hQ
    obtain ⟨T, -, -, rfl, -⟩ := (smallest_iff R).mp hR
    rw [hb, hb] at e
    rcases border_inj e with rfl | rfl
    · rfl
    · rw [compl_compl, pair_comm]
  have image : b '' {Q | SmallestCut (circle m) Q} =
      ((univ : Finset (Fin (m + 3))).powersetCard 2 : Set (Finset (Fin (m + 3)))) := by
    ext e
    simp only [Set.mem_image, mem_coe, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      obtain ⟨S, -, -, rfl, two⟩ := (smallest_iff Q).mp hQ
      rw [hb, two]
    · intro two
      obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp two
      obtain ⟨S, hS, hS', e⟩ := pieces' ne
      exact ⟨{S, Sᶜ}, (smallest_iff _).mpr ⟨S, hS, hS', rfl, by rw [e, card_pair ne]⟩,
        (hb S).trans e⟩
  rw [← inj.ncard_image, image, Set.ncard_coe_finset, card_powersetCard, card_univ,
    Fintype.card_fin, Nat.choose_two_right]

/-- The remark: in `n(n-1)` independent repetitions a given smallest cut is missed with a
probability of at most `e⁻²`. -/
theorem missed {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ} (net : Network c)
    (two : 2 ≤ Fintype.card V) {Q : Finset (Finset V)} (hQ : SmallestCut c Q) :
    (1 - contraction c Q) ^ (Fintype.card V * (Fintype.card V - 1)) ≤ Real.exp (-2) := by
  have one : contraction c Q ≤ 1 := by
    rw [← run_sum net (Fintype.card V - 2) points_part (by rw [points_card]; omega)]
    exact single_le_sum (f := contraction c) (fun Q _ => run_nonneg net.nonneg _ _ _) (mem_univ Q)
  have big : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast two
  have pos : 0 < (Fintype.card V : ℝ) * (Fintype.card V - 1) := by nlinarith
  have low := likely net two hQ
  have step : 1 - contraction c Q ≤
      Real.exp (-(2 / ((Fintype.card V : ℝ) * (Fintype.card V - 1)))) := by
    have := Real.add_one_le_exp (-(2 / ((Fintype.card V : ℝ) * (Fintype.card V - 1))))
    linarith
  refine (pow_le_pow_left₀ (by linarith) step _).trans (le_of_eq ?_)
  rw [← Real.exp_natCast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, mul_neg,
    mul_div_cancel₀ _ pos.ne']

/-- comb.flows.global-cut.proof. Random contraction is a probability distribution on the partitions
of `V` into two classes; then parts (a), (b) and (c). -/
theorem globalCut :
    (∀ (V : Type*) [Fintype V] [DecidableEq V] (c : V → V → ℝ), Network c → 2 ≤ Fintype.card V →
      ((∀ Q, 0 ≤ contraction c Q) ∧ ∑ Q, contraction c Q = 1 ∧
        ∀ Q, contraction c Q ≠ 0 → IsPart Q ∧ Q.card = 2) ∧
      (∀ Q, SmallestCut c Q →
        2 / ((Fintype.card V : ℝ) * (Fintype.card V - 1)) ≤ contraction c Q) ∧
      {Q | SmallestCut c Q}.ncard ≤ Fintype.card V * (Fintype.card V - 1) / 2) ∧
    ∀ m : ℕ, Network (circle m) ∧
      {Q | SmallestCut (circle m) Q}.ncard = (m + 3) * (m + 3 - 1) / 2 := by
  refine ⟨fun V _ _ c net two => ⟨⟨run_nonneg net.nonneg _ _, ?_, fun Q h => ?_⟩,
    fun Q => likely net two, few net two⟩, fun m => ⟨circle_network m, circle_count m⟩⟩
  · exact run_sum net _ points_part (by rw [points_card]; omega)
  · obtain ⟨part, card⟩ := run_support _ points_part h
    rw [points_card] at card
    exact ⟨part, by omega⟩

end Arche.Lessons.NetworkFlows.GlobalCutCircle
