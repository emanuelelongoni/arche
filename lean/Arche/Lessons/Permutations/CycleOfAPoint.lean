import Mathlib

namespace Arche.Lessons.Permutations.CycleOfAPoint

open Equiv Equiv.Perm Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Source: grp.permutations.cycle-of-a-point-has-uniform-length.proof-choose-the-rest-of-the-cycle.
The completions agreeing with a prescribed permutation on s are obtained by
multiplying it on the right by an arbitrary permutation of the complement. -/
private theorem countExtensions (g : Perm α) (s : Finset α) :
    #{σ : Perm α | ∀ x ∈ s, g x = σ x} = (Fintype.card α - #s).factorial := by
  let e : Perm {x // x ∉ s} → Perm α := fun τ => g * ofSubtype τ
  have inj : Function.Injective e := fun _ _ h => ofSubtype_injective (mul_left_cancel h)
  have he : ({σ : Perm α | ∀ x ∈ s, g x = σ x} : Finset (Perm α)) = univ.image e := by
    ext σ
    rw [mem_filter, mem_image, and_iff_right (mem_univ _)]
    simp only [mem_univ, true_and, e, ← eq_inv_mul_iff_mul_eq]
    change (∀ x ∈ s, g x = σ x) ↔
      g⁻¹ * σ ∈ (ofSubtype : Perm {x // x ∉ s} →* Perm α).range
    rw [mem_range_ofSubtype_iff]
    change _ ↔ ∀ ⦃x⦄, x ∈ (g⁻¹ * σ).supportFinset → x ∉ s
    simp only [mem_supportFinset_iff, mul_apply, Ne, Equiv.Perm.inv_eq_iff_eq]
    exact ⟨fun h x hx hs => hx (h x hs).symm,
      fun h x hs => Classical.byContradiction fun hx => h (Ne.symm hx) hs⟩
  rw [he, card_image_of_injective _ inj, card_univ, Fintype.card_perm,
    Fintype.card_subtype_compl (· ∈ s), Fintype.card_coe]

open Function

/-- Source: grp.permutations.cycle-of-a-point-has-uniform-length.proof-choose-the-rest-of-the-cycle.
Choose the ordered walk, then permute its complement. -/
theorem chooseTheRestOfTheCycle (a : α) {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ Fintype.card α) :
    #{σ : Perm α | minimalPeriod σ a = k} = (Fintype.card α - 1).factorial := by
  classical
  obtain _ | m := k
  · omega
  -- walk: prepend a to the m = k - 1 entries. Index zero is a.
  let W := Fin m ↪ {x : α // x ≠ a}
  let pts (w : W) : Fin (m + 1) ↪ α :=
    ⟨Fin.cons a (fun i => (w i).val), Fin.cons_injective_iff.mpr
      ⟨fun ⟨i, hi⟩ => (w i).property hi, fun _ _ h => w.injective (Subtype.ext h)⟩⟩
  have start (w : W) : pts w 0 = a := rfl
  let follows (σ : Perm α) (w : W) := ∀ i : Fin (m + 1), σ^[i.val] a = pts w i
  let edges (σ : Perm α) (w : W) :=
    ∀ i, σ (pts w i) = pts w (finRotate (m + 1) i)
  have next (i : Fin m) : finRotate (m + 1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  have walk (σ : Perm α) (h : minimalPeriod σ a = m + 1) :
      (∃! w : W, follows σ w) ∧ ∀ w, follows σ w → edges σ w := by
    have distinct (i j : Fin (m + 1)) (he : σ^[i.val] a = σ^[j.val] a) : i = j :=
      Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
        (by rw [h]; exact i.isLt) (by rw [h]; exact j.isLt)).mp he)
    let w : W := ⟨fun i => ⟨σ^[i.succ.val] a, fun he =>
      Fin.succ_ne_zero i (distinct i.succ 0 he)⟩, fun i j he =>
        Fin.succ_injective _ (distinct i.succ j.succ (congrArg Subtype.val he))⟩
    constructor
    · refine ⟨w, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          change σ^[i.succ.val] a = (Fin.cons a (fun j => (w j).val) : Fin (m + 1) → α) i.succ
          rw [Fin.cons_succ]
          rfl
      · intro v hv
        ext i
        simpa [pts, w] using (hv i.succ).symm
    · intro v hv i
      rw [← hv, ← hv, ← iterate_succ_apply' σ]
      cases i using Fin.lastCases with
      | cast i => rw [next]; rfl
      | last =>
        rw [finRotate_last]
        have hr := isPeriodicPt_minimalPeriod σ a
        rw [h] at hr
        exact hr

  -- completions: the prescribed edges force the first return and the walk.
  have completions (w : W) :
      #{σ : Perm α | minimalPeriod σ a = m + 1 ∧ follows σ w} =
        (Fintype.card α - (m + 1)).factorial := by
    have iffEdges (σ : Perm α) :
        (minimalPeriod σ a = m + 1 ∧ follows σ w) ↔ edges σ w := by
      refine ⟨fun ⟨h, hw⟩ => (walk σ h).2 w hw, fun he => ?_⟩
      have hw : follows σ w := by
        intro i
        induction i using Fin.induction with
        | zero => rfl
        | succ i ih =>
          rw [Fin.val_succ, iterate_succ_apply', ← Fin.val_castSucc i, ih, he, next]
      have ret : IsPeriodicPt σ (m + 1) a := by
        change σ^[m + 1] a = a
        rw [iterate_succ_apply', ← Fin.val_last m, hw, he, finRotate_last, start]
      refine ⟨le_antisymm (ret.minimalPeriod_le hk) (le_of_not_gt fun hlt => ?_), hw⟩
      let i : Fin (m + 1) := ⟨minimalPeriod σ a, hlt⟩
      have hz : i = 0 := (pts w).injective
        ((hw i).symm.trans ((isPeriodicPt_minimalPeriod σ a).eq.trans (start w).symm))
      exact (ret.minimalPeriod_pos hk).ne' (congrArg Fin.val hz)
    -- Rotation fixes everything outside S. Thus g * ofSubtype τ restricts
    -- to τ there, and removing g leaves exactly a permutation supported off S.
    let S := univ.map (pts w)
    let g := (finRotate (m + 1)).viaEmbedding (pts w)
    have agree : ({σ : Perm α | minimalPeriod σ a = m + 1 ∧ follows σ w} :
        Finset (Perm α)) =
        ({σ : Perm α | ∀ x ∈ S, g x = σ x} : Finset (Perm α)) := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, iffEdges]
      constructor
      · intro he x hx
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        exact (viaEmbedding_apply _ _ i).trans (he i).symm
      · intro ha i
        exact (ha _ (mem_map.mpr ⟨i, mem_univ _, rfl⟩)).symm.trans (viaEmbedding_apply _ _ i)
    rw [agree, countExtensions]
    simp [S]

  -- count-walks: the descending factorial counts the successive choices.
  have countWalks : Fintype.card W = (Fintype.card α - 1).descFactorial m := by
    unfold W
    rw [Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_subtype_compl (· = a), Fintype.card_subtype_eq]

  -- multiply: each qualifying permutation contributes once, in its unique walk.
  have once (σ : Perm α) :
      (if minimalPeriod σ a = m + 1 then 1 else 0 : ℕ) =
        #{w : W | minimalPeriod σ a = m + 1 ∧ follows σ w} := by
    by_cases h : minimalPeriod σ a = m + 1
    · rw [ite_eq_left h, eq_comm, card_eq_one_iff_existsUnique]
      simpa only [mem_filter, mem_univ, h, true_and] using (walk σ h).1
    · simp [h]
  rw [card_filter]
  simp_rw [once, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter, completions]
  rw [sum_const, card_univ, smul_eq_mul, countWalks, mul_comm,
    show Fintype.card α - (m + 1) = Fintype.card α - 1 - m by omega,
    Nat.factorial_mul_descFactorial (by omega)]

/-- Source: grp.permutations.cycle-of-a-point-has-uniform-length.
The least positive return time counts a fixed point as a cycle of length one. -/
theorem uniformLength (a : α) {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ Fintype.card α) :
    #{σ : Perm α | minimalPeriod σ a = k} = (Fintype.card α - 1).factorial :=
  chooseTheRestOfTheCycle a hk hle

/-- Source: grp.permutations.cycle-of-a-point-has-uniform-length.
For the uniform choice of a permutation, divide the count by the sample size. -/
theorem uniformProbability (a : α) {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ Fintype.card α) :
    (#{σ : Perm α | minimalPeriod σ a = k} : ℚ) / Fintype.card (Perm α) =
      1 / (Fintype.card α : ℚ) := by
  have hn : 0 < Fintype.card α := hk.trans hle
  rw [uniformLength a hk hle, Fintype.card_perm, div_eq_div_iff (by positivity) (by positivity),
    one_mul, mul_comm]
  exact_mod_cast Nat.mul_factorial_pred hn.ne'

end Arche.Lessons.Permutations.CycleOfAPoint
