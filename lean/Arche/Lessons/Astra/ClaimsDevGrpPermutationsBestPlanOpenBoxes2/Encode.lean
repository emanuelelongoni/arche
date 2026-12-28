import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared

namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Encode
open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- The smallest slip not revealed before position i. -/
def current (r : Arr n) (i : Fin n) : Fin n :=
  ((Finset.Ici i).image r).min' ⟨r i, Finset.mem_image.mpr ⟨i, by simp, rfl⟩⟩

theorem current_le (r : Arr n) (i j : Fin n) (h : i ≤ j) : current r i ≤ r j :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_Ici.mpr h, rfl⟩)

theorem current_mem (r : Arr n) (i : Fin n) : ∃ j, i ≤ j ∧ r j = current r i := by
  unfold current
  simpa only [Finset.mem_image, Finset.mem_Ici] using
    (Finset.min'_mem ((Finset.Ici i).image r) ⟨r i, Finset.mem_image.mpr ⟨i, by simp, rfl⟩⟩)

def Good (m : ℕ) (r : Arr n) : Prop :=
  ∀ p : Fin n, (Finset.univ.filter (fun i => current r i = p)).card ≤ m

private lemma mono (r : Arr n) : Monotone (current r) := by
  intro i j h
  obtain ⟨k,hk,e⟩ := current_mem r j
  exact e ▸ current_le r i k (h.trans hk)

private lemma prefix_le (r s : Arr n) (i : Fin n) (h : ∀ j < i, r j = s j) :
    current r i ≤ current s i := by
  obtain ⟨j,hj,e⟩ := current_mem s i
  obtain ⟨k,hk⟩ := r.surjective (s j)
  have hik : i ≤ k := by
    by_contra! hki
    exact (not_lt.mpr hj) ((s.injective ((h k hki).symm.trans hk)) ▸ hki)
  exact (current_le r i k hik).trans_eq (hk.trans e)

private lemma eq_of_prefix (r s : Arr n) (i : Fin n) (h : ∀ j < i, r j = s j) :
    current r i = current s i :=
  le_antisymm (prefix_le r s i h) (prefix_le s r i fun j hj => (h j hj).symm)

private def prev (i : Fin n) : Fin n := ⟨i.val-1, by omega⟩

private def cont (r : Arr n) (i : Fin n) : Prop :=
  0 < i.val ∧ current r (prev i) = current r i

/-- The loop strategy opens its player's box at the start of a turn,
and otherwise opens the box named on the previous slip. -/
private def box (r : Arr n) (i : Fin n) :=
  if cont r i then r (prev i) else current r i

private def owner (r : Arr n) (x : Fin n) := current r (r.symm x)

private lemma owner_box (r : Arr n) (i : Fin n) : owner r (box r i) = current r i := by
  unfold owner box
  split
  next h => simpa using h.2
  next =>
    obtain ⟨j,hj,e⟩ := current_mem r i
    have h : r.symm (current r i) = j := by rw [← e, Equiv.symm_apply_apply]
    rw [h]
    exact le_antisymm ((current_le r j j le_rfl).trans_eq e) (mono r hj)

private lemma step_ne (r : Arr n) (i : Fin n) (h : cont r i) :
    r (prev i) ≠ current r i := by
  obtain ⟨j,hj,e⟩ := current_mem r i
  intro he
  have heq := r.injective (he.trans e.symm)
  have hp := h.1
  have hval := congrArg Fin.val heq; simp only [prev] at hval
  omega

private lemma later (r : Arr n) (i j : Fin n) (lt : i < j)
    (e : current r i = current r j) : cont r j := by
  refine ⟨by omega, le_antisymm (mono r (by simp only [Fin.le_def, prev]; omega)) ?_⟩
  rw [← e]
  exact mono r (by simp only [Fin.le_def, prev]; omega)

private lemma distinct (r : Arr n) (i j : Fin n) (lt : i < j) : box r i ≠ box r j := by
  intro h
  have he := congrArg (owner r) h
  rw [owner_box, owner_box] at he
  have hj := later r i j lt he
  unfold box at h
  rw [ite_eq_left hj] at h
  split at h
  next hi =>
    have heq := r.injective h
    have hp := hi.1
    have hval := congrArg Fin.val heq; simp only [prev] at hval
    omega
  next => exact step_ne r j hj (h.symm.trans he)

private def order (r : Arr n) : Arr n :=
  Equiv.ofBijective (box r) (Finite.injective_iff_bijective.mp (by
    intro i j h
    exact le_antisymm (le_of_not_gt fun l => distinct r j i l h.symm)
      (le_of_not_gt fun l => distinct r i j l h)))

def encode (r : Arr n) : Arr n := (order r).symm.trans r

private lemma read_box (r : Arr n) (i : Fin n) : encode r (box r i) = r i := by
  change r ((order r).symm (order r i)) = r i
  simp

theorem inj : Function.Injective (encode (n := n)) := by
  intro r s e
  apply Equiv.ext
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hi := eq_of_prefix r s i ih
    have hb : box r i = box s i := by
      by_cases h : 0 < i.val
      · have hp : prev i < i := by simp only [Fin.lt_def, prev]; omega
        have hj := eq_of_prefix r s (prev i) (fun j hj => ih j (hj.trans hp))
        have hc : cont r i ↔ cont s i := by simp only [cont, hi, hj]
        by_cases hr : cont r i
        · simp [box, hr, hc.mp hr, ih _ hp]
        · simp [box, hr, mt hc.mpr hr, hi]
      · simp [box,cont,h,hi]
    rw [← read_box r i, ← read_box s i, hb, e]

private lemma stable (r : Arr n) (x : Fin n) : owner r (encode r x) = owner r x := by
  obtain ⟨i,hi⟩ := (order r).surjective x
  change box r i = x at hi
  rw [← hi, read_box, owner_box]
  simp [owner]

theorem bound {m : ℕ} {r : Arr n} (h : Good m r) (x : Fin n) :
    (Finset.univ.filter (fun y => (encode r).SameCycle x y)).card ≤ m := by
  refine le_trans (Finset.card_le_card_of_injOn r.symm ?_ (r.symm.injective.injOn)) (h (owner r x))
  intro y hy
  obtain ⟨k,rfl⟩ := (Finset.mem_filter.mp hy).2.exists_nat_pow_eq
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change owner r ((encode r ^ k) x) = owner r x
  clear hy
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, stable, ih]

end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Encode
