import Arche.Lessons.GroupProofs.FreeWords1.Shared
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-! Conjugacy in a free group, by peeling the conjugator one letter at a time. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords1.PeelConjugator

open FreeGroup Shared

variable {X : Type*}

/-- If neither junction of `g c g⁻¹` is an inverse pair, the word is reduced as written. -/
theorem isReduced_conjugate {g c : List (X × Bool)} {y : X × Bool} (hg : IsReduced (g ++ [y]))
    (hc : IsReduced c) (ne : c ≠ []) (h₁ : c.head? ≠ some (bar y)) (h₂ : c.getLast? ≠ some y) :
    IsReduced (g ++ [y] ++ (c ++ invRev (g ++ [y]))) := by
  rw [isReduced_append]
  refine ⟨hg, isReduced_append.mpr ⟨hc, isReduced_invRev hg, ?_⟩, ?_⟩
  · intro ω hω b hb e
    rw [invRev_concat, List.head?_cons, Option.mem_some_iff] at hb
    have : ω = y := by rw [← bar_bar ω, ← e, ← hb, bar_bar]
    exact h₂ (this ▸ hω)
  · intro a ha b hb e
    rw [List.getLast?_concat, Option.mem_some_iff] at ha
    rw [List.head?_append_of_ne_nil _ ne] at hb
    subst ha
    exact h₁ (e ▸ hb)

/-- A word `g c g⁻¹` with `g` not empty is not cyclically reduced. -/
theorem not_cyclic_conjugate {g : List (X × Bool)} (ne : g ≠ []) (c : List (X × Bool)) :
    ¬ IsCyclicallyReduced (g ++ (c ++ invRev g)) := by
  obtain ⟨z, t, rfl⟩ := List.exists_cons_of_ne_nil ne
  intro h
  have e : z :: t ++ (c ++ invRev (z :: t)) = z :: (t ++ c ++ invRev t) ++ [bar z] := by
    simp [invRev_cons']
  rw [e, isCyclicallyReduced_cons_append_iff] at h
  have := h.2 rfl
  simp [bar] at this

/-- The induction on the length of the conjugator. -/
theorem peel (g : List (X × Bool)) : IsReduced g → ∀ c d : List (X × Bool), c ≠ [] →
    IsCyclicallyReduced c → IsCyclicallyReduced d →
    FreeGroup.mk g * FreeGroup.mk c * (FreeGroup.mk g)⁻¹ = FreeGroup.mk d →
    Turns c d (FreeGroup.mk g) := by
  induction g using List.reverseRecOn with
  | nil =>
    intro _ c d _ hc hd h
    have : c = d := eq_of_mk hc.isReduced hd.isReduced (by simpa [← one_eq_mk] using h)
    exact ⟨[], d, 0, rfl, by simpa using this, by simp [← one_eq_mk]⟩
  | append_singleton g' y ih =>
    intro hg c d ne hc hd h
    have hg' : IsReduced g' := (isReduced_append.mp hg).1
    by_cases h₁ : c.head? = some (bar y)
    · -- the last letter of `g` undoes the first letter `α` of `c`
      obtain ⟨c₁, rfl⟩ := List.head?_eq_some_iff.mp h₁
      have rot : IsCyclicallyReduced (c₁ ++ [bar y]) := cyclic_rotate (p := [bar y]) hc
      have eq : FreeGroup.mk g' * FreeGroup.mk (c₁ ++ [bar y]) * (FreeGroup.mk g')⁻¹ =
          FreeGroup.mk d := by
        rw [← h, show bar y :: c₁ = [bar y] ++ c₁ from rfl, ← mul_mk, ← mul_mk, ← mul_mk, mk_bar]
        group
      obtain ⟨p', q', k, e₁, e₂, e₃⟩ := ih hg' _ d (by simp) rot hd eq
      rcases List.eq_nil_or_concat p' with rfl | ⟨p, z, rfl⟩
      · -- `p'` is empty
        have ed : d = c₁ ++ [bar y] := by simpa [e₂] using e₁
        refine ⟨c₁, [bar y], k - 1, ed, rfl, ?_⟩
        have em : FreeGroup.mk d = FreeGroup.mk c₁ * (FreeGroup.mk [y])⁻¹ := by
          rw [ed, ← mul_mk, mk_bar]
        have ec : FreeGroup.mk c₁ = FreeGroup.mk d * FreeGroup.mk [y] := by
          rw [em, inv_mul_cancel_right]
        rw [← mul_mk, e₃, ← one_eq_mk, mul_one, ec, ← mul_assoc, ← zpow_add_one, sub_add_cancel]
      · -- `p' = p α`
        rw [List.concat_eq_append] at e₁ e₂ e₃
        rw [← List.append_assoc] at e₂
        obtain ⟨e₄, e₅⟩ := List.append_inj' e₂ rfl
        obtain rfl : bar y = z := by simpa using e₅
        refine ⟨p, bar y :: q', k, by simpa using e₁, by simp [e₄], ?_⟩
        rw [← mul_mk, e₃, ← mul_mk, mk_bar]
        group
    by_cases h₂ : c.getLast? = some y
    · -- the last letter of `g` repeats the last letter `ω` of `c`
      obtain ⟨c₂, rfl⟩ := List.getLast?_eq_some_iff.mp h₂
      have rot : IsCyclicallyReduced ([y] ++ c₂) := cyclic_rotate hc
      have eq : FreeGroup.mk g' * FreeGroup.mk ([y] ++ c₂) * (FreeGroup.mk g')⁻¹ =
          FreeGroup.mk d := by
        rw [← h, ← mul_mk, ← mul_mk, ← mul_mk]
        group
      obtain ⟨p', q', k, e₁, e₂, e₃⟩ := ih hg' _ d (by simp) rot hd eq
      rcases q' with _ | ⟨z, q⟩
      · -- `q'` is empty
        have ed : d = p' := by simpa using e₁
        have ew : [y] ++ c₂ = p' := by simpa using e₂
        refine ⟨[y], c₂, k + 1, ed.trans ew.symm, rfl, ?_⟩
        rw [← mul_mk, e₃, ← ed, ← zpow_add_one]
      · -- `q' = ω q`
        obtain ⟨rfl, e₄⟩ : y = z ∧ c₂ = q ++ p' := by simpa using e₂
        refine ⟨p' ++ [y], q, k, by simpa using e₁, by simp [e₄], ?_⟩
        rw [← mul_mk, e₃, ← mul_mk, mul_assoc]
    · -- nothing cancels, so `d` is the word `g c g⁻¹`, which is not cyclically reduced
      have red := isReduced_conjugate hg hc.isReduced ne h₁ h₂
      have ed : d = g' ++ [y] ++ (c ++ invRev (g' ++ [y])) := by
        refine eq_of_mk hd.isReduced red ?_
        rw [← h, inv_mk, mul_mk, mul_mk, List.append_assoc]
      exact (not_cyclic_conjugate (by simp) c (ed ▸ hd)).elim

/-- Statement 1, for non-empty cyclically reduced words. -/
theorem conjugators {c d : List (X × Bool)} (ne : c ≠ []) (hc : IsCyclicallyReduced c)
    (hd : IsCyclicallyReduced d) (g : FreeGroup X) :
    g * FreeGroup.mk c * g⁻¹ = FreeGroup.mk d ↔ Turns c d g := by
  classical
  refine ⟨fun h => ?_, Turns.conj⟩
  have := peel g.toWord isReduced_toWord c d ne hc hd (by rwa [mk_toWord])
  rwa [mk_toWord] at this

/-- Cyclically reduced words, empty or not, are conjugate iff they are rotations of one another. -/
theorem isConj_iff_rotated {c d : List (X × Bool)} (hc : IsCyclicallyReduced c)
    (hd : IsCyclicallyReduced d) :
    IsConj (FreeGroup.mk c) (FreeGroup.mk d) ↔ c.IsRotated d := by
  rcases eq_or_ne c [] with rfl | ne
  · rw [← one_eq_mk, isConj_one_right, List.isRotated_nil_iff', one_eq_mk]
    exact ⟨fun h => (eq_of_mk hd.isReduced hc.isReduced h).symm, fun h => by rw [h]⟩
  · exact isConj_iff_isRotated (conjugators ne hc hd)

section Elements

variable [DecidableEq X]

/-- The cyclic reduction of an element: strip matching first and last letters from its reduced
word. `cyclicReduction_unique` says that it is the word `c` of the decomposition `u c u⁻¹`. -/
def cyclicReduction (g : FreeGroup X) : List (X × Bool) := reduceCyclically g.toWord

theorem cyclicReduction_cyclic (g : FreeGroup X) : IsCyclicallyReduced (cyclicReduction g) :=
  reduceCyclically.isCyclicallyReduced isReduced_toWord

/-- The decomposition `g = u c u⁻¹` as words. -/
theorem decomposition (g : FreeGroup X) :
    ∃ u, g.toWord = u ++ cyclicReduction g ++ invRev u :=
  ⟨_, (reduceCyclically.conj_conjugator_reduceCyclically g.toWord).symm⟩

/-- Stripping changes nothing exactly at the cyclically reduced words. -/
theorem reduceCyclically_eq {c : List (X × Bool)} (hc : IsCyclicallyReduced c) :
    reduceCyclically c = c := by
  induction c using List.bidirectionalRec with
  | nil => simp
  | singleton => simp
  | cons_append a l b _ =>
    have h := (isCyclicallyReduced_cons_append_iff (L := l)).mp (by simpa using hc)
    rw [reduceCyclically.cons_append, ite_eq_right]
    · simp
    · rintro ⟨h₁, h₂⟩
      have := h.2 h₁
      rw [this] at h₂
      simp at h₂

/-- The cyclic reduction is the only cyclically reduced `c` with `g = u c u⁻¹` as words. -/
theorem cyclicReduction_unique {g : FreeGroup X} {u c : List (X × Bool)}
    (hc : IsCyclicallyReduced c) (h : g.toWord = u ++ c ++ invRev u) : c = cyclicReduction g := by
  rw [cyclicReduction, h]
  induction u generalizing g with
  | nil => simpa using (reduceCyclically_eq hc).symm
  | cons y u ih =>
    have red : IsReduced (y :: u ++ c ++ invRev (y :: u)) := h ▸ isReduced_toWord
    have e : y :: u ++ c ++ invRev (y :: u) = y :: (u ++ c ++ invRev u ++ [bar y]) := by
      simp [invRev_cons']
    rw [e, reduceCyclically.cons_append, ite_eq_left (by simp [bar])]
    refine ih (g := FreeGroup.mk (u ++ c ++ invRev u)) ?_
    rw [toWord_mk]
    refine (red.infix ⟨[y], [bar y], ?_⟩).reduce_eq
    simp [invRev_cons']

theorem isConj_cyclicReduction (g : FreeGroup X) :
    IsConj (FreeGroup.mk (cyclicReduction g)) g := by
  obtain ⟨u, hu⟩ := decomposition g
  rw [isConj_iff]
  refine ⟨FreeGroup.mk u, ?_⟩
  rw [inv_mk, mul_mk, mul_mk, ← hu, mk_toWord]

/-- Statement 2. -/
theorem isConj_iff_cyclicReduction (g h : FreeGroup X) :
    IsConj g h ↔ (cyclicReduction g).IsRotated (cyclicReduction h) := by
  rw [← isConj_iff_rotated (cyclicReduction_cyclic g) (cyclicReduction_cyclic h)]
  have a := isConj_cyclicReduction g
  have b := isConj_cyclicReduction h
  exact ⟨fun k => (a.trans k).trans b.symm, fun k => (a.symm.trans k).trans b⟩

/-- An element is at least as long as its cyclic reduction, with equality iff it is cyclically
reduced. -/
theorem norm_cyclicReduction (g : FreeGroup X) : (cyclicReduction g).length ≤ g.norm ∧
    ((cyclicReduction g).length = g.norm ↔ IsCyclicallyReduced g.toWord) := by
  obtain ⟨u, hu⟩ := decomposition g
  have len : g.norm = (cyclicReduction g).length + 2 * u.length := by
    rw [FreeGroup.norm, hu]
    simp only [List.length_append, invRev_length]
    ring
  refine ⟨by omega, fun h => ?_, fun h => ?_⟩
  · have : u = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    have e : g.toWord = cyclicReduction g := by simpa using hu
    rw [e]
    exact cyclicReduction_cyclic g
  · rw [cyclicReduction, reduceCyclically_eq h, FreeGroup.norm]

/-- Statement 4, the procedure: reduce both words, strip matching first and last letters, and look
for the second result in the list of the rotations of the first. -/
def conjugate (a b : List (X × Bool)) : Bool :=
  decide (reduceCyclically (reduce b) ∈ (reduceCyclically (reduce a)).cyclicPermutations)

theorem conjugate_iff (a b : List (X × Bool)) :
    conjugate a b = true ↔ IsConj (FreeGroup.mk a) (FreeGroup.mk b) := by
  rw [conjugate, decide_eq_true_iff, List.mem_cyclicPermutations_iff, List.isRotated_comm,
    isConj_iff_cyclicReduction, cyclicReduction, cyclicReduction, toWord_mk, toWord_mk]

/-- The rotations of a non-empty word are the entries of a list with `ℓ` entries. -/
theorem rotations_card {A : Type*} (c : List A) (ne : c ≠ []) :
    {w | c.IsRotated w}.Finite ∧ {w | c.IsRotated w}.ncard ≤ c.length := by
  classical
  have e : {w | c.IsRotated w} = (c.cyclicPermutations.toFinset : Set (List A)) := by
    ext w
    simp [List.mem_cyclicPermutations_iff, List.isRotated_comm]
  rw [e]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  exact (List.toFinset_card_le _).trans (List.length_cyclicPermutations_of_ne_nil c ne).le

/-- `grp.free.conjugacy-in-free-groups.proof-peel-the-conjugator`: conjugacy in the free group.

1. For non-empty cyclically reduced words `c, d` and `g` in `F`, `g c g⁻¹ = d` iff there are words
`p, q` and an integer `k` with `d = pq`, `c = qp` as words and `g = d ^ k p` in `F`; so `c` and `d`
are conjugate iff `c` is a rotation of `d`, and then the lengths agree. The identity is conjugate
only to itself.
2. Two elements are conjugate iff their cyclic reductions are rotations of one another.
3. In the conjugacy class of `g`, an element is of least length iff it is cyclically reduced, such
elements exist, and they are the rotations of any one of them.
4. The computable function `conjugate` decides whether two words are conjugate in `F`; a non-empty
word of length `ℓ` has at most `ℓ` rotations. -/
theorem conjugacy :
    ((∀ c d : List (X × Bool), c ≠ [] → d ≠ [] → IsCyclicallyReduced c → IsCyclicallyReduced d →
        (∀ g : FreeGroup X, g * FreeGroup.mk c * g⁻¹ = FreeGroup.mk d ↔
          ∃ (p q : List (X × Bool)) (k : ℤ), d = p ++ q ∧ c = q ++ p ∧
            g = FreeGroup.mk d ^ k * FreeGroup.mk p) ∧
        (IsConj (FreeGroup.mk c) (FreeGroup.mk d) ↔ c.IsRotated d) ∧
        (IsConj (FreeGroup.mk c) (FreeGroup.mk d) → c.length = d.length)) ∧
      ∀ h : FreeGroup X, IsConj 1 h ↔ h = 1) ∧
    (∀ g h : FreeGroup X, IsConj g h ↔ (cyclicReduction g).IsRotated (cyclicReduction h)) ∧
    (∀ g : FreeGroup X, (∃ h, IsConj g h ∧ IsCyclicallyReduced h.toWord) ∧
      ∀ h, IsConj g h →
        ((∀ h', IsConj g h' → h.norm ≤ h'.norm) ↔ IsCyclicallyReduced h.toWord) ∧
        (IsCyclicallyReduced h.toWord → ∀ w : List (X × Bool), h.toWord.IsRotated w ↔
          ∃ h', IsConj g h' ∧ IsCyclicallyReduced h'.toWord ∧ h'.toWord = w)) ∧
    ((∀ a b : List (X × Bool),
        conjugate a b = true ↔ IsConj (FreeGroup.mk a) (FreeGroup.mk b)) ∧
      ∀ c : List (X × Bool), c ≠ [] →
        {w | c.IsRotated w}.Finite ∧ {w | c.IsRotated w}.ncard ≤ c.length) := by
  refine ⟨⟨fun c d ne _ hc hd => ⟨conjugators ne hc hd, isConj_iff_rotated hc hd, fun h =>
    ((isConj_iff_rotated hc hd).mp h).perm.length_eq⟩, fun h => isConj_one_right⟩,
    isConj_iff_cyclicReduction, fun g => ?_, conjugate_iff, rotations_card⟩
  have least : ∃ h, IsConj g h ∧ IsCyclicallyReduced h.toWord := by
    refine ⟨_, (isConj_cyclicReduction g).symm, ?_⟩
    rw [toWord_mk, (cyclicReduction_cyclic g).isReduced.reduce_eq]
    exact cyclicReduction_cyclic g
  refine ⟨least, fun h hh => ⟨⟨fun min => ?_, fun cyc h' hh' => ?_⟩, fun cyc w => ⟨fun rot => ?_, ?_⟩⟩⟩
  · obtain ⟨h', hh', cyc'⟩ := least
    have e := ((isConj_iff_cyclicReduction h h').mp (hh.symm.trans hh')).perm.length_eq
    have a := norm_cyclicReduction h
    have b := (norm_cyclicReduction h').2.mpr cyc'
    exact a.2.mp (le_antisymm a.1 (by have := min h' hh'; omega))
  · have e := ((isConj_iff_cyclicReduction h h').mp (hh.symm.trans hh')).perm.length_eq
    have a := (norm_cyclicReduction h).2.mpr cyc
    have b := (norm_cyclicReduction h').1
    omega
  · have cw : IsCyclicallyReduced w := by
      obtain ⟨p, q, rfl, e⟩ := isRotated_iff_split.mp rot
      exact cyclic_rotate (e ▸ cyc)
    have tw : (FreeGroup.mk w).toWord = w := by rw [toWord_mk, cw.isReduced.reduce_eq]
    refine ⟨FreeGroup.mk w, hh.trans ?_, by rwa [tw], tw⟩
    have := (isConj_iff_rotated cyc cw).mpr rot
    rwa [mk_toWord] at this
  · rintro ⟨h', hh', cyc', rfl⟩
    refine (isConj_iff_rotated cyc cyc').mp ?_
    rw [mk_toWord, mk_toWord]
    exact hh.symm.trans hh'

end Elements

end Arche.Lessons.GroupProofs.FreeWords1.PeelConjugator
