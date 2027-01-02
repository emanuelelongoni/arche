import Arche.Lessons.GroupProofs.FreeWords1.JunctionCancellation
import Arche.Lessons.GroupProofs.FreeWords1.PeelConjugator

/-!
# Cyclically reduced words, rotations and cyclic reduction

A letter is a pair `(x, true)`, read `x`, or `(x, false)`, read `x⁻¹`; `bar` is the formal inverse of a
letter and `FreeGroup.invRev` that of a word.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations1.CyclicReduction

open FreeGroup FreeWords1.Shared FreeWords1.JunctionCancellation

variable {X : Type*}

/-- Mathlib's cyclically reduced words are those of the text: reduced words whose last letter is not
the formal inverse of the first. (For the empty word the second condition is empty.) -/
theorem cyclic_def {w : List (X × Bool)} : IsCyclicallyReduced w ↔
    IsReduced w ∧ ∀ y ∈ w.getLast?, ∀ x ∈ w.head?, y ≠ bar x := by
  rw [isCyclicallyReduced_iff]
  simp only [compatible_iff]
  refine and_congr_right fun _ => ⟨fun h y hy x hx e => h y hy x hx ?_,
    fun h y hy x hx e => h y hy x hx ?_⟩ <;> simp [e]

/-- The rotation of `w` by the integer `k`: with `j` the remainder of `k` modulo the length of `w`, the
first `j` letters are moved to the end. -/
def rot (k : ℤ) (w : List (X × Bool)) : List (X × Bool) :=
  w.drop (k % w.length).toNat ++ w.take (k % w.length).toNat

/-- The rotations of `w` are the words `qp` with `w = pq`. -/
theorem rot_iff {w v : List (X × Bool)} : (∃ k, v = rot k w) ↔ ∃ p q, w = p ++ q ∧ v = q ++ p := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, _, (List.take_append_drop _ w).symm, rfl⟩
  · rintro ⟨p, q, rfl, rfl⟩
    rcases eq_or_ne q [] with rfl | hq
    · exact ⟨0, by simp [rot]⟩
    · have := List.length_pos_iff.2 hq
      have e : ((p.length : ℤ) % ((p ++ q).length : ℤ)).toNat = p.length := by
        rw [Int.emod_eq_of_lt (by omega) (by simp; omega)]; simp
      exact ⟨p.length, by rw [rot, e]; simp⟩

/-- Statement 1, the equivalences. -/
theorem tfae {w : List (X × Bool)} (red : IsReduced w) (ne : w ≠ []) :
    List.TFAE [IsCyclicallyReduced w, IsReduced (w ++ w), ∀ k, IsReduced (rot k w)] := by
  tfae_have 1 → 2 := cyclic_iff.1
  tfae_have 2 → 3 := by
    intro h k
    obtain ⟨p, q, e, e'⟩ := rot_iff.1 ⟨k, rfl⟩
    rw [e']
    exact h.infix ⟨p, q, by rw [e]; simp⟩
  tfae_have 3 → 1 := by
    intro h
    refine cyclic_def.2 ⟨red, fun y hy x hx e => ?_⟩
    obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.1 hy
    rcases p with _ | ⟨x', p⟩
    · -- a word of length one
      simp at hx
      subst hx
      simp [bar, Prod.ext_iff] at e
    · -- the rotation that puts the last letter in front
      simp at hx
      subst hx
      obtain ⟨k, hk⟩ := rot_iff.2 ⟨x' :: p, [y], rfl, rfl⟩
      have := h k
      rw [← hk, isReduced_append] at this
      exact this.2.2 y rfl x' rfl (by simp [e])
  tfae_finish

/-- The rotations of a cyclically reduced word are cyclically reduced: the last and the first letter
of `qp` are neighbours in `pq`. -/
theorem rotation_cyclic {w : List (X × Bool)} (h : IsCyclicallyReduced w) (k : ℤ) :
    IsCyclicallyReduced (rot k w) := by
  rcases eq_or_ne w [] with rfl | ne
  · simp [rot]
  have all : IsCyclicallyReduced w ↔ ∀ k, IsReduced (rot k w) := (tfae h.isReduced ne).out 1 3
  have red := all.1 h k
  obtain ⟨p, q, e, e'⟩ := rot_iff.1 ⟨k, rfl⟩
  rw [e'] at red ⊢
  subst e
  rcases eq_or_ne p [] with rfl | hp
  · simpa using h
  rcases eq_or_ne q [] with rfl | hq
  · simpa using h
  refine cyclic_def.2 ⟨red, fun y hy x hx e => ?_⟩
  rw [List.getLast?_append_of_ne_nil _ hp] at hy
  rw [List.head?_append_of_ne_nil _ hq] at hx
  exact (isReduced_append.1 h.isReduced).2.2 y hy x hx (by simp [e])

/-- The formal inverse of a cyclically reduced word is cyclically reduced. -/
theorem inverse_cyclic {w : List (X × Bool)} (h : IsCyclicallyReduced w) :
    IsCyclicallyReduced (invRev w) := by
  refine cyclic_def.2 ⟨isReduced_invRev h.isReduced, fun y hy x hx e => ?_⟩
  have hy' : ∃ y' ∈ w.head?, bar y' = y := by simpa [invRev, bar, List.getLast?_reverse] using hy
  have hx' : ∃ x' ∈ w.getLast?, bar x' = x := by simpa [invRev, bar, List.head?_reverse] using hx
  obtain ⟨y', my, rfl⟩ := hy'
  obtain ⟨x', mx, rfl⟩ := hx'
  exact (cyclic_def.1 h).2 x' mx y' my (by simpa using e.symm)

/-- Statement 2, existence, by induction on the length: strip matching ends. -/
theorem exists_decomposition (n : ℕ) : ∀ w : List (X × Bool), w.length = n → IsReduced w →
    ∃ u c, w = u ++ c ++ invRev u ∧ IsCyclicallyReduced c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn red
    by_cases h : IsCyclicallyReduced w
    · exact ⟨[], w, by simp [invRev], h⟩
    rw [cyclic_def] at h
    push Not at h
    obtain ⟨z, hz, y, hy, rfl⟩ := h red
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hy
    rcases List.eq_nil_or_concat t with rfl | ⟨w', z, rfl⟩
    · simp [bar, Prod.ext_iff] at hz
    · have e : z = bar y := by
        have : (y :: (w' ++ [z])).getLast? = some z := by
          rw [← List.cons_append]; exact List.getLast?_concat
        rw [List.concat_eq_append, this] at hz
        exact Option.some_injective _ hz
      subst e
      rw [List.concat_eq_append] at hn red ⊢
      obtain ⟨u, c, rfl, hc⟩ := ih w'.length (by simp at hn; omega) w' rfl
        (red.infix ⟨[y], [bar y], by simp⟩)
      exact ⟨y :: u, c, by simp [invRev_cons'], hc⟩

/-- Statement 2, uniqueness: a longer conjugating part leaves matching ends on the middle. -/
theorem not_longer {u c u' c' : List (X × Bool)} (hc : IsCyclicallyReduced c)
    (e : u ++ c ++ invRev u = u' ++ c' ++ invRev u') : ¬ u.length < u'.length := by
  intro lt
  have pre : u <+: u' := List.prefix_of_prefix_length_le (l₃ := u ++ c ++ invRev u)
    ⟨c ++ invRev u, by simp⟩ ⟨c' ++ invRev u', by rw [e]; simp⟩ lt.le
  obtain ⟨t, rfl⟩ := pre
  rcases t with _ | ⟨y, s⟩
  · simp at lt
  have e' : c = y :: (s ++ c' ++ invRev s) ++ [bar y] := by
    have h : u ++ c ++ invRev u = u ++ (y :: (s ++ c' ++ invRev s) ++ [bar y]) ++ invRev u := by
      rw [e]; simp [invRev, bar]
    exact List.append_cancel_left (List.append_cancel_right h)
  refine (cyclic_def.1 hc).2 (bar y) ?_ y ?_ rfl
  · rw [e']; exact List.getLast?_concat
  · rw [e']; rfl

theorem decomposition_unique {u c u' c' : List (X × Bool)} (hc : IsCyclicallyReduced c)
    (hc' : IsCyclicallyReduced c') (e : u ++ c ++ invRev u = u' ++ c' ++ invRev u') :
    u = u' ∧ c = c' := by
  have len : u.length = u'.length :=
    le_antisymm (not_lt.1 (not_longer hc' e.symm)) (not_lt.1 (not_longer hc e))
  have hu : u = u' := by
    rw [List.append_assoc, List.append_assoc] at e
    exact (List.append_inj e len).1
  subst hu
  exact ⟨rfl, List.append_cancel_left (List.append_cancel_right e)⟩

/-- Statement 3: the longest block that cancels at the junction of `w` with itself is `u⁻¹`. -/
theorem longest_block {u c : List (X × Bool)} (hc : IsCyclicallyReduced c) (ne : c ≠ []) :
    Longest (u ++ c ++ invRev u) (u ++ c ++ invRev u) (invRev u) := by
  refine ⟨⟨⟨u ++ c, rfl⟩, ⟨c ++ invRev u, by simp⟩⟩, fun d hd => ?_⟩
  by_contra lt
  push Not at lt
  -- a longer block ends with `y u⁻¹`, where `y` is the last letter of `c`
  obtain ⟨t, rfl⟩ := List.suffix_of_suffix_length_le (l₃ := u ++ c ++ invRev u) ⟨u ++ c, rfl⟩ hd.1 lt.le
  rcases List.eq_nil_or_concat t with rfl | ⟨t, y, rfl⟩
  · simp at lt
  rw [List.concat_eq_append] at hd
  have hy : y ∈ c.getLast? := by
    obtain ⟨s, hs⟩ := hd.1
    have h := List.append_cancel_right (as := s ++ (t ++ [y])) (bs := invRev u) (cs := u ++ c)
      (by rw [← hs]; simp)
    rw [← List.getLast?_append_of_ne_nil u ne, ← h, ← List.append_assoc]
    exact List.getLast?_concat
  have hy' : bar y ∈ c.head? := by
    obtain ⟨s, hs⟩ := hd.2
    have h : bar y :: (invRev t ++ s) = c ++ invRev u := by
      refine List.append_cancel_left (as := u) ?_
      rw [← List.append_assoc u c, ← hs, invRev_append, invRev_append, invRev_invRev]
      simp [invRev, bar]
    rw [← List.head?_append_of_ne_nil c ne, ← h]
    rfl
  exact (cyclic_def.1 hc).2 y hy _ hy' (by simp)

theorem steps_length {n : ℕ} {u v : List (X × Bool)} (h : Steps n u v) :
    v.length + 2 * n = u.length := by
  induction h with
  | zero => simp
  | succ s _ ih => have := s.length; omega

/-- grp.free.cyclically-reduced-word.proof-strip-matching-ends.
Let `w` be a reduced word.
(1) If `w` is not empty, then `w` is cyclically reduced iff `ww` is reduced iff every rotation of `w`
is reduced; and then all rotations, the inverse, and the powers `w ^ m` and `(w⁻¹) ^ m` with `m ≥ 1`
are reduced and cyclically reduced.
(2) `w = u c u⁻¹` as words for exactly one pair `(u, c)` with `c` cyclically reduced. If `w` is not
empty, neither is `c`. In the free group `w = u c u⁻¹`, so `w` is conjugate to `c`; and `c` is found by
deleting the first and the last letter as long as they are inverse to each other.
(3) If `w` is not empty, the longest block that cancels at the junction of `w` with itself is `u⁻¹`, the
reduced form of `ww` is `u c c u⁻¹`, and any sequence of deletions of inverse pairs that carries `ww` to
its reduced form has exactly `ℓ(u)` steps (and there is one). -/
theorem cyclic_reduction [DecidableEq X] (w : List (X × Bool)) (red : IsReduced w) :
    (w ≠ [] →
      List.TFAE [IsCyclicallyReduced w, IsReduced (w ++ w), ∀ k, IsReduced (rot k w)] ∧
      (IsCyclicallyReduced w → (∀ k, IsCyclicallyReduced (rot k w)) ∧
        IsCyclicallyReduced (invRev w) ∧
        ∀ m ≥ 1, IsCyclicallyReduced (List.replicate m w).flatten ∧
          IsReduced (List.replicate m w).flatten ∧
          IsCyclicallyReduced (List.replicate m (invRev w)).flatten ∧
          IsReduced (List.replicate m (invRev w)).flatten)) ∧
    (∃! p : List (X × Bool) × List (X × Bool),
      w = p.1 ++ p.2 ++ invRev p.1 ∧ IsCyclicallyReduced p.2) ∧
    ∀ u c, w = u ++ c ++ invRev u → IsCyclicallyReduced c →
      (w ≠ [] → c ≠ []) ∧
      FreeGroup.mk w = FreeGroup.mk u * FreeGroup.mk c * (FreeGroup.mk u)⁻¹ ∧
      IsConj (FreeGroup.mk c) (FreeGroup.mk w) ∧
      c = reduceCyclically w ∧
      (w ≠ [] → Longest w w (invRev u) ∧ reduce (w ++ w) = u ++ c ++ c ++ invRev u ∧
        ∀ n, Steps n (w ++ w) (reduce (w ++ w)) ↔ n = u.length) := by
  refine ⟨fun ne => ⟨tfae red ne, fun h => ⟨rotation_cyclic h, inverse_cyclic h, fun m _ =>
    ⟨h.flatten_replicate m, (h.flatten_replicate m).isReduced,
      (inverse_cyclic h).flatten_replicate m, ((inverse_cyclic h).flatten_replicate m).isReduced⟩⟩⟩,
    ?_, ?_⟩
  · obtain ⟨u, c, e, hc⟩ := exists_decomposition _ w rfl red
    refine ⟨(u, c), ⟨e, hc⟩, ?_⟩
    rintro ⟨u', c'⟩ ⟨e', hc'⟩
    obtain ⟨h₁, h₂⟩ := decomposition_unique hc hc' (e.symm.trans e')
    exact (Prod.ext h₁ h₂).symm
  · intro u c e hc
    have ne' : w ≠ [] → c ≠ [] := by
      rintro ne rfl
      -- `u u⁻¹` is reduced only for the empty `u`
      rcases List.eq_nil_or_concat u with rfl | ⟨t, y, rfl⟩
      · exact ne (by simpa [invRev] using e)
      · rw [e, List.append_nil, isReduced_append] at red
        exact red.2.2 y (by simp) (bar y) (by simp [invRev, bar]) rfl
    have prod : FreeGroup.mk w = FreeGroup.mk u * FreeGroup.mk c * (FreeGroup.mk u)⁻¹ := by
      rw [e, inv_mk, mul_mk, mul_mk]
    refine ⟨ne', prod, isConj_iff.2 ⟨_, prod.symm⟩, ?_, fun ne => ?_⟩
    · have tw : (FreeGroup.mk w).toWord = w := by rw [toWord_mk]; exact red.reduce_eq
      have := FreeWords1.PeelConjugator.cyclicReduction_unique (g := FreeGroup.mk w) hc (tw.trans e)
      rwa [FreeWords1.PeelConjugator.cyclicReduction, tw] at this
    · have L : Longest w w (invRev u) := e ▸ longest_block hc (ne' ne)
      obtain ⟨⟨a, b⟩, ⟨⟨h₁, h₂⟩, st, -, r, -⟩, -⟩ := (reduced_product w w red red).2 _ L
      dsimp only at h₁ h₂ st r
      have ha : a = u ++ c := List.append_cancel_right (h₁.symm.trans e)
      have hb : b = c ++ invRev u := by
        rw [invRev_invRev] at h₂
        refine List.append_cancel_left (h₂.symm.trans (e.trans (List.append_assoc _ _ _)))
      subst ha hb
      have r' : reduce (w ++ w) = u ++ c ++ c ++ invRev u := by rw [r]; simp
      rw [← r, invRev_length] at st
      refine ⟨L, r', fun n => ⟨fun h => ?_, fun h => h ▸ st⟩⟩
      have := steps_length h
      have := steps_length st
      omega

end Arche.Lessons.GroupProofs.FreePresentations1.CyclicReduction
