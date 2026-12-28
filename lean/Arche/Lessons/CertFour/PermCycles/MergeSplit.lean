import Mathlib
import Arche.Lessons.CertFour.PermCycles.Shared

namespace Arche.Lessons.CertFour.PermCycles.MergeSplit

open Equiv Equiv.Perm Shared

section Words

variable {X : Type*} [DecidableEq X]

/-- The successor of `z` in a cycle: the next entry, or the first one when `z` is the last. -/
theorem successor (p q : List X) (z : X) (h : (p ++ z :: q).Nodup) :
    (p ++ z :: q).formPerm z = q.headD (p.headD z) := by
  have hl : p.length < (p ++ z :: q).length := by simp
  have e := List.formPerm_apply_getElem (p ++ z :: q) h p.length hl
  rw [List.getElem_append_right le_rfl] at e
  simp only [Nat.sub_self, List.getElem_cons_zero] at e
  rw [e]
  rcases q with _ | ⟨v, q⟩
  · have m : (p.length + 1) % (p ++ [z]).length = 0 := by simp
    simp only [m]
    rcases p with _ | ⟨u, p⟩ <;> simp
  · have m : (p.length + 1) % (p ++ z :: v :: q).length = p.length + 1 :=
      Nat.mod_eq_of_lt (by simp)
    simp only [m]
    rw [List.getElem_append_right (by omega)]
    simp

theorem first (q : List X) (z : X) (h : (z :: q).Nodup) : (z :: q).formPerm z = q.headD z :=
  successor [] q z h

omit [DecidableEq X] in
theorem headD_mem (q : List X) (d : X) : q.headD d ∈ d :: q := by
  rcases q with _ | ⟨v, q⟩ <;> simp

omit [DecidableEq X] in
theorem headD_append_cons (q r : List X) (b d : X) : (q ++ b :: r).headD d = q.headD b := by
  rcases q with _ | ⟨v, q⟩ <;> simp

/-- `(a x₁ ⋯ x_r b y₁ ⋯ y_s)(a b) = (a y₁ ⋯ y_s)(b x₁ ⋯ x_r)`, one point at a time. -/
theorem cut (a b : X) (xs ys : List X) (h : (a :: (xs ++ b :: ys)).Nodup) :
    (a :: (xs ++ b :: ys)).formPerm * swap a b = (a :: ys).formPerm * (b :: xs).formPerm := by
  have h' := h
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, not_or] at h'
  obtain ⟨⟨axs, ab, ays⟩, nx, ⟨bys, ny⟩, cross⟩ := h'
  have bxs : b ∉ xs := fun k => cross b k b (Or.inl rfl) rfl
  have na : (a :: ys).Nodup := List.nodup_cons.mpr ⟨ays, ny⟩
  have nb : (b :: xs).Nodup := List.nodup_cons.mpr ⟨bxs, nx⟩
  -- entries of `(b x₁ ⋯ x_r)` are fixed by `(a y₁ ⋯ y_s)`
  have off (w : X) (hw : w ∈ b :: xs) : (a :: ys).formPerm w = w := by
    apply List.formPerm_apply_of_notMem
    rcases List.mem_cons.mp hw with rfl | hw
    · simp [Ne.symm ab, bys]
    · simp only [List.mem_cons, not_or]
      exact ⟨fun e => axs (e ▸ hw), fun k => cross w hw w (Or.inr k) rfl⟩
  ext1 z
  rw [Perm.mul_apply, Perm.mul_apply]
  by_cases za : z = a
  · subst za
    rw [swap_apply_left, List.formPerm_apply_of_notMem (l := b :: xs) (by simp [ab, axs])]
    exact (successor (z :: xs) ys b h).trans (first ys z na).symm
  by_cases zb : z = b
  · subst zb
    rw [swap_apply_right, first xs z nb, off _ (headD_mem xs z),
      first (xs ++ z :: ys) a h, headD_append_cons]
  rw [swap_apply_of_ne_of_ne za zb]
  by_cases zx : z ∈ xs
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem zx
    have e1 : (a :: (p ++ z :: q ++ b :: ys)) = (a :: p) ++ z :: (q ++ b :: ys) := by simp
    have r : (b :: (p ++ z :: q)).formPerm z = q.headD b := successor (b :: p) q z nb
    have m : q.headD b ∈ b :: (p ++ z :: q) := by
      rcases List.mem_cons.mp (headD_mem q b) with k | k
      · rw [k]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ k))
    rw [r, off _ m, e1, successor (a :: p) _ z (e1 ▸ h), headD_append_cons]
  by_cases zy : z ∈ ys
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem zy
    have e1 : (a :: (xs ++ b :: (p ++ z :: q))) = (a :: (xs ++ b :: p)) ++ z :: q := by simp
    rw [List.formPerm_apply_of_notMem (l := b :: xs) (by simp [zb, zx]), e1,
      successor _ q z (e1 ▸ h)]
    exact (successor (a :: p) q z na).symm
  · rw [List.formPerm_apply_of_notMem (l := b :: xs) (by simp [zb, zx]),
      List.formPerm_apply_of_notMem (by simp [za, zb, zx, zy]),
      List.formPerm_apply_of_notMem (by simp [za, zy])]

/-- `(a x₁ ⋯ x_r)(b y₁ ⋯ y_s)(a b) = (a y₁ ⋯ y_s b x₁ ⋯ x_r)`, one point at a time. -/
theorem join (a b : X) (xs ys : List X) (h : (a :: (xs ++ b :: ys)).Nodup) :
    (a :: xs).formPerm * (b :: ys).formPerm * swap a b = (a :: (ys ++ b :: xs)).formPerm := by
  have h' := h
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, not_or] at h'
  obtain ⟨⟨axs, ab, ays⟩, nx, ⟨bys, ny⟩, cross⟩ := h'
  have bxs : b ∉ xs := fun k => cross b k b (Or.inl rfl) rfl
  have na : (a :: xs).Nodup := List.nodup_cons.mpr ⟨axs, nx⟩
  have nb : (b :: ys).Nodup := List.nodup_cons.mpr ⟨bys, ny⟩
  have nr : (a :: (ys ++ b :: xs)).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, not_or]
    refine ⟨⟨ays, ab, axs⟩, ny, ⟨bxs, nx⟩, ?_⟩
    rintro u hu v (rfl | hv) rfl
    · exact bys hu
    · exact cross u hv u (Or.inr hu) rfl
  have off (w : X) (hw : w ∈ b :: ys) : (a :: xs).formPerm w = w := by
    apply List.formPerm_apply_of_notMem
    rcases List.mem_cons.mp hw with rfl | hw
    · simp [Ne.symm ab, bxs]
    · simp only [List.mem_cons, not_or]
      exact ⟨fun e => ays (e ▸ hw), fun k => cross w k w (Or.inr hw) rfl⟩
  ext1 z
  rw [Perm.mul_apply, Perm.mul_apply]
  by_cases za : z = a
  · subst za
    rw [swap_apply_left, first ys b nb, off _ (headD_mem ys b),
      first (ys ++ b :: xs) z nr, headD_append_cons]
  by_cases zb : z = b
  · subst zb
    rw [swap_apply_right, List.formPerm_apply_of_notMem (l := z :: ys) (by simp [ab, ays]),
      first xs a na]
    exact (successor (a :: ys) xs z nr).symm
  rw [swap_apply_of_ne_of_ne za zb]
  by_cases zx : z ∈ xs
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem zx
    have zy : z ∉ ys := fun k => cross z zx z (Or.inr k) rfl
    have e1 : (a :: (ys ++ b :: (p ++ z :: q))) = (a :: (ys ++ b :: p)) ++ z :: q := by simp
    rw [List.formPerm_apply_of_notMem (l := b :: ys) (by simp [zb, zy]), e1,
      successor _ q z (e1 ▸ nr)]
    exact successor (a :: p) q z na
  by_cases zy : z ∈ ys
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem zy
    have e1 : (a :: (p ++ z :: q ++ b :: xs)) = (a :: p) ++ z :: (q ++ b :: xs) := by simp
    have r : (b :: (p ++ z :: q)).formPerm z = q.headD b := successor (b :: p) q z nb
    have m : q.headD b ∈ b :: (p ++ z :: q) := by
      rcases List.mem_cons.mp (headD_mem q b) with k | k
      · rw [k]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ k))
    rw [r, off _ m, e1, successor (a :: p) _ z (e1 ▸ nr), headD_append_cons]
  · rw [List.formPerm_apply_of_notMem (l := b :: ys) (by simp [zb, zy]),
      List.formPerm_apply_of_notMem (by simp [za, zx]),
      List.formPerm_apply_of_notMem (by simp [za, zb, zx, zy])]

/-- Cycles written with disjoint lists are disjoint. -/
theorem disjoint_words {l m : List X} (h : ∀ z ∈ l, z ∉ m) :
    l.formPerm.Disjoint m.formPerm := fun z => by
  by_cases hz : z ∈ l
  · exact Or.inr (List.formPerm_apply_of_notMem (h z hz))
  · exact Or.inl (List.formPerm_apply_of_notMem hz)

theorem disjoint_word {l : List X} {μ : Perm X} (h : ∀ z ∈ l, μ z = z) :
    l.formPerm.Disjoint μ := fun z => by
  by_cases hz : z ∈ l
  · exact Or.inr (h z hz)
  · exact Or.inl (List.formPerm_apply_of_notMem hz)

theorem swap_commutes {a b : X} {μ : Perm X} (ha : μ a = a) (hb : μ b = b) :
    μ * swap a b = swap a b * μ := by
  have e := Equiv.swap_apply_apply μ a b
  rw [ha, hb] at e
  rw [eq_mul_inv_iff_mul_eq] at e
  exact e.symm

end Words

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Right multiplication when `a` and `b` lie in one cycle. -/
theorem right_same (σ : Perm X) {a b : X} (ab : a ≠ b) (h : σ.SameCycle a b) :
    numCycles (σ * swap a b) = numCycles σ + 1 := by
  obtain ⟨t, nd, word, mem⟩ := exists_word σ a
  obtain ⟨μ, split, _, fixes, _⟩ := split_cycle σ a
  have bt : b ∈ t := (List.mem_cons.mp ((mem b).mpr h)).resolve_left (Ne.symm ab)
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem bt
  have fix (z : X) (hz : z ∈ a :: (xs ++ b :: ys)) : μ z = z := fixes z ((mem z).mp hz)
  have nd' := nd
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, not_or] at nd'
  obtain ⟨⟨axs, _, ays⟩, nx, ⟨bys, ny⟩, cross⟩ := nd'
  have bxs : b ∉ xs := fun k => cross b k b (Or.inl rfl) rfl
  have product : σ * swap a b = (a :: ys).formPerm * (b :: xs).formPerm * μ := by
    rw [split, ← word, mul_assoc, swap_commutes (fix a (by simp)) (fix b (by simp)), ← mul_assoc,
      cut a b xs ys nd]
  have w1 : weight σ = (xs.length + ys.length + 1) + weight μ := by
    conv_lhs => rw [split, ← word]
    rw [weight_mul (disjoint_word fix), weight_formPerm nd]
    simp only [List.length_cons, List.length_append]
    omega
  have w2 : weight (σ * swap a b) = ys.length + xs.length + weight μ := by
    have d1 : (a :: ys).formPerm.Disjoint (b :: xs).formPerm := by
      apply disjoint_words
      intro z hz
      simp only [List.mem_cons, not_or]
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨ab, axs⟩
      · exact ⟨fun e => bys (e ▸ hz), fun k => cross z k z (Or.inr hz) rfl⟩
    have d2 : ((a :: ys).formPerm * (b :: xs).formPerm).Disjoint μ :=
      (disjoint_word fun z hz => fix z (by
        rcases List.mem_cons.mp hz with rfl | hz
        · simp
        · simp [hz])).mul_left
      (disjoint_word fun z hz => fix z (by
        rcases List.mem_cons.mp hz with rfl | hz
        · simp
        · simp [hz]))
    rw [product, weight_mul d2, weight_mul d1, weight_formPerm (List.nodup_cons.mpr ⟨ays, ny⟩),
      weight_formPerm (List.nodup_cons.mpr ⟨bxs, nx⟩)]
    simp
  have t1 := numCycles_add_weight σ
  have t2 := numCycles_add_weight (σ * swap a b)
  omega

/-- Right multiplication when `a` and `b` lie in different cycles. -/
theorem right_different (σ : Perm X) {a b : X} (h : ¬ σ.SameCycle a b) :
    numCycles (σ * swap a b) + 1 = numCycles σ := by
  obtain ⟨xs, ndx, wordx, memx⟩ := exists_word σ a
  obtain ⟨μ₁, split₁, _, fix₁, _⟩ := split_cycle σ a
  obtain ⟨ys, ndy, wordy, memy⟩ := exists_word μ₁ b
  obtain ⟨μ, split₂, _, fix₂, agree₂⟩ := split_cycle μ₁ b
  -- the two cycles have no common point
  have apart (z : X) (hx : z ∈ a :: xs) : z ∉ b :: ys := fun hy => by
    have s := (memx z).mp hx
    exact h (((memy z).mp hy).eq_of_right (fix₁ z s) ▸ s)
  have fx (z : X) (hz : z ∈ a :: xs) : μ z = z := by
    rw [agree₂ z fun k => apart z hz ((memy z).mpr k), fix₁ z ((memx z).mp hz)]
  have fy (z : X) (hz : z ∈ b :: ys) : μ z = z := fix₂ z ((memy z).mp hz)
  have nd : (a :: (xs ++ b :: ys)).Nodup := by
    rw [← List.cons_append]
    exact List.nodup_append.mpr ⟨ndx, ndy, fun u hu v hv e => apart u hu (e ▸ hv)⟩
  have whole : σ = (a :: xs).formPerm * (b :: ys).formPerm * μ := by
    rw [wordx, wordy, mul_assoc, ← split₂, ← split₁]
  have product : σ * swap a b = (a :: (ys ++ b :: xs)).formPerm * μ := by
    rw [whole, mul_assoc, swap_commutes (fx a (by simp)) (fy b (by simp)), ← mul_assoc,
      join a b xs ys nd]
  have nr : (a :: (ys ++ b :: xs)).Nodup := by
    refine (List.Perm.nodup_iff ?_).mp nd
    refine List.Perm.cons a ?_
    exact List.perm_append_comm.trans (by simpa using List.perm_middle.symm)
  have w1 : weight σ = xs.length + ys.length + weight μ := by
    conv_lhs => rw [whole]
    rw [weight_mul ((disjoint_word fx).mul_left (disjoint_word fy)),
      weight_mul (disjoint_words apart), weight_formPerm ndx, weight_formPerm ndy]
    simp
  have w2 : weight (σ * swap a b) = (xs.length + ys.length + 1) + weight μ := by
    rw [product, weight_mul (disjoint_word fun z hz => ?_), weight_formPerm nr]
    · simp only [List.length_cons, List.length_append]
      omega
    · simp only [List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | hz | rfl | hz
      · exact fx z (by simp)
      · exact fy z (by simp [hz])
      · exact fy z (by simp)
      · exact fx z (by simp [hz])
  have t1 := numCycles_add_weight σ
  have t2 := numCycles_add_weight (σ * swap a b)
  omega

/-- Conjugation keeps the lengths of the cycles, so left multiplication gives the same count. -/
theorem left_eq_right (σ : Perm X) (a b : X) :
    numCycles (swap a b * σ) = numCycles (σ * swap a b) := by
  have e : swap a b * σ = swap a b * (σ * swap a b) * (swap a b)⁻¹ := by group
  have w : weight (swap a b * σ) = weight (σ * swap a b) := by
    rw [e, weight, cycleType_conj, weight]
  have t1 := numCycles_add_weight (swap a b * σ)
  have t2 := numCycles_add_weight (σ * swap a b)
  omega

/-- Source: grp.permutations.transposition-merges-or-splits.proof-cut-or-join-the-cycles.
`numCycles` counts all cycles, fixed points included; `List.formPerm` is the cycle with the listed
entries, the identity for a list with one entry. -/
theorem cutOrJoinTheCycles {n : ℕ} (σ : Perm (Fin n)) (a b : Fin n) (ab : a ≠ b) :
    (σ.SameCycle a b → numCycles (σ * swap a b) = numCycles σ + 1 ∧
      numCycles (swap a b * σ) = numCycles σ + 1) ∧
    (¬ σ.SameCycle a b → numCycles (σ * swap a b) + 1 = numCycles σ ∧
      numCycles (swap a b * σ) + 1 = numCycles σ) ∧
    ∀ xs ys : List (Fin n), (a :: (xs ++ b :: ys)).Nodup →
      (a :: (xs ++ b :: ys)).formPerm * swap a b = (a :: ys).formPerm * (b :: xs).formPerm ∧
      (a :: xs).formPerm * (b :: ys).formPerm * swap a b = (a :: (ys ++ b :: xs)).formPerm := by
  refine ⟨fun h => ?_, fun h => ?_, fun xs ys h => ⟨cut a b xs ys h, join a b xs ys h⟩⟩
  · rw [left_eq_right]
    exact ⟨right_same σ ab h, right_same σ ab h⟩
  · rw [left_eq_right]
    exact ⟨right_different σ h, right_different σ h⟩

end Arche.Lessons.CertFour.PermCycles.MergeSplit
