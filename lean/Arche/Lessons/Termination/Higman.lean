import Arche.Lessons.Termination.WellQuasiOrder

namespace Arche.Lessons.Termination.Higman

open WellQuasiOrder

universe u v

/-! ### Minimal bad sequences, for any measure of size -/

section Minimal

variable {X : Type u} {r : X → X → Prop}

/-- Step 1. Choose the members one after another, each as small as possible such that the chosen
members are the beginning of a bad sequence. The stage `n` keeps one such bad sequence. -/
theorem minimalBad (r : X → X → Prop) (size : X → ℕ) (h : ∃ x : ℕ → X, Bad r x) :
    ∃ w : ℕ → X, Bad r w ∧
      ∀ n (y : ℕ → X), Bad r y → (∀ i < n, y i = w i) → ¬ size (y n) < size (w n) := by
  obtain ⟨x, hx⟩ := h
  have choice (n : ℕ) (s : {s : ℕ → X // Bad r s}) : ∃ t : {t : ℕ → X // Bad r t},
      (∀ i < n, t.val i = s.val i) ∧
      ∀ y : ℕ → X, Bad r y → (∀ i < n, y i = s.val i) → ¬ size (y n) < size (t.val n) := by
    obtain ⟨t, ⟨bad, same⟩, least⟩ := (measure fun y : ℕ → X => size (y n)).wf.has_min
      {y | Bad r y ∧ ∀ i < n, y i = s.val i} ⟨s.val, s.property, fun _ _ => rfl⟩
    exact ⟨⟨t, bad⟩, same, fun y hy e => least y ⟨hy, e⟩⟩
  choose next same least using choice
  let stage : ℕ → {s : ℕ → X // Bad r s} := Nat.rec ⟨x, hx⟩ next
  let w : ℕ → X := fun i => (stage (i + 1)).val i
  have stable {i n : ℕ} (hi : i < n) : w i = (stage n).val i := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hi ih => exact ih.trans (same n (stage n) i hi).symm
  refine ⟨w, fun i j hij => ?_, fun n y hy e => ?_⟩
  · -- The places `i` and `j` lie in the beginning of length `j + 1`.
    rw [stable (Nat.lt_succ_of_lt hij), stable (Nat.lt_succ_self j)]
    exact (stage (j + 1)).property i j hij
  · exact least n (stage n) y hy fun i hi => (e i hi).trans (stable hi)

/-- The sequence `w 0, …, w (q - 1), v 0, v 1, …`. -/
def splice (q : ℕ) (w v : ℕ → X) (i : ℕ) : X := if i < q then w i else v (i - q)

lemma splice_lt {q i : ℕ} (w v : ℕ → X) (h : i < q) : splice q w v i = w i := ite_eq_left h

lemma splice_self (q : ℕ) (w v : ℕ → X) : splice q w v q = v 0 := by simp [splice]

/-- If `w` is bad and the spliced sequence is not, there are two cases. -/
lemma splice_cases {q : ℕ} {w v : ℕ → X} (hw : Bad r w) (h : ¬ Bad r (splice q w v)) :
    (∃ i k, i < q ∧ r (w i) (v k)) ∨ ∃ k l, k < l ∧ r (v k) (v l) := by
  obtain ⟨i, j, hij, hr⟩ := (not_bad_iff _).mp h
  unfold splice at hr
  by_cases hj : j < q
  · rw [ite_eq_left hj, ite_eq_left (hij.trans hj)] at hr
    exact (hw i j hij hr).elim
  rw [ite_eq_right hj] at hr
  by_cases hi : i < q
  · rw [ite_eq_left hi] at hr
    exact Or.inl ⟨i, _, hi, hr⟩
  · rw [ite_eq_right hi] at hr
    exact Or.inr ⟨_, _, by omega, hr⟩

end Minimal

/-! ### The order of words -/

variable {X : Type u} {Y : Type v}

/-- `u ≤ v` if there are strictly increasing places `p i` in `v` with `u i ≤ v (p i)`. -/
def Below (r : X → X → Prop) (u v : List X) : Prop :=
  ∃ p : Fin u.length → Fin v.length, StrictMono p ∧ ∀ i, r (u.get i) (v.get (p i))

variable {r : X → X → Prop}

/-- The empty word is below every word. -/
lemma nil_below (v : List X) : Below r [] v :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- A letter may be added in front of the larger word. -/
lemma Below.cons_right {u v : List X} (h : Below r u v) (a : X) : Below r u (a :: v) := by
  obtain ⟨p, mono, hp⟩ := h
  exact ⟨fun i => (p i).succ, fun i j hij => Fin.succ_lt_succ_iff.mpr (mono hij), hp⟩

/-- Letters `a ≤ b` may be added in front of both words. -/
lemma Below.cons_cons {u v : List X} (h : Below r u v) {a b : X} (hab : r a b) :
    Below r (a :: u) (b :: v) := by
  obtain ⟨p, mono, hp⟩ := h
  refine ⟨Fin.cases 0 fun i => (p i).succ, fun i j hij => ?_, Fin.cases hab hp⟩
  induction j using Fin.cases with
  | zero => exact (Fin.not_lt_zero i hij).elim
  | succ j =>
    induction i using Fin.cases with
    | zero => exact Fin.succ_pos (p j)
    | succ i => exact Fin.succ_lt_succ_iff.mpr (mono (Fin.succ_lt_succ_iff.mp hij))

/-- The order of words, seen through a map of the letters. -/
lemma Below.map {s : Y → Y → Prop} (f : X → Y) {u v : List X}
    (h : Below (fun a b => s (f a) (f b)) u v) : Below s (u.map f) (v.map f) := by
  obtain ⟨p, mono, hp⟩ := h
  refine ⟨fun i => Fin.cast (List.length_map f).symm (p (Fin.cast (List.length_map f) i)),
    fun i j hij => mono hij, fun i => ?_⟩
  simpa using hp (Fin.cast (List.length_map f) i)

/-- The relation on words is a quasi-order, because the places can be composed. -/
lemma quasiOrder (q : QuasiOrder r) : QuasiOrder (Below r) where
  refl _ := ⟨id, strictMono_id, fun _ => q.refl _⟩
  trans := by
    rintro u v w ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    exact ⟨p' ∘ p, hp'.comp hp, fun i => q.trans _ _ _ (h i) (h' (p i))⟩

/-- Step 2. There is no bad sequence of words. -/
lemma no_bad (hr : IsWQO r) : ¬ ∃ w : ℕ → List X, Bad (Below r) w := by
  intro h
  obtain ⟨w, bad, least⟩ := minimalBad (Below r) List.length h
  have nonempty (n : ℕ) : w n ≠ [] := fun e =>
    bad n (n + 1) (Nat.lt_succ_self n) (e ▸ nil_below _)
  choose a v word using fun n => List.exists_cons_of_ne_nil (nonempty n)
  -- The first letters increase along the places `n 0 < n 1 < …`.
  obtain ⟨n, mono, step⟩ := increasing_of_good hr.good a
  have letters {k l : ℕ} (hkl : k < l) : r (a (n k)) (a (n l)) :=
    hr.toQuasiOrder.chain (x := fun k => a (n k)) step hkl.le
  have shorter : (splice (n 0) w (fun k => v (n k)) (n 0)).length < (w (n 0)).length := by
    rw [splice_self, word (n 0)]
    exact Nat.lt_succ_self _
  have notbad : ¬ Bad (Below r) (splice (n 0) w fun k => v (n k)) := fun b =>
    least (n 0) _ b (fun i hi => splice_lt _ _ hi) shorter
  rcases splice_cases bad notbad with ⟨i, k, hi, h⟩ | ⟨k, l, hkl, h⟩
  · refine bad i (n k) (hi.trans_le (mono.monotone (Nat.zero_le k))) ?_
    rw [word (n k)]
    exact h.cons_right _
  · refine bad (n k) (n l) (mono hkl) ?_
    rw [word (n k), word (n l)]
    exact h.cons_cons (letters hkl)

/-- logic.termination.higman.proof -/
theorem higman (X : Type u) (r : X → X → Prop) (hr : IsWQO r) :
    IsWQO (Below r) ∧ ∀ v : List X, Below r [] v :=
  ⟨isWQO_of_not_bad (quasiOrder hr.toQuasiOrder) (no_bad hr), nil_below⟩

end Arche.Lessons.Termination.Higman
