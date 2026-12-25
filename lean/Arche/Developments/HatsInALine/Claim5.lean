import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HatsInALine.Claim5

/-!
Certificate for the claim `m5` of `dev.set.maps.choice.hats-in-a-line`, the first part of the
problem "If one may listen". The set `{0, 1}` is `Fin 2`, with `0` for white and `1` for black.

The plan is built for any line `P` of people with a first person `o`, in which only finitely many
people stand before each person, and for any map `t` that gives to all sequences of a class one and
the same sequence of this class. For ten people there is one class, and `t` is constantly `0`: one
counts the black hats. Claim 6 uses the same plan with a transversal.
-/

section
variable {P : Type*} [LinearOrder P] [LocallyFiniteOrderBot P]

/-- `s` is what the people say when the hats are `u`: the person `o` says `a u`, and each later
person `n` says `f n c s u`, where `c` is the announcement of `o`. -/
def Spoken (o : P) (a : (P → Fin 2) → Fin 2)
    (f : P → Fin 2 → (P → Fin 2) → (P → Fin 2) → Fin 2) (u s : P → Fin 2) : Prop :=
  s o = a u ∧ ∀ n, o < n → s n = f n (s o) s u

/-- "Black" for an odd number, "white" for an even one. -/
def parity (k : ℕ) : Fin 2 := if Odd k then 1 else 0

theorem parity_eq_one (k : ℕ) : parity k = 1 ↔ Odd k := by
  unfold parity
  split_ifs with h <;> simp [h]

theorem parity_succ (k : ℕ) : parity (k + 1) ≠ parity k := by
  unfold parity
  by_cases h : Odd k <;> simp [h, Nat.odd_add_one]

/-- The places after `o` at which `u` and `v` differ. -/
def places (o : P) (u v : P → Fin 2) : Set P := {m | o < m ∧ u m ≠ v m}

/-- What person `n` knows of the hats: those ahead from looking, those between `o` and `n` from
listening. At the other places stands `0`. -/
def known (o n : P) (s u : P → Fin 2) : P → Fin 2 :=
  fun m => if n < m then u m else if o < m ∧ m < n then s m else 0

/-- The announcement: is the number of places with `u` different from `t` odd? -/
noncomputable def announce (o : P) (t : (P → Fin 2) → P → Fin 2) (u : P → Fin 2) : Fin 2 :=
  parity (places o u (t u)).ncard

/-- Person `n` counts the places other than `n` at which `u` and `t` differ. If the announcement is
the parity of this number, they say the colour of `t` at `n`, and otherwise the other colour. -/
noncomputable def answer (o : P) (t : (P → Fin 2) → P → Fin 2) (n : P) (c : Fin 2)
    (s u : P → Fin 2) : Fin 2 :=
  if c = parity (places o (known o n s u) (t (known o n s u)) \ {n}).ncard then
    t (known o n s u) n else 1 - t (known o n s u) n

omit [LocallyFiniteOrderBot P] in
theorem known_congr {o n : P} {s s' u u' : P → Fin 2} (hs : ∀ m, o < m → m < n → s m = s' m)
    (hu : ∀ m, n < m → u m = u' m) : known o n s u = known o n s' u' := by
  funext m
  unfold known
  split_ifs with h1 h2
  · exact hu m h1
  · exact hs m h2.1 h2.2
  · rfl

omit [LocallyFiniteOrderBot P] in
/-- If the persons between `o` and `n` were right, person `n` knows all hats but those of `o` and
`n`. -/
theorem known_eq {o n : P} {s u : P → Fin 2} (hs : ∀ m, o < m → m < n → s m = u m) {m : P}
    (hm : o < m) (hn : m ≠ n) : known o n s u m = u m := by
  unfold known
  rcases lt_or_gt_of_ne hn with h | h
  · rw [ite_eq_right h.not_gt, ite_eq_left ⟨hm, h⟩, hs m hm h]
  · rw [ite_eq_left h]

variable {o : P} {t : (P → Fin 2) → P → Fin 2}

omit [LocallyFiniteOrderBot P] in
/-- The announcement depends only on the hats after `o`. -/
theorem announce_congr (first : ∀ m, o ≤ m)
    (same : ∀ u v : P → Fin 2, {m | u m ≠ v m}.Finite → t u = t v) {u v : P → Fin 2}
    (h : ∀ m, o < m → u m = v m) : announce o t u = announce o t v := by
  have e : t u = t v := same u v <| (Set.finite_singleton o).subset fun m hm =>
    ((first m).eq_or_lt.resolve_right fun hom => hm (h m hom)).symm
  have : places o u (t u) = places o v (t v) := by
    ext m
    refine and_congr_right fun hm => ?_
    rw [h m hm, e]
  rw [announce, announce, this]

/-- One person: if the announcement is known and the persons between `o` and `n` were right, then
person `n` is right. -/
theorem answer_eq (fin : ∀ u : P → Fin 2, {m | u m ≠ t u m}.Finite)
    (same : ∀ u v : P → Fin 2, {m | u m ≠ v m}.Finite → t u = t v) {n : P} (hn : o < n)
    {s u : P → Fin 2} (hs : ∀ m, o < m → m < n → s m = u m) :
    answer o t n (announce o t u) s u = u n := by
  -- person `n` finds the same sequence `t u` as everybody
  have e : t (known o n s u) = t u := same _ _ <| (Set.finite_Iic n).subset fun m hm =>
    not_lt.1 fun h => hm (ite_eq_left h)
  have rest : places o (known o n s u) (t u) \ {n} = places o u (t u) \ {n} := by
    ext m
    simp only [places, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine and_congr_left fun hmn => and_congr_right fun hm => ?_
    rw [known_eq hs hm hmn]
  have finite : (places o u (t u)).Finite := (fin u).subset fun m hm => hm.2
  rw [answer, announce, e, rest]
  by_cases h : u n = t u n
  · -- no difference at `n`: both numbers are the same
    rw [Set.sdiff_singleton_eq_self fun hm : n ∈ places o u (t u) => hm.2 h, ite_eq_left rfl, h]
  · -- a difference at `n`: the numbers differ by `1`
    rw [← Set.ncard_sdiff_singleton_add_one (show n ∈ places o u (t u) from ⟨hn, h⟩) finite,
      ite_eq_right (parity_succ _)]
    revert h
    generalize u n = x
    generalize t u n = y
    revert x y
    decide

/-- The plan: what is said is determined, and everybody after `o` is right. -/
theorem plan (first : ∀ m, o ≤ m) (fin : ∀ u : P → Fin 2, {m | u m ≠ t u m}.Finite)
    (same : ∀ u v : P → Fin 2, {m | u m ≠ v m}.Finite → t u = t v) :
    (∀ u v, (∀ m, o < m → u m = v m) → announce o t u = announce o t v) ∧
    (∀ n, o < n → ∀ c s s' u u', (∀ m, o < m → m < n → s m = s' m) → (∀ m, n < m → u m = u' m) →
      answer o t n c s u = answer o t n c s' u') ∧
    ∀ u, (∃! s, Spoken o (announce o t) (answer o t) u s) ∧
      ∀ s, Spoken o (announce o t) (answer o t) u s →
        (∀ n, o < n → s n = u n) ∧ {n | s n ≠ u n}.encard ≤ 1 := by
  have right : ∀ u s, Spoken o (announce o t) (answer o t) u s → ∀ n, o < n → s n = u n := by
    intro u s h n
    induction n using WellFoundedLT.induction with
    | ind n ih =>
      intro hn
      rw [h.2 n hn, h.1]
      exact answer_eq fin same hn fun m hm hmn => ih m hmn hm
  refine ⟨fun u v => announce_congr first same, fun n _ c s s' u u' hs hu => ?_, fun u =>
    ⟨⟨fun n => if n = o then announce o t u else u n, ⟨ite_eq_left rfl, fun n hn => ?_⟩, ?_⟩,
      fun s h => ⟨right u s h, ?_⟩⟩⟩
  · unfold answer
    rw [known_congr hs hu]
  · simp only [ite_eq_right hn.ne', ite_true]
    exact (answer_eq fin same hn fun m hm _ => ite_eq_right hm.ne').symm
  · intro s h
    funext n
    split_ifs with hn
    · rw [hn, h.1]
    · exact right u s h n ((first n).lt_of_ne' hn)
  · refine (Set.encard_le_encard (t := {o}) fun n hn => ?_).trans (Set.encard_singleton o).le
    exact ((first n).eq_or_lt.resolve_right fun h' => hn (right u s h n h')).symm

end

/-- The claim `m5`. -/
theorem certificate :
    -- `a u` is the announcement of person `0`; `f n c s u` is what person `n` says after the
    -- announcement `c`, if `s` are the values said and `u` are the hats
    ∃ (a : (Fin 10 → Fin 2) → Fin 2)
      (f : Fin 10 → Fin 2 → (Fin 10 → Fin 2) → (Fin 10 → Fin 2) → Fin 2),
      -- person `0` says whether the number of black hats ahead is odd
      (∀ u, a u = 1 ↔ Odd {m | 0 < m ∧ u m = 1}.ncard) ∧
      -- the announcement depends only on the hats `1` to `9`
      (∀ u v, (∀ m, 0 < m → u m = v m) → a u = a v) ∧
      -- what person `n` says depends only on the announcement, the values said by the persons `1`
      -- to `n - 1`, and the hats `m > n`
      (∀ n, 0 < n → ∀ c s s' u u', (∀ m, 0 < m → m < n → s m = s' m) →
        (∀ m, n < m → u m = u' m) → f n c s u = f n c s' u') ∧
      -- for all hats `u` the plan determines what is said
      ∀ u, (∃! s : Fin 10 → Fin 2, s 0 = a u ∧ ∀ n, 0 < n → s n = f n (s 0) s u) ∧
        -- the persons `1` to `9` are right, and so at most one person is wrong
        ∀ s : Fin 10 → Fin 2, (s 0 = a u ∧ ∀ n, 0 < n → s n = f n (s 0) s u) →
          (∀ n, 0 < n → s n = u n) ∧ {n | s n ≠ u n}.encard ≤ 1 := by
  refine ⟨announce 0 fun _ _ => 0, answer 0 fun _ _ => 0, fun u => ?_,
    plan Fin.zero_le (fun _ => Set.toFinite _) fun _ _ _ => rfl⟩
  have : ∀ x : Fin 2, x ≠ 0 ↔ x = 1 := by decide
  simp only [announce, parity_eq_one, places, this]

end Arche.Developments.HatsInALine.Claim5
