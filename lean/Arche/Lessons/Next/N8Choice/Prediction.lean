import Arche.Lessons.Next.N8Choice.WellOrderedReals
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic

/-!
# To know the present from the past

A forecaster sees a history before the moment `t` and names a colour for the moment `t`. With a
well-ordering of all histories there is a forecaster whose errors are always well-ordered; and
every forecaster can be made to fail on any given well-ordered set of moments.
-/

open Set

namespace Arche.Lessons.Next.N8Choice.Prediction

universe u v

variable {T : Type u} [LinearOrder T] {C : Type v}

/-- A forecaster gives for every moment `t` and every map from the moments before `t` to the
colours a colour. -/
abbrev Forecaster (T : Type u) [LinearOrder T] (C : Type v) := (t : T) → (Iio t → C) → C

/-- The history `h` before the moment `t`. -/
def past (h : T → C) (t : T) : Iio t → C := fun s => h s

/-- The set of the moments at which the forecaster `G` is wrong for the history `h`. -/
def errors (G : Forecaster T C) (h : T → C) : Set T := {t | G t (past h t) ≠ h t}

/-- The set `E` is well-ordered by the order of `T`: each non-empty part has a least element. -/
def WellOrdered (E : Set T) : Prop := ∀ F ⊆ E, F.Nonempty → ∃ m, IsLeast F m

lemma WellOrdered.wellFounded {E : Set T} (hE : WellOrdered E) :
    WellFounded fun s t : E => s < t := by
  refine WellFounded.wellFounded_iff_has_min.2 fun F ⟨x, hx⟩ => ?_
  obtain ⟨m, ⟨y, hy, rfl⟩, hm⟩ := hE (Subtype.val '' F) (by rintro _ ⟨y, -, rfl⟩; exact y.2)
    ⟨x, x, hx, rfl⟩
  exact ⟨y, hy, fun z hz => not_lt.2 (hm ⟨z, hz, rfl⟩)⟩

/-! ### No forecaster makes fewer errors -/

open Classical in
/-- The history that contradicts `G` at every moment of `E`, on `E`: if it is defined on the
moments of `E` before `t`, and is `a` outside `E`, it is `b` at `t` if `G` names `a`, and `a`
otherwise. -/
noncomputable def contrary (G : Forecaster T C) (a b : C) {E : Set T}
    (wf : WellFounded fun s t : E => s < t) : E → C :=
  wf.fix fun t rec =>
    if G t (fun s => if hs : s.1 ∈ E then rec ⟨s, hs⟩ s.2 else a) = a then b else a

/-- Certifies `set.choice.prediction-sharp.proof`: whatever the forecaster does, for each
well-ordered set `E` of moments there is a history for which it is wrong at every moment of `E`. -/
theorem prediction_sharp (T : Type u) [LinearOrder T] (C : Type v) (two : ∃ a b : C, a ≠ b)
    (G : Forecaster T C) (E : Set T) (hE : WellOrdered E) :
    ∃ h : T → C, ∀ t ∈ E, G t (past h t) ≠ h t := by
  classical
  obtain ⟨a, b, hab⟩ := two
  let k := contrary G a b hE.wellFounded
  let h : T → C := fun t => if ht : t ∈ E then k ⟨t, ht⟩ else a
  refine ⟨h, fun t ht => ?_⟩
  -- the rule at the moment `t`
  have rule : h t = if G t (past h t) = a then b else a := by
    have e : h t = k ⟨t, ht⟩ := dite_eq_left ht
    rw [e]
    exact hE.wellFounded.fix_eq _ _
  rw [rule]
  split_ifs with c
  · rw [c]; exact hab
  · exact c

/-! ### The first history that fits -/

section Prefer

variable (r : (T → C) → (T → C) → Prop) [IsWellOrder (T → C) r]

/-- Because `C` is not empty, there is a history with the given past. -/
lemma exists_fit [Nonempty C] (t : T) (g : Iio t → C) : ∃ k : T → C, past k t = g := by
  classical
  refine ⟨fun s => if hs : s < t then g ⟨s, hs⟩ else Classical.arbitrary C, ?_⟩
  funext s
  exact dite_eq_left s.2

/-- The first history in the well-ordering `r` that agrees with `g` before `t`. -/
noncomputable def believed [Nonempty C] (t : T) (g : Iio t → C) : T → C :=
  (IsWellOrder.wf (r := r)).min {k | past k t = g} (exists_fit t g)

/-- The forecaster who believes the first history that fits. -/
noncomputable def prefer [Nonempty C] : Forecaster T C := fun t g => believed r t g t

variable [Nonempty C]

/-- The believed history agrees with the true one before `t`. -/
lemma believed_past (h : T → C) {s t : T} (hs : s < t) : believed r t (past h t) s = h s :=
  congrFun ((IsWellOrder.wf (r := r)).min_mem {k | past k t = past h t} (exists_fit t _)) ⟨s, hs⟩

/-- Later beliefs are not before earlier ones: `h_t` also agrees with the past at `s < t`. So if
`h_t` differs from `h_s`, then `h_s` comes strictly before `h_t`. -/
lemma believed_before (h : T → C) {s t : T} (hs : s < t)
    (ne : believed r s (past h s) ≠ believed r t (past h t)) :
    r (believed r s (past h s)) (believed r t (past h t)) := by
  have fit : past (believed r t (past h t)) s = past h s :=
    funext fun q => believed_past r h (lt_trans q.2 hs)
  have first : ¬ r (believed r t (past h t)) (believed r s (past h s)) :=
    (IsWellOrder.wf (r := r)).not_lt_min {k | past k s = past h s} fit
  rcases trichotomous_of r (believed r s (past h s)) (believed r t (past h t)) with c | c | c
  · exact c
  · exact (ne c).elim
  · exact (first c).elim

/-- Step 2: if the forecaster is wrong at `s` and `s < t`, then `h_s` comes before `h_t` and is
different from it. -/
lemma step_two (h : T → C) {s t : T} (hs : s < t) (wrong : s ∈ errors (prefer r) h) :
    r (believed r s (past h s)) (believed r t (past h t)) := by
  refine believed_before r h hs fun e => wrong ?_
  change believed r s (past h s) s = h s
  rw [e, believed_past r h hs]

omit [Nonempty C] in
/-- The argument of Step 3: a set of moments along which the beliefs strictly increase is
well-ordered. -/
lemma wellOrdered_of_increasing (φ : T → T → C) {E : Set T}
    (inc : ∀ s ∈ E, ∀ t ∈ E, s < t → r (φ s) (φ t)) : WellOrdered E := by
  intro F hF ne
  -- the first one of the histories `φ t` with `t` in `F`
  obtain ⟨_, ⟨m, hm, rfl⟩, first⟩ := (IsWellOrder.wf (r := r)).has_min (φ '' F) (ne.image φ)
  refine ⟨m, hm, fun s hs => ?_⟩
  by_contra! lt
  exact first (φ s) ⟨s, hs, rfl⟩ (inc s (hF hs) m (hF hm) lt)

/-- Step 3. -/
lemma errors_wellOrdered (h : T → C) : WellOrdered (errors (prefer r) h) :=
  wellOrdered_of_increasing r (fun t => believed r t (past h t))
    fun _ hs _ _ lt => step_two r h lt hs

end Prefer

/-- Certifies `set.choice.prediction.proof`: (a) there is a forecaster whose errors form a
well-ordered set for every history, namely, for any well-ordering of the set of all histories, the
one who believes the first history that fits; (b) for `T = ℝ` this forecaster is wrong at most at
countably many moments. -/
theorem prediction (T : Type u) [LinearOrder T] (C : Type v) [Nonempty C] :
    (∃ G : Forecaster T C, ∀ h, WellOrdered (errors G h)) ∧
    (∀ (r : (T → C) → (T → C) → Prop) [IsWellOrder (T → C) r], ∀ h,
      WellOrdered (errors (prefer r) h)) ∧
    (∃ G : Forecaster ℝ C, ∀ h, WellOrdered (errors G h) ∧ (errors G h).Countable) ∧
    ∀ (r : (ℝ → C) → (ℝ → C) → Prop) [IsWellOrder (ℝ → C) r], ∀ h,
      (errors (prefer r) h).Countable := by
  have line : ∀ (r : (ℝ → C) → (ℝ → C) → Prop) [IsWellOrder (ℝ → C) r], ∀ h,
      (errors (prefer r) h).Countable := fun r _ h =>
    WellOrderedReals.countable_of_wellOrdered _ (errors_wellOrdered r h)
  exact ⟨⟨prefer WellOrderingRel, errors_wellOrdered _⟩, fun r _ => errors_wellOrdered r,
    ⟨prefer WellOrderingRel, fun h => ⟨errors_wellOrdered _ h, line _ h⟩⟩, line⟩

end Arche.Lessons.Next.N8Choice.Prediction
