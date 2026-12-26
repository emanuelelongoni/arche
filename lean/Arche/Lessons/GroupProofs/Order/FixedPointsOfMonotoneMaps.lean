import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Fixed points of order-preserving maps on complete lattices

The Knaster–Tarski theorem by the meet of the pre-fixed points, and the extremal fixed points by
iteration from the bottom and from the top.
-/

namespace Arche.Lessons.GroupProofs.Order.FixedPointsOfMonotoneMaps

universe u

/-! ## The meet of the pre-fixed points -/

/-- Statement 1, for a poset in which the pre-fixed points have an infimum `m`. -/
lemma meet_of_prefixed {L : Type u} [PartialOrder L] {f : L → L} (mono : Monotone f) {m : L}
    (hm : IsGLB {x | f x ≤ x} m) : IsLeast {x | f x = x} m := by
  have below : f m ≤ m := hm.2 fun x hx => (mono (hm.1 hx)).trans hx
  have above : m ≤ f m := hm.1 (show f (f m) ≤ f m from mono below)
  exact ⟨le_antisymm below above, fun q hq => hm.1 (show f q ≤ q from le_of_eq hq)⟩

/-- Statement 2 is statement 1 in the dual order. -/
lemma join_of_postfixed {L : Type u} [PartialOrder L] {f : L → L} (mono : Monotone f) {M : L}
    (hM : IsLUB {x | x ≤ f x} M) : IsGreatest {x | f x = x} M := by
  let g : Lᵒᵈ → Lᵒᵈ := fun x => OrderDual.toDual (f (OrderDual.ofDual x))
  have g_mono : Monotone g := fun _ _ h => mono h
  have hM' : IsGLB {x | g x ≤ x} (OrderDual.toDual M) := hM
  exact meet_of_prefixed g_mono hM'

/-- `grp.order.knaster-tarski.proof-meet-of-the-pre-fixed-points`: the infimum of the pre-fixed
points is pre-fixed and its image is again pre-fixed; statement 2 is statement 1 in `Lᵒᵈ`; for
statement 3, statement 1 is applied to `f` on the elements above the supremum `s` of a set of fixed
points. -/
theorem knaster_tarski {L : Type u} [CompleteLattice L] (f : L → L) (mono : Monotone f) :
    IsLeast {x | f x = x} (sInf {x | f x ≤ x}) ∧
    IsGreatest {x | f x = x} (sSup {x | x ≤ f x}) ∧
    (∀ S : Set {x // f x = x}, (∃ p, IsLUB S p) ∧ ∃ p, IsGLB S p) := by
  refine ⟨meet_of_prefixed mono (isGLB_sInf _),
    join_of_postfixed mono (isLUB_sSup _), ?_⟩
  have sups (S : Set {x // f x = x}) : ∃ p, IsLUB S p := by
    set s : L := sSup (Subtype.val '' S) with hs
    have le_s (x : {x // f x = x}) (hx : x ∈ S) : (x : L) ≤ s := le_sSup ⟨x, hx, rfl⟩
    have post : s ≤ f s := by
      refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      calc (x : L) = f x := x.2.symm
        _ ≤ f s := mono (le_s x hx)
    -- the elements above `s`, with the induced order
    let g : {y // s ≤ y} → {y // s ≤ y} := fun y => ⟨f y, post.trans (mono y.2)⟩
    have g_mono : Monotone g := fun a b h => mono h
    have infima (T : Set {y // s ≤ y}) : ∃ i, IsGLB T i := by
      have low : s ≤ sInf (Subtype.val '' T) := by
        refine le_sInf ?_
        rintro _ ⟨y, _, rfl⟩
        exact y.2
      refine ⟨⟨_, low⟩, fun y hy => sInf_le (s := Subtype.val '' T) ⟨y, hy, rfl⟩, fun t ht => ?_⟩
      refine le_sInf (s := Subtype.val '' T) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ht hy
    obtain ⟨p, hp⟩ := infima {y | g y ≤ y}
    obtain ⟨fixed, least⟩ := meet_of_prefixed g_mono hp
    refine ⟨⟨p, congrArg Subtype.val fixed⟩, fun x hx => (le_s x hx).trans p.2, fun q hq => ?_⟩
    have sq : s ≤ q := by
      refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hq hx
    exact least (show g ⟨q, sq⟩ = ⟨q, sq⟩ from Subtype.ext q.2)
  -- all suprema give all infima
  refine fun S => ⟨sups S, ?_⟩
  obtain ⟨p, hp⟩ := sups (lowerBounds S)
  exact ⟨p, isLUB_lowerBounds.mp hp⟩

/-! ## Iteration from the bottom -/

/-- The ascending chain condition: no infinite strictly ascending sequence. -/
def ACC (L : Type u) [PartialOrder L] : Prop := ¬ ∃ a : ℕ → L, ∀ n, a n < a (n + 1)
/-- The descending chain condition: no infinite strictly descending sequence. -/
def DCC (L : Type u) [PartialOrder L] : Prop := ¬ ∃ a : ℕ → L, ∀ n, a (n + 1) < a n

/-- `f` preserves suprema of increasing sequences. -/
def PreservesSups {L : Type u} [CompleteLattice L] (f : L → L) : Prop :=
  ∀ a : ℕ → L, (∀ n, a n ≤ a (n + 1)) → f (⨆ n, a n) = ⨆ n, f (a n)
/-- `f` preserves infima of decreasing sequences. -/
def PreservesInfs {L : Type u} [CompleteLattice L] (f : L → L) : Prop :=
  ∀ a : ℕ → L, (∀ n, a (n + 1) ≤ a n) → f (⨅ n, a n) = ⨅ n, f (a n)

/-- Under the ascending chain condition an increasing sequence is eventually constant. -/
lemma ACC.constant {L : Type u} [PartialOrder L] (acc : ACC L) {a : ℕ → L} (mono : Monotone a) :
    ∃ N, ∀ n ≥ N, a n = a N := by
  have : WellFoundedGT L := wellFounded_iff_isEmpty_descending_chain.mpr
    ⟨fun ⟨b, hb⟩ => acc ⟨b, hb⟩⟩
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition ⟨a, mono⟩
  exact ⟨N, fun n hn => (hN n hn).symm⟩

section
variable {L : Type u} [CompleteLattice L] {f : L → L}

/-- The values climb. -/
lemma climb (mono : Monotone f) (n : ℕ) : f^[n] ⊥ ≤ f^[n + 1] ⊥ := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [Function.iterate_succ_apply' f n, Function.iterate_succ_apply' f (n + 1)]
    exact mono ih

/-- The values stay below every fixed point. -/
lemma climb_below (mono : Monotone f) {q : L} (hq : f q = q) (n : ℕ) : f^[n] ⊥ ≤ q := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← hq]
    exact mono ih

/-- If two successive values agree, the climb has stopped at its supremum, a fixed point. -/
lemma stops (mono : Monotone f) {i : ℕ} (h : f^[i + 1] ⊥ = f^[i] ⊥) :
    f (f^[i] ⊥) = f^[i] ⊥ ∧ ∀ n ≥ i, f^[n] ⊥ = ⨆ k, f^[k] ⊥ := by
  have fixed : f (f^[i] ⊥) = f^[i] ⊥ := by rwa [Function.iterate_succ_apply'] at h
  refine ⟨fixed, fun n hn => le_antisymm (le_iSup (fun k => f^[k] ⊥) n) (iSup_le fun k => ?_)⟩
  exact (climb_below mono fixed k).trans (monotone_nat_of_le_succ (climb mono) hn)

lemma least_of_stops (mono : Monotone f) {i : ℕ} (h : f^[i + 1] ⊥ = f^[i] ⊥) :
    IsLeast {x | f x = x} (⨆ k, f^[k] ⊥) := by
  obtain ⟨fixed, eq⟩ := stops mono h
  rw [← eq i le_rfl]
  exact ⟨fixed, fun q hq => climb_below mono hq i⟩

/-- Case 1, `L` finite: a value is repeated, so two successive ones agree. -/
lemma stops_of_finite [Finite L] (mono : Monotone f) : ∃ i, f^[i + 1] ⊥ = f^[i] ⊥ := by
  have up := monotone_nat_of_le_succ (climb mono)
  obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n] (⊥ : L)
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm eq.symm (lt_of_le_of_ne (not_lt.mp lt) ne.symm)
  exact ⟨i, le_antisymm ((up (Nat.succ_le_of_lt lt)).trans eq.ge) (climb mono i)⟩

/-- Case 1 under the ascending chain condition. -/
lemma stops_of_acc (acc : ACC L) (mono : Monotone f) : ∃ i, f^[i + 1] ⊥ = f^[i] ⊥ := by
  obtain ⟨N, hN⟩ := acc.constant (monotone_nat_of_le_succ (climb mono))
  exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩

/-- Case 2, `f` preserves suprema of increasing sequences. -/
lemma least_of_preserves (mono : Monotone f) (pres : PreservesSups f) :
    IsLeast {x | f x = x} (⨆ k, f^[k] ⊥) := by
  refine ⟨?_, fun q hq => iSup_le fun n => climb_below mono hq n⟩
  change f (⨆ k, f^[k] ⊥) = ⨆ k, f^[k] ⊥
  rw [pres _ (climb mono)]
  refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun n => ?_)
  · rw [← Function.iterate_succ_apply' f n]
    exact le_iSup (fun k => f^[k] (⊥ : L)) (n + 1)
  · refine (climb mono n).trans ?_
    rw [Function.iterate_succ_apply']
    exact le_iSup (fun k => f (f^[k] (⊥ : L))) n

/-- The half from the bottom. -/
lemma from_bottom (mono : Monotone f) :
    (ACC L ∨ PreservesSups f → IsLeast {x | f x = x} (⨆ n, f^[n] ⊥)) ∧
    (ACC L → ∃ N, ∀ n ≥ N, f^[n] ⊥ = ⨆ k, f^[k] ⊥) ∧
    (Finite L → IsLeast {x | f x = x} (⨆ n, f^[n] ⊥) ∧
      ∃ N, ∀ n ≥ N, f^[n] ⊥ = ⨆ k, f^[k] ⊥) := by
  refine ⟨?_, fun acc => ?_, fun fin => ?_⟩
  · rintro (acc | pres)
    · obtain ⟨i, hi⟩ := stops_of_acc acc mono
      exact least_of_stops mono hi
    · exact least_of_preserves mono pres
  · obtain ⟨i, hi⟩ := stops_of_acc acc mono
    exact ⟨i, (stops mono hi).2⟩
  · obtain ⟨i, hi⟩ := stops_of_finite mono
    exact ⟨least_of_stops mono hi, i, (stops mono hi).2⟩

end

/-- `grp.order.knaster-tarski.proof-iterate-from-the-bottom`: the iterates of the bottom climb and
stay below every fixed point; either they stop, at a fixed point, or their supremum is fixed because
`f` preserves it. The descent from the top is the climb in `Lᵒᵈ`. -/
theorem fixed_points_by_iteration {L : Type u} [CompleteLattice L] (f : L → L) (mono : Monotone f) :
    ((ACC L ∨ PreservesSups f → IsLeast {x | f x = x} (⨆ n, f^[n] ⊥)) ∧
      (ACC L → ∃ N, ∀ n ≥ N, f^[n] ⊥ = ⨆ k, f^[k] ⊥) ∧
      (Finite L → IsLeast {x | f x = x} (⨆ n, f^[n] ⊥) ∧
        ∃ N, ∀ n ≥ N, f^[n] ⊥ = ⨆ k, f^[k] ⊥)) ∧
    ((DCC L ∨ PreservesInfs f → IsGreatest {x | f x = x} (⨅ n, f^[n] ⊤)) ∧
      (DCC L → ∃ N, ∀ n ≥ N, f^[n] ⊤ = ⨅ k, f^[k] ⊤) ∧
      (Finite L → IsGreatest {x | f x = x} (⨅ n, f^[n] ⊤) ∧
        ∃ N, ∀ n ≥ N, f^[n] ⊤ = ⨅ k, f^[k] ⊤)) :=
  ⟨from_bottom mono, from_bottom (L := Lᵒᵈ) (f := f) fun _ _ h => mono h⟩

end Arche.Lessons.GroupProofs.Order.FixedPointsOfMonotoneMaps
