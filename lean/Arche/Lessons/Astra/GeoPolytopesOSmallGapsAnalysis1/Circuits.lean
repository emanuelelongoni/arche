import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Circuits
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared


variable {S T : Type*}

abbrev turn (a b : Flip S) := a.act ∘ b.act

variable (a b : Flip S)

theorem period_pos [Finite S] (x : S) : 0 < minimalPeriod (turn a b) x :=
  minimalPeriod_pos_of_mem_periodicPts
    ((a.twice.injective.comp b.twice.injective).mem_periodicPts x)

/-- If a two-colour walk returns along its reflection, its middle
exchange would fix a flag. -/
theorem no_return (x : S) (n : ℕ) : (turn a b)^[n] x ≠ b x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact (b.move x).symm
  | one => exact a.move (b x)
  | more n h _ =>
    intro he
    rw [iterate_succ_apply', iterate_succ_apply] at he
    apply h (turn a b x)
    change a (b _) = b x at he
    apply b.twice.injective
    rw [b.twice _]
    change _ = a (b x)
    apply a.twice.injective
    rw [a.twice _]
    exact he

theorem disjoint (x : S) (i j : ℕ) :
    (turn a b)^[i] x ≠ b ((turn a b)^[j] x) := by
  induction j generalizing i with
  | zero => exact no_return a b x i
  | succ j ih =>
    intro e
    apply ih (i + 1)
    rw [iterate_succ_apply', e, iterate_succ_apply']
    simp only [turn, comp_apply, b.twice _, a.twice _]

theorem same_turn (x : S) (i : ℕ) : key a b ((turn a b)^[i] x) = key a b x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    exact (first _ _ _).trans ((second _ _ _).trans ih)

variable [Finite S]

/-- Every word is a power of the two-step turn, possibly reflected. -/
theorem normal_form {x y : S} (e : key a b y = key a b x) :
    ∃ i : ℕ, (turn a b)^[i] x = y ∨ b ((turn a b)^[i] x) = y := by
  let t := turn a b
  let p := fun y => ∃ i : ℕ, t^[i] x = y ∨ b (t^[i] x) = y
  have prev (i : ℕ) : ∃ j, t^[i] x = t (t^[j] x) := by
    cases i with
    | succ i => exact ⟨i, iterate_succ_apply' _ _ _⟩
    | zero =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (period_pos a b x).ne'
      have h : t^[minimalPeriod (turn a b) x] x = x := iterate_minimalPeriod
      rw [hk, iterate_succ_apply'] at h
      exact ⟨k, h.symm⟩
  have ha : Holds a p := by
    apply holds
    rintro _ ⟨i, rfl|rfl⟩
    · obtain ⟨j, h⟩ := prev i
      exact ⟨j, .inr (by rw [h]; exact (a.twice _).symm)⟩
    · exact ⟨i+1, .inl (iterate_succ_apply' t i x)⟩
  have hb : Holds b p := by
    apply holds
    rintro _ ⟨i, rfl|rfl⟩
    · exact ⟨i, .inr rfl⟩
    · exact ⟨i, .inl (b.twice _).symm⟩
  exact (same.mp e p ha hb).mpr ⟨0, .inl rfl⟩

theorem size (x : S) :
    Nat.card (fibre (key a b) x) = 2 * minimalPeriod (turn a b) x := by
  let t := turn a b
  let k := minimalPeriod t x
  let f : Fin k ⊕ Fin k → fibre (key a b) x :=
    Sum.elim (fun i => ⟨t^[i.val] x, same_turn a b x i.val⟩)
      (fun i => ⟨b (t^[i.val] x), (second _ _ _).trans (same_turn a b x i.val)⟩)
  have inj : Injective f := by
    rintro (i|i) (j|j) h <;> replace h := congrArg Subtype.val h
    · exact congrArg Sum.inl (Fin.ext
        ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp h))
    · exact (disjoint a b x i.val j.val h).elim
    · exact (disjoint a b x j.val i.val h.symm).elim
    · exact congrArg Sum.inr (Fin.ext
        ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp (b.twice.injective h)))
  have onto : Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨i, hi⟩ := normal_form a b hy
    let j : Fin k := ⟨i % k, Nat.mod_lt _ (period_pos a b x)⟩
    have e : t^[j.val] x = t^[i] x := iterate_mod_minimalPeriod_eq
    rcases hi with h|h
    · exact ⟨.inl j, Subtype.ext (e.trans h)⟩
    · exact ⟨.inr j, Subtype.ext ((congrArg b.act e).trans h)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj, onto⟩), Nat.card_sum, Nat.card_fin,
    ← two_mul]

theorem period {v : S → T} (lab : Labels a b v) {k : ℕ}
    (hv : ∀ x, Nat.card (fibre v x) = 2 * k) (x : S) :
    minimalPeriod (turn a b) x = k := by
  have e : fibre v x = fibre (key a b) x := by
    unfold fibre
    exact congrArg Subtype (funext fun y => propext (lab.labels y x))
  have h := hv x
  rw [e, size] at h
  omega
end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Circuits

