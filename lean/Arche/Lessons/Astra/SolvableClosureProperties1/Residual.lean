import Arche.Lessons.Solvable.DerivedSeries
namespace Arche.Lessons.Astra.SolvableClosureProperties1.Residual
open Subgroup
open Arche.Lessons.Solvable.DerivedSeries

theorem certificate (G : Type*) [Group G] [Finite G] :
    ∃ k : ℕ, let R := Subgroup.derivedSeries G k
      R = Subgroup.derivedSeries G (k+1) ∧
      (∀ j, k ≤ j → Subgroup.derivedSeries G j = R) ∧
      ⁅R,R⁆ = R ∧ R.Characteristic ∧
      (∀ P : Subgroup G, ⁅P,P⁆ = P → P ≤ R) ∧
      (∀ N : Subgroup G, ∀ [N.Normal], Group.IsSolvable (G ⧸ N) ↔ R ≤ N) ∧
      R.Normal ∧ Group.IsSolvable (G ⧸ R) ∧ (Group.IsSolvable G ↔ R = ⊥) := by
  classical
  let D := Subgroup.derivedSeries G
  have ex : ∃ m : ℕ, ∃ i, Nat.card (D i) = m := ⟨_,0,rfl⟩
  obtain ⟨k,hk⟩ := Nat.find_spec ex
  have least (j : ℕ) : Nat.card (D k) ≤ Nat.card (D j) := by
    rw [hk]
    exact Nat.find_min' ex ⟨j,rfl⟩
  let R := D k
  have fixed : R = D (k+1) := (Subgroup.eq_of_le_of_card_ge
    (Subgroup.derivedSeries_antitone G (Nat.le_succ k)) (least (k+1))).symm
  have perf : ⁅R,R⁆ = R := fixed.symm
  have stable (j : ℕ) (hj : k ≤ j) : D j = R := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j _ ih =>
      change ⁅D j,D j⁆ = R
      rw [ih,perf]
  have quot (N : Subgroup G) [N.Normal] : Group.IsSolvable (G ⧸ N) ↔ R ≤ N := by
    constructor
    · rintro ⟨m,hm⟩
      rw [← stable (max m k) (le_max_right _ _)]
      exact (Subgroup.derivedSeries_antitone G (le_max_left _ _)).trans (into_kernel N hm)
    · intro h
      refine ⟨k,?_⟩
      rw [← quotient_series]
      exact (R.map_eq_bot_iff).mpr (h.trans_eq (QuotientGroup.ker_mk' N).symm)
  refine ⟨k,fixed,stable,perf,Subgroup.derivedSeries_characteristic G k,?_,quot,
    Subgroup.derivedSeries_normal G k,(quot R).mpr le_rfl,?_⟩
  · intro P hp
    change P ≤ D k
    suffices h : ∀ j, P ≤ D j from h k
    intro j
    induction j with
    | zero => exact le_top
    | succ j ih => exact hp.ge.trans (commutator_mono ih ih)
  · change Group.IsSolvable G ↔ R = ⊥
    rw [eq_bot_iff,← quot]
    exact ⟨fun _ => inferInstance, fun _ =>
      Group.isSolvable_of_surjective QuotientGroup.quotientBot.surjective⟩
end Arche.Lessons.Astra.SolvableClosureProperties1.Residual
