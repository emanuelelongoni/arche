import Arche.Lessons.Degrees.Hierarchy

/-! # Search for each witness in turn (x.logic.degrees.total.solution) -/

noncomputable section
open TauCeti.Oracle.Single Encodable Denumerable
open scoped Classical
namespace Arche.Lessons.Degrees.Total
open Shared Shared2 Oracle Jump Hierarchy

/-- The set `T` of the `e` for which `φ_e(x)` is defined for all `x`. The programs have the oracle `∅`,
which gives the partial functions computable without an oracle. -/
def total : Set ℕ := {e | ∀ x, (phi ∅ e x).Dom}

lemma pi_iff {n : ℕ} {B : Set ℕ} : Pi n B ↔ Form false n (· ∈ B) :=
  ⟨fun h => h.not.of_iff fun _ => not_not.symm, fun h => h.not⟩

/-- Step 1. `e ∈ T` if and only if for all `x` there is `s` such that `φ_e(x)` stops within `s`
steps. -/
theorem pi_total : Pi 2 total :=
  pi_iff.2 (form_forall.2 ⟨_, form_exists.2 ⟨_, form_of_computable decidable_stops 0,
    fun _ => Iff.rfl⟩, fun _ => forall_congr' fun _ => dom_phi_iff⟩)

/-- Step 2. For `B = {x : ∀ y ∃ z R(x, y, z)}` let `h(x)` be a program that on the input `y` searches for
`z` with `R(x, y, z)`. It stops on all inputs `y` exactly if for each `y` there is such a `z`. -/
theorem exists_map {B : Set ℕ} (hB : Pi 2 B) :
    ∃ h : ℕ → ℕ, Computable h ∧ ∀ x, x ∈ B ↔ h x ∈ total := by
  obtain ⟨Q, hQ, hB⟩ := form_forall.1 (pi_iff.1 hB)
  obtain ⟨R, hR, hQ⟩ := form_exists.1 hQ
  have hc : ComputablePred fun q : ℕ × ℕ => R (q.1.unpair, q.2) :=
    decidable_comp (form_zero hR) ((Primrec.unpair.comp .fst).pair .snd).to_comp
  obtain ⟨e, he⟩ := listable_exists (A := ∅) hc.decide.computableIn
  refine ⟨fun x => encode ((ofNat Code e).curry x),
    (Primrec.encode.comp (Code.primrec₂_curry.comp (.const _) .id)).to_comp, fun x => ?_⟩
  refine (hB x).trans (forall_congr' fun y => ?_)
  have hphi : phi ∅ (encode ((ofNat Code e).curry x)) y = phi ∅ e (Nat.pair x y) := by
    rw [phi, phi, ofNat_encode, Code.eval_curry]
  rw [hphi, ← he, hQ]
  simp

/-- Step 3. If `T ≤_T ∅'`, then every `Π_2` set is computable from `∅'`, in particular the complement of
`∅''`. -/
theorem not_red : ¬ total ≤ₜ jump ∅ := by
  intro hT
  have hall (B : Set ℕ) (hB : Pi 2 B) : B ≤ₜ jump ∅ := by
    obtain ⟨h, hh, hB⟩ := exists_map hB
    refine red_iff_computableIn.2 (RecursiveIn.of_eq
      ((red_iff_computableIn.1 hT).comp hh.computableIn) fun x => ?_)
    exact congrArg Part.some (Bool.eq_iff_iff.2 (by rw [chi_iff, chi_iff, hB]))
  obtain ⟨-, hb, hs, hn⟩ := hierarchy 1
  have hcompl : Pi 2 (iter 2)ᶜ := by rwa [Pi, compl_compl]
  exact hn ((hb _).2 (hall _ hcompl)).1

/-- x.logic.degrees.total.solution. (a) `T` is `Π_2`. (b) For each `Π_2` set `B` there is a computable
total `h` with `x ∈ B ↔ h(x) ∈ T`. (c) `T` is not computable from the halting problem. -/
theorem totalSet : Pi 2 total ∧
    (∀ B : Set ℕ, Pi 2 B → ∃ h : ℕ → ℕ, Computable h ∧ ∀ x, x ∈ B ↔ h x ∈ total) ∧
    ¬ total ≤ₜ jump ∅ :=
  ⟨pi_total, fun _ => exists_map, not_red⟩

end Arche.Lessons.Degrees.Total
