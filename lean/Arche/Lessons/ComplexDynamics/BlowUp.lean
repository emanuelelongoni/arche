import Arche.Lessons.ComplexDynamics.MontelTwo
import Arche.Lessons.ComplexDynamics.Shared
import Arche.Lessons.ComplexDynamics.Squares

/-! The images of an open set that meets the Julia set miss at most one number, and the preimages
of a point of the Julia set are dense in it. -/

open Set Metric Polynomial
open Arche.Lessons.ComplexDynamics.FatouJulia Arche.Lessons.ComplexDynamics.Shared
namespace Arche.Lessons.ComplexDynamics.BlowUp

variable {P : ℂ[X]} {U : Set ℂ}

/-- The numbers in none of the sets `P(U), P²(U), …`. -/
def missed (P : ℂ[X]) (U : Set ℂ) : Set ℂ := {c | ∀ n ≥ 1, c ∉ iter P n '' U}

/-- Step 1. Two missed values would make the iterates normal. -/
lemma one_missed (hd : 2 ≤ P.natDegree) (o : IsOpen U) (h : (U ∩ julia P).Nonempty) :
    (missed P U).Subsingleton := by
  intro α hα β hβ
  by_contra ab
  obtain ⟨a, ha, hj⟩ := h
  have N := MontelTwo.montel_two (F := fun n => iter P (n+1)) o ab
    (fun n => (iter_diff (n+1)).differentiableOn)
    (fun n z hz e => hα (n+1) (by omega) ⟨z, hz, e⟩)
    (fun n z hz e => hβ (n+1) (by omega) ⟨z, hz, e⟩) a ha
  exact not_normal hd hj (N.1.mono (subset_univ U))

/-- Step 2. A missed value is its own only preimage, so it has a disc of bounded orbits. -/
lemma missed_not_julia (hd : 2 ≤ P.natDegree) (o : IsOpen U) (h : (U ∩ julia P).Nonempty) {e : ℂ}
    (he : e ∈ missed P U) : e ∉ julia P := by
  have only (w : ℂ) (hw : P.eval w = e) : w = e := by
    refine one_missed hd o h (fun n hn => ?_) he
    rintro ⟨u, hu, rfl⟩
    exact he (n+1) (by omega) ⟨u, hu, by rw [iter_succ, hw]⟩
  obtain ⟨α, -, hα⟩ := only_root hd only
  exact fun hj => hj.2 (disc_of_power hd hα)

lemma preimages_sub (hd : 2 ≤ P.natDegree) (n : ℕ) :
    ∀ w, iter P n w ∈ julia P → w ∈ julia P := by
  induction n with
  | zero => exact fun _ => id
  | succ n h => exact fun w hw => (preimage_julia hd).subset (h _ hw)

/-- The number `0` is missed by all iterates of `z ^ 2` on the disc with centre `1` and radius `1`. -/
lemma missing_zero : (0:ℂ) ∈ missed (X^2) (ball 1 1) := by
  rintro n - ⟨u, hu, e⟩
  rw [Squares.iter_sq] at e
  rw [eq_zero_of_pow_eq_zero e] at hu
  simp at hu

/-- ana.complex-dynamics.blow-up.proof. (a) At most one number is in none of the images `Pⁿ(U)`,
`n ≥ 1`, of an open set that meets the Julia set. (b) The iterated preimages of a point of the
Julia set are in the Julia set and dense in it. -/
theorem blow_up (P : ℂ[X]) (hd : 2 ≤ P.natDegree) :
    (∀ U : Set ℂ, IsOpen U → (U ∩ julia P).Nonempty →
      {c | ∀ n ≥ 1, c ∉ iter P n '' U}.Subsingleton) ∧
    ∀ z ∈ julia P, {w | ∃ n ≥ 1, iter P n w = z} ⊆ julia P ∧
      julia P ⊆ closure {w | ∃ n ≥ 1, iter P n w = z} := by
  refine ⟨fun U o h => one_missed hd o h, fun z hz => ⟨?_, fun z₀ h₀ => ?_⟩⟩
  · rintro w ⟨n, -, rfl⟩
    exact preimages_sub hd n w hz
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have : z ∉ missed P (ball z₀ ε) := fun h => missed_not_julia hd isOpen_ball
      ⟨z₀, mem_ball_self hε, h₀⟩ h hz
    simp only [missed, mem_ofPred_eq, not_forall, not_not] at this
    obtain ⟨n, hn, w, hw, e⟩ := this
    exact ⟨w, ⟨n, hn, e⟩, by rwa [dist_comm]⟩

end Arche.Lessons.ComplexDynamics.BlowUp
