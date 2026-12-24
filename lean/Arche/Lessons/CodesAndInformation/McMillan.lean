import Mathlib
import Arche.Lessons.FiniteChance.SourceCoding

namespace Arche.Lessons.CodesAndInformation.McMillan
open Finset Real
open FiniteChance.SourceCoding (code cost chooseCode)
noncomputable section
open scoped Classical
variable {I : Type}

variable [Fintype I]

open Filter Topology
variable {A : Type} [Fintype A]

def joinWords (w : I → List A) (s : List I) := (s.map w).flatten

private lemma powerBound (w : I → List A) (ud : Function.Injective (joinWords w))
    (q : ℝ) (hq : q = Fintype.card A) (pos : 0 < q) (k : ℕ) (hk : 1 ≤ k) :
    (∑ i, (q⁻¹) ^ (w i).length)^k ≤ (k : ℝ) * (univ.sup fun i => (w i).length : ℕ) := by
  let L := univ.sup fun i => (w i).length
  let word (f : Fin k → I) := joinWords w (List.ofFn f)
  let len (f : Fin k → I) := (word f).length
  have lengthSum (f : Fin k → I) : len f = ∑ j, (w (f j)).length := by
    simp [len, word, joinWords, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [Fintype.sum_pow]
  have expansion : (∑ f : Fin k → I, ∏ i, q⁻¹ ^ (w (f i)).length) =
      ∑ f : Fin k → I, q⁻¹ ^ len f := by
    apply sum_congr rfl
    intro f _
    rw [lengthSum, prod_pow_eq_pow_sum]
  rw [expansion]
  have inject : Function.Injective word := fun _ _ e => List.ofFn_injective (ud e)
  have nonempty (i : I) : 1 ≤ (w i).length := by
    by_contra! h
    have e : w i = [] := List.length_eq_zero_iff.mp (by omega)
    have bad : [i] = [] := ud (by simp [joinWords, e])
    contradiction
  have rangeLen : Set.MapsTo len (↑(univ : Finset (Fin k → I))) (↑(Icc 1 (k*L))) := by
    intro f _
    rw [mem_coe, mem_Icc, lengthSum]
    constructor
    · exact hk.trans (by simpa using sum_le_sum (s := univ) (fun j _ => nonempty (f j)))
    · simpa using sum_le_sum (s := univ) (fun j _ =>
        show (w (f j)).length ≤ L from le_sup (f := fun i => (w i).length) (mem_univ (f j)))
  rw [← sum_fiberwise_of_maps_to rangeLen]
  calc
    _ ≤ ∑ _m ∈ Icc 1 (k*L), (1 : ℝ) := by
      apply sum_le_sum
      intro m _
      let t := univ.filter fun f => len f = m
      let enc (f : ↥t) : List.Vector A m := ⟨word f, (mem_filter.mp f.property).2⟩
      have count' := Fintype.card_le_of_injective enc
        (fun _ _ h => Subtype.ext (inject (congrArg Subtype.val h)))
      rw [Fintype.card_coe, card_vector] at count'
      have bound : (#t : ℝ) ≤ q ^ m := by rw [hq]; exact_mod_cast count'
      change ∑ f ∈ t, q⁻¹ ^ len f ≤ 1
      rw [sum_congr rfl (g := fun _ => q⁻¹ ^ m)
        (fun f hf => by rw [(mem_filter.mp hf).2]), sum_const, nsmul_eq_mul, inv_pow,
        ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
      exact bound
    _ = _ := by simp [Nat.card_Icc, L]

/-- prob.codes.mcmillan.proof. Karush's power bound and the binary prefix realization. -/
theorem mcmillan (w : I → List A) (ud : Function.Injective (joinWords w))
    (hq : 2 ≤ Fintype.card A) :
    (∑ i, ((Fintype.card A : ℝ)⁻¹) ^ (w i).length) ≤ 1 ∧
    (Fintype.card A = 2 → ∃ v, code univ (fun i => (w i).length) v) := by
  let q : ℝ := Fintype.card A
  let L : ℝ := ↑(univ.sup fun i => (w i).length)
  let s := ∑ i, q⁻¹ ^ (w i).length
  have pos : 0 < q := by unfold q; exact_mod_cast (by omega : 0 < Fintype.card A)
  have bound : s ≤ 1 := by
    by_contra! h
    have lim := (tendsto_pow_const_div_const_pow_of_one_lt 1 h).mul_const L
    rw [zero_mul] at lim
    obtain ⟨k, hk, small⟩ := ((eventually_ge_atTop 1).and
      (lim.eventually (gt_mem_nhds zero_lt_one))).exists
    change (k : ℝ)^1 / s^k * L < 1 at small
    rw [pow_one, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul] at small
    exact small.not_ge (powerBound w ud q rfl pos k hk)
  refine ⟨bound, fun two => chooseCode _ _ ?_⟩
  unfold s q at bound
  simpa [two, cost, inv_pow] using bound
end
end Arche.Lessons.CodesAndInformation.McMillan
