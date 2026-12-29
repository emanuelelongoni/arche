import Arche.Lessons.DedekindZeta.SharedCharacters

namespace Arche.Lessons.Astra.NtProgressions2.Alternating

open Filter Finset
open scoped Topology
open Arche.Lessons.AnalyticPrimes.Characters
open Arche.Lessons.DedekindZeta.SharedCharacters

noncomputable def χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma val (n : ℕ) : χ n = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := rfl

lemma ne : χ ≠ 1 := by
  intro h
  have he := val 3
  rw [h, MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide)),
    ZMod.χ₄_nat_three_mod_four (by decide)] at he
  norm_num at he

/-- Only indices 2i contribute, since the partial sums start with χ(1). -/
private lemma even_indices (n : ℕ) :
    partialSums χ (2 * n) 1 = ∑ i ∈ range n, (-1 : ℂ) ^ i / (2 * i + 1) := by
  let S := (range n).image (fun i => 2 * i)
  have sub : S ⊆ range (2 * n) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (by have := mem_range.mp hi; omega)
  unfold partialSums
  rw [← sum_subset sub]
  · unfold S
    rw [sum_image (by intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)]
    refine sum_congr rfl fun i _ => ?_
    have hi : χ (((2 * i : ℕ) : ZMod 4) + 1) = (-1 : ℂ) ^ i := by
      rw [← Nat.cast_succ, val, ZMod.χ₄_eq_neg_one_pow (by omega),
        show (2 * i).succ / 2 = i by omega]
      simp
    rw [hi, Complex.cpow_neg, Complex.cpow_one, div_eq_mul_inv]
    push_cast
    rfl
  · intro k hk hn
    have ho : k % 2 = 1 := by
      by_contra he
      have := mem_range.mp hk
      exact hn (mem_image.mpr ⟨k / 2, mem_range.mpr (by omega), by omega⟩)
    rw [← Nat.cast_succ, val, ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by omega)]
    simp

theorem limit :
    Tendsto (fun n : ℕ => ∑ i ∈ range n, (-1 : ℂ) ^ i / (2 * i + 1))
      atTop (𝓝 (χ.LFunction 1)) := by
  have h := tendsto_LFunction χ ne (s := 1) (by simp)
  exact (h.comp (tendsto_id.const_mul_atTop' (show (0 : ℕ) < 2 by decide))).congr even_indices

end Arche.Lessons.Astra.NtProgressions2.Alternating
