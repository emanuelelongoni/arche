import Mathlib

namespace Arche.Lessons.CodesAndInformation.Hamming
open Finset
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {n r : ℕ}
abbrev W (K : Type) (n : ℕ) := Fin n → K

lemma near (y : W K n) (i : Fin n) (c : K) :
    hammingDist y (y - Pi.single i c) ≤ 1 := by
  apply card_le_one.mpr
  have he (j : Fin n) (hj : y j ≠ (y - Pi.single i c : W K n) j) : j = i := by
    by_contra h
    simp [h] at hj
  exact fun a ha b hb => (he a (mem_filter.mp ha).2).trans (he b (mem_filter.mp hb).2).symm

lemma represent [Nonempty (Fin n)] (y x : W K n) (hd : hammingDist y x ≤ 1) :
    ∃ i c, x = y - Pi.single i c := by
  obtain ⟨i,hi⟩ := card_le_one_iff_subset_singleton.mp hd
  refine ⟨i, y i - x i, ?_⟩
  ext j
  by_cases e : j = i
  · simp [e]
  have h : y j = x j := by
    by_contra hj
    exact e (mem_singleton.mp (hi (mem_filter.mpr ⟨mem_univ _,hj⟩)))
  simp [e,h]

omit [Field K] in
lemma middle (x z : W K n) (hd : hammingDist x z ≤ 2) :
    ∃ y, hammingDist y x ≤ 1 ∧ hammingDist y z ≤ 1 := by
  by_cases h : hammingDist x z ≤ 1
  · exact ⟨x, by simp, h⟩
  have he : hammingDist x z = 2 := by omega
  obtain ⟨i,j,_,hij⟩ := card_eq_two.mp he
  let y := Function.update x i (z i)
  refine ⟨y, ?_, ?_⟩
  · apply le_trans (card_le_card (t := {i}) ?_) (by simp)
    intro k hk
    by_contra hn
    simp [y, show k ≠ i by simpa using hn] at hk
  apply le_trans (card_le_card (t := {j}) ?_) (by simp)
  intro k hk
  by_cases e : k = i
  · simp [y,e] at hk
  have hx : x k ≠ z k := by simpa [y,e] using (mem_filter.mp hk).2
  have hh : k ∈ univ.filter (fun l => x l ≠ z l) := mem_filter.mpr ⟨mem_univ k,hx⟩
  rw [hij] at hh
  simpa [e] using hh

/-- prob.codes.hamming.proof. Representatives encoded by unique index and scalar
for each nonzero syndrome. The distance bound includes an attaining pair. -/
theorem certify [Fintype K] (hr : 2 ≤ r) (h : Fin n → W K r)
    (nz : ∀ i, h i ≠ 0)
    (lines : ∀ s : W K r, s ≠ 0 → ∃! a : Fin n × K, s = a.2 • h a.1) :
    let C := LinearMap.ker (Fintype.linearCombination K h)
    Module.finrank K C = n-r ∧
    (∀ y, ∃! x, x ∈ C ∧ hammingDist y x ≤ 1) ∧
    (∀ x ∈ C, ∀ z ∈ C, x ≠ z → 3 ≤ hammingDist x z) ∧
    ∃ x ∈ C, ∃ z ∈ C, hammingDist x z = 3 := by
  let L := Fintype.linearCombination K h
  let C := LinearMap.ker L
  have single (i : Fin n) (c : K) : L (Pi.single i c) = c • h i :=
    Fintype.linearCombination_apply_single _ _ _ _
  have onto : Function.Surjective L := by
    intro s
    by_cases hs : s = 0
    · exact ⟨0, by simp [hs]⟩
    obtain ⟨a,ha,_⟩ := lines s hs
    exact ⟨Pi.single a.1 a.2, (single _ _).trans ha.symm⟩
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto] at rank
  simp at rank
  have hn : 2 ≤ n := by omega
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let _ : Nonempty (Fin n) := ⟨i⟩
  have correction (y : W K n) : ∃! x, x ∈ C ∧ hammingDist y x ≤ 1 := by
    have test (k : Fin n) (c : K) : y - Pi.single k c ∈ C ↔ L y = c • h k := by
      rw [LinearMap.mem_ker, map_sub, single, sub_eq_zero]
    by_cases hy : L y = 0
    · refine ⟨y, ⟨hy, by simp⟩, ?_⟩
      rintro x ⟨hx,hd⟩
      obtain ⟨k,c,rfl⟩ := represent y x hd
      have hc := (test k c).mp hx
      rw [hy, eq_comm, smul_eq_zero] at hc
      simp [hc.resolve_right (nz k)]
    obtain ⟨a,ha,unique⟩ := lines _ hy
    refine ⟨y - Pi.single a.1 a.2, ⟨(test _ _).mpr ha, near _ _ _⟩, ?_⟩
    rintro x ⟨hx,hd⟩
    obtain ⟨k,c,rfl⟩ := represent y x hd
    rw [← unique (k,c) ((test k c).mp hx)]
  have lower (x : W K n) (hx : x ∈ C) (z : W K n) (hz : z ∈ C) (hne : x ≠ z) :
      3 ≤ hammingDist x z := by
    by_contra! hd
    obtain ⟨y,a,b⟩ := middle x z (by omega)
    exact hne ((correction y).unique ⟨hx,a⟩ ⟨hz,b⟩)
  refine ⟨by change Module.finrank K L.ker = n-r; omega, correction, lower, ?_⟩
  let y : W K n := Pi.single i 1 + Pi.single j 1
  have hij : i ≠ j := by simp [i,j]
  have hy : hammingDist y 0 = 2 := by
    apply card_eq_two.mpr
    refine ⟨i,j,hij,?_⟩
    ext k
    by_cases a : k = i
    · simp [a,y,Pi.single_apply,hij]
    by_cases b : k = j <;> simp [y,Pi.single_apply,a,b,hij.symm]
  have hs : L y ≠ 0 := by
    intro hz
    have hh := lower y hz 0 C.zero_mem (by intro e; rw [e,hammingDist_self] at hy; omega)
    omega
  have pair : L y = h i + h j := by simp [y,single]
  obtain ⟨a,ha,_⟩ := lines (L y) hs
  have third : h i + h j = a.2 • h a.1 := pair.symm.trans ha
  let x := y - Pi.single a.1 a.2
  have hx : x ∈ C := by
    change L (y - Pi.single a.1 a.2) = 0
    rw [map_sub,single,pair,third,sub_self]
  have hd : hammingDist y x ≤ 1 := near _ _ _
  have hne : x ≠ 0 := by intro e; rw [e] at hd; omega
  refine ⟨x,hx,0,C.zero_mem, le_antisymm ?_ (lower x hx 0 C.zero_mem hne)⟩
  have := hammingDist_triangle_left x 0 y
  omega
end
end Arche.Lessons.CodesAndInformation.Hamming
