import Arche.Lessons.Next.N12Chains.DieIsRead

/-!
# A row of dice without a beginning

There is a fair die at every integer. All walkers from far away pass through one window of six
places, and the six walkers of a window soon meet. So almost surely all of them visit the place `0`
or none does, and the chance that all do is exactly the limit `2/7` of the certificate `DieIsRead.lean`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory ProbabilityTheory
open Arche.Lessons.Next.N12Chains.DiceRow Arche.Lessons.Next.N12Chains.DieIsRead
noncomputable section
namespace Arche.Lessons.Next.N12Chains.RowWithoutBeginning

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : ℤ → Ω → Fin 6}

/-- `E_N`: the six walkers who begin in the window `-N-5, …, -N` have a common place `≤ 0`. -/
def E (D : ℤ → Ω → Fin 6) (N : ℕ) : Set Ω :=
  {ω | ∃ m ≤ 0, ∀ i, -(N : ℤ) - 5 ≤ i → i ≤ -N → m ∈ visits (row D ω) i}

/-- `B`: for some `N` all walkers from places `≤ -N` visit `0`. -/
def B (D : ℤ → Ω → Fin 6) : Set Ω := {ω | ∃ N : ℕ, ∀ i ≤ -(N : ℤ), 0 ∈ visits (row D ω) i}

omit [MeasurableSpace Ω] in
/-- Steps 1 and 2: if `E_N` happens, each walker from a place `≤ -N` passes through the window and
through the common place, so all of them visit `0` or none does. -/
lemma same {N : ℕ} {ω : Ω} (h : ω ∈ E D N) {i : ℤ} (hi : i ≤ -N) :
    0 ∈ visits (row D ω) i ↔ 0 ∈ visits (row D ω) (-N) := by
  obtain ⟨m, m0, hm⟩ := h
  have through {i : ℤ} (hi : i ≤ -N) : m ∈ visits (row D ω) i := by
    obtain ⟨p, hp, p1, p2⟩ := window (row D ω) (i := i) (n := -N - 5) (by omega)
    exact mem_trans hp (hm p p1 (by omega))
  rw [mem_iff (through hi) m0, mem_iff (through le_rfl) m0]

/-- Step 2: for `N ≥ 3 j` the chance that `E_N` fails is at most `5 (5/6)^j`. -/
lemma fails (h : FairOn μ Set.univ D) {N j : ℕ} (hN : 3 * j ≤ N) :
    μ.real (E D N)ᶜ ≤ 5 * (5 / 6) ^ j := by
  have := h.indep.isProbabilityMeasure
  refine le_trans (measureReal_mono fun ω hω => ?_)
    (no_common (h.mono (Set.subset_univ (Set.Ici (-(N : ℤ) - 5)))) j)
  rintro ⟨m, -, m2, hm⟩
  exact hω ⟨m, by omega, fun i h1 h2 => hm i h1 (by omega)⟩

lemma small : Tendsto (fun j : ℕ => 5 * (5 / 6 : ℝ) ^ j) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (5 / 6 : ℝ)) (by norm_num)
    (by norm_num)).const_mul 5

/-- `q_N`, the chance that the walker from `-N` visits `0`. -/
lemma q_eq (h : FairOn μ Set.univ D) (N : ℕ) :
    μ.real {ω | 0 ∈ visits (row D ω) (-N)} = (P ^ N) 0 0 := by
  rw [← read_chance (h.mono (Set.subset_univ (Set.Ici (-(N : ℤ))))) le_rfl (by omega)
    (x := 0) (by simp) N]
  simp

/-- Step 3: `|P(B) - q_N| ≤ 1 - P(E_N)`. -/
lemma near (h : FairOn μ Set.univ D) (N : ℕ) :
    |μ.real (B D) - μ.real {ω | 0 ∈ visits (row D ω) (-N)}| ≤ μ.real (E D N)ᶜ := by
  have := h.indep.isProbabilityMeasure
  have u1 : B D ⊆ {ω | 0 ∈ visits (row D ω) (-N)} ∪ (E D N)ᶜ := by
    rintro ω ⟨M, hM⟩
    by_cases e : ω ∈ E D N
    · refine Or.inl ((same e (i := -(max M N : ℕ)) (by push_cast; omega)).1 (hM _ (by push_cast; omega)))
    · exact Or.inr e
  have u2 : {ω | 0 ∈ visits (row D ω) (-N)} ⊆ B D ∪ (E D N)ᶜ := by
    intro ω q
    by_cases e : ω ∈ E D N
    · exact Or.inl ⟨N, fun i hi => (same e hi).2 q⟩
    · exact Or.inr e
  have a1 := (measureReal_mono (μ := μ) u1).trans (measureReal_union_le _ _)
  have a2 := (measureReal_mono (μ := μ) u2).trans (measureReal_union_le _ _)
  rw [abs_le]; constructor <;> linarith

/-- The entries of `P ^ k` are multiples of `1 / 6^k`. -/
lemma sixths (k : ℕ) (r s : Fin 6) : ∃ c : ℤ, 6 ^ k * (P ^ k) r s = c := by
  induction k generalizing r with
  | zero => rw [pow_zero, pow_zero, Matrix.one_apply]; split_ifs; exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  | succ k ih =>
    have one (t : Fin 6) : ∃ c : ℤ, 6 * P r t = c := by
      rw [P]; split_ifs
      exacts [⟨1, by norm_num⟩, ⟨6, by norm_num⟩, ⟨0, by norm_num⟩]
    choose f hf using one
    choose g hg using ih
    refine ⟨∑ t, f t * g t, ?_⟩
    rw [pow_succ' P, Matrix.mul_apply, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun t _ => by rw [← hf, ← hg]; ring

/-- The remark: `2/7` is not a multiple of `1 / 6^k`. -/
lemma never (k : ℕ) : (P ^ k) 0 0 ≠ 2 / 7 := by
  intro e
  obtain ⟨c, hc⟩ := sixths k 0 0
  rw [e] at hc
  have h : (2 * 6 ^ k : ℤ) = 7 * c := by
    have : (2 * 6 ^ k : ℝ) = 7 * c := by rw [← hc]; ring
    exact_mod_cast this
  have p : Prime (7 : ℤ) := by norm_num
  rcases p.dvd_or_dvd (Dvd.intro c h.symm) with d | d
  · norm_num at d
  · have := p.dvd_of_dvd_pow d; norm_num at this

/-- x.prob.mixing.row-without-beginning.solution. The dice at all integers are independent and
fair. The last part is the remark that at no finite distance the chance is `2/7`. -/
theorem row_without_beginning (h : FairOn μ Set.univ D) :
    (∀ᵐ ω ∂μ, ∃ N : ℕ, (∀ i ≤ -(N : ℤ), 0 ∈ visits (row D ω) i) ∨
      ∀ i ≤ -(N : ℤ), 0 ∉ visits (row D ω) i) ∧
    μ.real {ω | ∃ N : ℕ, ∀ i ≤ -(N : ℤ), 0 ∈ visits (row D ω) i} = 2 / 7 ∧
    ∀ i ≤ (0 : ℤ), μ.real {ω | 0 ∈ visits (row D ω) i} ≠ 2 / 7 := by
  have := h.indep.isProbabilityMeasure
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · -- the chance that no `E_N` happens is at most the chance that a given one fails
    have z : μ.real (⋃ N, E D N)ᶜ = 0 := by
      refine le_antisymm (ge_of_tendsto' small fun j => ?_) measureReal_nonneg
      exact (measureReal_mono (Set.compl_subset_compl.2 (Set.subset_iUnion _ (3 * j)))).trans
        (fails h le_rfl)
    have z' : ∀ᵐ ω ∂μ, ω ∈ ⋃ N, E D N := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 z
    filter_upwards [z'] with ω hω
    obtain ⟨N, e⟩ := Set.mem_iUnion.1 hω
    refine ⟨N, ?_⟩
    by_cases q : 0 ∈ visits (row D ω) (-N)
    · exact Or.inl fun i hi => (same e hi).2 q
    · exact Or.inr fun i hi c => q ((same e hi).1 c)
  · change μ.real (B D) = 2 / 7
    have lim : Tendsto (fun j : ℕ => (P ^ (3 * j)) 0 0) atTop (𝓝 (2 / 7)) :=
      (limit 0).comp (tendsto_id.const_mul_atTop' (by norm_num))
    have q : Tendsto (fun j : ℕ => (P ^ (3 * j)) 0 0) atTop (𝓝 (μ.real (B D))) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) small)
      rw [Real.norm_eq_abs, abs_sub_comm, ← q_eq h]
      exact (near h (3 * j)).trans (fails h le_rfl)
    exact tendsto_nhds_unique q lim
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, i = -N := ⟨(-i).toNat, by omega⟩
    rw [q_eq h]; exact never N

end Arche.Lessons.Next.N12Chains.RowWithoutBeginning
