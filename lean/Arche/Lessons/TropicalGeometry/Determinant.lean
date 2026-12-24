import Arche.Lessons.TropicalGeometry.Univariate
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Order.Compact

namespace Arche.Lessons.TropicalGeometry.Determinant

open Finset Equiv Filter Topology Univariate

variable {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

/-- The tropical determinant: the least total cost `∑ i, a_{i σ(i)}`. -/
noncomputable def tdet : ℝ :=
  (univ : Finset (Perm (Fin (n + 1)))).inf' univ_nonempty fun σ => ∑ i, M i (σ i)

/-- Admissible prices. -/
def Adm (y z : Fin (n + 1) → ℝ) : Prop := ∀ i j, y i + z j ≤ M i j

/-- The sum of all prices. -/
def total (y z : Fin (n + 1) → ℝ) : ℝ := ∑ i, y i + ∑ j, z j

variable {M}

theorem total_perm (y z : Fin (n + 1) → ℝ) (σ : Perm (Fin (n + 1))) :
    total y z = ∑ i, (y i + z (σ i)) := by
  rw [total, sum_add_distrib, Equiv.sum_comp σ z]

/-- Step 1. Prices are lower bounds. -/
theorem lower {y z : Fin (n + 1) → ℝ} (h : Adm M y z) (σ : Perm (Fin (n + 1))) :
    total y z ≤ ∑ i, M i (σ i) := by
  rw [total_perm y z σ]
  exact sum_le_sum fun i _ => h i (σ i)

/-- Adding `t` to all `y i` and subtracting it from all `z j` changes nothing. -/
theorem shift {y z : Fin (n + 1) → ℝ} (h : Adm M y z) (t : ℝ) :
    Adm M (fun i => y i + t) (fun j => z j - t) ∧
      total (fun i => y i + t) (fun j => z j - t) = total y z := by
  refine ⟨fun i j => by linarith [h i j], ?_⟩
  simp only [total, sum_add_distrib, sum_sub_distrib]
  ring

/-- If the total is at least `s₀`, each sum `y i + z j` is bounded below. -/
theorem bounded {y z : Fin (n + 1) → ℝ} (h : Adm M y z) {s₀ : ℝ} (hs : s₀ ≤ total y z)
    (i j : Fin (n + 1)) : s₀ - ∑ h ∈ univ.erase i, M h (swap i j h) ≤ y i + z j := by
  have h1 := total_perm y z (swap i j)
  rw [← add_sum_erase _ _ (mem_univ i), swap_apply_left] at h1
  have h2 : ∑ h ∈ univ.erase i, (y h + z (swap i j h)) ≤
    ∑ h ∈ univ.erase i, M h (swap i j h) := sum_le_sum fun k _ => h k _
  linarith

/-- Step 2. Best prices exist. -/
theorem best (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ∃ y z, Adm M y z ∧ ∀ y' z', Adm M y' z' → total y' z' ≤ total y z := by
  -- an admissible pair: `z = 0` and all `y i` equal to the smallest entry
  obtain ⟨p, -, hp⟩ := (univ : Finset (Fin (n + 1) × Fin (n + 1))).exists_min_image
    (fun p => M p.1 p.2) univ_nonempty
  have h0 : Adm M (fun _ => M p.1 p.2) (fun _ => 0) := fun i j => by
    simpa using hp (i, j) (mem_univ _)
  set s₀ := total (n := n) (fun _ => M p.1 p.2) (fun _ => 0) with hs₀
  let L : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => s₀ - ∑ h ∈ univ.erase i, M h (swap i j h)
  let P : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
    {w | Adm M w.1 w.2 ∧ w.1 0 = 0 ∧ s₀ ≤ total w.1 w.2}
  have hc : Continuous fun w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => total w.1 w.2 := by
    unfold total; fun_prop
  have closed : IsClosed P := by
    have e : P = (⋂ i, ⋂ j, {w | w.1 i + w.2 j ≤ M i j}) ∩
        ({w | w.1 0 = 0} ∩ {w | s₀ ≤ total w.1 w.2}) := by
      ext w; simp [P, Adm]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le continuous_const hc))
  have sub : P ⊆ Set.Icc (fun i => L i 0 - M 0 0, fun j => L 0 j)
      (fun i => M i 0 - L 0 0, fun j => M 0 j) := by
    rintro ⟨y, z⟩ ⟨ha, hy, hs⟩
    have ha : Adm M y z := ha
    have hy : y 0 = 0 := hy
    have lo : ∀ i j, L i j ≤ y i + z j := bounded ha hs
    have z1 : ∀ j, L 0 j ≤ z j := fun j => by have := lo 0 j; rwa [hy, zero_add] at this
    have z2 : ∀ j, z j ≤ M 0 j := fun j => by have := ha 0 j; rwa [hy, zero_add] at this
    exact ⟨⟨fun i => by have := lo i 0; have := z2 0; simp only; linarith, z1⟩,
      ⟨fun i => by have := ha i 0; have := z1 0; simp only; linarith, z2⟩⟩
  have normal : ∀ y z, Adm M y z → s₀ ≤ total y z →
      ∃ w ∈ P, total w.1 w.2 = total y z := fun y z h hs => by
    obtain ⟨h1, h2⟩ := shift h (-y 0)
    exact ⟨(_, _), ⟨h1, by simp, h2 ▸ hs⟩, h2⟩
  obtain ⟨w₀, hw₀, -⟩ := normal _ _ h0 le_rfl
  obtain ⟨w, hw, hmax⟩ := (isCompact_Icc.of_isClosed_subset closed sub).exists_isMaxOn
    ⟨w₀, hw₀⟩ hc.continuousOn
  refine ⟨w.1, w.2, hw.1, fun y z h => ?_⟩
  rcases le_total s₀ (total y z) with hs | hs
  · obtain ⟨w', hw', e⟩ := normal y z h hs
    exact e ▸ hmax hw'
  · exact hs.trans hw.2.2

/-- Step 3. Best prices allow a perfect assignment, by Hall's theorem. -/
theorem perfect {y z : Fin (n + 1) → ℝ} (h : Adm M y z)
    (hmax : ∀ y' z', Adm M y' z' → total y' z' ≤ total y z) :
    ∃ σ : Perm (Fin (n + 1)), ∀ i, y i + z (σ i) = M i (σ i) := by
  classical
  let tight : Fin (n + 1) → Finset (Fin (n + 1)) := fun i => univ.filter fun j => y i + z j = M i j
  by_contra hno
  have hall : ¬ ∀ X : Finset (Fin (n + 1)), X.card ≤ (X.biUnion tight).card := by
    intro hX
    obtain ⟨f, hf, ht⟩ := (all_card_le_biUnion_card_iff_exists_injective tight).1 hX
    exact hno ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf),
      fun i => (mem_filter.1 (ht i)).2⟩
  push Not at hall
  obtain ⟨X, hX⟩ := hall
  set N := X.biUnion tight with hN
  have strict : ∀ i ∈ X, ∀ j, j ∉ N → y i + z j < M i j := fun i hi j hj =>
    lt_of_le_of_ne (h i j) fun e => hj (mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, e⟩⟩)
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, y i + z j < M i j → y i + z j + ε ≤ M i j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : y i + z j < M i j
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hij)] with ε hε _
      linarith [hε.2]
    · exact Eventually.of_forall fun ε hc => absurd hc hij
  obtain ⟨ε, hε, pos⟩ := (small.and self_mem_nhdsWithin).exists
  have pos : 0 < ε := pos
  have better := hmax (fun i => y i + if i ∈ X then ε else 0) (fun j => z j - if j ∈ N then ε else 0)
    fun i j => by
      have hij := h i j
      by_cases hi : i ∈ X <;> by_cases hj : j ∈ N <;> simp only [hi, hj, ite_true, ite_false]
      · linarith
      · linarith [hε i j (strict i hi j hj)]
      · linarith
      · linarith
  have hlt : (N.card : ℝ) < X.card := by exact_mod_cast hX
  simp only [total, sum_add_distrib, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const,
    nsmul_eq_mul] at better
  nlinarith

/-- geo.tropical.determinant.proof. (a) The tropical determinant is the largest value, and it is
attained, of `∑ y i + ∑ z j` for real prices with `y i + z j ≤ a_{ij}`. (b) It bounds the valuation
of a determinant from below, with equality if the minimum is attained for only one permutation. -/
theorem determinant (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsGreatest {s | ∃ y z : Fin (n + 1) → ℝ, (∀ i j, y i + z j ≤ M i j) ∧
      s = ∑ i, y i + ∑ j, z j} (tdet M) ∧
    ∀ {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
      (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K), (∀ i j, v (B i j) = (M i j : WithTop ℝ)) →
      (tdet M : WithTop ℝ) ≤ v B.det ∧
      ((∃! σ : Perm (Fin (n + 1)), ∑ i, M i (σ i) = tdet M) →
        v B.det = (tdet M : WithTop ℝ)) := by
  have below : ∀ σ : Perm (Fin (n + 1)), tdet M ≤ ∑ i, M i (σ i) := fun σ => inf'_le _ (mem_univ σ)
  refine ⟨?_, ?_⟩
  · -- Step 4
    have le : ∀ y z, Adm M y z → total y z ≤ tdet M := fun y z h => le_inf' _ _ fun σ _ => lower h σ
    refine ⟨?_, ?_⟩
    · obtain ⟨y, z, h, hmax⟩ := best M
      obtain ⟨σ, hσ⟩ := perfect h hmax
      refine ⟨y, z, h, le_antisymm ?_ (le y z h)⟩
      calc tdet M ≤ ∑ i, M i (σ i) := below σ
        _ = total y z := by rw [total_perm y z σ]; exact sum_congr rfl fun i _ => (hσ i).symm
    · rintro _ ⟨y, z, h, rfl⟩
      exact le y z h
  · -- Step 5
    intro K _ v B hB
    have hv : ∀ σ : Perm (Fin (n + 1)),
        v ((Perm.sign σ : ℤ) * ∏ i, B (σ i) i) = ((∑ i, M i (σ⁻¹ i) : ℝ) : WithTop ℝ) := by
      intro σ
      have hs : v (((Perm.sign σ : ℤ) : K)) = 0 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, v.map_neg]
      rw [v.map_mul, hs, zero_add, val_prod, WithTop.coe_sum, ← Equiv.sum_comp σ⁻¹]
      exact sum_congr rfl fun i _ => by rw [hB]; simp
    rw [Matrix.det_apply']
    refine ⟨v.map_le_sum fun σ _ => ?_, ?_⟩
    · rw [hv, WithTop.coe_le_coe]; exact below _
    · rintro ⟨σ, hσ, huniq⟩
      have h1 := hv σ⁻¹
      rw [inv_inv, hσ] at h1
      rw [val_sum_of_lt v univ _ σ⁻¹ (mem_univ _), h1]
      intro τ _ hne
      rw [h1, hv, WithTop.coe_lt_coe]
      exact lt_of_le_of_ne (below _) fun e => hne (by rw [← huniq τ⁻¹ e.symm, inv_inv])

end Arche.Lessons.TropicalGeometry.Determinant
