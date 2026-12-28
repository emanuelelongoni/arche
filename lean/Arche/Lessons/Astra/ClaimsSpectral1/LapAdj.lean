import Arche.Lessons.Astra.ClaimsSpectral1.Lap
namespace Arche.Lessons.Astra.ClaimsSpectral1.LapAdj
open Matrix SimpleGraph Finset Lap
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma eigen (i : V) : v (adj G) i ⬝ᵥ G.adjMatrix ℝ *ᵥ v (adj G) i = (adj G).eigenvalues i := by
  rw [diagonal (adj G), dotProduct_smul, unit, smul_eq_mul, mul_one]

lemma bound (i : V) : (adj G).eigenvalues i ≤ G.maxDegree := by
  let x := v (adj G) i
  have h := (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
  rw [star_trivial, lapMatrix, sub_mulVec, dotProduct_sub] at h
  rw [← eigen]
  refine (sub_nonneg.mp h).trans ?_
  rw [dotProduct_mulVec_degMatrix]
  calc
    _ ≤ ∑ j, (G.maxDegree : ℝ) * (x j * x j) := by
      apply sum_le_sum
      intro j _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree_le_maxDegree j) (mul_self_nonneg _)
    _ = _ := by rw [← mul_sum, show ∑ j, x j * x j = 1 from unit _ _, mul_one]

lemma abs_bound (L : ℝ) (hL : ∀ i, (adj G).eigenvalues i ≤ L) (i : V) :
    |(adj G).eigenvalues i| ≤ L := by
  let x := v (adj G) i
  let y := fun j => |x j|
  rw [← eigen]
  have hy : y ⬝ᵥ y = 1 := (sqmass x).trans (unit _ _)
  calc
    _ ≤ y ⬝ᵥ G.adjMatrix ℝ *ᵥ y := by
      rw [dotProduct_mulVec_adjMatrix, dotProduct_mulVec_adjMatrix]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      split_ifs <;> simp [abs_mul,y,x]
    _ ≤ _ := by simpa only [hy,mul_one] using upper (adj G) y L hL

def walks (k : ℕ) : ℕ := ∑ i, ∑ j, Fintype.card {p : G.Walk i j | p.length = k}

lemma count (k : ℕ) : (walks G k : ℝ) = (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ ^ k) *ᵥ 1 := by
  simp [walks, dotProduct, mulVec, adjMatrix_pow_apply_eq_card_walk]

theorem largest_number [Nonempty V] (L : ℝ)
    (hL : IsGreatest (Set.range (adj G).eigenvalues) L) :
    (∑ i, (G.degree i : ℝ)) / Fintype.card V ≤ L ∧ L ≤ G.maxDegree ∧
    ∀ k : ℕ, 1 ≤ k → (walks G k : ℝ) ≤ Fintype.card V * L ^ k := by
  have hu (i) := hL.2 (Set.mem_range_self i)
  obtain ⟨i,hi⟩ := hL.1
  refine ⟨?_, hi ▸ bound G i, ?_⟩
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card V)).mpr
    have h := upper (adj G) 1 L hu
    rw [ones, dotProduct_mulVec_adjMatrix] at h
    simpa [degree_eq_sum_if_adj] using h
  · intro k _
    rw [count, power (adj G), mul_comm (Fintype.card V : ℝ), ← ones (V := V),
      ← mass (adj G) 1, mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_bound G L hu j) k)) (sq_nonneg _)

theorem party {d : ℕ} (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (s : ℝ) (hs : IsLeast (Set.range (adj G).eigenvalues) (-s))
    (S : Finset V) (hi : G.IsIndepSet S) :
    (S.card : ℝ) ≤ Fintype.card V * s / (d+s) := by
  have hl (i) := hs.2 (Set.mem_range_self i)
  obtain ⟨j,_⟩ := hs.1
  have hs' : 0 ≤ s := by
    have h := ray (adj G) (Pi.single j 1) (-s) hl
    simpa [dotProduct_single, single_dotProduct, mulVec_single, adjMatrix_apply] using h
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  apply (le_div_iff₀ (by positivity : (0:ℝ) < d+s)).mpr
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  let x : V → ℝ := fun i => if i ∈ S then 1 else 0
  have hx : x ⬝ᵥ x = S.card := (centered S).1
  have hx' : x ⬝ᵥ 1 = S.card := (centered S).2
  have ha : G.adjMatrix ℝ *ᵥ 1 = (d : ℝ) • (1 : V → ℝ) := by
    funext i
    exact (adjMatrix_mulVec_const_apply_of_regular (v := i) (a := (1:ℝ)) reg)
  have hz : x ⬝ᵥ G.adjMatrix ℝ *ᵥ x = 0 := by
    rw [dotProduct_mulVec_adjMatrix]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro k _
    by_cases hik : G.Adj i k
    · have bad : i ∈ S → k ∈ S → False := fun h1 h2 =>
        (G.isIndepSet_iff.mp hi) h1 h2 hik.ne hik
      simp only [x]
      split_ifs <;> simp_all
    · simp [hik]
  let N := (Fintype.card V : ℝ)
  let m := (S.card : ℝ)
  have e := ray (adj G) (N • x - m • (1 : V → ℝ)) (-s) hl
  have h1 : (1 : V → ℝ) ⬝ᵥ G.adjMatrix ℝ *ᵥ x = (d:ℝ) * S.card := by
    rw [sym (adj G), ha, smul_dotProduct, dotProduct_comm, hx', smul_eq_mul]
  simp only [mulVec_sub, mulVec_smul, ha, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hx,hx',hz,h1,dotProduct_comm (1 : V → ℝ) x,ones] at e
  have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  have hm : 0 < m := by unfold m; exact_mod_cast card_pos.mpr he
  apply le_of_mul_le_mul_left _ (mul_pos hN hm)
  dsimp [N,m] at *
  linarith

end
end Arche.Lessons.Astra.ClaimsSpectral1.LapAdj
