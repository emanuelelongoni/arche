import Mathlib

open Finset
namespace Arche.Lessons.Additive.Increment

noncomputable section

/-- nt.additive.increment.proof, step 1, the Cauchy–Schwarz estimate after
permuting the factors to put the chosen transform first. -/
theorem spectral {ι : Type} (s : Finset ι) (a b c : ι → ℂ) (M B : ℝ)
    (hm : 0 ≤ M) (ha : ∀ i ∈ s, ‖a i‖ ≤ M)
    (hb : ∑ i ∈ s, ‖b i‖^2 ≤ B) (hc : ∑ i ∈ s, ‖c i‖^2 ≤ B) :
    ‖∑ i ∈ s, a i * b i * c i‖ ≤ M * B := by
  have bp : 0 ≤ B := le_trans (by positivity) hb
  calc
    _ ≤ ∑ i ∈ s, ‖a i * b i * c i‖ := norm_sum_le _ _
    _ ≤ M * ∑ i ∈ s, ‖b i‖ * ‖c i‖ := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (ha i hi) (by positivity)
    _ ≤ M * B := by
      apply mul_le_mul_of_nonneg_left _ hm
      refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖b i‖) (fun i => ‖c i‖)).trans ?_
      exact (mul_le_mul (Real.sqrt_le_sqrt hb) (Real.sqrt_le_sqrt hc)
        (by positivity) (by positivity)).trans_eq (Real.mul_self_sqrt bp)

def balance (A : Finset ℕ) (δ : ℝ) (x : ℕ) : ℝ :=
  (if x ∈ A then 1 else 0) - δ

private lemma mass (A P : Finset ℕ) (δ : ℝ) :
    ∑ x ∈ P, balance A δ x = ((A ∩ P).card : ℝ) - δ * P.card := by
  unfold balance
  rw [sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, mul_comm δ]
  rw [show P.filter (· ∈ A) = A ∩ P by ext; simp [and_comm]]

private lemma localBound (P A : Finset ℕ) (δ ε : ℝ) (w : ℕ → ℂ)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) (z : ℂ) (hz : ‖z‖ = 1)
    (hw : ∀ x ∈ P, ‖w x - z‖ ≤ ε) :
    ‖∑ x ∈ P, (balance A δ x : ℂ) * w x‖ ≤
      |∑ x ∈ P, balance A δ x| + ε * P.card := by
  have he : ‖∑ x ∈ P, (balance A δ x : ℂ) * (w x - z)‖ ≤ ε * P.card := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ P, ε := by
        refine sum_le_sum fun x hx => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hb : |balance A δ x| ≤ 1 := by
          unfold balance
          split <;> rw [abs_le] <;> constructor <;> linarith
        exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (hw x hx)
      _ = _ := by simp [mul_comm]
  simp_rw [mul_sub] at he
  rw [sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum] at he
  have h := norm_le_norm_sub_add (∑ x ∈ P, (balance A δ x : ℂ) * w x)
    (((∑ x ∈ P, balance A δ x : ℝ) : ℂ) * z)
  refine h.trans ((add_le_add_left he _).trans ?_)
  rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, add_comm]

/-- nt.additive.increment.proof, step 4. A large correlation on a partition
with slowly varying phases forces a positive density increment. -/
theorem denser (A I : Finset ℕ) (S : Finset (Finset ℕ))
    (hs : S.Nonempty) (dis : (↑S : Set (Finset ℕ)).PairwiseDisjoint (fun P => P))
    (cover : S.biUnion (fun P => P) = I) (sub : A ⊆ I)
    (δ η : ℝ) (hd : 0 ≤ δ) (hu : δ ≤ 1) (hp : 0 < η)
    (density : (A.card : ℝ) = δ * I.card) (w : ℕ → ℂ)
    (slow : ∀ P ∈ S, P.Nonempty ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x ∈ P, ‖w x - z‖ ≤ η/2)
    (corr : η * I.card ≤ ‖∑ x ∈ I, (balance A δ x : ℂ) * w x‖) :
    ∃ P ∈ S, (δ + η/4) * P.card ≤ ((A ∩ P).card : ℝ) := by
  let F (P : Finset ℕ) := ∑ x ∈ P, balance A δ x
  have total : ∑ P ∈ S, (P.card : ℝ) = I.card := by
    exact_mod_cast (card_biUnion dis).symm.trans (congrArg Finset.card cover)
  have zero : ∑ P ∈ S, F P = 0 := by
    unfold F
    rw [← sum_biUnion (t := fun P => P) (f := balance A δ) dis, cover, mass, inter_eq_left.mpr sub, density, sub_self]
  rw [← cover, sum_biUnion dis, cover] at corr
  have bound : η * I.card ≤ ∑ P ∈ S, (|F P| + η/2 * P.card) := by
    refine (corr.trans (norm_sum_le _ _)).trans (sum_le_sum fun P hP => ?_)
    obtain ⟨z,hz,hw⟩ := (slow P hP).2
    exact localBound P A δ _ w hd hu z hz hw
  rw [sum_add_distrib, ← mul_sum, total] at bound
  have ex : ∃ P ∈ S, η/2 * P.card ≤ |F P| + F P := by
    by_contra! h
    have hh := sum_lt_sum_of_nonempty hs h
    rw [sum_add_distrib, zero, ← mul_sum, total] at hh
    linarith
  obtain ⟨P,hP,hf⟩ := ex
  have pos : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr (slow P hP).1
  have nn : 0 ≤ F P := by
    by_contra! hn
    rw [abs_of_neg hn] at hf
    linarith [mul_pos hp pos]
  rw [abs_of_nonneg nn] at hf
  unfold F at hf
  rw [mass] at hf
  exact ⟨P,hP,by linarith⟩

/-- nt.additive.increment.proof, step 2, the numerical deduction from
the seven error terms and the diagonal count. -/
theorem coefficient (N δ M : ℝ) (hn : 0 < N) (hd : 0 < δ)
    (large : 4 / δ^3 ≤ N) (count : δ^3 * N^2 / 2 ≤ N + 7*N*M) :
    δ^3 / 28 * N ≤ M := by
  have h := (div_le_iff₀ (by positivity : 0 < δ^3)).mp large
  apply le_of_mul_le_mul_left _ hn
  linarith [mul_le_mul_of_nonneg_right h hn.le]

/-- nt.additive.increment.proof, final rounding of the progression length.
The threshold works uniformly for actual densities at least δ. -/
theorem lengthBound (δ : ℝ) (hd : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t : ℝ, δ ≤ t →
      δ^3 / 800 * Real.sqrt N ≤
        (⌊t^3 / 28 * (⌊Real.sqrt N⌋₊ : ℝ) / (8 * Real.pi)⌋₊ : ℝ) := by
  obtain ⟨R,hR⟩ := exists_nat_gt ((10 + 6000 / δ^3)^2)
  refine ⟨R,fun N hN t ht => ?_⟩
  have rn : (R:ℝ) ≤ N := by exact_mod_cast hN
  have low := Real.le_sqrt_of_sq_le (hR.le.trans rn)
  have slack : 6000 ≤ (Real.sqrt N - 10) * δ^3 := by
    apply (div_le_iff₀ (by positivity : 0 < δ^3)).mp
    linarith
  let Q : ℝ := ⌊Real.sqrt N⌋₊
  have q : Real.sqrt N < Q + 1 := Nat.lt_floor_add_one _
  have q0 : 0 ≤ Q := by unfold Q; positivity
  have cmp : δ^3 * Q ≤ t^3 * Q :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le ht 3) q0
  let L : ℝ := ⌊t^3 / 28 * Q / (8 * Real.pi)⌋₊
  have l0 : 0 ≤ L := by unfold L; positivity
  have l : t^3 / 28 * Q < (L+1) * (8 * Real.pi) :=
    (div_lt_iff₀ (by positivity : 0 < 8 * Real.pi)).mp (Nat.lt_floor_add_one _)
  change _ ≤ L
  linarith [mul_lt_mul_of_pos_left q (by positivity : 0 < δ^3),
    mul_lt_mul_of_pos_left Real.pi_lt_d4 (by positivity : 0 < L+1),
    pow_pos hd 3]

end

end Arche.Lessons.Additive.Increment
