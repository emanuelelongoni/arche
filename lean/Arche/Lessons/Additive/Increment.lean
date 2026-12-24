import Arche.Lessons.Additive.IncrementPartition

/-! Step 4 of nt.additive.increment.proof and the increment lemma. Steps 1 and 2 are in
IncrementFourier.lean, step 3 is in IncrementPartition.lean. -/

open Finset
namespace Arche.Lessons.Additive.Increment

noncomputable section

open IncrementFourier IncrementPartition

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

/-- nt.additive.increment.proof. There is `N₀`, depending only on `δ`, such that for `N ≥ N₀`
every `A ⊆ {1, …, N}` with at least `δN` elements and without `x, x+d, x+2d`, `d ≥ 1`, has
density at least `δ + δ³/112` on a progression of length at least `(δ³/800) √N`. -/
theorem increment (δ : ℝ) (hd : 0 < δ) (_hu : δ ≤ 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A ⊆ Icc 1 N, δ * N ≤ A.card →
      (¬ ∃ x d : ℕ, 1 ≤ d ∧ x ∈ A ∧ x+d ∈ A ∧ x+2*d ∈ A) →
      ∃ a q l : ℕ, 1 ≤ q ∧ prog a q l ⊆ Icc 1 N ∧ δ^3 / 800 * Real.sqrt N ≤ l ∧
        (δ + δ^3 / 112) * l ≤ ((A ∩ prog a q l).card : ℝ) := by
  obtain ⟨N₁, h₁⟩ := lengthBound δ hd
  obtain ⟨N₂, h₂⟩ := exists_nat_gt (4 / δ^3)
  refine ⟨max 1 (max N₁ N₂), fun N hN A sub dense free => ?_⟩
  have one : 1 ≤ N := (le_max_left _ _).trans hN
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂ : (N₂:ℝ) ≤ N := by
    exact_mod_cast (le_max_right N₁ N₂).trans ((le_max_right _ _).trans hN)
  have Np : (0:ℝ) < N := by exact_mod_cast one
  -- the exact density `t = |A|/N`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = A.card / N := ⟨_, rfl⟩
  have card : (A.card : ℝ) = t * N := by rw [ht]; field_simp
  have dt : δ ≤ t := by rwa [ht, le_div_iff₀ Np]
  have tp := hd.trans_le dt
  have t1 : t ≤ 1 := by
    rw [ht, div_le_one Np]
    have := card_le_card sub
    rw [Nat.card_Icc] at this
    exact_mod_cast this
  have cube : δ^3 ≤ t^3 := pow_le_pow_left₀ hd.le dt 3
  have big : 4 / t^3 ≤ N :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) cube).trans (h₂.le.trans hN₂)
  obtain ⟨k, corr⟩ := large N one A sub t tp t1 big free
  have len := h₁ N hN₁ t dt
  set Q := ⌊Real.sqrt N⌋₊ with hQ
  set L := ⌊t^3 / 28 * (Q:ℝ) / (8 * Real.pi)⌋₊ with hL
  have Lpos : 1 ≤ L := by
    have : (0:ℝ) < L := lt_of_lt_of_le (by positivity) len
    exact_mod_cast this
  have η1 : t^3 / 28 ≤ 1 := by
    have : t^3 ≤ 1 := pow_le_one₀ tp.le t1
    linarith
  obtain ⟨S, dis, cover, form⟩ := slowWaves N k (t^3/28) (by positivity) η1 Q L hQ hL Lpos
  have hs : S.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    have : (1:ℕ) ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl, one⟩
    rw [← cover] at this
    simp at this
  obtain ⟨P, hP, gain⟩ := denser A (Icc 1 N) S hs dis cover sub t (t^3/28) tp.le t1
    (by positivity) (by rw [card, Nat.card_Icc]; simp) (wave N k)
    (fun P hP => by
      obtain ⟨a, q, l, hq, hl, _, e, slow⟩ := form P hP
      refine ⟨?_, wave N k a, norm_wave N k a, slow⟩
      rw [← card_pos, e, card_prog a q l hq]
      omega)
    (by rw [Nat.card_Icc]; simpa [hat] using corr)
  obtain ⟨a, q, l, hq, hl, _, rfl, _⟩ := form P hP
  refine ⟨a, q, l, hq, ?_, len.trans (by exact_mod_cast hl), ?_⟩
  · rw [← cover]
    exact subset_biUnion_of_mem (fun P => P) hP
  · rw [card_prog a q l hq] at gain
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg l)) gain
    linarith

end

end Arche.Lessons.Additive.Increment
