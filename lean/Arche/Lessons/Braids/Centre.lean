import Arche.Lessons.Braids.NormalForm

/-! # The centre of the braid group -/

namespace Arche.Lessons.Braids.Centre

open Equiv Simple Garside NormalForm

variable {n : ℕ}

/-! ### Step 1: the half twist divides -/

/-- A property of the generators that passes to neighbours holds for all generators. -/
lemma reach (P : Fin (n - 1) → Prop) (i : Fin (n - 1)) (hi : P i)
    (h : ∀ i j : Fin (n - 1), i.val + 1 = j.val ∨ j.val + 1 = i.val → P i → P j) (j) : P j := by
  have up : ∀ d (i j : Fin (n - 1)), j.val = i.val + d → (P i ↔ P j) := by
    intro d
    induction d with
    | zero => intro i j e; rw [Fin.ext (by omega : i.val = j.val)]
    | succ d ih =>
      intro i j e
      have hj := j.isLt
      rw [ih i ⟨i.val + d, by omega⟩ rfl]
      exact ⟨h _ _ (Or.inl (by simp; omega)), h _ _ (Or.inr (by simp; omega))⟩
  rcases le_total i.val j.val with c | c
  · exact (up (j.val - i.val) i j (by omega)).1 hi
  · exact (up (i.val - j.val) j i (by omega)).2 hi

/-- If all `sᵢ` are prefixes of `w`, then `w⁻¹` is decreasing and `w = w₀`. -/
lemma eq_w0_of_pre {w : Perm (Fin n)} (h : ∀ i, Pre (s i) w) : w = w0 n := by
  have : w * w0 n = 1 := by
    by_contra ne
    obtain ⟨i, k⟩ := exists_s_pre ne
    have h := h i
    rw [s_pre] at h k
    change Fin.rev (w⁻¹ (hi i)) < Fin.rev (w⁻¹ (lo i)) at k
    exact h.not_gt (Fin.rev_lt_rev.1 k)
  have sq : w0 n * w0 n = 1 := Equiv.ext fun a => Fin.rev_rev a
  rw [← mul_one w, ← sq, ← mul_assoc, this, one_mul]

/-- Step 1. (That `τ` is a permutation is not needed; for `n = 2` the statement holds as well.) -/
lemma half_dvd {z : Positive n} (hz : z ≠ 1) (τ : Fin (n - 1) → Fin (n - 1))
    (h : ∀ i, pσ i * z = z * pσ (τ i)) : pΔ n ∣ z := by
  have all : ∀ j, pσ j ∣ z := by
    obtain ⟨i, hi⟩ := exists_σ_dvd hz
    refine reach (fun j => pσ j ∣ z) i hi fun i j hij hi => ?_
    have h1 : pσ i ∣ pσ j * z := by rw [h j]; exact hi.mul_right _
    obtain ⟨y, hy⟩ := dl_dvd (i := j) (j := i) ⟨z, rfl⟩ h1
    have ht : t j i = pσ i * pσ j := by
      rw [t_eq]
      rcases hij with c | c
      · rw [(dlTail_near c).2]; simp
      · rw [(dlTail_near c).1]; simp
    rw [r_dl, mul_assoc] at hy
    have hy := cancel_left hy
    rw [ht, mul_assoc] at hy
    -- `z = σᵢσⱼy`
    have h2 : pσ i * z = pσ i * (pσ j * (y * pσ (τ i))) := by
      rw [h i]; nth_rw 1 [hy]; simp only [mul_assoc]
    exact ⟨_, cancel_left h2⟩
  obtain ⟨w, hw, top⟩ := exists_alpha z
  have : w = w0 n := eq_w0_of_pre fun i => top _ (by rw [r_s]; exact all i)
  rwa [this] at hw

/-! ### Step 2: the centre -/

/-- `2ℓ(w₀) = n(n-1)`. -/
lemma two_ell_w0 (n : ℕ) : 2 * ell (w0 n) = n * (n - 1) := by
  rw [← card_D]
  have : D (w0 n) = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨a, b⟩
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
    change (a < b ∧ Fin.rev b < Fin.rev a) ∨ (b < a ∧ Fin.rev a < Fin.rev b) ↔ _
    rw [Fin.rev_lt_rev, Fin.rev_lt_rev, and_self, and_self]
    exact lt_or_lt_iff_ne
  rw [this, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub, mul_one]

lemma e_full (n : ℕ) : e (Δ n ^ 2) = n * (n - 1 : ℕ) := by
  rw [e_pow, Δ, e_toBraid, pΔ, len_r]
  exact_mod_cast two_ell_w0 n

lemma e_full_ne (hn : 2 ≤ n) : e (Δ n ^ 2) ≠ 0 := by
  rw [e_full]
  have : n * (n - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  exact_mod_cast this

lemma infinite_order (hn : 2 ≤ n) : Function.Injective fun k : ℤ => (Δ n ^ 2) ^ k := by
  intro k l h
  have h := congrArg e h
  simp only [e_zpow] at h
  exact mul_right_cancel₀ (e_full_ne hn) h

lemma pσ_injective : Function.Injective (pσ (n := n)) := by
  intro i j h
  have h := congrArg (pp n) h
  rw [pp_pσ, pp_pσ] at h
  have h1 : (s i (lo i)).val = (s j (lo i)).val := by rw [h]
  rw [s_lo, s_val, hi_val] at h1
  apply Fin.ext
  by_contra ne
  rw [ite_eq_right (show (lo i).val ≠ j.val from ne)] at h1
  by_cases c : (lo i).val = j.val + 1
  · rw [ite_eq_left c] at h1; rw [lo_val] at c; omega
  · rw [ite_eq_right c, lo_val] at h1; omega

/-- A positive braid that commutes with all generators is a power of `Δ²`. -/
lemma central_positive (hn : 3 ≤ n) (N : ℕ) (z : Positive n) (hz : len z = N)
    (h : ∀ i, pσ i * z = z * pσ i) : ∃ k : ℕ, z = (pΔ n ^ 2) ^ k := by
  induction N using Nat.strong_induction_on generalizing z with
  | _ N ih =>
    by_cases h1 : z = 1
    · exact ⟨0, by simp [h1]⟩
    obtain ⟨y, rfl⟩ := half_dvd h1 id h
    have hy (i : Fin (n - 1)) : pσ i * y = y * pσ i.rev := by
      have := h i.rev
      rw [← mul_assoc, σ_pΔ, Fin.rev_rev, mul_assoc, mul_assoc] at this
      exact cancel_left this
    have y1 : y ≠ 1 := by
      rintro rfl
      have := pσ_injective (by simpa using hy ⟨0, by omega⟩)
      have := congrArg Fin.val this
      rw [Fin.val_rev] at this
      simp only at this; omega
    obtain ⟨y', rfl⟩ := half_dvd y1 Fin.rev hy
    have pos : ell (w0 n) ≠ 0 := fun q => w0_ne_one (by omega) (ell_eq_zero q)
    rw [len_mul, len_mul, pΔ, len_r] at hz
    have comm (i : Fin (n - 1)) := (full_comm (pσ i)).eq
    obtain ⟨k, hk⟩ := ih (len y') (by omega) y' rfl fun i => by
      apply cancel_left (x := pΔ n ^ 2)
      have := h i
      rw [← mul_assoc (pΔ n), ← pow_two] at this
      rw [← mul_assoc, comm, mul_assoc, this, mul_assoc]
    exact ⟨k + 1, by rw [← mul_assoc, ← pow_two, hk, pow_succ' (pΔ n ^ 2)]⟩

lemma centre_eq (hn : 3 ≤ n) : Subgroup.center (Braid n) = Subgroup.zpowers (Δ n ^ 2) := by
  apply le_antisymm
  · intro z hz
    rw [Subgroup.mem_center_iff] at hz
    obtain ⟨k, x, rfl⟩ := exists_frac z
    have hx (i) : pσ i * x = x * pσ i := by
      apply toBraid_injective
      have := hz (σ i)
      have c := ((Δ_sq_comm (σ i)).inv_left.pow_left k).eq
      rw [← mul_assoc, ← c, mul_assoc, mul_assoc] at this
      rw [map_mul, map_mul, toBraid_pσ]
      exact mul_left_cancel this
    obtain ⟨l, rfl⟩ := central_positive hn _ x rfl hx
    rw [map_pow, map_pow, ← Δ]
    exact mul_mem (pow_mem (inv_mem (Subgroup.mem_zpowers _)) _) (pow_mem (Subgroup.mem_zpowers _) _)
  · rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
    exact fun b => (Δ_sq_comm b).eq.symm

/-! ### Step 3: the full twist -/

/-- `σ` with natural numbers as indices, and `1` outside the range. -/
def g (n k : ℕ) : Braid n := if h : k < n - 1 then σ ⟨k, h⟩ else 1

/-- The product of `m` neighbours, beginning with the index `a`. -/
def P (n a m : ℕ) : Braid n := ((List.range' a m).map (g n)).prod

lemma g_far {i j : ℕ} (h : i + 2 ≤ j) : Commute (g n i) (g n j) := by
  unfold g
  split_ifs
  · exact σ_far _ _ h
  all_goals simp

lemma g_near {i : ℕ} (h : i + 1 < n - 1) :
    g n i * g n (i + 1) * g n i = g n (i + 1) * g n i * g n (i + 1) := by
  unfold g
  rw [dite_eq_left (by omega), dite_eq_left h]
  exact σ_near _ _ rfl

lemma P_succ (a m : ℕ) : P n a (m + 1) = g n a * P n (a + 1) m := by simp [P, List.range'_succ]
lemma P_add (a m k : ℕ) : P n a (m + k) = P n a m * P n (a + m) k := by
  rw [P, ← List.range'_append_1, List.map_append, List.prod_append]; rfl

/-- `δ = σ₁σ₂⋯σₙ₋₁`. -/
def δ (n : ℕ) : Braid n := ((List.finRange (n - 1)).map σ).prod

lemma δ_eq (n : ℕ) : δ n = P n 0 (n - 1) := by
  unfold δ P
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have : i < n - 1 := by simpa using h1
    simp [g, this]

lemma δ_eq' {m : ℕ} (h : n - 1 = m) : δ n = P n 0 m := (δ_eq n).trans (congrArg (P n 0) h)

/-- `δσᵢ = σᵢ₊₁δ`. -/
lemma δ_g {i : ℕ} (h : i + 1 < n - 1) : δ n * g n i = g n (i + 1) * δ n := by
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = i + (m + 1 + 1) := ⟨n - 1 - i - 2, by omega⟩
  have c1 : Commute (P n (i + 1 + 1) m) (g n i) := by
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range'_1] at hk
    exact (g_far (by omega)).symm
  have c2 : Commute (g n (i + 1)) (P n 0 i) := by
    refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range'_1] at hk
    exact (g_far (by omega)).symm
  rw [δ_eq' hm, P_add, zero_add, P_succ, P_succ]
  calc _ = P n 0 i * (g n i * g n (i + 1) * (P n (i + 1 + 1) m * g n i)) := by group
    _ = P n 0 i * (g n i * g n (i + 1) * g n i) * P n (i + 1 + 1) m := by rw [c1.eq]; group
    _ = (P n 0 i * g n (i + 1)) * (g n i * g n (i + 1) * P n (i + 1 + 1) m) := by
        rw [g_near h]; group
    _ = _ := by rw [← c2.eq]; group

lemma δ_P (m : ℕ) (a : ℕ) (h : a + m < n - 1) : δ n * P n a m = P n (a + 1) m * δ n := by
  induction m generalizing a with
  | zero => simp [P]
  | succ m ih =>
    rw [P_succ, P_succ, ← mul_assoc, δ_g (by omega), mul_assoc, ih _ (by omega), mul_assoc]

/-- Conjugation by `δ²` maps `σₙ₋₁` to `σ₁`. -/
lemma δ_sq (hn : 2 ≤ n) : δ n ^ 2 * g n (n - 2) = g n 0 * δ n ^ 2 := by
  have h1 : δ n = P n 0 (n - 2) * g n (n - 2) := by
    rw [δ_eq' (show n - 1 = n - 2 + 1 by omega), P_add]
    simp [P]
  have h2 : δ n = g n 0 * P n 1 (n - 2) := by
    rw [δ_eq' (show n - 1 = n - 2 + 1 by omega), P_succ]
  have h3 : δ n ^ 2 = P n 1 (n - 2) * δ n * g n (n - 2) := by
    rw [pow_two]; nth_rw 2 [h1]
    rw [← mul_assoc, δ_P _ _ (by omega)]
  symm
  nth_rw 1 [h3]
  rw [← mul_assoc, ← mul_assoc, ← h2, ← pow_two]

lemma δ_pow_g (k i : ℕ) (h : i + k < n - 1) : δ n ^ k * g n i = g n (i + k) * δ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih (by omega), ← mul_assoc, δ_g (by omega), mul_assoc]; rfl

lemma δ_pow_comm (hn : 2 ≤ n) (i : Fin (n - 1)) : δ n ^ n * σ i = σ i * δ n ^ n := by
  have hi := i.isLt
  have hg : g n i.val = σ i := by simp [g]
  have h1 := δ_pow_g (n := n) (n - 2 - i.val) i.val (by omega)
  have h2 := δ_pow_g (n := n) i.val 0 (by omega)
  rw [show i.val + (n - 2 - i.val) = n - 2 by omega] at h1
  rw [zero_add] at h2
  have e1 : δ n ^ n = δ n ^ i.val * (δ n ^ 2 * δ n ^ (n - 2 - i.val)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [← hg]
  nth_rw 1 [e1]
  rw [mul_assoc, mul_assoc, h1, ← mul_assoc (δ n ^ 2), δ_sq hn, mul_assoc, ← mul_assoc, h2, mul_assoc,
    ← e1]

lemma e_δ (n : ℕ) : e (δ n) = (n - 1 : ℕ) := by
  have (l : List (Fin (n - 1))) : e ((l.map σ).prod) = l.length := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih, add_comm]
  rw [δ, this, List.length_finRange]

lemma gen_two (b : Braid 2) : b = σ ⟨0, by omega⟩ ^ e b := by
  induction b using braid_induction with
  | one => simp
  | gen i => rw [e_σ, zpow_one]; congr 1; exact Fin.ext (by omega)
  | inv i => rw [e_inv, e_σ, zpow_neg, zpow_one]; congr 2; exact Fin.ext (by omega)
  | mul a b ha hb => rw [e_mul, zpow_add, ← ha, ← hb]

lemma half_two : Δ 2 = σ ⟨0, by omega⟩ := by
  have h := gen_two (Δ 2)
  have h1 : e (Δ 2) = 1 := by
    have := e_full 2
    rw [e_pow] at this
    norm_num at this; exact this
  rwa [h1, zpow_one] at h

lemma full_twist (hn : 2 ≤ n) : Δ n ^ 2 = δ n ^ n := by
  rcases Nat.lt_or_ge 2 n with h3 | h3
  · -- `δⁿ` is central, so it is a power of `Δ²`, and the exponent sums agree
    have hc : δ n ^ n ∈ Subgroup.center (Braid n) := by
      rw [Subgroup.mem_center_iff]
      intro b
      suffices Commute (δ n ^ n) b from this.eq.symm
      induction b using braid_induction with
      | one => exact .one_right _
      | gen i => exact δ_pow_comm hn i
      | inv i => exact Commute.inv_right (δ_pow_comm hn i)
      | mul a b ha hb => exact ha.mul_right hb
    rw [centre_eq h3] at hc
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hc
    have he := congrArg e hk
    rw [e_zpow, e_pow (δ n), e_δ, ← e_full] at he
    have : k = 1 := mul_right_cancel₀ (e_full_ne hn) (by rw [he, one_mul])
    rw [← hk, this, zpow_one]
  · obtain rfl : n = 2 := by omega
    rw [half_two]; congr 1

/-- `grp.braids.centre.proof`. Part (a): for `n ≥ 3` the centre of `B_n` consists of the powers of `Δ²`,
and `Δ²` has infinite order. Part (b): `Δ² = (σ₁⋯σₙ₋₁)ⁿ` and `e(Δ²) = n(n-1)` for `n ≥ 2`. The rest is
the remark on `B₁` and `B₂`. -/
theorem centre :
    (∀ n, 3 ≤ n → Subgroup.center (Braid n) = Subgroup.zpowers (Δ n ^ 2) ∧
      Function.Injective fun k : ℤ => (Δ n ^ 2) ^ k) ∧
    (∀ n, 2 ≤ n → Δ n ^ 2 = ((List.finRange (n - 1)).map σ).prod ^ n ∧
      e (Δ n ^ 2) = (n : ℤ) * (n - 1)) ∧
    Subsingleton (Braid 1) ∧
    (Δ 2 = σ ⟨0, by omega⟩ ∧ (∀ b : Braid 2, ∃! k : ℤ, b = Δ 2 ^ k) ∧
      Subgroup.center (Braid 2) = ⊤ ∧ Subgroup.zpowers (Δ 2 ^ 2) ≠ ⊤) := by
  refine ⟨fun n hn => ⟨centre_eq hn, infinite_order (by omega)⟩, fun n hn => ⟨full_twist hn, ?_⟩,
    ⟨fun a b => ?_⟩, half_two, fun b => ⟨e b, ?_, fun k hk => ?_⟩, ?_, fun h => ?_⟩
  · rw [e_full, Nat.cast_sub (by omega)]; rfl
  · have (b : Braid 1) : b = 1 := by
      induction b using braid_induction with
      | one => rfl
      | gen i => exact i.elim0
      | inv i => exact i.elim0
      | mul a b ha hb => rw [ha, hb, one_mul]
    rw [this a, this b]
  · rw [half_two]; exact gen_two b
  · rw [hk, half_two]; simp
  · rw [Subgroup.eq_top_iff']
    intro z
    rw [Subgroup.mem_center_iff]
    intro b
    rw [gen_two z, gen_two b]
    exact (Commute.refl _).zpow_zpow _ _
  · have : Δ 2 ∈ Subgroup.zpowers (Δ 2 ^ 2) := h ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 this
    have := congrArg e hk
    rw [half_two, e_zpow, e_pow, e_σ] at this
    push_cast at this; omega

end Arche.Lessons.Braids.Centre
