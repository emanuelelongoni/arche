import Arche.Lessons.HyperbolicGroups.Shared

namespace Arche.Lessons.HyperbolicGroups.InfiniteOrder

open Arche.Lessons.HyperbolicGroups Arche.Lessons.HyperbolicGroups.Shared

section
variable {G : Type*} [Group G] [MetricSpace G] {δ : ℝ}

/-- Step 1: displacements that grow. -/
lemma grow (W : WordLike G) (hG : Hyp G δ) {f p : G}
    (h : dist p (f * p) + 2 * δ + 1 ≤ dist p (f ^ 2 * p)) (n : ℕ) :
    (n : ℝ) ≤ dist p (f ^ n * p) := by
  have hδ := hG.1
  let a (n : ℕ) : ℝ := dist p (f ^ n * p)
  have shift (i n : ℕ) : dist (f ^ i * p) (f ^ (i + n) * p) = a n := by
    rw [pow_add, mul_assoc, W.inv]
  have a1 : a 1 = dist p (f * p) := by simp [a]
  have step (n : ℕ) : a (n + 1) + 1 ≤ a (n + 2) := by
    induction n with
    | zero => change a 1 + 1 ≤ dist p (f ^ 2 * p); linarith
    | succ n ih =>
      have four := hG.four p (f ^ 2 * p) (f ^ 1 * p) (f ^ (n + 3) * p)
      rw [show n + 3 = 1 + (n + 2) by omega, shift, show 1 + (n + 2) = 2 + (n + 1) by omega,
        shift, dist_comm (f ^ 2 * p), show 2 = 1 + 1 from rfl, shift] at four
      change a 2 + a (n + 2) ≤ max (a 1 + a (n + 1)) (a 1 + a (1 + 1 + (n + 1))) + 2 * δ at four
      rw [show 1 + 1 + (n + 1) = n + 3 by omega, max_add_add_left] at four
      have h' : a 1 + 2 * δ + 1 ≤ a 2 := by rw [a1]; exact h
      rcases le_max_iff.mp (show a (n + 2) + 1 ≤ max (a (n + 1)) (a (n + 3)) by linarith) with k | k
      · linarith
      · exact k
  have one : 1 ≤ a 1 := by
    obtain ⟨m, hm⟩ := integral W p (f * p)
    rw [a1, hm]
    rcases m with _ | m
    · exfalso
      rw [Nat.cast_zero] at hm
      have e : f * p = p := (dist_eq_zero.mp hm).symm
      rw [pow_two, mul_assoc, e, e, dist_self] at h
      linarith
    · push_cast; linarith [m.cast_nonneg (α := ℝ)]
  rcases n with _ | n
  · simp
  · change ((n + 1 : ℕ) : ℝ) ≤ a (n + 1)
    induction n with
    | zero => simpa using one
    | succ n ih => push_cast at ih ⊢; linarith [step n]

/-- Step 2: small powers are shifts. Here `f` is any element that commutes with `y`. -/
lemma shifts (W : WordLike G) (hG : Hyp G δ) {A : ℝ} {f y p : G} (comm : f * y = y * f)
    (hf : dist 1 f ≤ A) (hf2 : dist 1 (f ^ 2) ≤ A) (on : dist 1 p + dist p y = dist 1 y)
    (hs : 2 * A + 3 * δ + 1 ≤ dist 1 p) (hL : 2 * A + 3 * δ + 1 ≤ dist p y) :
    dist p (f * p) ≤ |dist 1 (f * p) - dist 1 p| + 6 * δ ∧
    |dist 1 (f ^ 2 * p) - dist 1 p - 2 * (dist 1 (f * p) - dist 1 p)| ≤ 2 * δ := by
  have hδ := hG.1
  have A0 : 0 ≤ A := dist_nonneg.trans hf
  have fp1 : dist (f * p) f = dist 1 p := by
    simpa [dist_comm] using W.inv f p 1
  have fpy : dist (f * p) (f * y) = dist p y := W.inv f p y
  have yfy : dist (f * y) y = dist 1 f := by
    rw [dist_comm, comm]; simpa using W.inv y 1 f
  have zero : gp f (f * y) (f * p) ≤ 0 := by
    have : dist f (f * y) = dist 1 y := by simpa using W.inv f 1 y
    unfold gp
    rw [this, dist_comm f, dist_comm (f * y), fp1, fpy]
    linarith
  have mv := Chains.move hG (x' := 1) (y' := y) zero
    (by rw [fp1, dist_comm f]; linarith) (by rw [fpy, yfy]; linarith)
  unfold gp at mv
  have four := hG.four p (f * p) 1 y
  rw [dist_comm p 1, dist_comm (f * p) 1] at four
  rw [dist_comm y (f * p)] at mv
  have first : dist p (f * p) ≤ |dist 1 (f * p) - dist 1 p| + 6 * δ := by
    have : max (dist 1 p + dist (f * p) y) (dist 1 (f * p) + dist p y) ≤
        dist 1 y + |dist 1 (f * p) - dist 1 p| + 4 * δ :=
      max_le (by linarith [neg_abs_le (dist 1 (f * p) - dist 1 p)])
        (by linarith [le_abs_self (dist 1 (f * p) - dist 1 p)])
    linarith
  refine ⟨first, ?_⟩
  have small : |dist 1 (f * p) - dist 1 p| ≤ A := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have := dist_triangle 1 (f * p) f
      have := dist_triangle_left 1 p (f * p)
      have := dist_triangle f 1 (f * p)
      linarith [dist_comm f 1, dist_comm (f * p) f]
    · linarith [dist_triangle 1 f (f * p), dist_comm (f * p) f]
  have z1 : dist (f ^ 2 * p) f = dist 1 (f * p) := by
    rw [pow_two, mul_assoc, dist_comm]; simpa using W.inv f 1 (f * p)
  have z2 : dist (f * p) (f ^ 2 * p) = dist p (f * p) := by
    rw [pow_two, mul_assoc]; exact W.inv f _ _
  have low : dist 1 p - A ≤ dist 1 (f ^ 2 * p) := by
    have : dist (f ^ 2) (f ^ 2 * p) = dist 1 p := by simpa using W.inv (f ^ 2) 1 p
    linarith [dist_triangle (f ^ 2) 1 (f ^ 2 * p), dist_comm (f ^ 2) 1]
  obtain ⟨sm1, sm2⟩ := abs_le.mp small
  -- the three sums
  have S1 := hG.four (f ^ 2 * p) 1 (f * p) f
  have S2 := hG.four (f * p) 1 (f ^ 2 * p) f
  rw [dist_comm (f ^ 2 * p) 1, dist_comm (f ^ 2 * p) (f * p), z1, z2, fp1] at S1
  rw [dist_comm (f * p) 1, z1, z2, fp1] at S2
  rw [max_eq_right (by linarith [dist_comm 1 (f * p)])] at S1
  rw [max_eq_right (by linarith)] at S2
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [dist_comm 1 (f * p)]

/-- Step 3: a power of `g` that shifts some point far. -/
lemma large (W : WordLike G) (hG : Hyp G δ) {g : G} (hg : ¬IsOfFinOrder g) :
    ∃ i : ℕ, 1 ≤ i ∧ ∃ p : G,
      dist p (g ^ i * p) + 2 * δ + 1 ≤ dist p ((g ^ i) ^ 2 * p) := by
  have hδ := hG.1
  let B := {h : G | dist 1 h ≤ 16 * δ + 1}
  have fin : B.Finite := W.ball 1 _
  let K := B.ncard
  have ne : (Finset.range (2 * K + 1)).Nonempty := ⟨0, by simp⟩
  let A := (Finset.range (2 * K + 1)).sup' ne fun i => dist 1 (g ^ i)
  have hA (i : ℕ) (hi : i ≤ 2 * K) : dist 1 (g ^ i) ≤ A :=
    Finset.le_sup' (fun i => dist 1 (g ^ i)) (Finset.mem_range.mpr (by omega))
  have A0 : 0 ≤ A := dist_nonneg.trans (hA 0 (Nat.zero_le _))
  let s := ⌈2 * A + 3 * δ + 1⌉₊
  have hs : 2 * A + 3 * δ + 1 ≤ s := Nat.le_ceil _
  obtain ⟨N, hN⟩ := (finite_powers W hg (2 * s)).exists_notMem
  simp only [Set.mem_ofPred_eq, not_le] at hN
  obtain ⟨L, q, hL, q0, qL, iso⟩ := W.geo 1 (g ^ N)
  rw [hL] at hN
  have sL : 2 * s < L := by exact_mod_cast hN
  have sL' : (2 : ℝ) * s < L := hN
  let p := q s
  have p1 : dist 1 p = s := by
    rw [← q0, iso 0 (Nat.zero_le _) s (by omega)]; simp
  have p2 : dist p (g ^ N) = L - s := by
    rw [← qL, iso s (by omega) L le_rfl, abs_sub_comm, abs_of_nonneg (by linarith)]
  classical
  -- one of the `K + 1` conjugates is long
  obtain ⟨i, hi, long⟩ : ∃ i ≤ K, 16 * δ + 1 < dist p (g ^ i * p) := by
    by_contra! all
    have inj : Function.Injective fun i : ℕ => p⁻¹ * g ^ i * p := fun i j e =>
      injective_pow_iff_not_isOfFinOrder.mpr hg (mul_left_cancel (mul_right_cancel e))
    have sub : (((Finset.range (K + 1)).image fun i : ℕ => p⁻¹ * g ^ i * p : Finset G) : Set G)
        ⊆ B := by
      intro h hh
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh)
      have := all i (by have := Finset.mem_range.mp hi; omega)
      rwa [dist_eq_one W, ← mul_assoc] at this
    have := Set.ncard_le_ncard sub fin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ inj, Finset.card_range] at this
    omega
  have i1 : 1 ≤ i := by
    by_contra h
    obtain rfl : i = 0 := by omega
    simp at long
    linarith
  obtain ⟨u, v⟩ := shifts W hG (A := A) (f := g ^ i) (y := g ^ N) (p := p)
    (by rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]) (hA i (by omega))
    (by rw [← pow_mul]; exact hA _ (by omega)) (by rw [p1, p2, hL]; ring) (by rw [p1]; exact hs)
    (by rw [p2]; linarith)
  refine ⟨i, i1, p, ?_⟩
  set σ := dist 1 (g ^ i * p) - dist 1 p
  have tri : |dist 1 ((g ^ i) ^ 2 * p) - dist 1 p| ≤ dist p ((g ^ i) ^ 2 * p) := by
    simpa [dist_comm] using abs_dist_sub_le ((g ^ i) ^ 2 * p) p 1
  have two : 2 * |σ| - 2 * δ ≤ |dist 1 ((g ^ i) ^ 2 * p) - dist 1 p| := by
    have := abs_sub_abs_le_abs_sub (2 * σ) (dist 1 ((g ^ i) ^ 2 * p) - dist 1 p)
    rw [abs_sub_comm (2 * σ), abs_mul, abs_of_nonneg (zero_le_two (α := ℝ))] at this
    linarith
  linarith

/-- Step 4. -/
lemma powers (W : WordLike G) (hG : Hyp G δ) {g : G} (hg : ¬IsOfFinOrder g) :
    ∃ l c : ℝ, 1 ≤ l ∧ 0 ≤ c ∧ ∀ n : ℤ,
      1 / l * |(n : ℝ)| - c ≤ dist 1 (g ^ n) ∧ dist 1 (g ^ n) ≤ l * |(n : ℝ)| := by
  obtain ⟨i, hi, p, hp⟩ := large W hG hg
  have i1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  let l : ℝ := max i (dist 1 g)
  have il : (i : ℝ) ≤ l := le_max_left _ _
  let c := 1 + 2 * dist 1 p + i * dist 1 g
  refine ⟨l, c, i1.trans il, by positivity, ?_⟩
  have nat (n : ℕ) : 1 / l * (n : ℝ) - c ≤ dist 1 (g ^ n) ∧ dist 1 (g ^ n) ≤ l * n := by
    constructor
    · have far (m : ℕ) : (m : ℝ) - 2 * dist 1 p ≤ dist 1 (g ^ (i * m)) := by
        have a := grow W hG hp m
        rw [← pow_mul] at a
        have : dist (g ^ (i * m)) (g ^ (i * m) * p) = dist 1 p := by
          simpa using W.inv (g ^ (i * m)) 1 p
        linarith [dist_triangle4 p 1 (g ^ (i * m)) (g ^ (i * m) * p), dist_comm p 1]
      have e := Nat.div_add_mod n i
      have r := Nat.mod_lt n (by omega : i > 0)
      have b := far (n / i)
      have d : dist 1 (g ^ (i * (n / i))) ≤ dist 1 (g ^ n) + i * dist 1 g := by
        have h1 := dist_one_mul W (g ^ n) (g ^ (n % i))⁻¹
        rw [dist_one_inv W, show g ^ n * (g ^ (n % i))⁻¹ = g ^ (i * (n / i)) by
          rw [mul_inv_eq_iff_eq_mul, ← pow_add, e]] at h1
        have h2 := dist_one_pow W g (n % i)
        have h3 : ((n % i : ℕ) : ℝ) ≤ i := by exact_mod_cast r.le
        linarith [mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := (1 : G)) (y := g))]
      have q : 1 / l * (n : ℝ) ≤ (n / i : ℕ) + 1 := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (by linarith)]
        have h1 : (n : ℝ) ≤ ((n / i : ℕ) + 1) * i := by
          exact_mod_cast (by nlinarith : n ≤ (n / i + 1) * i)
        exact h1.trans (mul_le_mul_of_nonneg_left il (by positivity))
      simp only [c]
      linarith
    · refine (dist_one_pow W g n).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) n.cast_nonneg
  intro n
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using nat m
  · simpa [dist_one_inv W] using nat m
end

/-- `grp.hyperbolic.infinite-order.proof` -/
theorem certificate {G I : Type*} [Group G] [Finite I] (S : Group.Generators G I) {δ : ℝ}
    (hG : Hyp (WordSpace S) δ) {g : G} (hg : ¬IsOfFinOrder g) :
    ∃ l c : ℝ, 1 ≤ l ∧ 0 ≤ c ∧ ∀ n : ℤ,
      1 / l * |(n : ℝ)| - c ≤ S.wordLength (g ^ n) ∧
      (S.wordLength (g ^ n) : ℝ) ≤ l * |(n : ℝ)| := by
  let := wordMetric S
  simpa only [length_eq] using powers (onGroup S) (show Hyp G δ from hG) hg

end Arche.Lessons.HyperbolicGroups.InfiniteOrder
