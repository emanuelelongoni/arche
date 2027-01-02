import Mathlib
import Arche.Lessons.Primes.Counting
import Arche.Lessons.Next.N5Primes.Avoiding

/-! What the theorem on shares (`Avoiding`) says about the primes, two false claims, and the first
six primes. Only the two false claims use the certificate of `nt.primes.reciprocals`. -/

namespace Arche.Lessons.Next.N5Primes.Shares
open Finset Filter Topology SharedShares Avoiding
noncomputable section

/-! ### The primes -/

/-- Only the number `1` avoids all primes, so their share `δ` is `0`. -/
lemma delta_primes : delta P = 0 :=
  tendsto_nhds_unique (avoiding.1 P fun _ h => h).2.1 alone_share

/-- `nt.spread.rare.proof`. The number of primes up to `x`, divided by `x`, tends to `0`. -/
theorem rare : Tendsto (fun x : ℝ => (number Nat.Prime x : ℝ) / x) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε' hε'
  obtain ⟨ε, hε, less⟩ := exists_between hε'
  -- Step 1. The greatest lower bound of the products is `0`, so some product is below `ε/3`.
  obtain ⟨T, hT, near⟩ := delta_near (S := P) (fun _ h => h) (show 0 < ε/3 by positivity)
  rw [delta_primes, zero_add] at near
  -- Step 2
  have step (x : ℝ) : number Nat.Prime x ≤ T.card + number (Avoids T) x := by
    simp only [number_eq]
    refine le_trans (card_le_card fun n hn => ?_) (card_union_le T _)
    obtain ⟨m, hn⟩ := mem_filter.mp hn
    by_cases t : n ∈ T
    · exact mem_union_left _ t
    · refine mem_union_right _ (mem_filter.mpr ⟨m, fun p hp d => t ?_⟩)
      exact (Nat.prime_dvd_prime_iff_eq (hT hp) hn).mp d ▸ hp
  have lim := has_share (S := (T : Set ℕ)) (fun p hp => hT hp)
  rw [delta_finset fun p hp => hT hp] at lim
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (lim.eventually_le_const (show share T < 2*ε/3 by linarith))
  refine ⟨max 1 (max a (3 * T.card / ε)), fun x hx => ?_⟩
  have x0 : 0 < x := by linarith [(le_max_left 1 (max a (3 * T.card / ε))).trans hx]
  have h1 := ha x ((le_max_left _ _).trans ((le_max_right 1 _).trans hx))
  have h2 := (le_max_right a _).trans ((le_max_right 1 _).trans hx)
  rw [div_le_iff₀ x0] at h1
  rw [div_le_iff₀ hε] at h2
  have h3 : (number Nat.Prime x : ℝ) ≤ T.card + number (Avoids T) x := by exact_mod_cast step x
  have : (number Nat.Prime x : ℝ) / x ≤ ε := by rw [div_le_iff₀ x0]; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

/-! ### Two false claims -/

/-- The certified theorem `nt.primes.reciprocals`, for the two false claims. -/
lemma unbounded : ¬ BddAbove (sums P) := by
  rw [not_bddAbove_iff]
  intro C
  obtain ⟨T, hT, h⟩ := Arche.Lessons.Primes.Counting.reciprocals C
  exact ⟨_, ⟨T, hT, rfl⟩, h⟩

/-- The set of the squares `1, 4, 9, …`. -/
def squares : Set ℕ := {m | ∃ n : ℕ, 1 ≤ n ∧ m = n^2}

/-- `nt.spread.false-infinite.witness`. The squares are infinitely many, and every finite sum of
their reciprocals is at most `2`; so the claim is false. For the primes the sums are not bounded,
and unbounded sums imply an infinite set. -/
theorem false_infinite :
    (squares.Infinite ∧ (∀ m ∈ squares, 1 ≤ m) ∧
      ∀ F : Finset ℕ, (F : Set ℕ) ⊆ squares → recip F ≤ 2) ∧
    (¬ ∀ M : Set ℕ, M.Infinite → (∀ m ∈ M, 1 ≤ m) → ¬ BddAbove (sums M)) ∧
    ¬ BddAbove (sums {p | p.Prime}) ∧
    ∀ M : Set ℕ, ¬ BddAbove (sums M) → M.Infinite := by
  classical
  have ex : squares.Infinite ∧ (∀ m ∈ squares, 1 ≤ m) ∧
      ∀ F : Finset ℕ, (F : Set ℕ) ⊆ squares → recip F ≤ 2 := by
    refine ⟨?_, ?_, fun F hF => ?_⟩
    · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n+1)^2) ?_
        fun n => ⟨n+1, by omega, rfl⟩
      intro a b h
      have := Nat.pow_left_injective two_ne_zero h
      omega
    · rintro _ ⟨n, hn, rfl⟩
      exact Nat.one_le_pow _ _ hn
    · have root (m : ℕ) (hm : m ∈ F) : m.sqrt ^ 2 = m := by
        obtain ⟨n, -, rfl⟩ := hF hm
        rw [Nat.sqrt_eq']
      have e : recip F = ∑ n ∈ F.image Nat.sqrt, 1 / (n:ℝ)^2 := by
        have inj : Set.InjOn Nat.sqrt F := by
          intro a ha b hb h
          rw [← root a ha, ← root b hb, h]
        rw [sum_image inj]
        refine sum_congr rfl fun m hm => ?_
        rw [← Nat.cast_pow, root m hm]
      rw [e]
      exact squares_le _
  refine ⟨ex, fun claim => claim _ ex.1 ex.2.1 ⟨2, ?_⟩, unbounded,
    fun M h fin => h ⟨recip fin.toFinset, ?_⟩⟩
  · rintro _ ⟨F, hF, rfl⟩
    exact ex.2.2 F hF
  · rintro _ ⟨F, hF, rfl⟩
    exact sum_le_sum_of_subset_of_nonneg (fun m hm => fin.mem_toFinset.mpr (hF hm))
      fun _ _ _ => by positivity

/-- The converse: bounded sums of reciprocals force the share `0`. -/
lemma bounded_zero {M : Set ℕ} (b : BddAbove (sums M)) : HasShare (· ∈ M) 0 := by
  classical
  rw [HasShare, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, -, rest⟩ := tail b (half_pos hε)
  refine ⟨max 1 (2 * T.card / ε), fun x hx => ?_⟩
  have x0 : 0 < x := by linarith [(le_max_left 1 (2 * T.card / ε)).trans hx]
  have big := (le_max_right 1 _).trans hx
  rw [div_le_iff₀ hε] at big
  let F := (Icc 1 ⌊x⌋₊).filter fun m => m ∈ M ∧ m ∉ T
  have hF : recip F < ε / 2 := rest F (fun p hp => (mem_filter.mp hp).2.1)
    (disjoint_left.mpr fun p h h' => (mem_filter.mp h').2.2 h)
  -- each of the others contributes at least `1/x`
  have each : (F.card : ℝ) * (1/x) ≤ recip F := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum F _ _ fun m hm => ?_
    obtain ⟨m1, mx⟩ := mem_Icc.mp (mem_filter.mp hm).1
    exact one_div_le_one_div_of_le (by exact_mod_cast m1) ((Nat.le_floor_iff x0.le).mp mx)
  have few : (F.card : ℝ) < ε / 2 * x := by
    have := each.trans_lt hF
    rwa [mul_one_div, div_lt_iff₀ x0] at this
  have c : number (· ∈ M) x ≤ T.card + F.card := by
    simp only [number_eq]
    refine le_trans (card_le_card fun n hn => ?_) (card_union_le T F)
    obtain ⟨m, hn⟩ := mem_filter.mp hn
    by_cases t : n ∈ T
    · exact mem_union_left _ t
    · exact mem_union_right _ (mem_filter.mpr ⟨m, hn, t⟩)
  have c' : (number (· ∈ M) x : ℝ) ≤ T.card + F.card := by exact_mod_cast c
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ x0]
  linarith

/-- `nt.spread.false-positive-share.witness`. The primes have the share `0` and unbounded sums of
reciprocals; so the claim is false. The converse: a set of positive integers with bounded sums of
reciprocals has the share `0`. -/
theorem false_positive_share :
    (HasShare Nat.Prime 0 ∧ ¬ BddAbove (sums {p | p.Prime})) ∧
    (¬ ∀ M : Set ℕ, (∀ m ∈ M, 1 ≤ m) → HasShare (· ∈ M) 0 → BddAbove (sums M)) ∧
    ∀ M : Set ℕ, (∀ m ∈ M, 1 ≤ m) → BddAbove (sums M) → HasShare (· ∈ M) 0 :=
  ⟨⟨rare, unbounded⟩, fun claim => unbounded (claim P (fun _ h => h.pos) rare),
    fun _ _ b => bounded_zero b⟩

/-! ### The first six primes -/

lemma finite_share {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : HasShare (Avoids T) (share T) :=
  delta_finset hT ▸ has_share (S := (T : Set ℕ)) hT

/-- One more prime `q`: of the numbers that avoid `T`, the part `1/q` is lost, and `1 - 1/q`
remains. -/
lemma next {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {q : ℕ} (hq : q.Prime) (out : q ∉ T) :
    HasShare (fun n => Avoids T n ∧ q ∣ n) (share T * (1/q)) ∧
    HasShare (Avoids (insert q T : Finset ℕ)) (share T * (1 - 1/q)) := by
  have hT' : ∀ p ∈ insert q T, p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    exacts [hq, hT p hp]
  have e : share (insert q T) = share T * (1 - 1/q) := by
    unfold share; rw [prod_insert out, mul_comm]
  have b := finite_share hT'
  rw [e] at b
  refine ⟨?_, b⟩
  have s := (finite_share hT).sub b
  rw [show share T - share T * (1 - 1/(q:ℝ)) = share T * (1/q) by ring] at s
  refine s.congr fun x => ?_
  have := number_split (P := Avoids T) (Q := fun n => Avoids T n ∧ q ∣ n)
    (R := Avoids (insert q T : Finset ℕ)) (fun n _ => by
      simp only [Avoids, coe_insert, Set.forall_mem_insert]; tauto) (fun n _ h h' => by
      simp only [Avoids, coe_insert, Set.forall_mem_insert] at h'; exact h'.1 h.2) x
  rw [this]; push_cast; ring

/-- A test for primes up to `1000` that uses only divisors below `32`. -/
private def test (n : ℕ) : Bool := decide (2 ≤ n) && (List.range 32).all fun m =>
  decide (m ≤ 1) || decide (m = n) || decide (n % m ≠ 0)

private lemma test_iff {n : ℕ} (hn : n ≤ 1000) : test n = true ↔ n.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨two, h⟩
    by_contra np
    have sq := Nat.minFac_sq_le_self (by omega) np
    have f := Nat.minFac_prime (show n ≠ 1 by omega)
    have l : n.minFac < 32 := by nlinarith
    rcases h _ l with (h | h) | h
    · exact absurd f.two_le (by omega)
    · exact np (h ▸ f)
    · exact h (Nat.mod_eq_zero_of_dvd n.minFac_dvd)
  · intro p
    refine ⟨p.two_le, fun m _ => ?_⟩
    by_cases d : m ∣ n
    · rcases (Nat.dvd_prime p).mp d with h | h <;> simp [h]
    · exact Or.inr fun h => d (Nat.dvd_of_mod_eq_zero h)

private lemma upTo : (range 1001).filter Nat.Prime = (range 1001).filter (test · = true) :=
  filter_congr fun _ h => (test_iff (Nat.lt_succ_iff.mp (mem_range.mp h))).symm

set_option maxRecDepth 20000 in
private lemma compute :
    ((range 1001).filter (test · = true)).card = 168 ∧
    809 * ∏ p ∈ (range 1001).filter (test · = true), p <
      10000 * ∏ p ∈ (range 1001).filter (test · = true), (p-1) ∧
    10000 * ∏ p ∈ (range 1001).filter (test · = true), (p-1) <
      810 * ∏ p ∈ (range 1001).filter (test · = true), p := by
  decide +kernel

private lemma share_quotient {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    share T * (∏ p ∈ T, p : ℕ) = (∏ p ∈ T, (p-1) : ℕ) := by
  unfold share
  push_cast
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have : (p:ℝ) ≠ 0 := by exact_mod_cast (hT p hp).ne_zero
  rw [Nat.cast_sub (hT p hp).one_le]
  field_simp
  simp

private lemma bounds {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {a b c : ℕ}
    (l : a * ∏ p ∈ T, p < c * ∏ p ∈ T, (p-1)) (u : c * ∏ p ∈ T, (p-1) < b * ∏ p ∈ T, p) :
    (a:ℝ) < c * share T ∧ c * share T < (b:ℝ) := by
  have q := share_quotient hT
  have pos : (0:ℝ) < (∏ p ∈ T, p : ℕ) := by exact_mod_cast prod_pos fun p h => (hT p h).pos
  have l' : (a:ℝ) * (∏ p ∈ T, p : ℕ) < c * (∏ p ∈ T, (p-1) : ℕ) := by exact_mod_cast l
  have u' : (c:ℝ) * (∏ p ∈ T, (p-1) : ℕ) < b * (∏ p ∈ T, p : ℕ) := by exact_mod_cast u
  rw [← q, ← mul_assoc] at l' u'
  exact ⟨lt_of_mul_lt_mul_right l' pos.le, lt_of_mul_lt_mul_right u' pos.le⟩

/-- After the 168 primes up to `1000` the share is `0.0809…`. -/
lemma thousand : ((range 1001).filter Nat.Prime).card = 168 ∧
    0.0809 < share ((range 1001).filter Nat.Prime) ∧
    share ((range 1001).filter Nat.Prime) < 0.081 := by
  obtain ⟨c, l, u⟩ := compute
  rw [← upTo] at c l u
  have b := bounds (T := (range 1001).filter Nat.Prime) (fun p h => (mem_filter.mp h).2) l u
  refine ⟨c, ?_⟩
  generalize share ((range 1001).filter Nat.Prime) = s at b ⊢
  norm_num at b ⊢
  constructor <;> linarith [b.1, b.2]

/-- The shares that are left go down to `0`. -/
lemma down : Tendsto (fun N : ℕ => share ((range (N+1)).filter Nat.Prime)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT, near⟩ := delta_near (S := P) (fun _ h => h) hε
  rw [delta_primes, zero_add] at near
  refine ⟨T.sup id, fun N hN => ?_⟩
  have pr : ∀ p ∈ (range (N+1)).filter Nat.Prime, p.Prime := fun p h => (mem_filter.mp h).2
  have sub : T ⊆ (range (N+1)).filter Nat.Prime := fun p hp => mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f := id) hp).trans hN)), hT hp⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (share_pos pr)]
  refine lt_of_le_of_lt ?_ near
  rw [← delta_finset pr]
  exact delta_le pr (by exact_mod_cast sub)

/-- `nt.spread.eg-share`. The table: after each of the first six primes the numbers that remain have
the stated share, and the decimals are right. At each step the part `1/q` is lost of those that
remained; for `3` this is `1/6`. The multiples of `5` have the share `1/5`, those among them that
were not struck out before have the share `1/15`. The products over the primes go down to `0`, and
after the 168 primes up to `1000` the product is `0.0809…`. -/
theorem six_primes :
    (HasShare (Avoids {2}) (1/2) ∧ HasShare (Avoids {2,3}) (1/3) ∧
      HasShare (Avoids {2,3,5}) (4/15) ∧ HasShare (Avoids {2,3,5,7}) (8/35) ∧
      HasShare (Avoids {2,3,5,7,11}) (16/77) ∧ HasShare (Avoids {2,3,5,7,11,13}) (192/1001)) ∧
    ((1/2:ℝ) = 0.5 ∧ (0.333:ℝ) < 1/3 ∧ (1/3:ℝ) < 0.334 ∧ (0.266:ℝ) < 4/15 ∧ (4/15:ℝ) < 0.267 ∧
      (0.228:ℝ) < 8/35 ∧ (8/35:ℝ) < 0.229 ∧ (0.207:ℝ) < 16/77 ∧ (16/77:ℝ) < 0.208 ∧
      (0.191:ℝ) < 192/1001 ∧ (192/1001:ℝ) < 0.192) ∧
    HasShare (fun n => Avoids {2} n ∧ 3 ∣ n) (1/2 * (1/3)) ∧
    HasShare (fun n => 5 ∣ n) (1/5) ∧
    HasShare (fun n => Avoids {2,3} n ∧ 5 ∣ n) (1/3 * (1/5)) ∧
    Tendsto (fun N : ℕ => share ((range (N+1)).filter Nat.Prime)) atTop (𝓝 0) ∧
    ((range 1001).filter Nat.Prime).card = 168 ∧
    0.0809 < share ((range 1001).filter Nat.Prime) ∧
    share ((range 1001).filter Nat.Prime) < 0.081 := by
  have row (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (d : ℝ) (e : share T = d) :
      HasShare (Avoids T) d := e ▸ finite_share hT
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by norm_num, ?_, ?_, ?_, down, thousand⟩
  · simpa using row {2} (by simp; norm_num) (1/2) (by norm_num [share])
  · simpa using row {2,3} (by simp; norm_num) (1/3) (by norm_num [share])
  · simpa using row {2,3,5} (by simp; norm_num) (4/15) (by norm_num [share])
  · simpa using row {2,3,5,7} (by simp; norm_num) (8/35) (by norm_num [share])
  · simpa using row {2,3,5,7,11} (by simp; norm_num) (16/77) (by norm_num [share])
  · simpa using row {2,3,5,7,11,13} (by simp; norm_num) (192/1001) (by norm_num [share])
  · have h := (next (T := {2}) (by simp; norm_num) (q := 3) (by norm_num) (by decide)).1
    rw [show share {2} = 1/2 by norm_num [share]] at h
    simpa using h
  · have h := (next (T := ∅) (by simp) (q := 5) (by norm_num) (by decide)).1
    rw [show share ∅ = 1 by simp [share], one_mul] at h
    simpa [Avoids] using h
  · have h := (next (T := {2,3}) (by simp; norm_num) (q := 5) (by norm_num) (by decide)).1
    rw [show share {2,3} = 1/3 by norm_num [share]] at h
    simpa using h

end
end Arche.Lessons.Next.N5Primes.Shares
