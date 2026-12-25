import Arche.Developments.MissingBorder.Claim10
import Arche.Developments.SixPromises.Basic
import Mathlib.Data.Finset.Max

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.line.equivalent-forms.six-promises`, stated at the opening:
one family of fractions breaks the six promises. The upper row `r` is that of
`dev.ana.line.supremum.the-missing-border`. It is counted from 0 here, so `r 0` is the `r_1` of the
claim. All of this happens among the fractions `ℚ`, and limits have `ε` in `ℚ`.
-/

open MissingBorder (no_fraction)
open MissingBorder.Claim10 (r r_facts r_lt)

theorem r_pos (n : ℕ) : 0 < r n := one_pos.trans_le (r_facts n).1

theorem r_strictMono : StrictMono r := strictMono_nat_of_lt_succ r_lt

/-- The lower row, the ratio of the half: it falls. -/
theorem half_strictAnti : StrictAnti fun n => 2 / r n := fun m _ h =>
  div_lt_div_of_pos_left two_pos (r_pos m) (r_strictMono h)

/-- The lower row has squares above 2, and they come close to 2. -/
theorem half_facts (n : ℕ) : 2 < (2 / r n) ^ 2 ∧ (2 / r n) ^ 2 - 2 ≤ 2 / 2 ^ n ∧
    2 / r n - r n ≤ 1 / 2 ^ n := by
  obtain ⟨one, lt, c⟩ := r_facts n
  have p := r_pos n
  have e : (2 / r n) ^ 2 - 2 = 2 * (2 - r n ^ 2) / r n ^ 2 := by field_simp
  have f : 2 / r n - r n = (2 - r n ^ 2) / r n := by field_simp
  have q : 1 ≤ r n ^ 2 := one_le_pow₀ one
  refine ⟨sub_pos.1 ?_, ?_, ?_⟩
  · rw [e]; exact div_pos (by linarith) (by positivity)
  · rw [e]
    refine (div_le_self (by linarith) q).trans ?_
    calc 2 * (2 - r n ^ 2) ≤ 2 * (1 / 2 ^ n) := by linarith
      _ = 2 / 2 ^ n := by ring
  · rw [f]
    exact (div_le_self (by linarith) one).trans c

/-- Every left end is below every right end. -/
theorem cross (m n : ℕ) : r m < 2 / r n :=
  lt_of_pow_lt_pow_left₀ 2 (div_pos two_pos (r_pos n)).le ((r_facts m).2.1.trans (half_facts n).1)

theorem small {e : ℚ} (he : 0 < e) (d : ℚ) : ∃ k : ℕ, d / 2 ^ k < e :=
  halves_small ((companion_iff ℚ).2 inferInstance) d he

/-- A positive fraction has a square below 2 or above 2, so it is below some `r n` or above some
`2 / r n`. -/
theorem reach (q : ℚ) (hq : 0 < q) : (∃ n, q < r n) ∨ ∃ n, 2 / r n < q := by
  rcases lt_or_gt_of_ne (no_fraction q) with l | g
  · left
    obtain ⟨n, hn⟩ := small (sub_pos.2 l) 1
    exact ⟨n, lt_of_pow_lt_pow_left₀ 2 (r_pos n).le (by linarith [(r_facts n).2.2])⟩
  · right
    obtain ⟨n, hn⟩ := small (sub_pos.2 g) 2
    exact ⟨n, lt_of_pow_lt_pow_left₀ 2 hq.le (by linarith [(half_facts n).2.1])⟩

/-- No fraction lies in all the intervals. -/
theorem no_common (q : ℚ) : ¬ ∀ n, q ∈ Set.Icc (r n) (2 / r n) := by
  intro h
  rcases reach q ((r_pos 0).trans_le (h 0).1) with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact absurd (h n).1 (not_le.2 hn)
  · exact absurd (h n).2 (not_le.2 hn)

/-- No subsequence converges to a fraction: the limit would lie in all the intervals. -/
theorem no_limit (i : ℕ → ℕ) (hi : StrictMono i) (s : ℚ) : ¬ Lim (fun k => r (i k)) s := by
  intro h
  refine no_common s fun n => ⟨?_, lim_le h fun k => (cross _ n).le⟩
  exact (r_strictMono.monotone hi.le_apply).trans
    (le_lim (r_strictMono.comp hi).monotone h n)

theorem no_least (s : ℚ) : ¬ IsLUB (Set.range r) s := fun h =>
  no_common s fun n => ⟨h.1 ⟨n, rfl⟩, h.2 (by rintro _ ⟨m, rfl⟩; exact (cross m n).le)⟩

theorem settles : Settles r := by
  intro e he
  obtain ⟨N, hN⟩ := small he 1
  refine ⟨N, fun m hm n hn => abs_lt.2 ?_⟩
  have a := r_strictMono.monotone hm
  have b := r_strictMono.monotone hn
  constructor <;> linarith [cross m N, cross n N, (half_facts N).2.2]

/-- The rays: everything below `r n`, and everything above `2 / r n`. -/
def rays : Set (Set ℚ) := Set.range (fun n => Set.Iio (r n)) ∪ Set.range fun n => Set.Ioi (2 / r n)

/-- Finitely many rays do not cover all the numbers of the upper row: they miss `r N`, if no ray below
an `r n` with `n > N` is among them. -/
theorem not_finite (F : Set (Set ℚ)) (hF : F ⊆ rays) (fin : F.Finite) :
    ∃ N, r N ∉ ⋃₀ F := by
  have inj : Function.Injective fun n => Set.Iio (r n) :=
    Set.Iio_injective.comp r_strictMono.injective
  obtain ⟨N, hN⟩ := (fin.preimage inj.injOn).bddAbove
  refine ⟨N, ?_⟩
  rintro ⟨U, hU, mem⟩
  rcases hF hU with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact absurd (r_strictMono.monotone (hN hU)) (not_le.2 mem)
  · exact absurd (cross N n) (not_lt.2 (le_of_lt mem))

/-- The claim `m1`. -/
theorem certificate :
    -- the rows: 1, 4/3, 7/5, 24/17, each from the one before, and below them 2, 3/2, 10/7, 17/12
    ((r 0 = 1 ∧ ∀ n, r (n + 1) = (2 * r n + 2) / (r n + 2)) ∧
      (r 1 = 4 / 3 ∧ r 2 = 7 / 5 ∧ r 3 = 24 / 17) ∧
      (2 / r 0 = 2 ∧ 2 / r 1 = 3 / 2 ∧ 2 / r 2 = 10 / 7 ∧ 2 / r 3 = 17 / 12)) ∧
    -- the upper row rises, the lower row falls, and they come as close to each other as we like
    (StrictMono r ∧ (StrictAnti fun n => 2 / r n) ∧
      ∀ e : ℚ, 0 < e → ∃ N, ∀ n ≥ N, 0 < 2 / r n - r n ∧ 2 / r n - r n < e) ∧
    -- Border: the upper row has upper bounds, but no least one
    (BddAbove (Set.range r) ∧ ¬ ∃ s, IsLUB (Set.range r) s) ∧
    -- Rise: it rises under a ceiling (above), and converges to nothing
    (¬ ∃ s, Lim r s) ∧
    -- Nest: the intervals lie inside each other, and nothing lies in all of them
    ((∀ n, r n ≤ 2 / r n ∧
        Set.Icc (r (n + 1)) (2 / r (n + 1)) ⊆ Set.Icc (r n) (2 / r n)) ∧
      ¬ ∃ s, ∀ n, s ∈ Set.Icc (r n) (2 / r n)) ∧
    -- Settle: the terms settle among themselves (and converge to nothing, as above)
    Settles r ∧
    -- Select: the row stays between 1 and 2, and no subsequence converges
    ((∀ n, r n ∈ Set.Icc 1 2) ∧
      ¬ ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ s, Lim (fun k => r (i k)) s) ∧
    -- Cover: the rays are open and cover all fractions from 1 to 2, but no finite number of them does;
    -- what they miss is even one of the numbers of the upper row
    ((∀ U ∈ rays, Opn U) ∧ Set.Icc 1 2 ⊆ ⋃₀ rays ∧
      ∀ F ⊆ rays, F.Finite → ∃ N, r N ∈ Set.Icc 1 2 ∧ r N ∉ ⋃₀ F) ∧
    -- so the fractions keep none of the six promises
    (¬ Border ℚ ∧ ¬ Rise ℚ ∧ ¬ Nest ℚ ∧ ¬ Settle ℚ ∧ ¬ Select ℚ ∧ ¬ Cover ℚ) := by
  have bd : BddAbove (Set.range r) := ⟨2 / r 0, by rintro _ ⟨m, rfl⟩; exact (cross m 0).le⟩
  have lub : ¬ ∃ s, IsLUB (Set.range r) s := fun ⟨s, h⟩ => no_least s h
  have lim : ¬ ∃ s, Lim r s := fun ⟨s, h⟩ => no_limit id strictMono_id s h
  have nested (n) : r n ≤ 2 / r n ∧
      Set.Icc (r (n + 1)) (2 / r (n + 1)) ⊆ Set.Icc (r n) (2 / r n) :=
    ⟨(cross n n).le, Set.Icc_subset_Icc (r_lt n).le (half_strictAnti n.lt_succ_self).le⟩
  have com : ¬ ∃ s, ∀ n, s ∈ Set.Icc (r n) (2 / r n) := fun ⟨s, h⟩ => no_common s h
  have mem (n) : r n ∈ Set.Icc (1 : ℚ) 2 :=
    ⟨(r_facts n).1, by have := cross n 0; norm_num [r] at this; exact this.le⟩
  have sel : ¬ ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ s, Lim (fun k => r (i k)) s :=
    fun ⟨i, hi, s, h⟩ => no_limit i hi s h
  have opn : ∀ U ∈ rays, Opn U := by
    rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact opn_Iio _
    · exact opn_Ioi _
  have cov : Set.Icc 1 2 ⊆ ⋃₀ rays := by
    intro q hq
    rcases reach q (one_pos.trans_le hq.1) with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨_, Or.inl ⟨n, rfl⟩, hn⟩
    · exact ⟨_, Or.inr ⟨n, rfl⟩, hn⟩
  have few : ∀ F ⊆ rays, F.Finite → ∃ N, r N ∈ Set.Icc 1 2 ∧ r N ∉ ⋃₀ F := fun F hF fin =>
    (not_finite F hF fin).imp fun N h => ⟨mem N, h⟩
  refine ⟨⟨⟨rfl, fun _ => rfl⟩, by norm_num [r], by norm_num [r]⟩,
    ⟨r_strictMono, half_strictAnti, fun e he => ?_⟩, ⟨bd, lub⟩, lim, ⟨nested, com⟩, settles,
    ⟨mem, sel⟩, ⟨opn, cov, few⟩, fun h => lub (h _ (Set.range_nonempty r) bd),
    fun h => lim (h r r_strictMono.monotone bd),
    fun h => com (h _ _ (fun n => (nested n).1) fun n => (nested n).2),
    fun h => lim (h r settles), fun h => sel (h 1 2 r mem), fun h => ?_⟩
  · obtain ⟨N, hN⟩ := small he 1
    refine ⟨N, fun n hn => ⟨sub_pos.2 (cross n n), ?_⟩⟩
    linarith [r_strictMono.monotone hn, half_strictAnti.antitone hn, (half_facts N).2.2]
  · obtain ⟨F, hF, fin, c⟩ := h 1 2 one_le_two rays opn cov
    obtain ⟨N, m, out⟩ := few F hF fin
    exact out (c m)

end Arche.Developments.SixPromises.Claim1
