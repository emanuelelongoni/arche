import Arche.Developments.CutAndJoin.Claim3
import Arche.Developments.SameSpace.Claim3

set_option autoImplicit false

namespace Arche.Developments.CutAndJoin.Claim4

/-!
Certificate for the claim `m4` of `dev.top.built.patching.cut-and-join`, stated in the sections
"How close to the border?" and "Two walks make one".

`IsWalk w q r` says that `w` is a continuous map from `[0, 1]` with `w(0) = q` and `w(1) = r`. A formula
such as `w(t) = u(2t)` for `t ≤ 1/2` is written with two members `t` and `s` of `[0, 1]`: if `t ≤ 1/2` and
`s = 2t`, then `w t = u s`.
-/

open Set Topology
open SameSpace.Claim3 (IsWalk)
open Claim3 (two_closed few_at_a_time)

/-! ### The cut at the integers -/

/-- The open interval from `x - 1/2` to `x + 1/2` meets at most two of the intervals `[n, n + 1]`. -/
theorem meets_two (x : ℝ) : ∃ m : ℤ, {n : ℤ | (Ioo (x - 1 / 2) (x + 1 / 2) ∩ Icc (n : ℝ) (n + 1)).Nonempty}
    ⊆ {m - 1, m} := by
  refine ⟨⌈x + 1 / 2⌉ - 1, ?_⟩
  rintro n ⟨y, ⟨h1, h2⟩, h3, h4⟩
  have a : (n : ℝ) < ⌈x + 1 / 2⌉ := by linarith [Int.le_ceil (x + 1 / 2)]
  have b : (⌈x + 1 / 2⌉ : ℝ) < n + 3 := by linarith [Int.ceil_lt_add_one (x + 1 / 2)]
  have a : n < ⌈x + 1 / 2⌉ := by exact_mod_cast a
  have b : ⌈x + 1 / 2⌉ < n + 3 := by exact_mod_cast b
  simp only [mem_insert_iff, mem_singleton_iff]
  omega

theorem unit_intervals : ⋃ n : ℤ, Icc (n : ℝ) (n + 1) = univ :=
  eq_univ_of_forall fun x => mem_iUnion.2 ⟨⌊x⌋, Int.floor_le x, (Int.lt_floor_add_one x).le⟩

/-- Continuous on each interval `[n, n + 1]`, so continuous. -/
theorem integers {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y}
    (hf : ∀ n : ℤ, Continuous ((Icc (n : ℝ) (n + 1)).domRestrict f)) : Continuous f := by
  refine few_at_a_time unit_intervals (fun _ => isClosed_Icc) (fun x => ?_) hf
  obtain ⟨m, hm⟩ := meets_two x
  exact ⟨Ioo (x - 1 / 2) (x + 1 / 2), isOpen_Ioo, ⟨by linarith, by linarith⟩,
    ((toFinite {m - 1, m}).subset hm).image _⟩

/-! ### Up and down on each piece -/

/-- Up from `0` to `1` and down again on `[1/(n+1), 1/n]`. -/
noncomputable def tent (n x : ℝ) : ℝ := 1 - |2 * n * (n + 1) * x - (2 * n + 1)|

/-- On `[1/(n+1), 1/n]` the function `tent n`. -/
noncomputable def zigzag (x : ℝ) : ℝ := tent ⌊1 / x⌋ x

theorem tent_right {n : ℝ} (hn : 0 < n) : tent n (1 / n) = 0 := by
  unfold tent
  rw [show 2 * n * (n + 1) * (1 / n) - (2 * n + 1) = 1 by field_simp; ring, abs_one, sub_self]

theorem tent_left {n : ℝ} (hn : 0 < n) : tent n (1 / (n + 1)) = 0 := by
  unfold tent
  rw [show 2 * n * (n + 1) * (1 / (n + 1)) - (2 * n + 1) = -1 by field_simp; ring, abs_neg, abs_one,
    sub_self]

theorem tent_middle {n : ℝ} (hn : 0 < n) : tent n ((1 / (n + 1) + 1 / n) / 2) = 1 := by
  unfold tent
  rw [show 2 * n * (n + 1) * ((1 / (n + 1) + 1 / n) / 2) - (2 * n + 1) = 0 by field_simp; ring,
    abs_zero, sub_zero]

theorem continuous_tent (n : ℝ) : Continuous (tent n) := by unfold tent; fun_prop

theorem zigzag_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Icc (1 / ((n : ℝ) + 1)) (1 / n)) :
    zigzag x = tent n x := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have h1 : (n : ℝ) ≤ 1 / x := (le_one_div n0 x0).2 hx.2
  rcases hx.1.eq_or_lt with h | h
  · -- the left end belongs to the next piece as well
    have e : 1 / x = ((n + 1 : ℕ) : ℝ) := by rw [← h, one_div_one_div]; push_cast; rfl
    unfold zigzag
    rw [e, Int.floor_natCast, ← h, tent_left n0]
    push_cast
    exact tent_right (by positivity)
  · have h2 : 1 / x < n + 1 := (one_div_lt x0 (by positivity)).2 h
    have e : ⌊1 / x⌋ = (n : ℤ) := Int.floor_eq_iff.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    unfold zigzag
    rw [e, Int.cast_natCast]

theorem ends {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < 1 / (n + 1) ∧ (1 : ℝ) / (n + 1) < 1 / n ∧
    (1 : ℝ) / n ≤ 1 := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity, one_div_lt_one_div_of_lt (by linarith) (by linarith),
    (div_le_one (by linarith)).2 n1⟩

theorem zigzag_end {n : ℕ} (hn : 1 ≤ n) : zigzag (1 / n) = 0 := by
  rw [zigzag_eq hn ⟨(ends hn).2.1.le, le_rfl⟩]
  exact tent_right (by exact_mod_cast hn)

theorem zigzag_middle {n : ℕ} (hn : 1 ≤ n) : zigzag ((1 / ((n : ℝ) + 1) + 1 / n) / 2) = 1 := by
  obtain ⟨-, h, -⟩ := ends hn
  rw [zigzag_eq hn ⟨by linarith, by linarith⟩]
  exact tent_middle (by exact_mod_cast hn)

/-- The pieces cover the numbers from `0` to `1` without `0`. -/
theorem pieces : ⋃ n : {n : ℕ // 1 ≤ n}, Icc (1 / ((n : ℕ) + 1 : ℝ)) (1 / (n : ℕ)) = Ioc 0 1 := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨n, h1, h2⟩
    exact ⟨(ends n.2).1.trans_le h1, h2.trans (ends n.2).2.2⟩
  · rintro ⟨h0, h1⟩
    have h : 1 ≤ 1 / x := (le_div_iff₀ h0).2 (by linarith)
    have hn : 1 ≤ ⌊1 / x⌋₊ := (Nat.one_le_floor_iff _).2 h
    refine ⟨⟨⌊1 / x⌋₊, hn⟩, ?_, ?_⟩
    · exact (one_div_le (by positivity) h0).2 (Nat.lt_floor_add_one _).le
    · exact (le_one_div h0 (by exact_mod_cast hn)).2 (Nat.floor_le (by positivity))

/-- Any function on `[0, 1]` with the value `0` at each `1/n` and `1` in the middle of each piece is not
continuous at `0`: no number has a distance less than `1/2` from both `0` and `1`. -/
theorem not_continuous_at_zero (g : Icc (0 : ℝ) 1 → ℝ)
    (h0 : ∀ n : ℕ, 1 ≤ n → ∀ x : Icc (0 : ℝ) 1, (x : ℝ) = 1 / n → g x = 0)
    (h1 : ∀ n : ℕ, 1 ≤ n → ∀ x : Icc (0 : ℝ) 1, (x : ℝ) = (1 / ((n : ℝ) + 1) + 1 / n) / 2 → g x = 1) :
    ¬ ContinuousAt g 0 := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 h (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨a, b, c⟩ := ends (Nat.le_add_left 1 k)
  have hk' : (1 : ℝ) / (k + 1 : ℕ) < δ := by exact_mod_cast hk
  have near (x : Icc (0 : ℝ) 1) (hx : (x : ℝ) ≤ 1 / (k + 1 : ℕ)) : |g x - g 0| < 1 / 2 := by
    refine hd ?_
    rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg x.2.1]
    exact hx.trans_lt hk'
  have e0 := near ⟨1 / (k + 1 : ℕ), by positivity, c⟩ le_rfl
  have e1 := near ⟨(1 / (((k + 1 : ℕ) : ℝ) + 1) + 1 / (k + 1 : ℕ)) / 2, by positivity, by linarith⟩
    (show _ / 2 ≤ _ by linarith)
  rw [h0 (k + 1) (Nat.le_add_left 1 k) _ rfl] at e0
  rw [h1 (k + 1) (Nat.le_add_left 1 k) _ rfl] at e1
  linarith [(abs_lt.1 e0).1, (abs_lt.1 e1).2]

/-! ### Joining two walks -/

section walks
variable {X : Type*} [TopologicalSpace X]

/-- `w` is `u` up to the time `c`, and `v` from then on, each run through at constant speed. -/
def Joined (c : ℝ) (u v w : Icc (0 : ℝ) 1 → X) : Prop :=
  (∀ t s : Icc (0 : ℝ) 1, (t : ℝ) ≤ c → (s : ℝ) = t / c → w t = u s) ∧
    ∀ t s : Icc (0 : ℝ) 1, c ≤ (t : ℝ) → (s : ℝ) = (t - c) / (1 - c) → w t = v s

omit [TopologicalSpace X] in
/-- Both formulas say the same at the time `c`, so there is such a `w`. -/
theorem exists_joined {c : ℝ} (h0 : 0 < c) {u v : Icc (0 : ℝ) 1 → X} (h : u 1 = v 0) :
    ∃ w, Joined c u v w := by
  classical
  refine ⟨fun t => if (t : ℝ) ≤ c then u (projIcc 0 1 zero_le_one (t / c))
    else v (projIcc 0 1 zero_le_one ((t - c) / (1 - c))), fun t s ht hs => ?_, fun t s ht hs => ?_⟩
  · dsimp only
    rw [ite_eq_left ht, ← hs, projIcc_val]
  · dsimp only
    rcases ht.eq_or_lt with e | e
    · have hs0 : s = 0 := Subtype.ext (by rw [hs, ← e]; simp)
      rw [ite_eq_left e.ge, ← e, div_self h0.ne', hs0, ← h, projIcc_right]
      rfl
    · rw [ite_eq_right e.not_ge, ← hs, projIcc_val]

/-- The two halves of `[0, 1]` are closed, so `w` is continuous. -/
theorem walk_joined {c : ℝ} (h0 : 0 < c) (h1 : c < 1) {u v w : Icc (0 : ℝ) 1 → X} {q r s : X}
    (hu : IsWalk u q r) (hv : IsWalk v r s) (h : Joined c u v w) : IsWalk w q s := by
  have h1' : 0 < 1 - c := sub_pos.2 h1
  refine ⟨two_closed (A := {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ c})
    (B := {t : Icc (0 : ℝ) 1 | c ≤ (t : ℝ)})
    (isClosed_le continuous_subtypeVal continuous_const)
    (isClosed_le continuous_const continuous_subtypeVal)
    (eq_univ_of_forall fun t => le_total (t : ℝ) c) ?_ ?_, ?_, ?_⟩
  · have k : Continuous fun t : {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ c} =>
        (⟨(t : ℝ) / c, div_nonneg t.1.2.1 h0.le, (div_le_one h0).2 t.2⟩ : Icc (0 : ℝ) 1) :=
      Continuous.subtype_mk (by fun_prop) _
    exact (hu.1.comp k).congr fun t => (h.1 t _ t.2 rfl).symm
  · have k : Continuous fun t : {t : Icc (0 : ℝ) 1 | c ≤ (t : ℝ)} =>
        (⟨((t : ℝ) - c) / (1 - c), div_nonneg (sub_nonneg.2 t.2) h1'.le,
          (div_le_one h1').2 (by linarith [t.1.2.2])⟩ : Icc (0 : ℝ) 1) :=
      Continuous.subtype_mk (by fun_prop) _
    exact (hv.1.comp k).congr fun t => (h.2 t _ t.2 rfl).symm
  · rw [h.1 0 0 h0.le (by simp), hu.2.1]
  · rw [h.2 1 1 h1.le (by simp [div_self h1'.ne']), hv.2.2]

/-- One can walk from `q` to `r`. -/
def Reach (q r : X) : Prop := ∃ w, IsWalk w q r

theorem reach_refl (q : X) : Reach q q := ⟨fun _ => q, continuous_const, rfl, rfl⟩

/-- One can walk back. -/
theorem reach_symm {q r : X} : Reach q r → Reach r q := by
  rintro ⟨w, hw, h0, h1⟩
  exact ⟨w ∘ unitInterval.symm, hw.comp unitInterval.continuous_symm, by simp [h1], by simp [h0]⟩

theorem reach_trans {q r s : X} : Reach q r → Reach r s → Reach q s := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨w, hw⟩ := exists_joined (c := 1 / 2) (by norm_num) (hu.2.2.trans hv.2.1.symm)
  exact ⟨w, walk_joined (by norm_num) (by norm_num) hu hv hw⟩

/-- The relation "one can walk from `q` to `r`". -/
def walks (X : Type*) [TopologicalSpace X] : Setoid X where
  r := Reach
  iseqv := ⟨reach_refl, reach_symm, reach_trans⟩

omit [TopologicalSpace X] in
/-- For the time `1/2` these are the formulas of the text. -/
theorem joined_half (u v w : Icc (0 : ℝ) 1 → X) : Joined (1 / 2) u v w ↔
    (∀ t s : Icc (0 : ℝ) 1, (t : ℝ) ≤ 1 / 2 → (s : ℝ) = 2 * t → w t = u s) ∧
      ∀ t s : Icc (0 : ℝ) 1, 1 / 2 ≤ (t : ℝ) → (s : ℝ) = 2 * t - 1 → w t = v s := by
  have a (t : ℝ) : t / (1 / 2) = 2 * t := by ring
  have b (t : ℝ) : (t - 1 / 2) / (1 - 1 / 2) = 2 * t - 1 := by ring
  simp only [Joined, a, b]

end walks

/-- The claim `m4`. -/
theorem certificate :
    -- the cut at the integers
    (∀ (Y : Type*) [TopologicalSpace Y] (f : ℝ → Y),
      (∀ n : ℤ, Continuous ((Icc (n : ℝ) (n + 1)).domRestrict f)) → Continuous f) ∧
    -- the pieces `[1/(n+1), 1/n]` and the point `0` make up `[0, 1]`; there is a function that is
    -- continuous on each piece, `0` at the ends and `1` in the middle
    (((⋃ n : {n : ℕ // 1 ≤ n}, Icc (1 / ((n : ℕ) + 1 : ℝ)) (1 / (n : ℕ))) = Ioc 0 1 ∧
        {0} ∪ Ioc (0 : ℝ) 1 = Icc 0 1) ∧
      ∃ f : ℝ → ℝ, ∀ n : ℕ, 1 ≤ n →
        Continuous ((Icc (1 / ((n : ℝ) + 1)) (1 / n)).domRestrict f) ∧
          f (1 / n) = 0 ∧ f ((1 / ((n : ℝ) + 1) + 1 / n) / 2) = 1) ∧
    -- no such function is continuous at `0`, whatever its value there
    (∀ f : ℝ → ℝ, (∀ n : ℕ, 1 ≤ n → f (1 / n) = 0 ∧ f ((1 / ((n : ℝ) + 1) + 1 / n) / 2) = 1) →
      ∀ g : Icc (0 : ℝ) 1 → ℝ, (∀ x : Icc (0 : ℝ) 1, 0 < (x : ℝ) → g x = f x) → ¬ ContinuousAt g 0) ∧
    -- two walks make one: the formulas define one map `w`, and it is a walk
    (∀ (X : Type*) [TopologicalSpace X] (q r s : X) (u v : Icc (0 : ℝ) 1 → X),
      IsWalk u q r → IsWalk v r s →
      ∃ w, ((∀ t s : Icc (0 : ℝ) 1, (t : ℝ) ≤ 1 / 2 → (s : ℝ) = 2 * t → w t = u s) ∧
        ∀ t s : Icc (0 : ℝ) 1, 1 / 2 ≤ (t : ℝ) → (s : ℝ) = 2 * t - 1 → w t = v s) ∧ IsWalk w q s) ∧
    -- the relation "there is a walk from `q` to `r`"
    (∀ (X : Type*) [TopologicalSpace X], Equivalence fun q r : X => ∃ w, IsWalk w q r) := by
  refine ⟨fun Y _ f => integers, ⟨⟨pieces, ?_⟩, zigzag, fun n hn => ⟨?_, zigzag_end hn,
    zigzag_middle hn⟩⟩, fun f hf g hg => ?_, fun X _ q r s u v hu hv => ?_,
    fun X _ => (walks X).iseqv⟩
  · rw [union_comm, Ioc_union_left zero_le_one]
  · exact ((continuous_tent n).comp continuous_subtypeVal).congr fun x => (zigzag_eq hn x.2).symm
  · refine not_continuous_at_zero g (fun n hn x hx => ?_) fun n hn x hx => ?_
    · obtain ⟨a, b, -⟩ := ends hn
      rw [hg x (by rw [hx]; linarith), hx, (hf n hn).1]
    · obtain ⟨a, b, -⟩ := ends hn
      rw [hg x (by rw [hx]; linarith), hx, (hf n hn).2]
  · obtain ⟨w, hw⟩ := exists_joined (c := 1 / 2) (by norm_num)
      (hu.2.2.trans hv.2.1.symm)
    exact ⟨w, (joined_half u v w).1 hw, walk_joined (by norm_num) (by norm_num) hu hv hw⟩

end Arche.Developments.CutAndJoin.Claim4
