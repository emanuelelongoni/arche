import Arche.Developments.CloseEnough.Claim1
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

namespace Arche.Drills.Items.CloseEnough

/-!
Certificates for the drills of
`library/drills/dev.top.filters.filters-suffice.close-enough.yaml`.

Filters are families of sets, as in `Arche.Developments.CloseEnough.Claim1`: `FilterBase 𝓑` says that
`𝓑` is not empty, that no member is empty, and that inside `B ∩ B'` there lies a member; `Laws` is a
filter, `Proper` a filter without `∅`, `generatedBy 𝓑` the family of all sets that contain a member
of `𝓑`, and `reaches 𝓕 x` says that every open set around `x` belongs to `𝓕`.
-/

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases
open Arche.Developments.CloseEnough.Claim1

/-! ### Can they say "close enough"? -/

/-- All open intervals of length 1 on the line. -/
def unitIntervals : Set (Set ℝ) := {B | ∃ x : ℝ, B = Ioo x (x + 1)}

/-- For each `k ≥ 1` the set of all positive multiples of `k`. -/
def multiples : Set (Set ℕ) := {B | ∃ k : ℕ, 1 ≤ k ∧ B = {n | 0 < n ∧ k ∣ n}}

/-- Drill `dev.top.filters.filters-suffice.close-enough/which-are-bases`. The intervals `(r, ∞)`, the
one set `{1, 2, 3}` and the sets of positive multiples are filter bases. The open intervals of length
1 are not, since `(0, 1)` and `(1, 2)` have no common point. The infinite sets of natural numbers are
not, since the even and the odd numbers have no common element. Of any two sets `(r, ∞)` one lies in
the other, and the common multiples of `k` and `l` contain the multiples of `kl`. -/
theorem which_are_bases :
    (FilterBase rays ∧ FilterBase {({1, 2, 3} : Set ℕ)} ∧ ¬ FilterBase unitIntervals ∧
      FilterBase multiples ∧ ¬ FilterBase {B : Set ℕ | B.Infinite}) ∧
    (∀ r s : ℝ, Ioi r ⊆ Ioi s ∨ Ioi s ⊆ Ioi r) ∧
    (∀ k l : ℕ, {n | 0 < n ∧ k * l ∣ n} ⊆ {n | 0 < n ∧ k ∣ n} ∩ {n | 0 < n ∧ l ∣ n}) ∧
    (Ioo (0 : ℝ) 1 ∈ unitIntervals ∧ Ioo (1 : ℝ) 2 ∈ unitIntervals ∧
      Ioo (0 : ℝ) 1 ∩ Ioo 1 2 = ∅) ∧
    ({n : ℕ | Even n}.Infinite ∧ {n : ℕ | Odd n}.Infinite ∧
      {n : ℕ | Even n} ∩ {n | Odd n} = ∅) := by
  have hmul : ∀ k l : ℕ,
      {n | 0 < n ∧ k * l ∣ n} ⊆ {n | 0 < n ∧ k ∣ n} ∩ {n | 0 < n ∧ l ∣ n} := fun k l n hn =>
    ⟨⟨hn.1, dvd_of_mul_right_dvd hn.2⟩, hn.1, dvd_of_mul_left_dvd hn.2⟩
  have h01 : Ioo (0 : ℝ) 1 ∈ unitIntervals := ⟨0, by rw [zero_add]⟩
  have h12 : Ioo (1 : ℝ) 2 ∈ unitIntervals := ⟨1, by rw [one_add_one_eq_two]⟩
  have hd : Ioo (0 : ℝ) 1 ∩ Ioo 1 2 = ∅ :=
    eq_empty_of_forall_notMem fun _ h => lt_asymm h.1.2 h.2.1
  have heven : {n : ℕ | Even n}.Infinite :=
    infinite_of_injective_forall_mem (f := fun n => 2 * n) (fun _ _ h => by simpa using h)
      fun n => even_two_mul n
  have hodd : {n : ℕ | Odd n}.Infinite :=
    infinite_of_injective_forall_mem (f := fun n => 2 * n + 1) (fun _ _ h => by simpa using h)
      fun n => ⟨n, rfl⟩
  have hp : {n : ℕ | Even n} ∩ {n | Odd n} = ∅ :=
    eq_empty_of_forall_notMem fun _ h => Nat.not_even_iff_odd.2 h.2 h.1
  -- two members without a common point
  have no : ∀ {X : Type} {𝓑 : Set (Set X)} {B B' : Set X}, B ∈ 𝓑 → B' ∈ 𝓑 → B ∩ B' = ∅ →
      ¬ FilterBase 𝓑 := by
    intro X 𝓑 B B' hB hB' he h
    obtain ⟨C, hC, hs⟩ := h.smaller B hB B' hB'
    obtain ⟨x, hx⟩ := h.point C hC
    have := hs hx
    rwa [he] at this
  refine ⟨⟨rays_base, ⟨singleton_nonempty _, ?_, ?_⟩, no h01 h12 hd, ?_, no heven hodd hp⟩,
    fun r s => ?_, hmul, ⟨h01, h12, hd⟩, heven, hodd, hp⟩
  · rintro _ rfl
    exact ⟨1, by simp⟩
  · rintro _ rfl _ rfl
    exact ⟨_, rfl, (inter_self _).symm.subset⟩
  · exact base_of ⟨1, le_rfl⟩ (fun k hk => ⟨k, hk, dvd_rfl⟩)
      fun k l hk hl => ⟨k * l, Nat.mul_pos hk hl, hmul k l⟩
  · exact (le_total r s).symm.imp Ioi_subset_Ioi Ioi_subset_Ioi

/-- Two families say the same if every member of one contains a member of the other, and the other
way round. -/
def SaySame {X : Type*} (𝓑 𝓒 : Set (Set X)) : Prop :=
  (∀ B ∈ 𝓑, ∃ C ∈ 𝓒, C ⊆ B) ∧ ∀ C ∈ 𝓒, ∃ B ∈ 𝓑, B ⊆ C

/-- All `[2^n, ∞)` with `n = 1, 2, 3, …`. -/
def powers : Set (Set ℝ) := {B | ∃ n : ℕ, 1 ≤ n ∧ B = Ici ((2 : ℝ) ^ n)}

/-- All sets `{n, n + 1, n + 2, …}` of real numbers with `n = 1, 2, 3, …`. -/
def wholeTails : Set (Set ℝ) := {B | ∃ n : ℕ, 1 ≤ n ∧ B = {t : ℝ | ∃ m : ℕ, n ≤ m ∧ t = m}}

/-- All `(n, ∞)` without the point `n^2`, with `n = 2, 3, 4, …`. -/
def punctured : Set (Set ℝ) := {B | ∃ n : ℕ, 2 ≤ n ∧ B = Ioi (n : ℝ) \ {(n : ℝ) ^ 2}}

/-- All sets of the `t` with `|t| > r`, with `r > 0`. -/
def bothEnds : Set (Set ℝ) := {B | ∃ r : ℝ, r > 0 ∧ B = {t | |t| > r}}

/-- A family of non-empty sets that says the same as a filter base is one. -/
theorem SaySame.base {X : Type*} {𝓑 𝓒 : Set (Set X)} (h𝓑 : FilterBase 𝓑) (h : SaySame 𝓑 𝓒) :
    FilterBase 𝓒 := by
  refine ⟨?_, fun C hC => ?_, fun C hC C' hC' => ?_⟩
  · obtain ⟨B, hB⟩ := h𝓑.nonempty
    obtain ⟨C, hC, _⟩ := h.1 B hB
    exact ⟨C, hC⟩
  · obtain ⟨B, hB, hs⟩ := h.2 C hC
    exact (h𝓑.point B hB).mono hs
  · obtain ⟨B, hB, hs⟩ := h.2 C hC
    obtain ⟨B', hB', hs'⟩ := h.2 C' hC'
    obtain ⟨B'', hB'', hs''⟩ := h𝓑.smaller B hB B' hB'
    obtain ⟨C'', hC'', ht⟩ := h.1 B'' hB''
    exact ⟨C'', hC'', ht.trans (hs''.trans (inter_subset_inter hs hs'))⟩

/-- Two filter bases say the same iff they generate the same filter. -/
theorem saySame_iff {X : Type*} {𝓑 𝓒 : Set (Set X)} (h𝓑 : FilterBase 𝓑) (h𝓒 : FilterBase 𝓒) :
    SaySame 𝓑 𝓒 ↔ generatedBy 𝓑 = generatedBy 𝓒 := by
  constructor
  · exact fun h => (generatedBy_subset h𝓒.proper.1 h.1).antisymm
      (generatedBy_subset h𝓑.proper.1 h.2)
  · exact fun h => ⟨fun B hB => (h ▸ subset_generatedBy 𝓑 hB : B ∈ generatedBy 𝓒),
      fun C hC => (h ▸ subset_generatedBy 𝓒 hC : C ∈ generatedBy 𝓑)⟩

theorem wholeTails_no_ray : ∀ B ∈ wholeTails, ∀ r : ℝ, ¬ Ioi r ⊆ B := by
  rintro _ ⟨n, _, rfl⟩ r h
  obtain ⟨k, hk⟩ := exists_nat_gt r
  obtain ⟨m, _, hm⟩ := h (show r < (k : ℝ) + 1 / 2 by linarith)
  have h2 : 2 * k + 1 = 2 * m := by
    have hm' : (k : ℝ) + 1 / 2 = m := hm
    have : (2 : ℝ) * k + 1 = 2 * m := by linarith
    exact_mod_cast this
  omega

theorem bothEnds_not_right : ∀ B ∈ bothEnds, ¬ B ⊆ Ioi 0 := by
  rintro _ ⟨r, hr, rfl⟩ h
  have h1 : (-(r + 1) : ℝ) ∈ {t : ℝ | |t| > r} := by
    change r < |-(r + 1)|
    rw [abs_neg, abs_of_pos (by linarith)]
    linarith
  have h2 : (0 : ℝ) < -(r + 1) := h h1
  linarith

/-- Drill `dev.top.filters.filters-suffice.close-enough/same-meaning`. The families of all `(n, ∞)`,
of all `[2^n, ∞)`, and of all `(n, ∞)` without `n^2` say the same as all `(r, ∞)`. The sets of whole
numbers do not, since none of them contains an interval `(r, ∞)`. The sets `|t| > r` do not, since
none of them lies in `(0, ∞)`. All families are filter bases, and to say the same is to generate the
same filter. -/
theorem same_meaning :
    (SaySame rays natRays ∧ SaySame rays powers ∧ ¬ SaySame rays wholeTails ∧
      SaySame rays punctured ∧ ¬ SaySame rays bothEnds) ∧
    (FilterBase rays ∧ FilterBase natRays ∧ FilterBase powers ∧ FilterBase wholeTails ∧
      FilterBase punctured ∧ FilterBase bothEnds) ∧
    (∀ B ∈ wholeTails, ∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ B) ∧
    (∀ B ∈ bothEnds, ¬ B ⊆ Ioi 0) ∧
    (∀ (X : Type*) (𝓑 𝓒 : Set (Set X)), FilterBase 𝓑 → FilterBase 𝓒 →
      (SaySame 𝓑 𝓒 ↔ generatedBy 𝓑 = generatedBy 𝓒)) := by
  have h0 : SaySame rays natRays := (saySame_iff rays_base natRays_base).2 rays_eq_natRays
  have h1 : SaySame rays powers := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨r, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_gt r
      refine ⟨_, ⟨n + 1, by omega, rfl⟩, fun t (ht : (2 : ℝ) ^ (n + 1) ≤ t) => ?_⟩
      have h2 : ((n + 1 : ℕ) : ℝ) < 2 ^ (n + 1) := by exact_mod_cast (n + 1).lt_two_pow_self
      push_cast at h2
      change r < t
      linarith
    · rintro _ ⟨n, _, rfl⟩
      exact ⟨_, ⟨2 ^ n, rfl⟩, Ioi_subset_Ici_self⟩
  have h3 : SaySame rays punctured := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨r, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_gt r
      refine ⟨_, ⟨n + 2, by omega, rfl⟩, fun t ht => ?_⟩
      have ht' : ((n + 2 : ℕ) : ℝ) < t := ht.1
      push_cast at ht'
      change r < t
      linarith
    · rintro _ ⟨n, hn, rfl⟩
      refine ⟨_, ⟨(n : ℝ) ^ 2, rfl⟩, fun t (ht : (n : ℝ) ^ 2 < t) => ⟨?_, ht.ne'⟩⟩
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      change (n : ℝ) < t
      nlinarith
  have b2 : FilterBase wholeTails := by
    refine base_of ⟨1, le_rfl⟩ (fun n _ => ⟨n, n, le_rfl, rfl⟩) fun n m hn _ =>
      ⟨max n m, hn.trans (le_max_left n m), ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨⟨k, (le_max_left n m).trans hk, rfl⟩, k, (le_max_right n m).trans hk, rfl⟩
  have b4 : FilterBase bothEnds := by
    refine base_of ⟨1, one_pos⟩ (fun r hr => ⟨r + 1, ?_⟩) fun r s hr _ =>
      ⟨max r s, lt_max_of_lt_left hr, fun t (ht : max r s < |t|) => max_lt_iff.1 ht⟩
    change r < |r + 1|
    rw [abs_of_pos (by linarith)]
    linarith
  refine ⟨⟨h0, h1, fun h => ?_, h3, fun h => ?_⟩,
    ⟨rays_base, natRays_base, h1.base rays_base, b2, h3.base rays_base, b4⟩, ?_,
    bothEnds_not_right, fun X 𝓑 𝓒 => saySame_iff⟩
  · obtain ⟨_, ⟨r, rfl⟩, hs⟩ := h.2 _ ⟨1, le_rfl, rfl⟩
    exact wholeTails_no_ray _ ⟨1, le_rfl, rfl⟩ r hs
  · obtain ⟨B, hB, hs⟩ := h.1 _ ⟨0, rfl⟩
    exact bothEnds_not_right B hB hs
  · rintro _ ⟨n, _, rfl⟩ a b hab h
    obtain ⟨x, hx, hab'⟩ := exists_irrational_btwn hab
    obtain ⟨m, _, hm⟩ := h hab'
    exact hx ⟨m, by simp [hm]⟩

/-! ### Along which family? -/

/-- `y` is the limit of `f` along the family `𝓑`: for every open interval around `y` there is a member
of the family that `f` sends into it. -/
def IsLimit (f : ℝ → ℝ) (𝓑 : Set (Set ℝ)) (y : ℝ) : Prop :=
  ∀ a b : ℝ, a < y → y < b → ∃ B ∈ 𝓑, ∀ t ∈ B, f t ∈ Ioo a b

/-- The largest whole number that is not greater than `t`. -/
noncomputable def whole (t : ℝ) : ℝ := (⌊t⌋ : ℝ)

/-- If `f` has only the value `c` on one member of a filter base, then `c` is the one limit. -/
theorem isLimit_iff {f : ℝ → ℝ} {𝓑 : Set (Set ℝ)} (h : FilterBase 𝓑) {B : Set ℝ} (hB : B ∈ 𝓑) {c : ℝ}
    (hc : ∀ t ∈ B, f t = c) (y : ℝ) : IsLimit f 𝓑 y ↔ y = c := by
  constructor
  · intro hy
    have key : ∀ a b : ℝ, a < y → y < b → c ∈ Ioo a b := by
      intro a b ha hb
      obtain ⟨B', hB', hs⟩ := hy a b ha hb
      obtain ⟨C, hC, hCs⟩ := h.smaller B hB B' hB'
      obtain ⟨t, ht⟩ := h.point C hC
      have := hs t (hCs ht).2
      rwa [hc t (hCs ht).1] at this
    rcases lt_trichotomy y c with hlt | heq | hgt
    · exact absurd (key (y - 1) c (by linarith) hlt).2 (lt_irrefl c)
    · exact heq
    · exact absurd (key c (y + 1) hgt (by linarith)).1 (lt_irrefl c)
  · rintro rfl a b ha hb
    exact ⟨B, hB, fun t ht => by rw [hc t ht]; exact ⟨ha, hb⟩⟩

theorem whole_eq {t : ℝ} (n : ℤ) (h1 : (n : ℝ) ≤ t) (h2 : t < n + 1) : whole t = n := by
  rw [whole, Int.floor_eq_iff.2 ⟨h1, h2⟩]

/-- Drill `dev.top.filters.filters-suffice.close-enough/one-function-many-limits`. The largest whole
number `≤ t` has exactly one limit along each of the families: `1` along all `(2 - r, 2)`, `2` along
all `(2, 2 + r)`, `5` along all `(5.5 - r, 5.5 + r)`, and `0` along the one set `(0, 1)`. It is the
only value there on a member of the family. -/
theorem one_function_many_limits :
    (∀ t : ℝ, ∃ n : ℤ, whole t = n ∧ (n : ℝ) ≤ t ∧ ∀ m : ℤ, (m : ℝ) ≤ t → m ≤ n) ∧
    (∀ y, IsLimit whole {B | ∃ r : ℝ, (0 < r ∧ r < 1) ∧ B = Ioo (2 - r) 2} y ↔ y = 1) ∧
    (∀ y, IsLimit whole {B | ∃ r : ℝ, (0 < r ∧ r < 1) ∧ B = Ioo 2 (2 + r)} y ↔ y = 2) ∧
    (∀ y, IsLimit whole {B | ∃ r : ℝ, r > 0 ∧ B = Ioo (5.5 - r) (5.5 + r)} y ↔ y = 5) ∧
    (∀ y, IsLimit whole {{t | 0 < t ∧ t < 1}} y ↔ y = 0) ∧
    ((∀ r : ℝ, r < 1 → ∀ t ∈ Ioo (2 - r) 2, whole t = 1) ∧
      (∀ r : ℝ, r < 1 → ∀ t ∈ Ioo 2 (2 + r), whole t = 2) ∧
      (∀ t ∈ Ioo (5.5 - 1 / 2 : ℝ) (5.5 + 1 / 2), whole t = 5) ∧
      ∀ t : ℝ, 0 < t ∧ t < 1 → whole t = 0) := by
  have v1 : ∀ r : ℝ, r < 1 → ∀ t ∈ Ioo (2 - r) 2, whole t = 1 := fun r hr t ht => by
    have := whole_eq (t := t) 1 (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2])
    simpa using this
  have v2 : ∀ r : ℝ, r < 1 → ∀ t ∈ Ioo 2 (2 + r), whole t = 2 := fun r hr t ht => by
    have := whole_eq (t := t) 2 (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2])
    simpa using this
  have v3 : ∀ t ∈ Ioo (5.5 - 1 / 2 : ℝ) (5.5 + 1 / 2), whole t = 5 := fun t ht => by
    obtain ⟨h1, h2⟩ := ht
    norm_num at h1 h2
    have := whole_eq (t := t) 5 (by push_cast; linarith) (by push_cast; linarith)
    simpa using this
  have v4 : ∀ t : ℝ, 0 < t ∧ t < 1 → whole t = 0 := fun t ht => by
    have := whole_eq (t := t) 0 (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2])
    simpa using this
  have half : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨fun t => ⟨⌊t⌋, rfl, Int.floor_le t, fun m hm => Int.le_floor.2 hm⟩,
    fun y => isLimit_iff ?_ (by exact ⟨1 / 2, half, rfl⟩) (v1 _ half.2) y,
    fun y => isLimit_iff ?_ (by exact ⟨1 / 2, half, rfl⟩) (v2 _ half.2) y,
    fun y => isLimit_iff ?_ (by exact ⟨1 / 2, half.1, rfl⟩) v3 y,
    fun y => isLimit_iff ?_ (mem_singleton _) v4 y, v1, v2, v3, v4⟩
  · refine base_of ⟨1 / 2, half⟩ (fun r hr => nonempty_Ioo.2 (by linarith [hr.1]))
      fun r s hr hs => ⟨min r s, ⟨lt_min hr.1 hs.1, (min_le_left r s).trans_lt hr.2⟩, fun t ht => ?_⟩
    have := min_le_left r s
    have := min_le_right r s
    exact ⟨⟨by linarith [ht.1], ht.2⟩, by linarith [ht.1], ht.2⟩
  · refine base_of ⟨1 / 2, half⟩ (fun r hr => nonempty_Ioo.2 (by linarith [hr.1]))
      fun r s hr hs => ⟨min r s, ⟨lt_min hr.1 hs.1, (min_le_left r s).trans_lt hr.2⟩, fun t ht => ?_⟩
    have := min_le_left r s
    have := min_le_right r s
    exact ⟨⟨ht.1, by linarith [ht.2]⟩, ht.1, by linarith [ht.2]⟩
  · refine base_of ⟨1 / 2, half.1⟩ (fun r hr => nonempty_Ioo.2 (by linarith))
      fun r s hr hs => ⟨min r s, lt_min hr hs, fun t ht => ?_⟩
    have := min_le_left r s
    have := min_le_right r s
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩
  · refine ⟨singleton_nonempty _, ?_, ?_⟩
    · rintro _ rfl
      exact ⟨1 / 2, half⟩
    · rintro _ rfl _ rfl
      exact ⟨_, rfl, (inter_self _).symm.subset⟩

/-! ### Count the filters -/

/-- The space of the drill. Its points `1, 2, 3` are the elements `0, 1, 2` of `Fin 3`, and the open
sets are `∅`, `{3}`, `{2, 3}` and the whole. -/
@[instance_reducible]
def space : TopologicalSpace (Fin 3) where
  IsOpen U := U = ∅ ∨ U = {2} ∨ U = {1, 2} ∨ U = univ
  isOpen_univ := .inr (.inr (.inr rfl))
  isOpen_inter U V hU hV := by
    rcases hU with rfl | rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl | rfl <;> simp
  isOpen_sUnion 𝓤 h := by
    by_cases h0 : univ ∈ 𝓤
    · exact .inr (.inr (.inr (univ_subset_iff.1 (subset_sUnion_of_mem h0))))
    by_cases h1 : ({1, 2} : Set (Fin 3)) ∈ 𝓤
    · refine .inr (.inr (.inl ((sUnion_subset fun U hU => ?_).antisymm (subset_sUnion_of_mem h1))))
      rcases h U hU with rfl | rfl | rfl | rfl
      · exact empty_subset _
      · simp
      · exact Subset.rfl
      · exact absurd hU h0
    by_cases h2 : ({2} : Set (Fin 3)) ∈ 𝓤
    · refine .inr (.inl ((sUnion_subset fun U hU => ?_).antisymm (subset_sUnion_of_mem h2)))
      rcases h U hU with rfl | rfl | rfl | rfl
      · exact empty_subset _
      · exact Subset.rfl
      · exact absurd hU h1
      · exact absurd hU h0
    · refine .inl (sUnion_eq_empty.2 fun U hU => ?_)
      rcases h U hU with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hU h2
      · exact absurd hU h1
      · exact absurd hU h0

/-- The family of all sets that contain `A`. -/
def above {X : Type*} (A : Set X) : Set (Set X) := {S | A ⊆ S}

/-- A proper filter on a finite set consists of all sets that contain its smallest member, and this
is not empty. -/
theorem proper_iff_above {X : Type*} [Finite X] (𝓕 : Set (Set X)) :
    Proper 𝓕 ↔ ∃ A : Set X, A.Nonempty ∧ 𝓕 = above A := by
  constructor
  · intro h
    have hm : ⋂₀ 𝓕 ∈ 𝓕 := sInter_mem h.1 (toFinite 𝓕) Subset.rfl
    exact ⟨_, pointExists h hm, Subset.antisymm (fun S hS => sInter_subset_of_mem hS)
      fun S hS => h.1.enlarge hm hS⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨⟨⟨A, Subset.rfl⟩, fun h1 h2 => h1.trans h2, fun h1 h2 => subset_inter h1 h2⟩,
      fun h => hA.not_subset_empty h⟩

theorem above_injective {X : Type*} : Function.Injective (above (X := X)) := fun A B h =>
  Subset.antisymm (show B ∈ above A from h ▸ (Subset.rfl : B ⊆ B))
    (show A ∈ above B from h ▸ (Subset.rfl : A ⊆ A))

/-- So the proper filters with a property are counted by the non-empty sets `A` with a property. -/
theorem count_filters {P : Set (Set (Fin 3)) → Prop} (Q : Finset (Fin 3) → Prop) [DecidablePred Q]
    (h : ∀ A : Finset (Fin 3), P (above (A : Set (Fin 3))) ↔ Q A) :
    {𝓕 | Proper 𝓕 ∧ P 𝓕}.ncard =
      ((Finset.univ : Finset (Finset (Fin 3))).filter fun A => A.Nonempty ∧ Q A).card := by
  have e : {𝓕 | Proper 𝓕 ∧ P 𝓕} = (fun A : Finset (Fin 3) => above (A : Set (Fin 3))) ''
      ((Finset.univ : Finset (Finset (Fin 3))).filter fun A => A.Nonempty ∧ Q A) := by
    ext 𝓕
    simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hP⟩
      obtain ⟨A, hA, rfl⟩ := (proper_iff_above 𝓕).1 hp
      lift A to Finset (Fin 3) using toFinite A
      exact ⟨A, ⟨Finset.coe_nonempty.1 hA, (h A).1 hP⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hQ⟩, rfl⟩
      exact ⟨(proper_iff_above _).2 ⟨A, Finset.coe_nonempty.2 hA, rfl⟩, (h A).2 hQ⟩
  have hi : Function.Injective fun A : Finset (Fin 3) => above (A : Set (Fin 3)) :=
    above_injective.comp Finset.coe_injective
  rw [e, ncard_image_of_injective _ hi, ncard_coe_finset]

theorem reaches_one (𝓕 : Set (Set (Fin 3))) (h : Laws 𝓕) : @reaches _ space 𝓕 0 := by
  obtain ⟨A, hA⟩ := h.someSet
  rintro U (rfl | rfl | rfl | rfl) hx
  · exact absurd hx (notMem_empty _)
  · simp at hx
  · simp at hx
  · exact h.enlarge hA (subset_univ A)

theorem reaches_two (𝓕 : Set (Set (Fin 3))) (h : Laws 𝓕) :
    @reaches _ space 𝓕 1 ↔ {1, 2} ∈ 𝓕 := by
  refine ⟨fun hr => hr _ (.inr (.inr (.inl rfl))) (by simp), fun hA => ?_⟩
  rintro U (rfl | rfl | rfl | rfl) hx
  · exact absurd hx (notMem_empty _)
  · simp at hx
  · exact hA
  · exact h.enlarge hA (subset_univ _)

theorem reaches_three (𝓕 : Set (Set (Fin 3))) (h : Laws 𝓕) :
    @reaches _ space 𝓕 2 ↔ {2} ∈ 𝓕 := by
  refine ⟨fun hr => hr _ (.inr (.inl rfl)) rfl, fun hA => ?_⟩
  rintro U (rfl | rfl | rfl | rfl) hx
  · exact absurd hx (notMem_empty _)
  · exact hA
  · exact h.enlarge hA (by simp)
  · exact h.enlarge hA (subset_univ _)

/-- Drill `dev.top.filters.filters-suffice.close-enough/converging-filters`. The points `1, 2, 3` are
written `0, 1, 2`. There are `7` proper filters; `7` of them converge to `1`, `3` to `2`, and `1` to
`3`. A proper filter on a finite set consists of all sets that contain its smallest member. All
filters converge to `1`; a filter converges to `2` iff it contains `{2, 3}`, and to `3` iff it
contains `{3}`. -/
theorem converging_filters :
    ({𝓕 : Set (Set (Fin 3)) | Proper 𝓕}.ncard = 7 ∧
      {𝓕 | Proper 𝓕 ∧ @reaches _ space 𝓕 0}.ncard = 7 ∧
      {𝓕 | Proper 𝓕 ∧ @reaches _ space 𝓕 1}.ncard = 3 ∧
      {𝓕 | Proper 𝓕 ∧ @reaches _ space 𝓕 2}.ncard = 1) ∧
    (∀ U : Set (Fin 3), @IsOpen _ space U ↔ U = ∅ ∨ U = {2} ∨ U = {1, 2} ∨ U = univ) ∧
    (∀ (X : Type*) [Finite X] (𝓕 : Set (Set X)),
      Proper 𝓕 ↔ ∃ A : Set X, A.Nonempty ∧ 𝓕 = {S | A ⊆ S}) ∧
    (∀ 𝓕 : Set (Set (Fin 3)), Laws 𝓕 → @reaches _ space 𝓕 0 ∧
      (@reaches _ space 𝓕 1 ↔ {1, 2} ∈ 𝓕) ∧ (@reaches _ space 𝓕 2 ↔ {2} ∈ 𝓕)) := by
  have e0 : {𝓕 : Set (Set (Fin 3)) | Proper 𝓕} = {𝓕 | Proper 𝓕 ∧ True} := by simp
  have e1 : {𝓕 | Proper 𝓕 ∧ @reaches _ space 𝓕 0} = {𝓕 | Proper 𝓕 ∧ True} :=
    ext fun 𝓕 => and_congr_right fun h => iff_true_intro (reaches_one 𝓕 h.1)
  have e2 : {𝓕 | Proper 𝓕 ∧ @reaches _ space 𝓕 1} = {𝓕 | Proper 𝓕 ∧ {1, 2} ∈ 𝓕} :=
    ext fun 𝓕 => and_congr_right fun h => reaches_two 𝓕 h.1
  have e3 : {𝓕 | Proper 𝓕 ∧ @reaches _ space 𝓕 2} = {𝓕 | Proper 𝓕 ∧ {2} ∈ 𝓕} :=
    ext fun 𝓕 => and_congr_right fun h => reaches_three 𝓕 h.1
  have c7 : {𝓕 : Set (Set (Fin 3)) | Proper 𝓕 ∧ True}.ncard = 7 := by
    rw [count_filters (fun _ => True) fun _ => Iff.rfl]
    decide
  refine ⟨⟨e0 ▸ c7, e1 ▸ c7, ?_, ?_⟩, fun U => Iff.rfl, fun X _ => proper_iff_above,
    fun 𝓕 h => ⟨reaches_one 𝓕 h, reaches_two 𝓕 h, reaches_three 𝓕 h⟩⟩
  · rw [e2, count_filters (fun A => A ⊆ {1, 2}) fun A => by
      rw [← Finset.coe_subset, Finset.coe_pair]
      rfl]
    decide
  · rw [e3, count_filters (fun A => A ⊆ {2}) fun A => by
      rw [← Finset.coe_subset, Finset.coe_singleton]
      rfl]
    decide

/-! ### Do they contradict each other? -/

/-- There is a filter that contains all sets of `𝓢` and does not contain `∅`. -/
def CanBeGranted (𝓢 : Set (Set ℝ)) : Prop := ∃ 𝓕, Laws 𝓕 ∧ 𝓢 ⊆ 𝓕 ∧ ∅ ∉ 𝓕

/-- Drill `dev.top.filters.filters-suffice.close-enough/which-can-be-granted`. A proper filter contains
all `(r, ∞)`, another one all sets that miss one number, and another one all `(0, 1/n)`. None
contains `(0, 1)`, `(1, 2)` and `(2, 3)`, and none contains `{1, 2}`, `{2, 3}` and `{1, 3}`. The test
is whether any finitely many of the sets have a common point. In the three good families all sets
together have none. In the last family each two sets have a common point and all three have none. -/
theorem which_can_be_granted :
    (CanBeGranted {S | ∃ r, S = Ioi r} ∧ CanBeGranted {S | ∃ a, S = {t | t ≠ a}} ∧
      ¬ CanBeGranted {Ioo 0 1, Ioo 1 2, Ioo 2 3} ∧
      CanBeGranted {S | ∃ n : ℕ, 1 ≤ n ∧ S = Ioo 0 (1 / (n : ℝ))} ∧
      ¬ CanBeGranted {{1, 2}, {2, 3}, {1, 3}}) ∧
    (∀ 𝓢, CanBeGranted 𝓢 ↔ ∀ E ⊆ 𝓢, E.Finite → E.Nonempty → ∃ x, ∀ S ∈ E, x ∈ S) ∧
    ((¬ ∃ x : ℝ, ∀ r, x ∈ Ioi r) ∧ (¬ ∃ x : ℝ, ∀ a, x ∈ {t | t ≠ a}) ∧
      ¬ ∃ x : ℝ, ∀ n : ℕ, 1 ≤ n → x ∈ Ioo 0 (1 / (n : ℝ))) ∧
    (Ioo (0 : ℝ) 1 ∩ Ioo 1 2 = ∅ ∧ Ioo (0 : ℝ) 1 ∩ Ioo 2 3 = ∅) ∧
    ((2 : ℝ) ∈ ({1, 2} ∩ {2, 3} : Set ℝ) ∧ (1 : ℝ) ∈ ({1, 2} ∩ {1, 3} : Set ℝ) ∧
      (3 : ℝ) ∈ ({2, 3} ∩ {1, 3} : Set ℝ) ∧ ({1, 2} ∩ {2, 3} ∩ {1, 3} : Set ℝ) = ∅) := by
  have small : FilterBase {S | ∃ n : ℕ, 1 ≤ n ∧ S = Ioo 0 (1 / (n : ℝ))} := by
    refine base_of ⟨1, le_rfl⟩ (fun n hn => nonempty_Ioo.2 ?_) fun n m hn hm =>
      ⟨max n m, hn.trans (le_max_left n m), fun t ht => ?_⟩
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    · have h1 : (0 : ℝ) < n := by exact_mod_cast hn
      have h2 : (0 : ℝ) < m := by exact_mod_cast hm
      have h3 : (n : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_left n m
      have h4 : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
      exact ⟨⟨ht.1, ht.2.trans_le (one_div_le_one_div_of_le h1 h3)⟩,
        ht.1, ht.2.trans_le (one_div_le_one_div_of_le h2 h4)⟩
  have d1 : Ioo (0 : ℝ) 1 ∩ Ioo 1 2 = ∅ :=
    eq_empty_of_forall_notMem fun _ h => lt_asymm h.1.2 h.2.1
  have d2 : Ioo (0 : ℝ) 1 ∩ Ioo 2 3 = ∅ :=
    eq_empty_of_forall_notMem fun x h => by linarith [h.1.2, h.2.1]
  have d3 : ({1, 2} ∩ {2, 3} ∩ {1, 3} : Set ℝ) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨⟨h1 | h1, h2 | h2⟩, h3 | h3⟩ <;>
      · rw [h1] at h2 h3
        revert h2 h3
        norm_num
  refine ⟨⟨⟨_, rays_base.proper.1, subset_generatedBy _, rays_base.proper.2⟩,
    ⟨_, rays_base.proper.1, ?_, rays_base.proper.2⟩, ?_,
    ⟨_, small.proper.1, subset_generatedBy _, small.proper.2⟩, ?_⟩, fun 𝓢 => ?_,
    ⟨fun ⟨x, h⟩ => lt_irrefl x (h x), fun ⟨x, h⟩ => h x rfl, ?_⟩, ⟨d1, d2⟩,
    by simp, by simp, by simp, d3⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, fun t (ht : a < t) => ht.ne'⟩
  · rintro ⟨𝓕, h, hs, h0⟩
    have := h.meet (hs (by simp : Ioo (0 : ℝ) 1 ∈ _)) (hs (by simp : Ioo (1 : ℝ) 2 ∈ _))
    exact h0 (d1 ▸ this)
  · rintro ⟨𝓕, h, hs, h0⟩
    have := h.meet (h.meet (hs (by simp : ({1, 2} : Set ℝ) ∈ _))
      (hs (by simp : ({2, 3} : Set ℝ) ∈ _))) (hs (by simp : ({1, 3} : Set ℝ) ∈ _))
    exact h0 (d3 ▸ this)
  · refine Iff.trans ?_ ((exists_proper_iff 𝓢).trans (finitelyMeeting_iff 𝓢))
    exact ⟨fun ⟨𝓕, h, hs, h0⟩ => ⟨𝓕, ⟨h, h0⟩, hs⟩, fun ⟨𝓕, h, hs⟩ => ⟨𝓕, h.1, hs, h.2⟩⟩
  · rintro ⟨x, h⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h 1 le_rfl).1
    have := (h (n + 1) (by omega)).2
    push_cast at this
    exact lt_asymm hn this

end Arche.Drills.Items.CloseEnough
