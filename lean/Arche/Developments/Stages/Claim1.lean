import Arche.Lessons.FilterNet
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic

set_option autoImplicit false

open Real Set
open Arche.FilterNet (Stages)

namespace Arche.Developments.Stages.Claim1

/-!
Certificate for the claim `m1` of `dev.top.net.recover.stages`, stated in the opening, in its pause,
in "Stages" and in the margin note on length.

The plane is the plane of complex numbers with its usual distance, and `Circle` is the set of
complex numbers with absolute value 1.
-/

/-! ### The length of a polygon -/

section Lists
variable {E : Type*} [PseudoMetricSpace E]

/-- The length of the way through the points of a list, from each one straight to the next. -/
noncomputable def way : List E → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => dist a b + way (b :: l)

/-- The length of the closed polygon through the points of a list: from the last one the way goes
back to the first. -/
noncomputable def closedWay : List E → ℝ
  | [] => 0
  | a :: l => way (a :: l ++ [a])

theorem way_nonneg : ∀ l : List E, 0 ≤ way l
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: b :: l => add_nonneg dist_nonneg (way_nonneg (b :: l))

/-- The way over a new first point is no shorter than the direct one. -/
theorem way_detour (a x : E) : ∀ l : List E, way (a :: l) ≤ dist a x + way (x :: l)
  | [] => by simp [way]
  | c :: l => by
    simp only [way]
    linarith [dist_triangle a x c]

theorem way_sublist {l₁ l₂ : List E} (h : l₁.Sublist l₂) (b : E) :
    ∀ a, way (a :: (l₁ ++ [b])) ≤ way (a :: (l₂ ++ [b])) := by
  induction h with
  | slnil => exact fun _ => le_rfl
  | cons x _ ih => exact fun a => (ih a).trans (way_detour a x _)
  | cons_cons x _ ih =>
    intro a
    simp only [List.cons_append, way]
    linarith [ih x]

theorem way_snoc (a b : E) : ∀ l : List E, way (l ++ [a, b]) = way (l ++ [a]) + dist a b
  | [] => by simp [way]
  | [c] => by simp [way]
  | c :: d :: l => by
    have := way_snoc a b (d :: l)
    simp only [List.cons_append, way] at this ⊢
    linarith

theorem way_last (a x : E) (l : List E) : way (l ++ [a]) ≤ way (l ++ [x]) + dist x a := by
  rcases List.eq_nil_or_concat l with rfl | ⟨m, c, rfl⟩
  · simp [way]
  · simp only [List.concat_eq_append, List.append_assoc, List.singleton_append, way_snoc]
    linarith [dist_triangle c x a]

/-- A polygon becomes no shorter when points are added. -/
theorem closedWay_sublist {l₁ l₂ : List E} (h : l₁.Sublist l₂) : closedWay l₁ ≤ closedWay l₂ := by
  induction h with
  | slnil => exact le_rfl
  | @cons l₁ l₂ x _ ih =>
    refine ih.trans ?_
    cases l₂ with
    | nil => exact way_nonneg _
    | cons a m =>
      have := way_last a x (a :: m)
      simp only [closedWay, List.cons_append, way] at this ⊢
      linarith
  | cons_cons x h _ => exact way_sublist h x x

/-- It does not matter with which point the closed polygon begins. -/
theorem closedWay_rotate (l m : List E) : closedWay (l ++ m) = closedWay (m ++ l) := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    have step : closedWay (a :: (l ++ m)) = closedWay (l ++ m ++ [a]) := by
      cases h : l ++ m with
      | nil => simp
      | cons b k =>
        have := way_snoc a b (b :: k)
        simp only [closedWay, List.cons_append, List.append_assoc, List.nil_append, way] at this ⊢
        linarith
    rw [List.cons_append, step, List.append_assoc, ih]
    simp

end Lists

/-! ### Points of the circle in their order -/

/-- The angle of a point of the circle, from `0` inclusive to `2π` exclusive. -/
noncomputable def angle (z : Circle) : ℝ := toIcoMod two_pi_pos 0 (Complex.arg z)

theorem angle_mem (z : Circle) : angle z ∈ Ico 0 (2 * π) := toIcoMod_mem_Ico' _ _

theorem exp_angle (z : Circle) : Circle.exp (angle z) = z := by
  rw [angle, toIcoMod, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq, Circle.exp_arg]

theorem angle_exp {t : ℝ} (ht : t ∈ Ico 0 (2 * π)) : angle (Circle.exp t) = t :=
  Circle.exp_injOn_Ico (by simp) (by simpa using angle_mem _) ht (exp_angle _)

theorem angle_injective : Function.Injective angle := fun z w h => by
  rw [← exp_angle z, h, exp_angle]

open scoped Classical in
/-- The angles of the points of `F`, from the smallest to the largest. -/
noncomputable def angles (F : Finset Circle) : List ℝ := (F.image angle).sort

/-- The points of `F` in the order in which they stand on the circle. -/
noncomputable def inOrder (F : Finset Circle) : List ℂ := (angles F).map fun t => (Circle.exp t : ℂ)

/-- `ℓ(F)`: the length of the closed polygon that joins the points of `F` in their order. -/
noncomputable def len (F : Finset Circle) : ℝ := closedWay (inOrder F)

theorem mem_angles {F : Finset Circle} {t : ℝ} : t ∈ angles F ↔ ∃ z ∈ F, angle z = t := by
  simp [angles]

theorem angles_sorted (F : Finset Circle) : (angles F).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _

theorem mem_inOrder {F : Finset Circle} {w : ℂ} : w ∈ inOrder F ↔ ∃ z ∈ F, (z : ℂ) = w := by
  simp only [inOrder, List.mem_map, mem_angles]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by rw [exp_angle]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, by rw [exp_angle]⟩

theorem inOrder_nodup (F : Finset Circle) : (inOrder F).Nodup := by
  refine List.Nodup.map_on ?_ (Finset.sort_nodup _ _)
  intro s hs t ht h
  obtain ⟨z, _, rfl⟩ := mem_angles.1 hs
  obtain ⟨w, _, rfl⟩ := mem_angles.1 ht
  rw [exp_angle, exp_angle] at h
  rw [Circle.ext h]

theorem len_mono {F G : Finset Circle} (h : F ⊆ G) : len F ≤ len G := by
  classical
  refine closedWay_sublist (List.Sublist.map _ ?_)
  refine List.sublist_of_subperm_of_pairwise (List.subperm_of_subset (Finset.sort_nodup _ _) ?_)
    (angles_sorted F) (angles_sorted G)
  intro t ht
  obtain ⟨z, hz, rfl⟩ := mem_angles.1 ht
  exact mem_angles.2 ⟨z, h hz, rfl⟩

/-! ### Upper bounds -/

/-- The chord between the angles `s` and `t`. -/
theorem chord (s t : ℝ) :
    dist (Circle.exp s : ℂ) (Circle.exp t) = |2 * sin ((t - s) / 2)| := by
  rw [dist_comm, dist_eq_norm, ← Real.norm_eq_abs, ← Complex.norm_exp_I_mul_ofReal_sub_one]
  have : (Circle.exp t : ℂ) - Circle.exp s =
      Circle.exp s * (Complex.exp (Complex.I * ((t - s : ℝ) : ℂ)) - 1) := by
    simp only [Circle.coe_exp, mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [this, norm_mul, Circle.norm_coe, one_mul]

/-- A chord is no longer than its arc. -/
theorem chord_le {s t : ℝ} (h : s ≤ t) : dist (Circle.exp s : ℂ) (Circle.exp t) ≤ t - s := by
  rw [chord, abs_mul, abs_two]
  have := abs_sin_le_abs (x := (t - s) / 2)
  rw [abs_of_nonneg (by linarith : 0 ≤ (t - s) / 2)] at this
  linarith

/-- The way through points with increasing angles between `a` and `c` is at most `c - a`. -/
theorem way_le (c : ℝ) : ∀ (l : List ℝ) (a : ℝ), (a :: l).Pairwise (· ≤ ·) → (∀ x ∈ a :: l, x ≤ c) →
    way ((a :: l).map fun t => (Circle.exp t : ℂ)) ≤ c - a
  | [], a, _, hc => by simpa [way] using hc a (by simp)
  | b :: l, a, hs, hc => by
    have ih := way_le c l b (List.pairwise_cons.1 hs).2 fun x hx => hc x (by simp_all)
    have h1 := chord_le ((List.pairwise_cons.1 hs).1 b (by simp))
    simp only [List.map_cons, way] at ih ⊢
    linarith

theorem len_le (F : Finset Circle) : len F ≤ 2 * π := by
  unfold len inOrder
  have hs := angles_sorted F
  have hm : ∀ t ∈ angles F, t ∈ Ico 0 (2 * π) := fun t ht => by
    obtain ⟨z, _, rfl⟩ := mem_angles.1 ht
    exact angle_mem z
  cases h : angles F with
  | nil => simpa [closedWay] using pi_pos.le
  | cons a l =>
    rw [h] at hs hm
    have ha := hm a (by simp)
    have := way_le (a + 2 * π) (l ++ [a + 2 * π]) a (by
      rw [← List.cons_append, List.pairwise_append]
      refine ⟨hs, by simp, fun x hx y hy => ?_⟩
      rw [List.mem_singleton.1 hy]
      linarith [(hm x hx).2, ha.1]) (by
      intro x hx
      rw [← List.cons_append, List.mem_append] at hx
      rcases hx with hx | hx
      · linarith [(hm x hx).2, ha.1]
      · rw [List.mem_singleton.1 hx])
    simp only [List.map_cons, List.map_append, List.map_nil, Circle.exp_add_two_pi] at this
    simp only [closedWay, List.map_cons, List.cons_append]
    linarith

/-! ### The regular polygons -/

/-- The way along `m` equal chords. -/
theorem way_regular (d : ℝ) : ∀ (m k : ℕ),
    way ((List.range' k (m + 1)).map fun j : ℕ => (Circle.exp (j * d) : ℂ)) =
      m * |2 * sin (d / 2)|
  | 0, k => by simp [way]
  | m + 1, k => by
    have ih := way_regular d m (k + 1)
    rw [List.range'_succ, List.map_cons]
    rw [List.range'_succ, List.map_cons] at ih ⊢
    rw [way, ih, chord]
    push_cast
    rw [show ((k : ℝ) + 1) * d - k * d = d by ring]
    ring

open scoped Classical in
/-- The corners of the regular polygon with `n` corners, one of them at the angle 0. -/
noncomputable def regular (n : ℕ) : Finset Circle :=
  (Finset.range n).image fun j : ℕ => Circle.exp (j * (2 * π / n))

theorem len_regular {n : ℕ} (hn : 0 < n) : len (regular n) = n * (2 * sin (π / n)) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < 2 * π / n := by positivity
  have hm : ∀ j ∈ Finset.range n, (j : ℝ) * (2 * π / n) ∈ Ico 0 (2 * π) := fun j hj => by
    have hj' : (j : ℝ) < n := by exact_mod_cast Finset.mem_range.1 hj
    refine ⟨by positivity, ?_⟩
    calc (j : ℝ) * (2 * π / n) < n * (2 * π / n) := by gcongr
      _ = 2 * π := by field_simp
  have h1 : angles (regular n) = (List.range n).map fun j : ℕ => (j : ℝ) * (2 * π / n) := by
    have h2 : (regular n).image angle =
        ((List.range n).map fun j : ℕ => (j : ℝ) * (2 * π / n)).toFinset := by
      ext t
      simp only [regular, Finset.mem_image, List.mem_toFinset, List.mem_map, List.mem_range,
        Finset.mem_range]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨j, hj, (angle_exp (hm j (Finset.mem_range.2 hj))).symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨_, ⟨j, hj, rfl⟩, angle_exp (hm j (Finset.mem_range.2 hj))⟩
    have mono : StrictMono fun j : ℕ => (j : ℝ) * (2 * π / n) := fun i j h => by
      have : (i : ℝ) < j := by exact_mod_cast h
      exact mul_lt_mul_of_pos_right this hd
    rw [angles, h2]
    refine (List.toFinset_sort _ ?_).2 ?_
    · exact List.nodup_range.map mono.injective
    · exact List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => (mono h).le)
  have h3 := way_regular (2 * π / n) n 0
  have h4 : (n : ℝ) * (2 * π / n) = 2 * π := by field_simp
  have h5 : 0 ≤ sin (π / n) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (div_le_self pi_pos.le (by exact_mod_cast hn))
  rw [show 2 * π / n / 2 = π / n by ring, abs_of_nonneg (by linarith), ← List.range_eq_range',
    List.range_succ, List.map_append, List.map_singleton, h4, Circle.exp_two_pi] at h3
  rw [len, inOrder, h1, List.map_map, ← h3]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_succ_eq_map]
  simp only [Function.comp_def, List.map_cons, closedWay, Nat.cast_zero, zero_mul, Circle.exp_zero]

/-- The lengths of the regular polygons come as near to `2π` as one likes. -/
theorem exists_len_gt {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧ 2 * π - ε < len (regular n) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (π ^ 3 / ε))
  have h1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have h2 : π ^ 3 / ε < n := (le_max_right _ _).trans_lt hn
  have h0 : (0 : ℝ) < n := by linarith
  have hn0 : 0 < n := by exact_mod_cast h0
  refine ⟨n, hn0, ?_⟩
  rw [len_regular hn0]
  have hs := sin_gt_sub_cube (div_pos pi_pos h0)
  have h3 : π ^ 3 < n * ε := (div_lt_iff₀ hε).1 h2
  have h4 : (n : ℝ) * (2 * (π / n - (π / n) ^ 3 / 6)) = 2 * π - π ^ 3 / (3 * n ^ 2) := by
    field_simp
    ring
  have h5 : π ^ 3 / (3 * n ^ 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos h0 hε]
  have h6 : (n : ℝ) * (2 * (π / n - (π / n) ^ 3 / 6)) < n * (2 * sin (π / n)) := by gcongr
  linarith

theorem regular_nonempty {n : ℕ} (hn : 0 < n) : (regular n).Nonempty := by
  classical
  exact (Finset.nonempty_range_iff.2 hn.ne').image _

/-! ### All points on one half -/

/-- The closed half of the circle with the middle `u`: the points `z` whose scalar product with `u`
is not negative. -/
def half (u : Circle) : Set Circle :=
  {z | 0 ≤ (z : ℂ).re * (u : ℂ).re + (z : ℂ).im * (u : ℂ).im}

/-- The points of the half with the middle `exp b` have an angle from `b - π/2` to `b + π/2`. -/
theorem half_angle {b : ℝ} {z : Circle} (hz : z ∈ half (Circle.exp b)) :
    ∃ s ∈ Icc (b - π / 2) (b + π / 2), Circle.exp s = z := by
  have h1 : 0 ≤ ((z / Circle.exp b : Circle) : ℂ).re := by
    have : ((z / Circle.exp b : Circle) : ℂ).re =
        (z : ℂ).re * (Circle.exp b : ℂ).re + (z : ℂ).im * (Circle.exp b : ℂ).im := by
      rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
      simp
    rw [this]
    exact hz
  have h2 := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 h1)
  refine ⟨Complex.arg (z / Circle.exp b : Circle) + b, ⟨by linarith [h2.1], by linarith [h2.2]⟩, ?_⟩
  rw [Circle.exp_add, Circle.exp_arg, div_mul_cancel]

/-- A sorted list, cut at `c`. -/
theorem cut (c : ℝ) : ∀ l : List ℝ, l.Pairwise (· ≤ ·) →
    ∃ A B, l = A ++ B ∧ (∀ x ∈ A, x < c) ∧ ∀ x ∈ B, c ≤ x
  | [], _ => ⟨[], [], rfl, by simp, by simp⟩
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    by_cases hac : a < c
    · obtain ⟨A, B, rfl, hA, hB⟩ := cut c l h2
      exact ⟨a :: A, B, rfl, by simpa using ⟨hac, hA⟩, hB⟩
    · refine ⟨[], a :: l, rfl, by simp, ?_⟩
      have := not_lt.1 hac
      simpa using ⟨this, fun x hx => this.trans (h1 x hx)⟩

/-- The way back closes a polygon with a chord, which is at most 2. -/
theorem closed_le {l : List ℝ} {a c : ℝ} (hac : a ≤ c) (hs : l.Pairwise (· ≤ ·))
    (hl : ∀ x ∈ l, x ∈ Icc a c) :
    closedWay (l.map fun t => (Circle.exp t : ℂ)) ≤ c - a + 2 := by
  cases l with
  | nil => simp only [List.map_nil, closedWay]; linarith
  | cons b l =>
    have h1 := way_le c l b hs fun x hx => (hl x hx).2
    have h2 := (hl b (by simp)).1
    have two (z w : Circle) : dist (z : ℂ) w ≤ 2 := by
      have := dist_triangle (z : ℂ) 0 w
      rw [dist_zero_right, dist_zero_left, Circle.norm_coe, Circle.norm_coe] at this
      linarith
    rcases List.eq_nil_or_concat (b :: l) with h | ⟨m, x, h⟩
    · simp at h
    · have h3 : closedWay ((b :: l).map fun t => (Circle.exp t : ℂ)) =
          way (((b :: l).map fun t => (Circle.exp t : ℂ)) ++ [(Circle.exp b : ℂ)]) := rfl
      rw [h3]
      rw [h, List.concat_eq_append, List.map_append, List.map_singleton] at h1 ⊢
      rw [List.append_assoc, List.singleton_append, way_snoc]
      linarith [two (Circle.exp x) (Circle.exp b)]

theorem len_half {F : Finset Circle} {u : Circle} (hF : ∀ z ∈ F, z ∈ half u) : len F ≤ π + 2 := by
  -- the half begins at the angle `α` and ends at `α + π`
  let α : ℝ := angle (Circle.exp (angle u - π / 2))
  have hα : α ∈ Ico 0 (2 * π) := angle_mem _
  have hu : Circle.exp (α + π / 2) = u := by
    rw [Circle.exp_add, exp_angle, ← Circle.exp_add, sub_add_cancel, exp_angle]
  obtain ⟨A, B, h, hA, hB⟩ := cut α _ (angles_sorted F)
  have key : ∀ t ∈ angles F, 0 ≤ t ∧ t < 2 * π ∧
      (t ∈ Icc α (α + π) ∨ t + 2 * π ∈ Icc α (α + π)) := fun t ht => by
    obtain ⟨z, hz, rfl⟩ := mem_angles.1 ht
    obtain ⟨h0, h1⟩ := angle_mem z
    refine ⟨h0, h1, ?_⟩
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := half_angle (hu ▸ hF z hz)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hs.trans (exp_angle z).symm)
    have p := pi_pos
    have m1 : (-1 : ℝ) < m := by nlinarith [hα.1]
    have m2 : (m : ℝ) < 2 := by nlinarith [hα.2]
    have m3 : -1 < m := by exact_mod_cast m1
    have m4 : m < 2 := by exact_mod_cast m2
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · left; constructor <;> push_cast at hm <;> linarith
    · right; constructor <;> push_cast at hm <;> linarith
  have hs := angles_sorted F
  rw [h] at key hs
  obtain ⟨sA, sB, -⟩ := List.pairwise_append.1 hs
  have p := pi_pos
  have kA : ∀ t ∈ A, 0 ≤ t ∧ t + 2 * π ∈ Icc α (α + π) := fun t ht => by
    obtain ⟨h0, _, h1 | h1⟩ := key t (by simp [ht])
    · exact absurd h1.1 (not_le.2 (hA t ht))
    · exact ⟨h0, h1⟩
  have kB : ∀ t ∈ B, t < 2 * π ∧ t ∈ Icc α (α + π) := fun t ht => by
    obtain ⟨_, h2, h1 | h1⟩ := key t (by simp [ht])
    · exact ⟨h2, h1⟩
    · exact absurd h1.2 (by linarith [hB t ht])
  have h2 := closed_le (l := B ++ A.map (· + 2 * π)) (a := α) (c := α + π) (by linarith) (by
    refine List.pairwise_append.2 ⟨sB, List.pairwise_map.2 (sA.imp fun h => by linarith), ?_⟩
    intro x hx y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    linarith [(kB x hx).1, (kA t ht).1]) (by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (kB x hx).2
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact (kA t ht).2)
  rw [len, inOrder, h, List.map_append, closedWay_rotate]
  simp only [List.map_append, List.map_map, Function.comp_def, Circle.exp_add_two_pi] at h2
  linarith

/-! ### The claim -/

/-- The stages: the finite sets of points of the circle that are not empty. `G` is later than `F` if
`F ⊆ G`. -/
abbrev Stage : Type := {F : Finset Circle // F.Nonempty}

open scoped Classical in
/-- The claim `m1`. -/
theorem certificate :
    -- the angle puts each point of the circle at one place between 0 and 2π; the list `inOrder F`
    -- has the points of `F`, each once, with increasing angles, and `len F` is the length of the
    -- closed polygon through this list; with which point one begins does not matter
    ((∀ z : Circle, angle z ∈ Ico 0 (2 * π) ∧ (z : ℂ) = Complex.exp (angle z * Complex.I)) ∧
      (∀ F : Finset Circle, (inOrder F).Nodup ∧ (∀ w, w ∈ inOrder F ↔ ∃ z ∈ F, (z : ℂ) = w) ∧
        inOrder F = (angles F).map (fun t => (Circle.exp t : ℂ)) ∧
        (angles F).Pairwise (· ≤ ·)) ∧
      (∀ F : Finset Circle, ∀ l m, inOrder F = l ++ m → len F = closedWay (m ++ l))) ∧
    -- one point and two points
    ((∀ z : Circle, len {z} = 0) ∧
      ∀ z w : Circle, z ≠ w → len {z, w} = 2 * dist (z : ℂ) w) ∧
    -- more points do not make the polygon shorter
    (∀ F G : Stage, F ≤ G → len F.1 ≤ len G.1) ∧
    -- `2π` is the least number that is not smaller than any `ℓ(F)`
    IsLeast {c : ℝ | ∀ F : Stage, len F.1 ≤ c} (2 * π) ∧
    -- the stages are a directed set, with inclusion as order
    (Stages Stage ∧ ∀ F G : Stage, F ≤ G ↔ F.1 ⊆ G.1) ∧
    -- `ℓ` converges to `2π`
    (∀ ε > 0, ∃ F : Stage, ∀ G ≥ F, |len G.1 - 2 * π| < ε) ∧
    -- all points on one closed half of the circle
    ((∀ (u : Circle) (F : Stage), (∀ z ∈ F.1, z ∈ half u) → len F.1 ≤ π + 2) ∧
      π + 2 < 2 * π) ∧
    -- adding points one by one, always a new one, need not lead to `2π`
    ∃ F : ℕ → Stage, (∀ n, ∃ z ∉ (F n).1, ∀ w, w ∈ (F (n + 1)).1 ↔ w = z ∨ w ∈ (F n).1) ∧
      StrictMono F ∧ ¬ ∀ ε > 0, ∃ N, ∀ n ≥ N, |len (F n).1 - 2 * π| < ε := by
  classical
  have small : π + 2 < 2 * π := by linarith [Real.pi_gt_three]
  refine ⟨⟨fun z => ⟨angle_mem z, ?_⟩, fun F => ⟨inOrder_nodup F, fun w => mem_inOrder, rfl,
    angles_sorted F⟩, fun F l m h => by rw [len, h, closedWay_rotate]⟩,
    ⟨fun z => ?_, fun z w h => ?_⟩,
    fun F G h => len_mono h, ⟨fun F => len_le F.1, fun c hc => ?_⟩,
    ⟨⟨⟨⟨{1}, by simp⟩⟩, fun F G => ⟨⟨F.1 ∪ G.1, F.2.mono Finset.subset_union_left⟩,
      Finset.subset_union_left, Finset.subset_union_right⟩⟩, fun _ _ => Iff.rfl⟩,
    fun ε hε => ?_, ⟨fun u F h => len_half h, small⟩, ?_⟩
  · rw [← Circle.coe_exp, exp_angle]
  · simp [len, inOrder, angles, closedWay, way]
  · have two (a b : ℂ) (l : List ℂ) (hl : l.Nodup) (hm : ∀ x, x ∈ l ↔ x = a ∨ x = b) (hab : a ≠ b) :
        closedWay l = 2 * dist a b := by
      have hp : l.Perm [a, b] := (List.perm_ext_iff_of_nodup hl (by simp [hab])).2 (by simp [hm])
      rcases List.perm_pair.1 hp with rfl | rfl
      · simp only [closedWay, List.cons_append, List.nil_append, way, dist_comm b a]; ring
      · simp only [closedWay, List.cons_append, List.nil_append, way, dist_comm b a]; ring
    refine two z w _ (inOrder_nodup _) (fun x => ?_) (fun e => h (Circle.ext e))
    rw [mem_inOrder]
    simp [eq_comm]
  · by_contra hlt
    obtain ⟨n, hn, h⟩ := exists_len_gt (sub_pos.2 (not_le.1 hlt))
    linarith [hc ⟨regular n, regular_nonempty hn⟩]
  · obtain ⟨n, hn, h⟩ := exists_len_gt hε
    refine ⟨⟨regular n, regular_nonempty hn⟩, fun G hG => ?_⟩
    have h1 : len (regular n) ≤ len G.1 := len_mono hG
    rw [abs_lt]
    constructor <;> linarith [len_le G.1]
  · -- the points at the angles 1, 1/2, 1/3, ... stand on the upper half
    let p (k : ℕ) : Circle := Circle.exp (1 / ((k : ℝ) + 1))
    have hp (k : ℕ) : 1 / ((k : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := by
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
    have inj : Function.Injective p := fun i j h => by
      have mem (k : ℕ) : 1 / ((k : ℝ) + 1) ∈ Ico 0 (2 * π) :=
        ⟨(hp k).1.le, (hp k).2.trans_lt (by linarith [Real.pi_gt_three])⟩
      have h1 := congrArg angle h
      rw [angle_exp (mem i), angle_exp (mem j)] at h1
      simpa using h1
    let F (n : ℕ) : Stage := ⟨(Finset.range (n + 1)).image p, by simp⟩
    have step (n : ℕ) : ∃ z ∉ (F n).1, ∀ w, w ∈ (F (n + 1)).1 ↔ w = z ∨ w ∈ (F n).1 := by
      refine ⟨p (n + 1), fun h => ?_, fun w => ?_⟩
      · obtain ⟨k, hk, hk'⟩ := Finset.mem_image.1 h
        have := Finset.mem_range.1 hk
        have := inj hk'
        omega
      · change w ∈ (Finset.range (n + 1 + 1)).image p ↔ _
        rw [Finset.range_add_one, Finset.image_insert, Finset.mem_insert]
    refine ⟨F, step, strictMono_nat_of_lt_succ fun n => ?_, fun h => ?_⟩
    · obtain ⟨z, hz, h⟩ := step n
      exact lt_of_le_not_ge (fun w hw => (h w).2 (.inr hw)) fun h' => hz (h' ((h z).2 (.inl rfl)))
    · obtain ⟨N, hN⟩ := h (2 * π - (π + 2)) (by linarith)
      have h1 : len (F N).1 ≤ π + 2 := by
        refine len_half (u := Circle.exp (π / 2)) fun z hz => ?_
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hz
        have : 0 ≤ sin (1 / ((k : ℝ) + 1)) :=
          sin_nonneg_of_nonneg_of_le_pi (hp k).1.le
            ((hp k).2.trans (by linarith [Real.pi_gt_three]))
        change 0 ≤ (p k : ℂ).re * _ + (p k : ℂ).im * _
        simp only [p, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          cos_pi_div_two, sin_pi_div_two]
        linarith
      have h2 := (abs_lt.1 (hN N le_rfl)).1
      linarith

end Arche.Developments.Stages.Claim1
