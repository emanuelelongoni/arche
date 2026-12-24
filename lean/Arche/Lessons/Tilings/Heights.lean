import Arche.Lessons.Tilings.Shared

/-!
# The height function of a domino tiling

Corners are points of `ℤ × ℤ`. A side is given by its starting corner and a direction, so each
side occurs twice, once for each way of passing it. A path is a list of directions.
-/

namespace Arche.Lessons.Tilings.Heights

open Shared Relation

/-! ### Corners, sides and paths -/

/-- The corners of the squares are the points with integer coordinates. -/
abbrev Corner := ℤ × ℤ

/-- The four directions: east, north, west, south. -/
inductive Dir
  | E | N | W | S
  deriving DecidableEq, Fintype

/-- The opposite direction. -/
def Dir.opp : Dir → Dir
  | .E => .W | .N => .S | .W => .E | .S => .N

/-- The corner that one reaches from `u` along one side. -/
def step (u : Corner) : Dir → Corner
  | .E => (u.1 + 1, u.2) | .N => (u.1, u.2 + 1) | .W => (u.1 - 1, u.2) | .S => (u.1, u.2 - 1)

/-- The square to the left when one leaves `u` in the given direction. -/
def left (u : Corner) : Dir → Cell
  | .E => (u.1, u.2) | .N => (u.1 - 1, u.2) | .W => (u.1 - 1, u.2 - 1) | .S => (u.1, u.2 - 1)

/-- The square to the right when one leaves `u` in the given direction. -/
def right (u : Corner) : Dir → Cell
  | .E => (u.1, u.2 - 1) | .N => (u.1, u.2) | .W => (u.1 - 1, u.2) | .S => (u.1 - 1, u.2 - 1)

/-- `v` is a corner of a square of `R`. -/
def IsCorner (R : Finset Cell) (v : Corner) : Prop :=
  ∃ c ∈ R, (v.1 = c.1 ∨ v.1 = c.1 + 1) ∧ (v.2 = c.2 ∨ v.2 = c.2 + 1)

/-- The side is a side of a square of `R`. -/
def IsSide (R : Finset Cell) (u : Corner) (d : Dir) : Prop := left u d ∈ R ∨ right u d ∈ R

/-- The side is on the border of `R`: exactly one of the two squares at it belongs to `R`. -/
def IsBorder (R : Finset Cell) (u : Corner) (d : Dir) : Prop :=
  (left u d ∈ R ∧ right u d ∉ R) ∨ (left u d ∉ R ∧ right u d ∈ R)

/-- The corner is on the border of `R`: a border side starts there. -/
def OnBorder (R : Finset Cell) (v : Corner) : Prop := ∃ d, IsBorder R v d

/-- The end of the path that starts at `u`. -/
def endpoint : Corner → List Dir → Corner
  | u, [] => u
  | u, d :: l => endpoint (step u d) l

/-- The path runs along sides of squares of `R`. -/
def Along (R : Finset Cell) : Corner → List Dir → Prop
  | _, [] => True
  | u, d :: l => IsSide R u d ∧ Along R (step u d) l

/-- The sum of the values of `ω` at the sides of a path. -/
def total (ω : Corner → Dir → ℤ) : Corner → List Dir → ℤ
  | _, [] => 0
  | u, d :: l => ω u d + total ω (step u d) l

/-- How often a side crosses the horizontal ray that goes from the middle of the square `c` to
the right: `1` upwards, `-1` downwards. -/
def crossing (c : Cell) (u : Corner) : Dir → ℤ
  | .N => if u.2 = c.2 ∧ c.1 < u.1 then 1 else 0
  | .S => if u.2 = c.2 + 1 ∧ c.1 < u.1 then -1 else 0
  | _ => 0

/-- The number of times that a closed path goes around the square `c`. -/
def winding (c : Cell) (u : Corner) (l : List Dir) : ℤ := total (crossing c) u l

/-- A region without holes: any two corners of its squares can be joined along sides of its
squares, and a closed path along sides goes around no square outside `R`. -/
structure NoHoles (R : Finset Cell) : Prop where
  joined : ∀ u v, IsCorner R u → IsCorner R v → ∃ l, Along R u l ∧ endpoint u l = v
  around : ∀ u l, Along R u l → endpoint u l = u → ∀ c, c ∉ R → winding c u l = 0

@[simp] theorem step_opp (u : Corner) (d : Dir) : step (step u d) d.opp = u := by
  cases d <;> simp [step, Dir.opp]

@[simp] theorem opp_opp (d : Dir) : d.opp.opp = d := by cases d <;> rfl

@[simp] theorem left_opp (u : Corner) (d : Dir) : left (step u d) d.opp = right u d := by
  cases d <;> simp [step, Dir.opp, left, right]

@[simp] theorem right_opp (u : Corner) (d : Dir) : right (step u d) d.opp = left u d := by
  cases d <;> simp [step, Dir.opp, left, right]

theorem IsSide.opp {R : Finset Cell} {u : Corner} {d : Dir} (h : IsSide R u d) :
    IsSide R (step u d) d.opp := by simpa [IsSide, or_comm] using h

theorem isSide_opp {R : Finset Cell} {u : Corner} {d : Dir} :
    IsSide R (step u d) d.opp ↔ IsSide R u d := by simp [IsSide, or_comm]

theorem isCorner_iff {R : Finset Cell} {v : Corner} : IsCorner R v ↔ ∃ d, left v d ∈ R := by
  constructor
  · rintro ⟨⟨a, b⟩, hc, h1 | h1, h2 | h2⟩
    · exact ⟨.E, by simpa [left, h1, h2] using hc⟩
    · exact ⟨.S, by simpa [left, h1, h2] using hc⟩
    · exact ⟨.N, by simpa [left, h1, h2] using hc⟩
    · exact ⟨.W, by simpa [left, h1, h2] using hc⟩
  · rintro ⟨d, hd⟩
    refine ⟨_, hd, ?_⟩
    cases d <;> simp [left]

theorem IsSide.start {R : Finset Cell} {u : Corner} {d : Dir} (h : IsSide R u d) :
    IsCorner R u := by
  rcases h with h | h
  · exact isCorner_iff.2 ⟨d, h⟩
  · refine ⟨_, h, ?_⟩
    cases d <;> simp [right]

theorem IsSide.stop {R : Finset Cell} {u : Corner} {d : Dir} (h : IsSide R u d) :
    IsCorner R (step u d) := h.opp.start

theorem IsBorder.isSide {R : Finset Cell} {u : Corner} {d : Dir} (h : IsBorder R u d) :
    IsSide R u d := by unfold IsBorder at h; unfold IsSide; tauto

theorem IsBorder.opp {R : Finset Cell} {u : Corner} {d : Dir} (h : IsBorder R u d) :
    IsBorder R (step u d) d.opp := by
  unfold IsBorder at *; simp only [left_opp, right_opp]; tauto

theorem OnBorder.isCorner {R : Finset Cell} {v : Corner} (h : OnBorder R v) : IsCorner R v :=
  let ⟨_, hd⟩ := h; hd.isSide.start

theorem endpoint_append (u : Corner) (l m : List Dir) :
    endpoint u (l ++ m) = endpoint (endpoint u l) m := by
  induction l generalizing u with
  | nil => rfl
  | cons d l ih => exact ih _

theorem along_append {R : Finset Cell} {u : Corner} {l m : List Dir} :
    Along R u (l ++ m) ↔ Along R u l ∧ Along R (endpoint u l) m := by
  induction l generalizing u with
  | nil => simp [Along, endpoint]
  | cons d l ih => simp [Along, endpoint, ih, and_assoc]

theorem total_append (ω : Corner → Dir → ℤ) (u : Corner) (l m : List Dir) :
    total ω u (l ++ m) = total ω u l + total ω (endpoint u l) m := by
  induction l generalizing u with
  | nil => simp [total, endpoint]
  | cons d l ih => simp [total, endpoint, ih, add_assoc]

/-- The path passed backwards. -/
def back : List Dir → List Dir
  | [] => []
  | d :: l => back l ++ [d.opp]

/-- A function on the sides that changes its sign if a side is passed backwards. -/
def Alternating (ω : Corner → Dir → ℤ) : Prop := ∀ u d, ω (step u d) d.opp = - ω u d

theorem endpoint_back (u : Corner) (l : List Dir) : endpoint (endpoint u l) (back l) = u := by
  induction l generalizing u with
  | nil => rfl
  | cons d l ih => simp [back, endpoint, endpoint_append, ih]

theorem along_back {R : Finset Cell} {u : Corner} {l : List Dir} (h : Along R u l) :
    Along R (endpoint u l) (back l) := by
  induction l generalizing u with
  | nil => trivial
  | cons d l ih =>
    refine along_append.2 ⟨ih h.2, ?_⟩
    simp only [endpoint, endpoint_back]
    exact ⟨h.1.opp, trivial⟩

theorem total_back {ω : Corner → Dir → ℤ} (hω : Alternating ω) (u : Corner) (l : List Dir) :
    total ω (endpoint u l) (back l) = - total ω u l := by
  induction l generalizing u with
  | nil => rfl
  | cons d l ih =>
    simp only [back, endpoint, total_append, ih, endpoint_back, total, hω u d]; ring

/-! ### The sum along a closed path is the sum of the sums around squares -/

/-- The sum around the square `c`, in the positive direction. -/
def around (ω : Corner → Dir → ℤ) (c : Cell) : ℤ :=
  ω c .E + ω (c.1 + 1, c.2) .N + ω (c.1 + 1, c.2 + 1) .W + ω (c.1, c.2 + 1) .S

theorem crossing_alternating (c : Cell) : Alternating (crossing c) := by
  intro u d
  cases d <;> simp only [crossing, step, Dir.opp] <;> (try split_ifs) <;> first | rfl | omega

theorem bounded (R : Finset Cell) : ∃ K : ℤ, 0 < K ∧
    ∀ c ∈ R, -K < c.1 ∧ c.1 < K ∧ -K < c.2 ∧ c.2 < K := by
  induction R using Finset.induction with
  | empty => exact ⟨1, by omega, by simp⟩
  | insert a R _ ih =>
    obtain ⟨K, hK, h⟩ := ih
    refine ⟨K + |a.1| + |a.2| + 1, by positivity, ?_⟩
    have h1 := abs_nonneg a.1
    have h2 := abs_nonneg a.2
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · have h3 := neg_abs_le c.1
      have h4 := le_abs_self c.1
      have h5 := neg_abs_le c.2
      have h6 := le_abs_self c.2
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · have := h c hc
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- If the sums around the squares of `R` are `0`, the sum along each closed path is `0`. -/
theorem closed_sum {R : Finset Cell} (hR : NoHoles R) {ω : Corner → Dir → ℤ}
    (hω : Alternating ω) (h0 : ∀ c ∈ R, around ω c = 0) {u : Corner} {l : List Dir}
    (hl : Along R u l) (hu : endpoint u l = u) : total ω u l = 0 := by
  classical
  -- only the sides of squares of `R` matter
  let ω' : Corner → Dir → ℤ := fun u d => if IsSide R u d then ω u d else 0
  have hω' : Alternating ω' := by
    intro u d
    simp only [ω', isSide_opp]
    split_ifs
    · exact hω u d
    · simp
  have h0' : ∀ c ∈ R, around ω' c = 0 := by
    intro c hc
    rw [← h0 c hc]
    have h1 : IsSide R c .E := Or.inl (by simpa [left] using hc)
    have h2 : IsSide R (c.1 + 1, c.2) .N := Or.inl (by simpa [left] using hc)
    have h3 : IsSide R (c.1 + 1, c.2 + 1) .W := Or.inl (by simpa [left] using hc)
    have h4 : IsSide R (c.1, c.2 + 1) .S := Or.inl (by simpa [left] using hc)
    simp [around, ω', h1, h2, h3, h4]
  obtain ⟨K, hK, hb⟩ := bounded R
  -- the sum along the row to the left of a corner
  let Φ : Corner → ℤ := fun v => ∑ i ∈ Finset.Ico (-K) v.1, ω' (i, v.2) .E
  let B : Finset Cell := Finset.Ico (-K) (K + 1) ×ˢ Finset.Ico (-K) (K + 1)
  have hE : ∀ x y, -K ≤ x → ω' (x, y) .E = Φ (x + 1, y) - Φ (x, y) := by
    intro x y hx
    simp only [Φ]
    rw [← Finset.insert_Ico_right_eq_Ico_add_one hx, Finset.sum_insert (by simp)]
    ring
  have hW : ∀ x y, ω' (x + 1, y) .W = - ω' (x, y) .E := fun x y => hω' (x, y) .E
  have hS : ∀ x y, ω' (x, y + 1) .S = - ω' (x, y) .N := fun x y => hω' (x, y) .N
  -- the sum around the squares of one row to the left of a side
  have hrow : ∀ y (n : ℕ), ∑ i ∈ Finset.Ico (-K) (-K + n), around ω' (i, y) =
      ω' (-K + n, y) .N - ω' (-K, y) .N + Φ (-K + n, y) - Φ (-K + n, y + 1) := by
    intro y n
    induction n with
    | zero => simp [Φ]
    | succ n ih =>
      have hn : -K ≤ -K + (n : ℤ) := by omega
      push_cast
      rw [← add_assoc, ← Finset.insert_Ico_right_eq_Ico_add_one hn,
        Finset.sum_insert (by simp), ih]
      have e1 := hE (-K + n) y hn
      have e2 := hE (-K + n) (y + 1) hn
      simp only [around, hW, hS]
      linarith
  have hedge : ∀ y, ω' (-K, y) .N = 0 := by
    intro y
    simp only [ω']
    rw [ite_eq_right]
    rintro (h | h) <;> have := hb _ h <;> simp [left, right] at this
  -- each side: the change of `Φ`, and the squares whose ray it crosses
  have main : ∀ u d, IsSide R u d →
      ω' u d = Φ (step u d) - Φ u + ∑ c ∈ B, crossing c u d * around ω' c := by
    have pos : ∀ u d, (d = .E ∨ d = .N) → IsSide R u d →
        ω' u d = Φ (step u d) - Φ u + ∑ c ∈ B, crossing c u d * around ω' c := by
      rintro ⟨x, y⟩ d hd hs
      have hx : -K ≤ x ∧ x ≤ K ∧ (d = .N → -K ≤ y ∧ y ≤ K) := by
        rcases hd with rfl | rfl <;> rcases hs with h | h <;> have := hb _ h <;>
          simp only [left, right] at this <;> refine ⟨by omega, by omega, fun _ => by omega⟩
      rcases hd with rfl | rfl
      · rw [hE x y hx.1]; simp [step, crossing]
      · obtain ⟨n, hn⟩ : ∃ n : ℕ, x = -K + n := ⟨(x + K).toNat, by omega⟩
        have h1 := hrow y n
        rw [← hn, hedge] at h1
        have h2 : ∑ c ∈ B, crossing c (x, y) .N * around ω' c =
            ∑ i ∈ Finset.Ico (-K) x, around ω' (i, y) := by
          simp only [B, Finset.sum_product_right, crossing]
          rw [Finset.sum_eq_single y]
          · simp only [true_and, ite_mul, one_mul, zero_mul]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i
            simp only [Finset.mem_filter, Finset.mem_Ico]
            omega
          · intro j _ hj
            simp [Ne.symm hj]
          · intro hy
            have := hx.2.2 rfl
            exact absurd (Finset.mem_Ico.2 ⟨this.1, by omega⟩) hy
        rw [h2, h1]; simp only [step]; ring
    intro u d hs
    by_cases hd : d = .E ∨ d = .N
    · exact pos u d hd hs
    · have hd' : d.opp = .E ∨ d.opp = .N := by revert hd; cases d <;> simp [Dir.opp]
      have h1 := pos _ _ hd' hs.opp
      rw [hω', step_opp] at h1
      simp only [crossing_alternating _ u d, neg_mul, Finset.sum_neg_distrib] at h1
      linarith
  have path : ∀ l u, Along R u l →
      total ω u l = Φ (endpoint u l) - Φ u + ∑ c ∈ B, winding c u l * around ω' c := by
    intro l
    induction l with
    | nil => intro u _; simp [total, endpoint, winding]
    | cons d l ih =>
      intro u h
      have h1 := main u d h.1
      have h2 := ih _ h.2
      have h3 : ω' u d = ω u d := by simp only [ω', h.1, ite_true]
      simp only [total, endpoint, winding, add_mul, Finset.sum_add_distrib] at h2 ⊢
      rw [h2, ← h3, h1]; ring
  rw [path l u hl, hu, sub_self, zero_add]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c ∈ R
  · rw [h0' c hc, mul_zero]
  · rw [hR.around u l hl hu c hc, zero_mul]

/-- If the sum along each closed path is `0`, there is a function with the given changes. -/
theorem potential {R : Finset Cell} (hR : NoHoles R) {ω : Corner → Dir → ℤ}
    (hω : Alternating ω)
    (h0 : ∀ u l, Along R u l → endpoint u l = u → total ω u l = 0) {p : Corner}
    (hp : IsCorner R p) :
    ∃ φ : Corner → ℤ, φ p = 0 ∧ ∀ u d, IsSide R u d → φ (step u d) - φ u = ω u d := by
  classical
  choose! w hw hw' using fun v => hR.joined p v hp
  refine ⟨fun v => total ω p (w v), h0 _ _ (hw p hp) (hw' p hp), fun u d hs => ?_⟩
  have hu := hw u hs.start
  have hu' := hw' u hs.start
  have hv := hw _ hs.stop
  have hv' := hw' _ hs.stop
  have hb := along_back hv
  have hb' := endpoint_back p (w (step u d))
  have ht := total_back hω p (w (step u d))
  rw [hv'] at hb hb' ht
  have := h0 p (w u ++ d :: back (w (step u d)))
    (along_append.2 ⟨hu, by rw [hu']; exact ⟨hs, hb⟩⟩)
    (by rw [endpoint_append, hu']; exact hb')
  rw [total_append, hu'] at this
  simp only [total, ht] at this
  linarith

/-! ### The border is connected -/

/-- Two functions with the same changes along a path. -/
theorem change_along {R : Finset Cell} {φ : Corner → ℤ} {ω : Corner → Dir → ℤ}
    (h : ∀ u d, IsSide R u d → φ (step u d) - φ u = ω u d) :
    ∀ l u, Along R u l → φ (endpoint u l) - φ u = total ω u l := by
  intro l
  induction l with
  | nil => intro u _; simp [endpoint, total]
  | cons d l ih =>
    intro u hu
    have h1 := h u d hu.1
    have h2 := ih _ hu.2
    simp only [endpoint, total]
    linarith

/-- A function that does not change along the sides of the border is constant on the border.
The border sides, directed with `R` to the left and weighted by the function, are a flow that is
balanced at each corner. So no weight goes around a square outside `R`, and the weight that goes
around the squares of `R` is the same for all of them. -/
theorem constant_on_border {R : Finset Cell} (hR : NoHoles R) (g : Corner → ℤ)
    (hg : ∀ u d, IsBorder R u d → g (step u d) = g u) {p q : Corner} (hp : OnBorder R p)
    (hq : OnBorder R q) : g p = g q := by
  classical
  let i : Cell → ℤ := fun c => if c ∈ R then 1 else 0
  let z : Corner → Dir → ℤ := fun u d => g u * (i (left u d) - i (right u d))
  have hz : Alternating z := by
    intro u d
    simp only [z, left_opp, right_opp]
    by_cases h : IsBorder R u d
    · rw [hg u d h]; ring
    · have : i (left u d) = i (right u d) := by
        unfold IsBorder at h; simp only [i]; split_ifs <;> tauto
      rw [this]; ring
  have hz0 : ∀ u d, ¬ IsSide R u d → z u d = 0 := by
    intro u d h
    unfold IsSide at h
    push Not at h
    simp [z, i, h.1, h.2]
  have bal : ∀ v, ∑ d, z v d = 0 := by
    intro v
    have : (Finset.univ : Finset Dir) = {.E, .N, .W, .S} := rfl
    rw [this]
    simp only [z, left, right]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  obtain ⟨K, hK, hb⟩ := bounded R
  let C : Finset Corner := Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K
  have hC : ∀ v, IsCorner R v → v ∈ C := by
    rintro v ⟨c, hc, h1, h2⟩
    have := hb c hc
    simp only [C, Finset.mem_product, Finset.mem_Icc]
    omega
  let S : Finset (Corner × Dir) := (C ×ˢ Finset.univ).filter fun s => IsSide R s.1 s.2
  have hS : ∀ s : Corner × Dir, s ∈ S ↔ IsSide R s.1 s.2 := by
    intro s
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨fun h => h.2, fun h => ⟨hC _ h.start, h⟩⟩
  let P : (Corner → Dir → ℤ) → ℤ := fun ω => ∑ s ∈ S, z s.1 s.2 * ω s.1 s.2
  -- the flow is balanced, so it does not see the changes of a function
  have P0 : ∀ χ : Corner → ℤ, P (fun u d => χ (step u d) - χ u) = 0 := by
    intro χ
    have h1 : ∑ s ∈ S, z s.1 s.2 * χ s.1 = 0 := by
      rw [Finset.sum_filter_of_ne, Finset.sum_product]
      · refine Finset.sum_eq_zero fun v _ => ?_
        change ∑ e, z v e * χ v = 0
        rw [← Finset.sum_mul, bal, zero_mul]
      · intro s _ hs
        by_contra h
        exact hs (by rw [hz0 _ _ h, zero_mul])
    have h2 : ∑ s ∈ S, z s.1 s.2 * χ (step s.1 s.2) = ∑ s ∈ S, -(z s.1 s.2 * χ s.1) := by
      refine Finset.sum_nbij' (fun s => (step s.1 s.2, s.2.opp))
        (fun s => (step s.1 s.2, s.2.opp)) ?_ ?_ ?_ ?_ ?_
      · intro s hs; exact (hS _).2 ((hS _).1 hs).opp
      · intro s hs; exact (hS _).2 ((hS _).1 hs).opp
      · intro s _; simp
      · intro s _; simp
      · intro s _; simp only [hz s.1 s.2]; ring
    simp only [P, mul_sub, Finset.sum_sub_distrib]
    rw [h1, h2, Finset.sum_neg_distrib, h1]; simp
  -- twice the weight that goes around the square `c`
  let W : Cell → ℤ := fun c => P (crossing c)
  have W0 : ∀ c, c ∉ R → W c = 0 := by
    intro c hc
    obtain ⟨φ, -, hφ⟩ := potential hR (crossing_alternating c)
      (fun u l h1 h2 => hR.around u l h1 h2 c hc) hp.isCorner
    rw [← P0 φ]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [hφ _ _ ((hS s).1 hs)]
  -- it changes at a side by the weight of the side
  have jump : ∀ u d, W (left u d) - W (right u d) = 2 * z u d := by
    have delta : ∀ u d, ∑ s ∈ S, z s.1 s.2 * ((if s = (u, d) then 1 else 0) -
        (if s = (step u d, d.opp) then 1 else 0)) = 2 * z u d := by
      intro u d
      simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        hS, isSide_opp]
      split_ifs with h
      · rw [hz u d]; ring
      · rw [hz0 u d h]; ring
    have pos : ∀ u d, (d = .E ∨ d = .N) → W (left u d) - W (right u d) = 2 * z u d := by
      rintro ⟨x, y⟩ d hd
      rw [← delta]
      rcases hd with rfl | rfl
      · have h := P0 (fun v => if v.2 = y ∧ x < v.1 then -1 else 0)
        refine sub_eq_zero.1 (Eq.trans ?_ h)
        simp only [W, P, ← Finset.sum_sub_distrib]
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero ?_
        rintro ⟨⟨a, b⟩, e⟩ -
        rw [← mul_sub, ← mul_sub, ← mul_sub]
        refine mul_eq_zero_of_right _ ?_
        cases e <;> simp only [crossing, left, right, step, Dir.opp, Prod.mk.injEq, reduceCtorEq,
          and_false, and_true, ite_false] <;> split_ifs <;> omega
      · simp only [W, P, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        rintro ⟨⟨a, b⟩, e⟩ -
        rw [← mul_sub]
        congr 1
        cases e <;> simp only [crossing, left, right, step, Dir.opp, Prod.mk.injEq, reduceCtorEq,
          and_false, and_true, ite_false] <;> split_ifs <;> omega
    intro u d
    by_cases hd : d = .E ∨ d = .N
    · exact pos u d hd
    · have hd' : d.opp = .E ∨ d.opp = .N := by revert hd; cases d <;> simp [Dir.opp]
      have h1 := pos (step u d) _ hd'
      rw [left_opp, right_opp, hz] at h1
      linarith
  -- so the squares at one corner have a common value
  have common : ∀ v d e, W (left v d) - 2 * g v * i (left v d) =
      W (left v e) - 2 * g v * i (left v e) := by
    intro v
    have h1 := jump v .E
    have h2 := jump v .N
    have h3 := jump v .W
    simp only [z, left, right] at h1 h2 h3
    intro d e
    cases d <;> cases e <;> simp only [left] <;> linarith
  have border : ∀ v, OnBorder R v → ∀ d, left v d ∈ R → W (left v d) = 2 * g v := by
    rintro v ⟨e, he⟩ d hd
    obtain ⟨e', he'⟩ : ∃ e', left v e' ∉ R := by
      rcases he with ⟨-, h⟩ | ⟨h, -⟩
      · cases e
        · exact ⟨.S, h⟩
        · exact ⟨.E, h⟩
        · exact ⟨.N, h⟩
        · exact ⟨.W, h⟩
      · exact ⟨e, h⟩
    have := common v d e'
    simp only [i, hd, he', ite_true, ite_false, W0 _ he'] at this
    linarith
  -- and it does not change along a side of a square of `R`
  have equal : ∀ v d e, left v d ∈ R → left v e ∈ R → W (left v d) = W (left v e) := by
    intro v d e hd he
    have := common v d e
    simp only [i, hd, he, ite_true] at this
    linarith
  have walk : ∀ k l u, Along R u l → (∀ d, left u d ∈ R → W (left u d) = k) →
      ∀ d, left (endpoint u l) d ∈ R → W (left (endpoint u l) d) = k := by
    intro k l
    induction l with
    | nil => intro u _ h; exact h
    | cons d l ih =>
      intro u hu h
      refine ih _ hu.2 fun e he => ?_
      have hr : ∀ v : Corner, ∀ d, ∃ e, right v d = left v e := by
        intro v d
        cases d
        · exact ⟨.S, rfl⟩
        · exact ⟨.E, rfl⟩
        · exact ⟨.N, rfl⟩
        · exact ⟨.W, rfl⟩
      rcases hu.1 with h1 | h1
      · obtain ⟨e', he'⟩ := hr (step u d) d.opp
        rw [right_opp] at he'
        rw [equal _ e e' he (he' ▸ h1), ← he', h d h1]
      · obtain ⟨e', he'⟩ := hr u d
        rw [equal _ e d.opp he (by rwa [left_opp]), left_opp, he', h e' (he' ▸ h1)]
  obtain ⟨l, hl, hl'⟩ := hR.joined p q hp.isCorner hq.isCorner
  obtain ⟨d, hd⟩ := isCorner_iff.1 hq.isCorner
  have h1 := walk (2 * g p) l p hl (border p hp) d (by rwa [hl'])
  rw [hl', border q hq d hd] at h1
  linarith

/-- The border of a region without holes is connected: any two corners on it are joined by a
path along sides of the border. -/
theorem border_connected {R : Finset Cell} (hR : NoHoles R) {p q : Corner} (hp : OnBorder R p)
    (hq : OnBorder R q) : ReflTransGen (fun u v => ∃ d, IsBorder R u d ∧ v = step u d) p q := by
  classical
  let r : Corner → Corner → Prop := fun u v => ∃ d, IsBorder R u d ∧ v = step u d
  have := constant_on_border hR (fun v => if ReflTransGen r p v then 1 else 0) ?_ hp hq
  · by_contra h
    simp [r, h, ReflTransGen.refl] at this
  · intro u d hd
    have h1 : ReflTransGen r p u → ReflTransGen r p (step u d) := fun h => h.tail ⟨d, hd, rfl⟩
    have h2 : ReflTransGen r p (step u d) → ReflTransGen r p u :=
      fun h => h.tail ⟨d.opp, hd.opp, by simp⟩
    simp only [iff_iff_implies_and_implies.2 ⟨h2, h1⟩]

/-! ### Step 1: the height function exists -/

/-- A side is covered if one domino of `T` lies on both sides of it. -/
def Covered (T : Finset (Finset Cell)) (u : Corner) (d : Dir) : Prop :=
  ({left u d, right u d} : Finset Cell) ∈ T

instance (T : Finset (Finset Cell)) (u : Corner) (d : Dir) : Decidable (Covered T u d) := by
  unfold Covered; infer_instance

/-- The change of the height along a side. With the black square to the right it is the negative
of the change in the other direction. -/
def slope (T : Finset (Finset Cell)) (u : Corner) (d : Dir) : ℤ :=
  if Black (left u d) then (if Covered T u d then -3 else 1)
  else (if Covered T u d then 3 else -1)

theorem black_right (u : Corner) (d : Dir) : Black (right u d) ↔ ¬ Black (left u d) := by
  cases d <;> simp only [Black, left, right] <;> omega

theorem covered_opp (T : Finset (Finset Cell)) (u : Corner) (d : Dir) :
    Covered T (step u d) d.opp ↔ Covered T u d := by
  unfold Covered; rw [left_opp, right_opp, Finset.pair_comm]

theorem slope_alternating (T : Finset (Finset Cell)) : Alternating (slope T) := by
  intro u d
  unfold slope
  simp only [covered_opp, left_opp, black_right]
  split_ifs <;> rfl

/-- Around a square the changes add up to `0`, because exactly one of its sides is covered. -/
theorem around_slope {R : Finset Cell} {T : Finset (Finset Cell)} (hT : IsTiling R T) :
    ∀ c ∈ R, around (slope T) c = 0 := by
  rintro ⟨x, y⟩ hc
  obtain ⟨⟨a, b⟩, hd⟩ := hT.partner hc
  have hu : ∀ e, ({(x, y), e} : Finset Cell) ∈ T ↔ e = (a, b) :=
    fun e => ⟨fun h => hT.partner_unique h hd, fun h => h ▸ hd⟩
  have hadj := hT.adj hd
  simp only [around, slope, Covered, left, right, add_sub_cancel_right, hu, Prod.mk.injEq]
  unfold Adj RowAdj ColAdj at hadj
  split_ifs <;> omega

/-- `h` is `0` at `p` and has the changes that `T` prescribes. -/
def IsHeight (R : Finset Cell) (T : Finset (Finset Cell)) (p : Corner) (h : Corner → ℤ) : Prop :=
  h p = 0 ∧ ∀ u d, IsSide R u d → h (step u d) - h u = slope T u d

theorem exists_height {R : Finset Cell} (hR : NoHoles R) {T : Finset (Finset Cell)}
    (hT : IsTiling R T) {p : Corner} (hp : IsCorner R p) : ∃ h, IsHeight R T p h :=
  potential hR (slope_alternating T)
    (fun _ _ h1 h2 => closed_sum hR (slope_alternating T) (around_slope hT) h1 h2) hp

theorem height_unique {R : Finset Cell} (hR : NoHoles R) {T : Finset (Finset Cell)}
    {p : Corner} (hp : IsCorner R p) {h h' : Corner → ℤ} (hh : IsHeight R T p h)
    (hh' : IsHeight R T p h') {v : Corner} (hv : IsCorner R v) : h v = h' v := by
  obtain ⟨l, hl, rfl⟩ := hR.joined p v hp hv
  have h1 := change_along hh.2 l p hl
  have h2 := change_along hh'.2 l p hl
  rw [hh.1] at h1
  rw [hh'.1] at h2
  linarith

/-! ### Step 2: comparison -/

theorem exists_side {a b : Cell} (h : Adj a b) : ∃ u d, left u d = a ∧ right u d = b := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> simp only at h1 h2 <;> subst h1 <;> subst h2
  · exact ⟨(x + 1, y), .N, by simp [left, right]⟩
  · exact ⟨(x' + 1, y + 1), .S, by simp [left, right]⟩
  · exact ⟨(x + 1, y + 1), .W, by simp [left, right]⟩
  · exact ⟨(x, y' + 1), .E, by simp [left, right]⟩

/-- The height function shows which sides are covered. -/
theorem height_determines {R : Finset Cell} {T T' : Finset (Finset Cell)} (hT : IsTiling R T)
    (hT' : IsTiling R T') {p : Corner} {h h' : Corner → ℤ} (hh : IsHeight R T p h)
    (hh' : IsHeight R T' p h') (heq : ∀ v, IsCorner R v → h v = h' v) : T = T' := by
  refine hT.eq_of_subset hT' fun e he => ?_
  obtain ⟨a, b, hab, rfl⟩ := hT.domino e he
  obtain ⟨u, d, rfl, rfl⟩ := exists_side hab
  have hs : IsSide R u d := Or.inl (hT.left_mem he)
  have h1 := hh.2 u d hs
  have h2 := hh'.2 u d hs
  rw [heq _ hs.start, heq _ hs.stop, h2] at h1
  have h3 : Covered T u d := he
  have : Covered T' u d := by
    by_contra h4
    simp only [slope, h3, h4, ite_true, ite_false] at h1
    split_ifs at h1
  exact this

theorem not_covered_border {R : Finset Cell} {T : Finset (Finset Cell)} (hT : IsTiling R T)
    {u : Corner} {d : Dir} (h : IsBorder R u d) : ¬ Covered T u d := by
  intro hc
  have h1 := hT.left_mem hc
  have h2 := hT.right_mem hc
  unfold IsBorder at h
  tauto

theorem height_border {R : Finset Cell} (hR : NoHoles R) {T T' : Finset (Finset Cell)}
    (hT : IsTiling R T) (hT' : IsTiling R T') {p : Corner} (hp : OnBorder R p)
    {h h' : Corner → ℤ} (hh : IsHeight R T p h) (hh' : IsHeight R T' p h') {v : Corner}
    (hv : OnBorder R v) : h v = h' v := by
  induction border_connected hR hp hv with
  | refl => rw [hh.1, hh'.1]
  | tail _ hs ih =>
    obtain ⟨d, hd, rfl⟩ := hs
    have h0 := ih ⟨d, hd⟩
    have h1 := hh.2 _ d hd.isSide
    have h2 := hh'.2 _ d hd.isSide
    simp only [slope, not_covered_border hT hd, not_covered_border hT' hd, ite_false] at h1 h2
    linarith

theorem height_dvd {R : Finset Cell} (hR : NoHoles R) {T T' : Finset (Finset Cell)}
    {p : Corner} (hp : IsCorner R p) {h h' : Corner → ℤ} (hh : IsHeight R T p h)
    (hh' : IsHeight R T' p h') {v : Corner} (hv : IsCorner R v) : 4 ∣ h v - h' v := by
  obtain ⟨l, hl, rfl⟩ := hR.joined p v hp hv
  have key : ∀ l u, Along R u l → 4 ∣ h u - h' u → 4 ∣ h (endpoint u l) - h' (endpoint u l) := by
    intro l
    induction l with
    | nil => intro u _ h; exact h
    | cons d l ih =>
      intro u hu h0
      refine ih _ hu.2 ?_
      have h1 := hh.2 u d hu.1
      have h2 := hh'.2 u d hu.1
      unfold slope at h1 h2
      split_ifs at h1 h2 <;> omega
  exact key l p hl (by rw [hh.1, hh'.1]; simp)

/-! ### The theorem, for functions on the corners of `R` -/

/-- The rule of the statement, for a function on the corners of the squares of `R`: if one goes
from `u` to `v` along a side of a square of `R` with a black square to the left, the change is
`1` if the side is not covered and `-3` if it is. -/
def Rule (R : Finset Cell) (T : Finset (Finset Cell)) (h : {v // IsCorner R v} → ℤ) : Prop :=
  ∀ u v : {v // IsCorner R v}, ∀ d, v.1 = step u.1 d → IsSide R u.1 d → Black (left u.1 d) →
    h v - h u = if Covered T u.1 d then -3 else 1

theorem isHeight_of_rule {R : Finset Cell} {T : Finset (Finset Cell)} {p : Corner}
    (hp : IsCorner R p) {h : {v // IsCorner R v} → ℤ} (h0 : h ⟨p, hp⟩ = 0) (hr : Rule R T h) :
    ∃ h' : Corner → ℤ, IsHeight R T p h' ∧ ∀ v : {v // IsCorner R v}, h' v.1 = h v := by
  classical
  have ext : ∀ v : {v // IsCorner R v}, (if hv : IsCorner R v.1 then h ⟨v.1, hv⟩ else 0) = h v :=
    fun v => by rw [dite_eq_left v.2]
  refine ⟨fun v => if hv : IsCorner R v then h ⟨v, hv⟩ else 0, ⟨?_, ?_⟩, ext⟩
  · exact (ext ⟨p, hp⟩).trans h0
  · intro u d hs
    have e1 := ext ⟨u, hs.start⟩
    have e2 := ext ⟨_, hs.stop⟩
    simp only at e1 e2 ⊢
    rw [e1, e2]
    by_cases hb : Black (left u d)
    · rw [hr ⟨u, hs.start⟩ ⟨_, hs.stop⟩ d rfl hs hb]; simp [slope, hb]
    · have := hr ⟨_, hs.stop⟩ ⟨u, hs.start⟩ d.opp (by simp) hs.opp
        (by rw [left_opp, black_right]; exact hb)
      simp only [covered_opp] at this
      simp only [slope, hb, ite_false]
      split_ifs at this ⊢ <;> linarith

/-- `comb.tilings.heights.proof`. Let `R` be a region without holes and `p` a corner on its
border. For each tiling there is exactly one height function that is `0` at `p`; tilings with the
same height function are equal; the heights of two tilings agree on the border; and everywhere
their difference is divisible by `4`. -/
theorem heights {R : Finset Cell} (hR : NoHoles R) {p : Corner} (hp : OnBorder R p) :
    (∀ T, IsTiling R T → ∃! h : {v // IsCorner R v} → ℤ, h ⟨p, hp.isCorner⟩ = 0 ∧ Rule R T h) ∧
    ∀ T T', IsTiling R T → IsTiling R T' → ∀ h h' : {v // IsCorner R v} → ℤ,
      h ⟨p, hp.isCorner⟩ = 0 → Rule R T h → h' ⟨p, hp.isCorner⟩ = 0 → Rule R T' h' →
      (h = h' → T = T') ∧ (∀ v, OnBorder R v.1 → h v = h' v) ∧ ∀ v, 4 ∣ h v - h' v := by
  constructor
  · intro T hT
    obtain ⟨h, hh⟩ := exists_height hR hT hp.isCorner
    refine ⟨fun v => h v.1, ⟨hh.1, ?_⟩, ?_⟩
    · intro u v d hv hs hb
      simp only [hv, hh.2 _ d hs, slope, hb, ite_true]
    · rintro k ⟨hk0, hk⟩
      obtain ⟨k', hk', e⟩ := isHeight_of_rule hp.isCorner hk0 hk
      funext v
      rw [← e v]
      exact height_unique hR hp.isCorner hk' hh v.2
  · intro T T' hT hT' h h' h0 hr h0' hr'
    obtain ⟨k, hk, e⟩ := isHeight_of_rule hp.isCorner h0 hr
    obtain ⟨k', hk', e'⟩ := isHeight_of_rule hp.isCorner h0' hr'
    refine ⟨fun heq => ?_, fun v hv => ?_, fun v => ?_⟩
    · refine height_determines hT hT' hk hk' fun v hv => ?_
      rw [e ⟨v, hv⟩, e' ⟨v, hv⟩, heq]
    · rw [← e v, ← e' v]
      exact height_border hR hT hT' hp hk hk' hv
    · rw [← e v, ← e' v]
      exact height_dvd hR hp.isCorner hk hk' v.2

end Arche.Lessons.Tilings.Heights
