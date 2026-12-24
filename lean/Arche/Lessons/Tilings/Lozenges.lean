import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# The three kinds of lozenges in a hexagon

A point `(x, y)` of the triangular grid stands for `x e_a + y e_b`, where `e_a` and `e_b` are unit
vectors with the angle `60°`; then `e_c = e_b - e_a = (-1, 1)` is the third direction. The hexagon
has the corners `(0,0), (a,0), (a,b), (a-c,b+c), (-c,b+c), (-c,c)`, so its sides have in this order
the directions `e_a, e_b, e_c, -e_a, -e_b, -e_c` and the lengths `a, b, c, a, b, c`.
-/

namespace Arche.Lessons.Tilings.Lozenges

open scoped Classical

/-- The unit triangles of the grid: `up x y` has the lower left corner `(x, y)`, and `down x y`
lies to the right of it. -/
inductive Tri
  | up (x y : ℤ)
  | down (x y : ℤ)
  deriving DecidableEq

open Tri

/-- The corners of a unit triangle. -/
def corners : Tri → Finset (ℤ × ℤ)
  | up x y => {(x, y), (x + 1, y), (x, y + 1)}
  | down x y => {(x + 1, y), (x, y + 1), (x + 1, y + 1)}

/-- The points of the hexagon with the sides `a, b, c, a, b, c`. -/
def InHexagon (a b c : ℕ) (p : ℤ × ℤ) : Prop :=
  -c ≤ p.1 ∧ p.1 ≤ a ∧ 0 ≤ p.2 ∧ p.2 ≤ b + c ∧ 0 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ a + b

/-- A triangle lies in the hexagon if its corners do. -/
def Inside (a b c : ℕ) (t : Tri) : Prop := ∀ p ∈ corners t, InHexagon a b c p

/-- A lozenge whose two triangles have a common side in the direction `e`. -/
def Kind (e : ℤ × ℤ) (d : Finset Tri) : Prop :=
  ∃ s t, s ≠ t ∧ d = {s, t} ∧ ∃ p, p ∈ corners s ∧ p + e ∈ corners s ∧
    p ∈ corners t ∧ p + e ∈ corners t

def ea : ℤ × ℤ := (1, 0)
def eb : ℤ × ℤ := (0, 1)
def ec : ℤ × ℤ := (-1, 1)

/-- A tiling: a set of lozenges in the hexagon that contain each of its triangles once. -/
structure IsTiling (a b c : ℕ) (T : Finset (Finset Tri)) : Prop where
  lozenge : ∀ d ∈ T, Kind ea d ∨ Kind eb d ∨ Kind ec d
  inside : ∀ d ∈ T, ∀ t ∈ d, Inside a b c t
  cover : ∀ t, Inside a b c t → ∃! d, d ∈ T ∧ t ∈ d

/-! ### The kinds in coordinates -/

def lozA (x y : ℤ) : Finset Tri := {up x y, down x (y - 1)}
def lozB (x y : ℤ) : Finset Tri := {up x y, down (x - 1) y}
def lozC (x y : ℤ) : Finset Tri := {up x y, down x y}

lemma kindA (d : Finset Tri) : Kind ea d ↔ ∃ x y, d = lozA x y := by
  constructor
  · rintro ⟨s, t, ne, rfl, ⟨p, q⟩, h⟩
    rcases s with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases t with ⟨u, v⟩ | ⟨u, v⟩ <;>
      simp [corners, ea] at h ne
    · omega
    · exact ⟨x, y, by rw [lozA, show u = x by omega, show v = y - 1 by omega]⟩
    · exact ⟨u, v, by rw [lozA, Finset.pair_comm, show x = u by omega, show y = v - 1 by omega]⟩
    · omega
  · rintro ⟨x, y, rfl⟩
    exact ⟨up x y, down x (y - 1), by simp, rfl, (x, y), by simp [corners, ea]⟩

lemma kindB (d : Finset Tri) : Kind eb d ↔ ∃ x y, d = lozB x y := by
  constructor
  · rintro ⟨s, t, ne, rfl, ⟨p, q⟩, h⟩
    rcases s with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases t with ⟨u, v⟩ | ⟨u, v⟩ <;>
      simp [corners, eb] at h ne
    · omega
    · exact ⟨x, y, by rw [lozB, show u = x - 1 by omega, show v = y by omega]⟩
    · exact ⟨u, v, by rw [lozB, Finset.pair_comm, show x = u - 1 by omega, show y = v by omega]⟩
    · omega
  · rintro ⟨x, y, rfl⟩
    exact ⟨up x y, down (x - 1) y, by simp, rfl, (x, y), by simp [corners, eb]⟩

lemma kindC (d : Finset Tri) : Kind ec d ↔ ∃ x y, d = lozC x y := by
  constructor
  · rintro ⟨s, t, ne, rfl, ⟨p, q⟩, h⟩
    rcases s with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases t with ⟨u, v⟩ | ⟨u, v⟩ <;>
      simp [corners, ec] at h ne
    · omega
    · exact ⟨x, y, by rw [lozC, show u = x by omega, show v = y by omega]⟩
    · exact ⟨u, v, by rw [lozC, Finset.pair_comm, show x = u by omega, show y = v by omega]⟩
    · omega
  · rintro ⟨x, y, rfl⟩
    exact ⟨up x y, down x y, by simp, rfl, (x + 1, y), by simp [corners, ec]⟩

lemma inside_up {a b c : ℕ} {x y : ℤ} : Inside a b c (up x y) ↔
    -c ≤ x ∧ x < a ∧ 0 ≤ y ∧ y < b + c ∧ 0 ≤ x + y ∧ x + y < a + b := by
  simp [Inside, corners, InHexagon]; omega

lemma inside_down {a b c : ℕ} {x y : ℤ} : Inside a b c (down x y) ↔
    -c ≤ x ∧ x < a ∧ 0 ≤ y ∧ y < b + c ∧ -1 ≤ x + y ∧ x + y + 2 ≤ a + b := by
  simp [Inside, corners, InHexagon]; omega

lemma lozA_eq {x y : ℤ} {d : Finset Tri} (h : d = lozA x y) (u v : ℤ) :
    (up u v ∈ d ↔ u = x ∧ v = y) ∧ (down u v ∈ d ↔ u = x ∧ v = y - 1) := by
  subst h; simp [lozA]
lemma lozB_eq {x y : ℤ} {d : Finset Tri} (h : d = lozB x y) (u v : ℤ) :
    (up u v ∈ d ↔ u = x ∧ v = y) ∧ (down u v ∈ d ↔ u = x - 1 ∧ v = y) := by
  subst h; simp [lozB]
lemma lozC_eq {x y : ℤ} {d : Finset Tri} (h : d = lozC x y) (u v : ℤ) :
    (up u v ∈ d ↔ u = x ∧ v = y) ∧ (down u v ∈ d ↔ u = x ∧ v = y) := by
  subst h; simp [lozC]

/-! ### Strips -/

/-- What is needed to follow a family of strips. At the level `j` a strip has a position `p`; its
lozenge there keeps the position (`stay`) or lowers it by one (`move`). -/
structure Strips (m N : ℕ) (stay move : ℤ → ℕ → Prop) : Prop where
  first : ∀ p, (stay p 0 ∨ move p 0) ↔ 0 ≤ p ∧ p < m
  next_stay : ∀ p j, j + 1 < N → stay p j → stay p (j + 1) ∨ move p (j + 1)
  next_move : ∀ p j, j + 1 < N → move p j → stay (p - 1) (j + 1) ∨ move (p - 1) (j + 1)
  back : ∀ p j, j + 1 < N → stay p (j + 1) ∨ move p (j + 1) → stay p j ∨ move (p + 1) j
  one_exit : ∀ p j, stay p j → ¬ move p j
  one_entry : ∀ p j, stay p j → ¬ move (p + 1) j

/-- Follow the strip that starts at the `k`-th unit piece of the side. -/
noncomputable def strip (stay : ℤ → ℕ → Prop) (k : ℕ) : ℕ → ℤ
  | 0 => k
  | j + 1 => if stay (strip stay k j) j then strip stay k j else strip stay k j - 1

namespace Strips

variable {m N : ℕ} {stay move : ℤ → ℕ → Prop}

/-- The strip does not end before the last level. -/
lemma goes_on (h : Strips m N stay move) {k : ℕ} (hk : k < m) :
    ∀ j < N, stay (strip stay k j) j ∨ move (strip stay k j) j := by
  intro j
  induction j with
  | zero => intro _; exact (h.first _).2 ⟨by simp [strip], by simpa [strip] using hk⟩
  | succ j ih =>
    intro hj
    rw [strip]
    split
    · next s => exact h.next_stay _ _ hj s
    · next s => exact h.next_move _ _ hj ((ih (by omega)).resolve_left s)

/-- Every lozenge of the family is on a strip, as one sees by following it backwards. -/
lemma reached (h : Strips m N stay move) :
    ∀ j < N, ∀ p, stay p j ∨ move p j → ∃ k < m, strip stay k j = p := by
  intro j
  induction j with
  | zero =>
    intro _ p hp
    obtain ⟨h0, h1⟩ := (h.first p).1 hp
    exact ⟨p.toNat, by omega, by simp [strip]; omega⟩
  | succ j ih =>
    intro hj p hp
    rcases h.back p j hj hp with s | s
    · obtain ⟨k, hk, e⟩ := ih (by omega) p (Or.inl s)
      exact ⟨k, hk, by rw [strip, e, ite_eq_left s]⟩
    · obtain ⟨k, hk, e⟩ := ih (by omega) (p + 1) (Or.inr s)
      refine ⟨k, hk, ?_⟩
      rw [strip, e, ite_eq_right fun s' => h.one_exit _ _ s' s, add_sub_cancel_right]

/-- Different strips have no common lozenge. -/
lemma apart (h : Strips m N stay move) {k l : ℕ} (hk : k < m) (hl : l < m) :
    ∀ j < N, strip stay k j = strip stay l j → k = l := by
  intro j
  induction j with
  | zero => intro _ e; simpa [strip] using e
  | succ j ih =>
    intro hj e
    have gk := h.goes_on hk j (by omega)
    have gl := h.goes_on hl j (by omega)
    rw [strip, strip] at e
    split at e <;> split at e
    · exact ih (by omega) e
    · next s s' =>
      have := gl.resolve_left s'
      rw [show strip stay l j = strip stay k j + 1 by omega] at this
      exact absurd this (h.one_entry _ _ s)
    · next s s' =>
      have := gk.resolve_left s
      rw [show strip stay k j = strip stay l j + 1 by omega] at this
      exact absurd this (h.one_entry _ _ s')
    · exact ih (by omega) (by omega)

end Strips

/-! ### The tiling -/

section
variable {a b c : ℕ} {T : Finset (Finset Tri)}

lemma IsTiling.same (h : IsTiling a b c T) {d e : Finset Tri} (hd : d ∈ T) (he : e ∈ T) (t : Tri)
    (td : t ∈ d) (te : t ∈ e) : d = e :=
  (h.cover t (h.inside d hd t td)).unique ⟨hd, td⟩ ⟨he, te⟩

lemma IsTiling.at_up (h : IsTiling a b c T) {x y : ℤ} (i : Inside a b c (up x y)) :
    lozA x y ∈ T ∨ lozB x y ∈ T ∨ lozC x y ∈ T := by
  obtain ⟨d, ⟨hd, m⟩, -⟩ := h.cover _ i
  rcases h.lozenge d hd with k | k | k
  · obtain ⟨u, v, e⟩ := (kindA d).1 k
    obtain ⟨rfl, rfl⟩ := ((lozA_eq e x y).1).1 m
    exact Or.inl (e ▸ hd)
  · obtain ⟨u, v, e⟩ := (kindB d).1 k
    obtain ⟨rfl, rfl⟩ := ((lozB_eq e x y).1).1 m
    exact Or.inr (Or.inl (e ▸ hd))
  · obtain ⟨u, v, e⟩ := (kindC d).1 k
    obtain ⟨rfl, rfl⟩ := ((lozC_eq e x y).1).1 m
    exact Or.inr (Or.inr (e ▸ hd))

lemma IsTiling.at_down (h : IsTiling a b c T) {x y : ℤ} (i : Inside a b c (down x y)) :
    lozA x (y + 1) ∈ T ∨ lozB (x + 1) y ∈ T ∨ lozC x y ∈ T := by
  obtain ⟨d, ⟨hd, m⟩, -⟩ := h.cover _ i
  rcases h.lozenge d hd with k | k | k
  · obtain ⟨u, v, e⟩ := (kindA d).1 k
    obtain ⟨rfl, rfl⟩ := ((lozA_eq e x y).2).1 m
    exact Or.inl (by rw [sub_add_cancel, ← e]; exact hd)
  · obtain ⟨u, v, e⟩ := (kindB d).1 k
    obtain ⟨rfl, rfl⟩ := ((lozB_eq e x y).2).1 m
    exact Or.inr (Or.inl (by rw [sub_add_cancel, ← e]; exact hd))
  · obtain ⟨u, v, e⟩ := (kindC d).1 k
    obtain ⟨rfl, rfl⟩ := ((lozC_eq e x y).2).1 m
    exact Or.inr (Or.inr (e ▸ hd))

/-- The two triangles of a lozenge of the tiling, and what excludes each other. -/
lemma IsTiling.facts (h : IsTiling a b c T) (x y : ℤ) :
    (lozA x y ∈ T → Inside a b c (up x y) ∧ Inside a b c (down x (y - 1))) ∧
    (lozB x y ∈ T → Inside a b c (up x y) ∧ Inside a b c (down (x - 1) y)) ∧
    (lozC x y ∈ T → Inside a b c (up x y) ∧ Inside a b c (down x y)) ∧
    ¬ (lozA x y ∈ T ∧ lozB x y ∈ T) ∧ ¬ (lozA x y ∈ T ∧ lozC x y ∈ T) ∧
    ¬ (lozB x y ∈ T ∧ lozC x y ∈ T) ∧ ¬ (lozC x y ∈ T ∧ lozA x (y + 1) ∈ T) ∧
    ¬ (lozC x y ∈ T ∧ lozB (x + 1) y ∈ T) ∧ ¬ (lozB (x + 1) y ∈ T ∧ lozA x (y + 1) ∈ T) := by
  refine ⟨fun m => ⟨h.inside _ m _ (by simp [lozA]), h.inside _ m _ (by simp [lozA])⟩,
    fun m => ⟨h.inside _ m _ (by simp [lozB]), h.inside _ m _ (by simp [lozB])⟩,
    fun m => ⟨h.inside _ m _ (by simp [lozC]), h.inside _ m _ (by simp [lozC])⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨p, q⟩
    have e := h.same p q (up x y) (by simp [lozA]) (by simp [lozB])
    have := (lozB_eq e x (y - 1)).2.1 (by simp [lozA]); omega
  · rintro ⟨p, q⟩
    have e := h.same p q (up x y) (by simp [lozA]) (by simp [lozC])
    have := (lozC_eq e x (y - 1)).2.1 (by simp [lozA]); omega
  · rintro ⟨p, q⟩
    have e := h.same p q (up x y) (by simp [lozB]) (by simp [lozC])
    have := (lozC_eq e (x - 1) y).2.1 (by simp [lozB]); omega
  · rintro ⟨p, q⟩
    have e := h.same p q (down x y) (by simp [lozC]) (by simp [lozA])
    have := (lozA_eq e x y).1.1 (by simp [lozC]); omega
  · rintro ⟨p, q⟩
    have e := h.same p q (down x y) (by simp [lozC]) (by simp [lozB])
    have := (lozB_eq e x y).1.1 (by simp [lozC]); omega
  · rintro ⟨p, q⟩
    have e := h.same p q (down x y) (by simp [lozB]) (by simp [lozA])
    have := (lozA_eq e (x + 1) y).1.1 (by simp [lozB]); omega

/-- Step 1 for the side `a`: the strips start at the lower side and go up; at the height `j` they
move by `e_b` or by `e_c`. -/
lemma IsTiling.stripsA (h : IsTiling a b c T) (hb : 0 < b) :
    Strips a (b + c) (fun p j => lozC p j ∈ T) (fun p j => lozB p j ∈ T) := by
  refine ⟨fun p => ?_, fun p j hj s => ?_, fun p j hj s => ?_, fun p j hj s => ?_,
    fun p j s s' => (h.facts p j).2.2.2.2.2.1 ⟨s', s⟩,
    fun p j s s' => (h.facts p j).2.2.2.2.2.2.2.1 ⟨s, s'⟩⟩
  · constructor
    · intro s
      have i : Inside a b c (up p ((0 : ℕ) : ℤ)) :=
        s.elim (fun s => ((h.facts _ _).2.2.1 s).1) (fun s => ((h.facts _ _).2.1 s).1)
      rw [inside_up] at i; push_cast at i; omega
    · intro hp
      have n : lozA p ((0 : ℕ) : ℤ) ∉ T := fun s => by
        have := ((h.facts _ _).1 s).2
        rw [inside_down] at this; omega
      have := h.at_up (x := p) (y := ((0 : ℕ) : ℤ)) (by rw [inside_up]; omega)
      tauto
  · have i := ((h.facts _ _).2.2.1 s).2
    have n := (h.facts p j).2.2.2.2.2.2.1
    rw [inside_down] at i
    have := h.at_up (x := p) (y := (j : ℤ) + 1) (by rw [inside_up]; omega)
    push_cast
    tauto
  · have i := ((h.facts _ _).2.1 s).2
    have n := (h.facts (p - 1) j).2.2.2.2.2.2.2.2
    rw [sub_add_cancel] at n
    rw [inside_down] at i
    have := h.at_up (x := p - 1) (y := (j : ℤ) + 1) (by rw [inside_up]; omega)
    push_cast
    tauto
  · push_cast at s
    have i : Inside a b c (up p ((j : ℤ) + 1)) :=
      s.elim (fun s => ((h.facts _ _).2.2.1 s).1) (fun s => ((h.facts _ _).2.1 s).1)
    rw [inside_up] at i
    have n1 := (h.facts p ((j : ℤ) + 1)).2.2.2.1
    have n2 := (h.facts p ((j : ℤ) + 1)).2.2.2.2.1
    have := h.at_down (x := p) (y := j) (by rw [inside_down]; omega)
    tauto

/-- Step 1 for the side `b`: the strips start at the left side `x = -c` and go to the right; they
move by `e_a` or by `-e_c`. -/
lemma IsTiling.stripsB (h : IsTiling a b c T) (ha : 0 < a) :
    Strips b (a + c) (fun p i => lozC (-c + i) (c + p) ∈ T)
      (fun p i => lozA (-c + i) (c + p) ∈ T) := by
  have cast : ∀ i : ℕ, -(c : ℤ) + ((i + 1 : ℕ) : ℤ) = -c + i + 1 := by intro i; push_cast; ring
  have less : ∀ p : ℤ, (c : ℤ) + (p - 1) = c + p - 1 := by intro p; ring
  have more : ∀ p : ℤ, (c : ℤ) + (p + 1) = c + p + 1 := by intro p; ring
  constructor
  · intro p
    constructor
    · intro s
      have i : Inside a b c (up (-c + ((0 : ℕ) : ℤ)) (c + p)) :=
        s.elim (fun s => ((h.facts _ _).2.2.1 s).1) (fun s => ((h.facts _ _).1 s).1)
      rw [inside_up] at i; omega
    · intro hp
      have n : lozB (-c + ((0 : ℕ) : ℤ)) (c + p) ∉ T := fun s => by
        have := ((h.facts _ _).2.1 s).2
        rw [inside_down] at this; omega
      have := h.at_up (x := -c + ((0 : ℕ) : ℤ)) (y := c + p) (by rw [inside_up]; omega)
      tauto
  · intro p i hi s
    have j := ((h.facts _ _).2.2.1 s).2
    have n := (h.facts (-c + i) (c + p)).2.2.2.2.2.2.2.1
    rw [inside_down] at j
    have := h.at_up (x := -c + i + 1) (y := c + p) (by rw [inside_up]; omega)
    simp only [cast]
    tauto
  · intro p i hi s
    have j := ((h.facts _ _).1 s).2
    have n := (h.facts (-c + i) (c + p - 1)).2.2.2.2.2.2.2.2
    rw [sub_add_cancel] at n
    rw [inside_down] at j
    have := h.at_up (x := -c + i + 1) (y := c + p - 1) (by rw [inside_up]; omega)
    simp only [cast, less]
    tauto
  · intro p i hi s
    simp only [cast] at s
    have j : Inside a b c (up (-c + i + 1) (c + p)) :=
      s.elim (fun s => ((h.facts _ _).2.2.1 s).1) (fun s => ((h.facts _ _).1 s).1)
    rw [inside_up] at j
    have n1 := (h.facts (-c + i + 1) (c + p)).2.2.2.1
    have n2 := (h.facts (-c + i + 1) (c + p)).2.2.2.2.2.1
    have := h.at_down (x := -c + i) (y := c + p) (by rw [inside_down]; omega)
    simp only [more]
    tauto
  · exact fun p i s s' => (h.facts _ _).2.2.2.2.1 ⟨s', s⟩
  · intro p i s s'
    simp only [more] at s'
    exact (h.facts _ _).2.2.2.2.2.2.1 ⟨s, s'⟩

/-- The `k`-th strip of the first family: the position `x` as a function of the height. -/
noncomputable def sa (T : Finset (Finset Tri)) (k : ℕ) : ℕ → ℤ :=
  strip (fun p j => lozC p j ∈ T) k
/-- The `l`-th strip of the second family: the height above `c` in the column `-c + i`. -/
noncomputable def sb (c : ℕ) (T : Finset (Finset Tri)) (l : ℕ) : ℕ → ℤ :=
  strip (fun p i => lozC (-c + i) (c + p) ∈ T) l

/-- The strips end at the opposite sides: the last triangle of a strip has its free side on the
upper side of the hexagon, or on the right side for the second family. -/
lemma IsTiling.ends (h : IsTiling a b c T) (hb : 0 < b) (ha : 0 < a) :
    (∀ k < a, -(c : ℤ) ≤ sa T k (b + c) ∧ sa T k (b + c) < a - c) ∧
    (∀ l < b, 0 ≤ c + sb c T l (a + c) ∧ c + sb c T l (a + c) < b) := by
  constructor
  · intro k hk
    have g := (h.stripsA hb).goes_on hk (b + c - 1) (by omega)
    rw [show b + c = b + c - 1 + 1 by omega, sa, strip]
    split
    · next s =>
      have := ((h.facts _ _).2.2.1 s).2
      rw [inside_down] at this; omega
    · next s =>
      have := ((h.facts _ _).2.1 (g.resolve_left s)).2
      rw [inside_down] at this; omega
  · intro l hl
    have g := (h.stripsB ha).goes_on hl (a + c - 1) (by omega)
    rw [show a + c = a + c - 1 + 1 by omega, sb, strip]
    split
    · next s =>
      have := ((h.facts _ _).2.2.1 s).2
      rw [inside_down] at this; omega
    · next s =>
      have := ((h.facts _ _).1 (g.resolve_left s)).2
      rw [inside_down] at this; omega

/-- A walk on the integers from `≤ 0` to `≥ 0` that never goes back, makes no step longer
than `1`, and leaves `0` at once, is at `0` exactly once. -/
lemma once (f : ℕ → ℤ) (N : ℕ) (hN : 0 < N) (start : f 0 ≤ 0) (finish : 0 ≤ f (N - 1))
    (step : ∀ i, i + 1 < N → f i ≤ f (i + 1) ∧ f (i + 1) ≤ f i + 1 ∧ (f i = 0 → 0 < f (i + 1))) :
    ∃! i, i < N ∧ f i = 0 := by
  have after : ∀ i, f i = 0 → ∀ d, i + d + 1 < N → 0 < f (i + d + 1) := by
    intro i hi d
    induction d with
    | zero => intro h; exact (step i h).2.2 hi
    | succ d ih =>
      intro h
      have := ih (by omega)
      have := (step (i + d + 1) h).1
      rw [show i + (d + 1) + 1 = i + d + 1 + 1 by omega]; omega
  have ex : ∃ i, 0 ≤ f i := ⟨_, finish⟩
  have small : Nat.find ex ≤ N - 1 := Nat.find_min' ex finish
  have zero : f (Nat.find ex) = 0 := by
    have hs := Nat.find_spec ex
    rcases Nat.eq_zero_or_pos (Nat.find ex) with e | e
    · rw [e] at hs ⊢; omega
    · have m := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
      have := (step (Nat.find ex - 1) (by omega)).2.1
      rw [show Nat.find ex - 1 + 1 = Nat.find ex by omega] at this
      omega
  refine ⟨Nat.find ex, ⟨by omega, zero⟩, ?_⟩
  rintro j ⟨hj, fj⟩
  rcases lt_trichotomy j (Nat.find ex) with l | l | l
  · exact absurd fj.ge (Nat.find_min ex l)
  · exact l
  · have := after _ zero (j - Nat.find ex - 1) (by omega)
    rw [show Nat.find ex + (j - Nat.find ex - 1) + 1 = j by omega] at this
    omega

/-- Step 2. A strip of the first and one of the second family have exactly one common lozenge.
The second strip is followed from the left; `f` tells on which side of the first strip it is. -/
lemma IsTiling.crossing (h : IsTiling a b c T) (ha : 0 < a) (hb : 0 < b) {k l : ℕ}
    (hk : k < a) (hl : l < b) :
    ∃! p : ℤ × ℤ, lozC p.1 p.2 ∈ T ∧ sa T k p.2.toNat = p.1 ∧
      c + sb c T l (c + p.1).toNat = p.2 := by
  have SA := h.stripsA hb
  have SB := h.stripsB ha
  have gb := SB.goes_on hl
  have ga := SA.goes_on hk
  change ∀ i < a + c, lozC (-c + i) (c + sb c T l i) ∈ T ∨ lozA (-c + i) (c + sb c T l i) ∈ T at gb
  change ∀ j < b + c, lozC (sa T k j) j ∈ T ∨ lozB (sa T k j) j ∈ T at ga
  have ib : ∀ i < a + c, Inside a b c (up (-c + i) (c + sb c T l i)) := fun i hi =>
    (gb i hi).elim (fun s => ((h.facts _ _).2.2.1 s).1) (fun s => ((h.facts _ _).1 s).1)
  have ia : ∀ j < b + c, Inside a b c (up (sa T k j) j) := fun i hi =>
    (ga i hi).elim (fun s => ((h.facts _ _).2.2.1 s).1) (fun s => ((h.facts _ _).2.1 s).1)
  simp only [inside_up] at ia ib
  have stepA : ∀ j, sa T k (j + 1) = if lozC (sa T k j) j ∈ T then sa T k j else sa T k j - 1 :=
    fun j => by unfold sa; rw [strip]; congr
  have stepB : ∀ i, sb c T l (i + 1) = if lozC (-c + i) (c + sb c T l i) ∈ T
      then sb c T l i else sb c T l i - 1 := fun i => by
    unfold sb; rw [strip]; congr
  -- a common triangle belongs to a lozenge of both families
  have common : ∀ i < a + c, sa T k (c + sb c T l i).toNat = -c + i →
      lozC (-c + i) (c + sb c T l i) ∈ T := by
    intro i hi e
    have bd := ib i hi
    have g := ga (c + sb c T l i).toNat (by omega)
    rw [e, Int.toNat_of_nonneg (by omega)] at g
    have := gb i hi
    have := (h.facts (-c + i) (c + sb c T l i)).2.2.2.1
    tauto
  obtain ⟨i, ⟨hi, fi⟩, uniq⟩ := once (fun i => -c + i - sa T k (c + sb c T l i).toNat) (a + c)
    (by omega)
    (by have := ib 0 (by omega)
        have := ia (c + sb c T l 0).toNat (by omega)
        omega)
    (by have := ib (a + c - 1) (by omega)
        have := ia (c + sb c T l (a + c - 1)).toNat (by omega)
        omega)
    (by
      intro i hi
      have bd := ib i (by omega)
      have com := common i (by omega)
      rw [stepB]
      split
      · push_cast; omega
      · next s =>
        have low := ((h.facts _ _).1 ((gb i (by omega)).resolve_left s)).2
        rw [inside_down] at low
        have := stepA (c + sb c T l i - 1).toNat
        rw [show (c + sb c T l i - 1).toNat + 1 = (c + sb c T l i).toNat by omega] at this
        rw [show (c : ℤ) + (sb c T l i - 1) = c + sb c T l i - 1 by ring]
        have no : ¬ (sa T k (c + sb c T l i).toNat = -c + i) := fun e => s (com e)
        push_cast
        split at this <;> omega)
  refine ⟨(-c + i, c + sb c T l i), ⟨common i hi (by omega), by simp only; omega, ?_⟩, ?_⟩
  · simp only
    rw [show ((c : ℤ) + (-c + i)).toNat = i by omega]
  · rintro ⟨x, y⟩ ⟨m, e1, e2⟩
    simp only at m e1 e2
    have bd := ((h.facts _ _).2.2.1 m).1
    rw [inside_up] at bd
    have := uniq (c + x).toNat ⟨by omega, by rw [e2, e1]; omega⟩
    rw [this] at e2
    ext <;> simp only <;> omega

/-- There are `a b` lozenges with sides in the directions of `a` and `b`. -/
lemma IsTiling.countC (h : IsTiling a b c T) (ha : 0 < a) (hb : 0 < b) :
    (T.filter (Kind ec)).card = a * b := by
  have SA := h.stripsA hb
  have SB := h.stripsB ha
  rw [← Finset.card_range a, ← Finset.card_range b, ← Finset.card_product]
  symm
  have cr : ∀ q ∈ Finset.range a ×ˢ Finset.range b, _ := fun q hq =>
    h.crossing ha hb (Finset.mem_range.1 (Finset.mem_product.1 hq).1)
      (Finset.mem_range.1 (Finset.mem_product.1 hq).2)
  choose! g hg uniq using cr
  refine Finset.card_bij (fun q _ => lozC (g q).1 (g q).2) ?_ ?_ ?_
  · intro q hq
    exact Finset.mem_filter.2 ⟨(hg q hq).1, (kindC _).2 ⟨_, _, rfl⟩⟩
  · intro q hq q' hq' e
    -- each lozenge lies in one strip of each family
    have e' := ((lozC_eq e (g q).1 (g q).2).1).1 (by simp [lozC])
    have ee : g q = g q' := Prod.ext e'.1 e'.2
    have h1 := hg q hq
    have h2 := hg q' hq'
    rw [← ee] at h2
    have bd := ((h.facts _ _).2.2.1 h1.1).1
    rw [inside_up] at bd
    simp only [Finset.mem_product, Finset.mem_range] at hq hq'
    refine Prod.ext (SA.apart hq.1 hq'.1 (g q).2.toNat (by omega) (h1.2.1.trans h2.2.1.symm))
      (SB.apart hq.2 hq'.2 (c + (g q).1).toNat (by omega) ?_)
    have := h1.2.2.trans h2.2.2.symm
    exact add_left_cancel this
  · intro d hd
    obtain ⟨dT, k⟩ := Finset.mem_filter.1 hd
    obtain ⟨x, y, rfl⟩ := (kindC d).1 k
    have bd := ((h.facts _ _).2.2.1 dT).1
    rw [inside_up] at bd
    obtain ⟨k, hk, ek⟩ := SA.reached y.toNat (by omega) x
      (Or.inl (by rwa [Int.toNat_of_nonneg (by omega)]))
    obtain ⟨l, hl, el⟩ := SB.reached (c + x).toNat (by omega) (y - c)
      (Or.inl (by
        rwa [show -(c : ℤ) + ((c + x).toNat : ℤ) = x by omega, show (c : ℤ) + (y - c) = y by ring]))
    have hq : (k, l) ∈ Finset.range a ×ˢ Finset.range b := by simp [hk, hl]
    refine ⟨(k, l), hq, ?_⟩
    rw [← uniq (k, l) hq (x, y) ⟨dT, ek, ?_⟩]
    change c + strip _ l (c + x).toNat = y
    rw [el]; ring

end

/-! ### The other pairs -/

/-- The rotation by `120°` that carries the hexagon `a, b, c` to the hexagon `b, c, a`. -/
def turn (b c : ℕ) : Tri ≃ Tri where
  toFun
    | up x y => up (-x - y - 1 + b) (x + c)
    | down x y => down (-x - y - 2 + b) (x + c)
  invFun
    | up x y => up (y - c) (-x - 1 + b - (y - c))
    | down x y => down (y - c) (-x - 2 + b - (y - c))
  left_inv := by rintro (⟨x, y⟩ | ⟨x, y⟩) <;> simp <;> ring
  right_inv := by rintro (⟨x, y⟩ | ⟨x, y⟩) <;> simp <;> ring

lemma turn_inside (a b c : ℕ) (t : Tri) : Inside b c a (turn b c t) ↔ Inside a b c t := by
  rcases t with ⟨x, y⟩ | ⟨x, y⟩ <;> simp only [turn, Equiv.coe_fn_mk, inside_up, inside_down] <;>
    omega

lemma turnA (b c : ℕ) (x y : ℤ) :
    (lozA x y).map (turn b c).toEmbedding = lozC (-x - y - 1 + b) (x + c) := by
  simp [lozA, lozC, turn]; ring_nf
lemma turnB (b c : ℕ) (x y : ℤ) :
    (lozB x y).map (turn b c).toEmbedding = lozA (-x - y - 1 + b) (x + c) := by
  simp [lozB, lozA, turn]; ring_nf
lemma turnC (b c : ℕ) (x y : ℤ) :
    (lozC x y).map (turn b c).toEmbedding = lozB (-x - y - 1 + b) (x + c) := by
  simp [lozC, lozB, turn]; ring_nf

/-- The image of a tiling. -/
def turned (b c : ℕ) (T : Finset (Finset Tri)) : Finset (Finset Tri) :=
  T.map (Finset.mapEmbedding (turn b c).toEmbedding).toEmbedding

lemma mem_turned {b c : ℕ} {T : Finset (Finset Tri)} {d : Finset Tri} :
    d ∈ turned b c T ↔ ∃ e ∈ T, e.map (turn b c).toEmbedding = d := by
  simp [turned]

lemma IsTiling.turned {a b c : ℕ} {T : Finset (Finset Tri)} (h : IsTiling a b c T) :
    IsTiling b c a (turned b c T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨e, he, rfl⟩ := mem_turned.1 hd
    rcases h.lozenge e he with k | k | k
    · obtain ⟨x, y, rfl⟩ := (kindA e).1 k
      exact Or.inr (Or.inr ((kindC _).2 ⟨_, _, turnA b c x y⟩))
    · obtain ⟨x, y, rfl⟩ := (kindB e).1 k
      exact Or.inl ((kindA _).2 ⟨_, _, turnB b c x y⟩)
    · obtain ⟨x, y, rfl⟩ := (kindC e).1 k
      exact Or.inr (Or.inl ((kindB _).2 ⟨_, _, turnC b c x y⟩))
  · intro d hd t ht
    obtain ⟨e, he, rfl⟩ := mem_turned.1 hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
    exact (turn_inside a b c s).2 (h.inside e he s hs)
  · intro t ht
    obtain ⟨s, rfl⟩ := (turn b c).surjective t
    obtain ⟨d, ⟨hd, sd⟩, u⟩ := h.cover s ((turn_inside a b c s).1 ht)
    refine ⟨d.map (turn b c).toEmbedding, ⟨mem_turned.2 ⟨d, hd, rfl⟩, by simpa using sd⟩, ?_⟩
    rintro d' ⟨hd', sd'⟩
    obtain ⟨e, he, rfl⟩ := mem_turned.1 hd'
    rw [u e ⟨he, by simpa using sd'⟩]

lemma card_turned {b c : ℕ} {T : Finset (Finset Tri)} (e e' : ℤ × ℤ)
    (h : ∀ d ∈ T, Kind e d ↔ Kind e' (d.map (turn b c).toEmbedding)) :
    (T.filter (Kind e)).card = ((turned b c T).filter (Kind e')).card := by
  rw [turned, Finset.filter_map, Finset.card_map]
  congr 1
  exact Finset.filter_congr h

lemma kinds_apart (x y u v : ℤ) : lozA x y ≠ lozB u v ∧ lozA x y ≠ lozC u v ∧
    lozB x y ≠ lozC u v := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have h1 := (lozB_eq e x y).1.1 (by simp [lozA])
    have h2 := (lozB_eq e x (y - 1)).2.1 (by simp [lozA]); omega
  · have h1 := (lozC_eq e x y).1.1 (by simp [lozA])
    have h2 := (lozC_eq e x (y - 1)).2.1 (by simp [lozA]); omega
  · have h1 := (lozC_eq e x y).1.1 (by simp [lozB])
    have h2 := (lozC_eq e (x - 1) y).2.1 (by simp [lozB]); omega

lemma turn_kinds {a b c : ℕ} {T : Finset (Finset Tri)} (h : IsTiling a b c T) :
    ∀ d ∈ T, (Kind ea d ↔ Kind ec (d.map (turn b c).toEmbedding)) ∧
      (Kind eb d ↔ Kind ea (d.map (turn b c).toEmbedding)) := by
  intro d hd
  simp only [kindA, kindB, kindC]
  rcases h.lozenge d hd with k | k | k
  · obtain ⟨x, y, rfl⟩ := (kindA d).1 k
    rw [turnA]
    have := fun u v => kinds_apart x y u v
    have := fun u v => kinds_apart u v (-x - y - 1 + b) (x + c)
    exact ⟨⟨fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩⟩, ⟨fun ⟨u, v, e⟩ => by simp_all,
      fun ⟨u, v, e⟩ => by have := (this u v).2.1; exact absurd e.symm this⟩⟩
  · obtain ⟨x, y, rfl⟩ := (kindB d).1 k
    rw [turnB]
    exact ⟨⟨fun ⟨u, v, e⟩ => absurd e.symm (kinds_apart u v x y).1,
      fun ⟨u, v, e⟩ => absurd e (kinds_apart _ _ u v).2.1⟩,
      ⟨fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩⟩⟩
  · obtain ⟨x, y, rfl⟩ := (kindC d).1 k
    rw [turnC]
    exact ⟨⟨fun ⟨u, v, e⟩ => absurd e.symm (kinds_apart u v x y).2.1,
      fun ⟨u, v, e⟩ => absurd e (kinds_apart _ _ u v).2.2⟩,
      ⟨fun ⟨u, v, e⟩ => absurd e.symm (kinds_apart u v x y).2.2,
      fun ⟨u, v, e⟩ => absurd e.symm (kinds_apart u v _ _).1⟩⟩

/-- x.comb.tilings.lozenges.solution. In every tiling of the hexagon with the sides
`a, b, c, a, b, c` the lozenges with the common side in the direction of `c` (their sides have the
directions of `a` and `b`) are `a b`, those with the common side in the direction of `a` are `b c`,
and those with the common side in the direction of `b` are `c a`. -/
theorem certificate (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (T : Finset (Finset Tri)) (h : IsTiling a b c T) :
    (T.filter (Kind ec)).card = a * b ∧ (T.filter (Kind ea)).card = b * c ∧
      (T.filter (Kind eb)).card = c * a := by
  refine ⟨h.countC ha hb, ?_, ?_⟩
  · rw [card_turned ea ec fun d hd => (turn_kinds h d hd).1, h.turned.countC hb hc]
  · rw [card_turned eb ea fun d hd => (turn_kinds h d hd).2,
      card_turned ea ec fun d hd => (turn_kinds h.turned d hd).1, h.turned.turned.countC hc ha]

end Arche.Lessons.Tilings.Lozenges
