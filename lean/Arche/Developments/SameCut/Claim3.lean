import Arche.Lessons.LatticePaths.Objects
import Mathlib.GroupTheory.Perm.Cycle.Type

set_option autoImplicit false

namespace Arche.Developments.SameCut.Claim3

/-!
Certificate for the claim `m3` of `dev.comb.paths.objects.same-cut`, stated in the opening and in the
problem "What the turning tells".

The corners of the polygon are `0, …, m-1` in their order around the boundary, and a turn by `k` steps
sends the corner `j` to the remainder of `j + k` on division by `m`. A cut into triangles is a set `T`
of diagonals with `IsTriangulation m T`: no two of them cross, and no diagonal can be added without a
crossing. (The certificate of the claim `m1` shows that these are the sets of `m - 3` diagonals
without crossings, for `m ≥ 3`.)
-/

open Finset
open Arche.Lessons.LatticePaths.Shared
open Arche.Lessons.LatticePaths.Objects (C C_formula polygons number)
open scoped Classical

/-- The turn by `k` steps of the polygon with `m` corners, on chords. The two ends are written in
increasing order again. -/
def turn (m k : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  (min ((c.1 + k) % m) ((c.2 + k) % m), max ((c.1 + k) % m) ((c.2 + k) % m))

/-- The turn by `k` steps, on sets of chords. -/
def turnCut (m k : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := T.image (turn m k)

/-- Two turns one after the other are one turn. -/
lemma turn_turn (m k l : ℕ) (c : ℕ × ℕ) : turn m k (turn m l c) = turn m (l + k) c := by
  simp only [turn, ← add_assoc]
  rw [← Nat.mod_add_mod (c.1 + l) m k, ← Nat.mod_add_mod (c.2 + l) m k]
  rcases le_total ((c.1 + l) % m) ((c.2 + l) % m) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, min_comm, max_comm]

lemma turnCut_turnCut (m k l : ℕ) (T : Finset (ℕ × ℕ)) :
    turnCut m k (turnCut m l T) = turnCut m (l + k) T := by
  rw [turnCut, turnCut, image_image]
  exact image_congr fun c _ => turn_turn m k l c

/-- Only the remainder of the number of steps counts. -/
lemma turnCut_mod (m k : ℕ) (T : Finset (ℕ × ℕ)) : turnCut m (k % m) T = turnCut m k T := by
  refine image_congr fun c _ => ?_
  simp only [turn, Nat.add_mod_mod]

lemma turn_zero {m a b : ℕ} (h : a < b) (h' : b < m) : turn m 0 (a, b) = (a, b) := by
  simp only [turn, add_zero]
  rw [Nat.mod_eq_of_lt h', Nat.mod_eq_of_lt (h.trans h'), min_eq_left h.le, max_eq_right h.le]

lemma turnCut_zero {m : ℕ} {T : Finset (ℕ × ℕ)} (h : T ⊆ diagonals m) : turnCut m 0 T = T := by
  have : ∀ c ∈ T, turn m 0 c = c := by
    rintro ⟨a, b⟩ hc
    have := mem_diagonals.mp (h hc)
    exact turn_zero this.1 this.2.1
  rw [turnCut, image_congr (g := id) this, image_id]

/-- The turn by one step. -/
lemma turn_one {m a b : ℕ} (h : a < b) (h' : b < m) :
    turn m 1 (a, b) = if b = m - 1 then (0, a + 1) else (a + 1, b + 1) := by
  simp only [turn]
  rw [Nat.mod_eq_of_lt (show a + 1 < m by omega)]
  split_ifs with e
  · rw [show b + 1 = m by omega, Nat.mod_self, min_eq_right (by omega), max_eq_left (by omega)]
  · rw [Nat.mod_eq_of_lt (show b + 1 < m by omega), min_eq_left (by omega), max_eq_right (by omega)]

lemma turn_one_diagonal {m : ℕ} {c : ℕ × ℕ} (h : c ∈ diagonals m) : turn m 1 c ∈ diagonals m := by
  obtain ⟨a, b⟩ := c
  rw [mem_diagonals] at h
  rw [turn_one h.1 h.2.1]
  split_ifs <;> rw [mem_diagonals] <;> omega

lemma turn_diagonal {m : ℕ} (k : ℕ) {c : ℕ × ℕ} (h : c ∈ diagonals m) :
    turn m k c ∈ diagonals m := by
  induction k with
  | zero =>
    obtain ⟨a, b⟩ := c
    have := mem_diagonals.mp h
    rwa [turn_zero this.1 this.2.1]
  | succ k ih => rw [← turn_turn]; exact turn_one_diagonal ih

/-- Turned diagonals cross if and only if the diagonals do. -/
lemma turn_one_cross {m : ℕ} {c d : ℕ × ℕ} (hc : c ∈ diagonals m) (hd : d ∈ diagonals m) :
    Cross (turn m 1 c) (turn m 1 d) ↔ Cross c d := by
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := d
  rw [mem_diagonals] at hc hd
  rw [turn_one hc.1 hc.2.1, turn_one hd.1 hd.2.1]
  split_ifs <;> simp only [Cross] <;> omega

/-- A whole turn changes nothing. -/
lemma turn_back {m : ℕ} {c : ℕ × ℕ} (h : c ∈ diagonals m) : turn m 1 (turn m (m - 1) c) = c := by
  obtain ⟨a, b⟩ := c
  rw [mem_diagonals] at h
  rw [turn_turn, show m - 1 + 1 = m by omega]
  have := turn_zero h.1 h.2.1
  simpa only [turn, Nat.add_mod_right, add_zero] using this

lemma turnCut_one {m : ℕ} {T : Finset (ℕ × ℕ)} (h : IsTriangulation m T) :
    IsTriangulation m (turnCut m 1 T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c, hc', rfl⟩ := mem_image.mp hc
    exact turn_one_diagonal (h.sub hc')
  · intro c hc d hd
    obtain ⟨c, hc', rfl⟩ := mem_image.mp hc
    obtain ⟨d, hd', rfl⟩ := mem_image.mp hd
    rw [turn_one_cross (h.sub hc') (h.sub hd')]
    exact h.apart c hc' d hd'
  · intro c hc w
    have hc' := turn_diagonal (m - 1) hc
    refine mem_image.mpr ⟨turn m (m - 1) c, h.maximal _ hc' fun d hd => ?_, turn_back hc⟩
    rw [← turn_one_cross hc' (h.sub hd), turn_back hc]
    exact w _ (mem_image_of_mem _ hd)

/-- A turned cut is a cut. -/
lemma turnCut_cut {m : ℕ} (k : ℕ) {T : Finset (ℕ × ℕ)} (h : IsTriangulation m T) :
    IsTriangulation m (turnCut m k T) := by
  induction k with
  | zero => rwa [turnCut_zero h.sub]
  | succ k ih => rw [← turnCut_turnCut]; exact turnCut_one ih

/-- No cut goes to itself under a turn by one step: a diagonal and the turned diagonal cross. -/
lemma one_step {m : ℕ} (hm : 4 ≤ m) {T : Finset (ℕ × ℕ)} (h : IsTriangulation m T) :
    turnCut m 1 T ≠ T := by
  intro e
  obtain ⟨⟨a, b⟩, hc⟩ : T.Nonempty := card_pos.mp (by rw [(h.numbers (by omega)).1]; omega)
  have hc' : turn m 1 (a, b) ∈ T := by
    have := mem_image_of_mem (turn m 1) hc
    rwa [← turnCut, e] at this
  have b := mem_diagonals.mp (h.sub hc)
  refine h.apart _ hc _ hc' ?_
  rw [turn_one b.1 b.2.1]
  split_ifs <;> simp only [Cross] <;> omega

lemma repeated {m k : ℕ} {T : Finset (ℕ × ℕ)} (h : IsTriangulation m T) (e : turnCut m k T = T)
    (r : ℕ) : turnCut m (k * r) T = T := by
  induction r with
  | zero => rw [mul_zero, turnCut_zero h.sub]
  | succ r ih => rw [mul_add_one, ← turnCut_turnCut, ih, e]

/-- Nor under a turn by `k` steps, if `p` is a prime: some repetition is a turn by one step. -/
lemma some_steps {p : ℕ} (hp : p.Prime) (h4 : 4 ≤ p) {T : Finset (ℕ × ℕ)}
    (h : IsTriangulation p T) {k : ℕ} (hk : 0 < k) (hk' : k < p) : turnCut p k T ≠ T := by
  intro e
  obtain ⟨r, -, hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (Nat.coprime_of_lt_prime (by omega) hk' hp).symm hp.one_lt
  have := repeated h e r
  rw [← turnCut_mod, hr] at this
  exact one_step h4 h this

/-- The `p` turned cuts are all different. -/
lemma different {p : ℕ} (hp : p.Prime) (h4 : 4 ≤ p) {T : Finset (ℕ × ℕ)}
    (h : IsTriangulation p T) {j k : ℕ} (hjk : j < k) (hk : k < p) :
    turnCut p j T ≠ turnCut p k T := by
  intro e
  refine some_steps hp h4 (turnCut_cut j h) (k := k - j) (by omega) (by omega) ?_
  rw [turnCut_turnCut, show j + (k - j) = k by omega, e]

/-- The number of the cuts is a multiple of `p`. -/
lemma divides {p : ℕ} (hp : p.Prime) (h4 : 4 ≤ p) : p ∣ #(triangulations p) := by
  have : Fact p.Prime := ⟨hp⟩
  let f : Function.End (triangulations p) := fun T =>
    ⟨turnCut p 1 T.1, mem_triangulations.mpr (turnCut_one (mem_triangulations.mp T.2))⟩
  have power (k : ℕ) (T : triangulations p) : ((f ^ k) T).1 = turnCut p k T.1 := by
    induction k with
    | zero => exact (turnCut_zero (mem_triangulations.mp T.2).sub).symm
    | succ k ih =>
      rw [pow_succ', ← turnCut_turnCut, ← ih]
      rfl
  have order : f ^ p ^ 1 = 1 := by
    funext T
    refine Subtype.ext ?_
    rw [power, pow_one, ← turnCut_mod, Nat.mod_self]
    exact turnCut_zero (mem_triangulations.mp T.2).sub
  have key := Equiv.Perm.card_fixedPoints_modEq order
  have none : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun T => one_step h4 (mem_triangulations.mp T.1.2) (congrArg Subtype.val T.2)⟩
  rw [none, Fintype.card_coe] at key
  exact (Nat.modEq_zero_iff_dvd).mp key

/-- The number of the cuts of the polygon with `m` corners. -/
lemma count {m : ℕ} (hm : 2 ≤ m) :
    #(triangulations m) * (m - 1) = (2 * m - 4).choose (m - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [polygons, show 2 * (n + 2) - 4 = 2 * n by omega, show n + 2 - 2 = n by omega,
    show n + 2 - 1 = n + 1 by omega]
  have h := C_formula n
  rw [number] at h
  have : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp at h
  exact_mod_cast h

lemma count_div {m : ℕ} (hm : 2 ≤ m) :
    #(triangulations m) = (2 * m - 4).choose (m - 2) / (m - 1) :=
  (Nat.div_eq_of_eq_mul_left (by omega) (count hm).symm).symm

lemma five : #(triangulations 5) = 5 := by
  rw [count_div (by omega)]; decide

/-- The claim `m3`. -/
theorem certificate :
    -- The turns: a turn by `k` steps sends cuts to cuts, two turns one after the other are one turn,
    -- and a turn by `m` steps changes nothing.
    (∀ m k T, IsTriangulation m T → IsTriangulation m (turnCut m k T)) ∧
    (∀ m k l T, turnCut m k (turnCut m l T) = turnCut m (l + k) T) ∧
    (∀ m T, IsTriangulation m T → turnCut m m T = T) ∧
    -- A pentagon has five cuts, and from any one of them the turns by 0, 1, 2, 3, 4 steps give each
    -- of the five exactly once.
    #(triangulations 5) = 5 ∧
    (∀ T T', IsTriangulation 5 T → IsTriangulation 5 T' → ∃! k, k < 5 ∧ turnCut 5 k T = T') ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      -- No cut goes to itself under a turn by `k` steps with `0 < k < p`,
      (∀ T, IsTriangulation p T → ∀ k, 0 < k → k < p → turnCut p k T ≠ T) ∧
      -- so the `p` turned cuts are all different,
      (∀ T, IsTriangulation p T → ∀ j k, j < k → k < p → turnCut p j T ≠ turnCut p k T) ∧
      -- and `p` divides the number of the cuts. This is the number `C_(p-2)`, and the division by
      -- `p - 1` leaves no remainder.
      p ∣ #(triangulations p) ∧
      #(triangulations p) = (2 * p - 4).choose (p - 2) / (p - 1) ∧
      (p - 1) ∣ (2 * p - 4).choose (p - 2) ∧
      p ∣ (2 * p - 4).choose (p - 2) / (p - 1)) ∧
    -- The numbers for 7 and 11 (the number for 5 stands above).
    #(triangulations 7) = 42 ∧ #(triangulations 11) = 4862 := by
  have h5 : Nat.Prime 5 := by decide
  refine ⟨fun m k T h => turnCut_cut k h, turnCut_turnCut, fun m T h => ?_, five,
    fun T T' h h' => ?_, fun p hp h => ⟨fun T hT k => some_steps hp (by omega) hT,
      fun T hT j k => different hp (by omega) hT, divides hp (by omega), count_div (by omega),
      ⟨_, ((count (by omega)).symm.trans (mul_comm _ _))⟩,
      count_div (show 2 ≤ p by omega) ▸ divides hp (by omega)⟩, ?_, ?_⟩
  · rw [← turnCut_mod, Nat.mod_self, turnCut_zero h.sub]
  · -- The five turned cuts are different, and there are only five cuts.
    have inj : Set.InjOn (fun k => turnCut 5 k T) (range 5) := by
      intro j hj k hk e
      have hj := mem_range.mp hj
      have hk := mem_range.mp hk
      rcases lt_trichotomy j k with t | t | t
      · exact absurd e (different h5 (by omega) h t hk)
      · exact t
      · exact absurd e.symm (different h5 (by omega) h t hj)
    have all : (range 5).image (fun k => turnCut 5 k T) = triangulations 5 := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro U hU
        obtain ⟨k, -, rfl⟩ := mem_image.mp hU
        exact mem_triangulations.mpr (turnCut_cut k h)
      · rw [card_image_of_injOn inj, card_range, five]
    obtain ⟨k, hk, e⟩ := mem_image.mp (all ▸ mem_triangulations.mpr h')
    exact ⟨k, ⟨mem_range.mp hk, e⟩, fun j hj =>
      inj (mem_coe.mpr (mem_range.mpr hj.1)) (mem_coe.mpr hk) (hj.2.trans e.symm)⟩
  · rw [count_div (by omega)]; decide
  · rw [count_div (by omega)]; decide

end Arche.Developments.SameCut.Claim3
