import Arche.Lessons.SurfaceWords.Orbits

/-! Hurwitz's bound for the symmetries of a map: top.surfaces.symmetries.proof.

A map is a pair of permutations as in comb.graphs.maps, its genus is the number `g` of
comb.graphs.genus, and `symmetries σ α` is the group of the permutations that commute with both. -/

open Equiv Equiv.Perm Finset
open Arche.Lessons.Graphs.Genus Arche.Lessons.SurfaceWords.Orbits
namespace Arche.Lessons.SurfaceWords.Symmetries
noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
/-- comb.graphs.maps: two permutations of a nonempty set of darts, the second one an involution
without fixed points, such that every dart can be reached from every other one. -/
structure IsMap (σ α : Perm D) : Prop where
  nonempty : Nonempty D
  sq : α ^ 2 = 1
  free : ∀ x, α x ≠ x
  conn : TransitivePair σ α

/-- comb.graphs.genus: `V - E + F = 2 - 2g`. -/
def HasGenus (σ α : Perm D) (g : ℕ) : Prop :=
  (z σ : ℤ) - z α + z (σ * α) = 2 - 2 * (g : ℤ)

/-- The symmetries of a map: the permutations that commute with `σ` and `α`. -/
def symmetries (σ α : Perm D) : Subgroup (Perm D) where
  carrier := {c | c * σ = σ * c ∧ c * α = α * c}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨by rw [mul_assoc, b1, ← mul_assoc, a1, mul_assoc],
      by rw [mul_assoc, b2, ← mul_assoc, a2, mul_assoc]⟩
  inv_mem' := by
    rintro a ⟨a1, a2⟩
    exact ⟨by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, a1, mul_inv_cancel_right],
      by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, a2, mul_inv_cancel_right]⟩

omit [Fintype D] [DecidableEq D] in
lemma comm_apply {σ α : Perm D} (c : symmetries σ α) (x : D) :
    σ (c.1 x) = c.1 (σ x) ∧ α (c.1 x) = c.1 (α x) :=
  ⟨(DFunLike.congr_fun c.2.1 x).symm, (DFunLike.congr_fun c.2.2 x).symm⟩

omit [Fintype D] [DecidableEq D] in
/-- The idea of the proof: a symmetry that fixes a dart fixes all darts. -/
lemma symmetries_free {σ α : Perm D} (conn : TransitivePair σ α) (c : symmetries σ α) (x : D)
    (h : c • x = x) : c = 1 := by
  apply Subtype.ext
  ext y
  change c.1 y = y
  induction conn x y with
  | refl => exact h
  | tail _ s ih =>
    rcases s with rfl | rfl
    · rw [← (comm_apply c _).1, ih]
    · rw [← (comm_apply c _).2, ih]

/-! ### Step 3: the smallest positive value -/

/-- Three numbers in increasing order. -/
lemma three_sorted {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (pos : (0 : ℚ) < 1 - 1 / a - 1 / b - 1 / c) : (1 : ℚ) / 42 ≤ 1 - 1 / a - 1 / b - 1 / c := by
  have inv {n k : ℕ} (hk : 0 < k) (h : k ≤ n) : (1 : ℚ) / n ≤ 1 / k :=
    one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast h)
  rcases Nat.lt_or_ge 2 a with h3 | h2
  · -- `m ≥ 3`: the smallest value is `1/12`, for `(3,3,4)`.
    rcases Nat.lt_or_ge 3 c with h4 | h4
    · have := inv (by norm_num) (show 3 ≤ a from h3)
      have := inv (by norm_num) (show 3 ≤ b by omega)
      have := inv (by norm_num) (show 4 ≤ c from h4)
      norm_num at *; linarith
    · obtain rfl : a = 3 := by omega
      obtain rfl : b = 3 := by omega
      obtain rfl : c = 3 := by omega
      norm_num at pos
  · obtain rfl : a = 2 := by omega
    have hc : (0 : ℚ) < 1 / c := by
      have : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
      positivity
    have b3 : 3 ≤ b := by
      by_contra h
      obtain rfl : b = 2 := by omega
      norm_num at *; linarith
    rcases Nat.lt_or_ge 4 b with h5 | h4
    · have := inv (by norm_num) (show 5 ≤ b from h5)
      have := inv (by norm_num) (show 5 ≤ c by omega)
      norm_num at *; linarith
    · rcases (show b = 3 ∨ b = 4 by omega) with rfl | rfl
      · have c7 : 7 ≤ c := by
          by_contra h
          have := inv (n := 6) (k := c) (by omega) (by omega)
          norm_num at *; linarith
        have := inv (by norm_num) c7
        norm_num at *; linarith
      · have c5 : 5 ≤ c := by
          by_contra h
          have := inv (n := 4) (k := c) (by omega) (by omega)
          norm_num at *; linarith
        have := inv (by norm_num) c5
        norm_num at *; linarith

lemma three {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (pos : (0 : ℚ) < 1 - 1 / a - 1 / b - 1 / c) : (1 : ℚ) / 42 ≤ 1 - 1 / a - 1 / b - 1 / c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · exact three_sorted ha h1 h2 pos
  · exact three_sorted ha h1 h2 pos
  · have := three_sorted ha h3 h2 (by linarith); linarith
  · have := three_sorted hc h3 h1 (by linarith); linarith
  · have := three_sorted hb h1 h3 (by linarith); linarith
  · have := three_sorted hb h2 h3 (by linarith); linarith
  · have := three_sorted hc h2 h1 (by linarith); linarith
  · have := three_sorted hc h2 h1 (by linarith); linarith

/-- top.surfaces.symmetries.proof, Step 3. If `M = 2g' - 2 + ∑ (1 - 1/m)` is positive, it is at
least `1/42`. -/
theorem smallest {I : Type*} [Fintype I] [DecidableEq I] (m : I → ℕ) (hm : ∀ i, 1 ≤ m i) (g' : ℕ)
    (pos : (0 : ℚ) < 2 * g' - 2 + ∑ i, (1 - 1 / (m i : ℚ))) :
    (1 : ℚ) / 42 ≤ 2 * g' - 2 + ∑ i, (1 - 1 / (m i : ℚ)) := by
  -- Only the `m ≥ 2` count, and there each summand is at least `1/2`.
  let S := univ.filter fun i => 2 ≤ m i
  have red : ∑ i, (1 - 1 / (m i : ℚ)) = ∑ i ∈ S, (1 - 1 / (m i : ℚ)) := by
    refine (sum_subset (filter_subset _ _) fun i _ hi => ?_).symm
    have : m i = 1 := by have := hm i; simp at hi; omega
    simp [this]
  have half (i) (hi : i ∈ S) : (1 : ℚ) / 2 ≤ 1 - 1 / (m i : ℚ) := by
    have h : 2 ≤ m i := (mem_filter.mp hi).2
    have : (1 : ℚ) / m i ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    linarith
  have lt1 (i) (hi : i ∈ S) : 1 - 1 / (m i : ℚ) < 1 := by
    have h : 2 ≤ m i := (mem_filter.mp hi).2
    have : (0 : ℚ) < m i := by exact_mod_cast (show 0 < m i by omega)
    have : (0 : ℚ) < 1 / m i := by positivity
    linarith
  have low : (S.card : ℚ) * (1 / 2) ≤ ∑ i ∈ S, (1 - 1 / (m i : ℚ)) := by
    rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ half
  rw [red] at pos ⊢
  have cn : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
  rcases (show 2 ≤ g' ∨ g' = 1 ∨ g' = 0 by omega) with h | rfl | rfl
  · have : (2 : ℚ) ≤ g' := by exact_mod_cast h
    linarith
  · -- `g' = 1`: some `m ≥ 2`.
    have ne : S.card ≠ 0 := fun h => by
      rw [card_eq_zero.mp h] at pos; norm_num at pos
    have : (1 : ℚ) ≤ S.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
    rw [Nat.cast_one]; linarith
  · rcases (show 5 ≤ S.card ∨ S.card = 4 ∨ S.card = 3 ∨ S.card ≤ 2 by omega) with h | h | h | h
    · have : (5 : ℚ) ≤ S.card := by exact_mod_cast h
      rw [Nat.cast_zero]; linarith
    · -- Four numbers: not all are 2.
      have ex : ∃ i ∈ S, 3 ≤ m i := by
        by_contra! no
        have : ∑ i ∈ S, (1 - 1 / (m i : ℚ)) = ∑ i ∈ S, (1 / 2 : ℚ) := sum_congr rfl fun i hi => by
          have h1 : 2 ≤ m i := (mem_filter.mp hi).2
          have h2 := no i hi
          rw [show m i = 2 by omega]; norm_num
        rw [this, sum_const, h] at pos
        norm_num at pos
      obtain ⟨i, hi, h3⟩ := ex
      have big : (2 : ℚ) / 3 ≤ 1 - 1 / (m i : ℚ) := by
        have : (1 : ℚ) / m i ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h3)
        linarith
      have rest : ((S.erase i).card : ℚ) * (1 / 2) ≤ ∑ j ∈ S.erase i, (1 - 1 / (m j : ℚ)) := by
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun j hj => half j (mem_of_mem_erase hj)
      rw [card_erase_of_mem hi, h] at rest
      rw [← add_sum_erase S _ hi]
      norm_num at *; linarith
    · obtain ⟨a, b, c, hab, hac, hbc, e⟩ := card_eq_three.mp h
      have two (i) (hi : i ∈ S) : 2 ≤ m i := (mem_filter.mp hi).2
      have s : ∑ i ∈ S, (1 - 1 / (m i : ℚ))
          = (1 - 1 / (m a : ℚ)) + (1 - 1 / (m b : ℚ)) + (1 - 1 / (m c : ℚ)) := by
        rw [e, sum_insert (by simp [hab, hac]), sum_pair hbc]; ring
      rw [s] at pos ⊢
      have := three (two a (by simp [e])) (two b (by simp [e])) (two c (by simp [e]))
        (by push_cast at pos; linarith)
      push_cast; linarith
    · -- At most two numbers: the value is negative.
      exfalso
      have up : ∑ i ∈ S, (1 - 1 / (m i : ℚ)) ≤ S.card := by
        have := sum_le_card_nsmul S (fun i => 1 - 1 / (m i : ℚ)) 1 fun i hi => (lt1 i hi).le
        simpa using this
      have : (S.card : ℚ) ≤ 2 := by exact_mod_cast h
      rw [Nat.cast_zero] at pos; linarith

/-! ### Steps 1 and 2 -/

/-- top.surfaces.symmetries.proof, Step 2. For a group `G` that acts freely on the darts and commutes
with `σ` and `α`: `2g - 2 = |G| (2g' - 2 + ∑ (1 - 1/m))`, where the sum is over all cycles of the
induced permutations `σ', α', σ'α'` of the orbits, and the numbers `m` are those of Step 1. -/
theorem formula {G : Type*} [Group G] [MulAction G D]
    (free : ∀ (g : G) (x : D), g • x = x → g = 1) {σ α : Perm D} (map : IsMap σ α)
    (hσ : Comm G σ) (hα : Comm G α) {g : ℕ} (hg : HasGenus σ α g) :
    ∃ (g' : ℕ) (m : Cyc (down σ hσ) ⊕ Cyc (down α hα) ⊕ Cyc (down σ hσ * down α hα) → ℕ),
      (∀ c, 1 ≤ m c) ∧ ∀ [Fintype (Cyc (down σ hσ) ⊕ Cyc (down α hα) ⊕ Cyc (down σ hσ * down α hα))],
      (2 * g - 2 : ℚ) = Nat.card G * (2 * g' - 2 + ∑ c, (1 - 1 / (m c : ℚ))) := by
  classical
  have hφ : Comm G (σ * α) := fun g x => by
    simp only [Perm.mul_apply]; rw [hα, hσ]
  have : Finite (Orb G D) := inferInstance
  have := Fintype.ofFinite (Orb G D)
  have : Nonempty (Orb G D) := map.nonempty.map (orb G)
  -- The induced permutations still reach everything.
  have conn : TransitivePair (down σ hσ) (down α hα) := by
    intro a b
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    refine Relation.ReflTransGen.lift (orb G) (fun u v h => ?_) _ _ (map.conn x y)
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨g', hg'⟩ := (genus (down σ hσ) (down α hα) conn).1
  obtain ⟨m1, p1, c1⟩ := count_cycles free σ hσ
  obtain ⟨m2, p2, c2⟩ := count_cycles free α hα
  obtain ⟨m3, p3, c3⟩ : ∃ m : Cyc (down σ hσ * down α hα) → ℕ, (∀ c, 1 ≤ m c) ∧
      ∀ [Fintype (Cyc (down σ hσ * down α hα))],
        (Nat.card (Cyc (σ * α)) : ℚ) = ∑ c, (Nat.card G : ℚ) / m c := by
    rw [← down_mul hσ hα hφ]; exact count_cycles free (σ * α) hφ
  refine ⟨g', Sum.elim m1 (Sum.elim m2 m3), ?_, ?_⟩
  · rintro (c | c | c)
    exacts [p1 c, p2 c, p3 c]
  intro inst
  have := Fintype.ofFinite (Cyc (down σ hσ))
  have := Fintype.ofFinite (Cyc (down α hα))
  have := Fintype.ofFinite (Cyc (down σ hσ * down α hα))
  rw [Subsingleton.elim inst (instFintypeSum _ _)]
  -- `|D| = 2E` and `|D| = |G| |D'|`.
  have edges := pairs α map.sq map.free
  have darts := card_orbits (D := D) free
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := Orb G D)] at darts
  rw [HasGenus] at hg
  rw [z_eq, z_eq, z_eq] at hg
  rw [z_eq] at edges
  rw [z_eq, z_eq, z_eq] at hg'
  have e1 : ((Nat.card (Cyc σ) : ℚ)) - Nat.card (Cyc α) + Nat.card (Cyc (σ * α)) = 2 - 2 * g := by
    exact_mod_cast hg
  have e2 : (Fintype.card (Orb G D) : ℚ) * Nat.card G = 2 * Nat.card (Cyc α) := by
    exact_mod_cast darts.symm.trans edges
  have e3 : (Nat.card (Cyc (down σ hσ)) : ℚ) + Nat.card (Cyc (down α hα))
      + Nat.card (Cyc (down σ hσ * down α hα)) + 2 * g' = Fintype.card (Orb G D) + 2 := by
    exact_mod_cast hg'
  rw [c1, c2, c3] at e1
  rw [c2] at e2
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_sum, Fintype.card_sum]
  push_cast
  simp only [← Nat.card_eq_fintype_card (α := Quotient _)] at e2 e3 ⊢
  simp only [div_eq_mul_one_div (Nat.card G : ℚ), ← mul_sum] at e1 e2
  linear_combination -(Nat.card G : ℚ) * e3 + e1 - e2

/-- top.surfaces.symmetries.proof (Hurwitz). The symmetry group of a map of genus `g ≥ 2` has at most
`84 (g - 1)` elements. -/
theorem symmetries_bound {σ α : Perm D} (map : IsMap σ α) {g : ℕ} (hg : HasGenus σ α g)
    (two : 2 ≤ g) : Nat.card (symmetries σ α) ≤ 84 * (g - 1) := by
  classical
  have hσ : Comm (symmetries σ α) σ := fun c x => (comm_apply c x).1
  have hα : Comm (symmetries σ α) α := fun c x => (comm_apply c x).2
  obtain ⟨g', m, hm, f⟩ := formula (symmetries_free map.conn) map hσ hα hg
  have := Fintype.ofFinite (Cyc (down σ hσ) ⊕ Cyc (down α hα) ⊕ Cyc (down σ hσ * down α hα))
  have f := f
  have g2 : (2 : ℚ) ≤ g := by exact_mod_cast two
  have G0 : (0 : ℚ) < Nat.card (symmetries σ α) := by exact_mod_cast Nat.card_pos
  have pos : (0 : ℚ) < 2 * g' - 2 + ∑ i, (1 - 1 / (m i : ℚ)) := by
    refine pos_of_mul_pos_right (a := (Nat.card (symmetries σ α) : ℚ)) ?_ G0.le
    rw [← f]; linarith
  have low := mul_le_mul_of_nonneg_left (smallest m hm g' pos) G0.le
  rw [← f] at low
  have : (Nat.card (symmetries σ α) : ℚ) ≤ (84 * (g - 1) : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; linarith
  exact_mod_cast this

end
end Arche.Lessons.SurfaceWords.Symmetries
