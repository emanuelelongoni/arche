import Arche.Lessons.First.W1Maps.InheritedQuotients

set_option autoImplicit false

namespace Arche.Developments.WhatAMapForgets.Claim1

/-!
Certificate for the claim `m1` of `dev.set.maps.quotient.what-a-map-forgets`: the two rules for
fractions. A way of writing a fraction is a pair of integers whose second entry is not zero.
`Classes rel` is the set of classes, and `proj rel` sends a pair to its class.
-/

open Function Arche.Lessons.First.W1Maps.InheritedQuotients

/-- The pairs `(a, b)` of integers with `b ≠ 0`. -/
abbrev Pair : Type := {p : ℤ × ℤ // p.2 ≠ 0}

/-- `(a, b) ∼ (c, d)` means `a d = b c`. -/
def rel (p q : Pair) : Prop := p.1.1 * q.1.2 = p.1.2 * q.1.1

/-- The number `a / b`. -/
def value (p : Pair) : ℚ := (p.1.1 : ℚ) / p.1.2

/-- The rule `(a, b) ↦ (a + b, b)`, that is, `a / b ↦ (a + b) / b`. -/
def rule (p : Pair) : Pair := ⟨(p.1.1 + p.1.2, p.1.2), p.2⟩

theorem rel_iff (p q : Pair) : rel p q ↔ value p = value q := by
  have hb : (p.1.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 p.2
  have hd : (q.1.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 q.2
  unfold rel value
  rw [div_eq_div_iff hb hd, mul_comm (q.1.1 : ℚ)]
  exact_mod_cast Iff.rfl

theorem rel_equivalence : Equivalence rel :=
  ⟨fun p => (rel_iff p p).2 rfl, fun h => (rel_iff _ _).2 ((rel_iff _ _).1 h).symm,
    fun h k => (rel_iff _ _).2 (((rel_iff _ _).1 h).trans ((rel_iff _ _).1 k))⟩

/-- The comparison of the reading: `(a + b) d = a d + b d` and `b (c + d) = b c + b d`. -/
theorem compare {p q : Pair} (h : rel p q) :
    (p.1.1 + p.1.2) * q.1.2 = p.1.2 * (q.1.1 + q.1.2) := by
  unfold rel at h
  rw [add_mul, mul_add, h]

theorem value_rule (p : Pair) : value (rule p) = value p + 1 := by
  have hb : (p.1.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 p.2
  unfold value rule
  push_cast
  rw [add_div, div_self hb]

/-- The claim `m1`. -/
theorem certificate :
    Equivalence rel ∧
    -- two pairs are related exactly if they are ways of writing the same rational number
    (∀ p q : Pair, rel p q ↔ (p.1.1 : ℚ) / p.1.2 = (q.1.1 : ℚ) / q.1.2) ∧
    -- numerator plus denominator: `(1, 2)` and `(2, 4)` are related and give `3` and `6`
    (∃ p q : Pair, p.1 = (1, 2) ∧ q.1 = (2, 4) ∧ rel p q ∧
      p.1.1 + p.1.2 = 3 ∧ q.1.1 + q.1.2 = 6) ∧
    -- and so this rule gives no map on the classes
    (¬ ∃ g : Classes rel → ℤ, ∀ p, g (proj rel p) = p.1.1 + p.1.2) ∧
    -- the comparison for the second rule
    (∀ p q : Pair, rel p q → (p.1.1 + p.1.2) * q.1.2 = p.1.2 * (q.1.1 + q.1.2)) ∧
    -- the classes are the rational numbers, the class of `(a, b)` being `a / b`
    ∃ e : Classes rel → ℚ, Bijective e ∧ (∀ p, e (proj rel p) = (p.1.1 : ℚ) / p.1.2) ∧
      -- the rule `(a, b) ↦ (a + b, b)` induces exactly one map on the classes
      (∃! g : Classes rel → Classes rel, ∀ p, g (proj rel p) = proj rel (rule p)) ∧
      -- and this map is `x ↦ x + 1`
      ∀ g : Classes rel → Classes rel, (∀ p, g (proj rel p) = proj rel (rule p)) →
        ∀ C, e (g C) = e C + 1 := by
  have E := rel_equivalence
  have pair : rel ⟨(1, 2), by decide⟩ ⟨(2, 4), by decide⟩ := by unfold rel; norm_num
  obtain ⟨W, props⟩ := well_defined_map E value
  obtain ⟨e, he⟩ := W.2 fun p q h => (rel_iff p q).1 h
  obtain ⟨_, _, sur, inj, _⟩ := props e (funext he)
  obtain ⟨V, unique⟩ := well_defined_map E fun p => proj rel (rule p)
  obtain ⟨g, hg⟩ := V.2 fun p q h => (proj_eq_iff E).2 (compare h)
  refine ⟨E, rel_iff, ⟨_, _, rfl, rfl, pair, by norm_num, by norm_num⟩, ?_,
    fun p q h => compare h, e, ⟨inj.2 fun p q h => (rel_iff p q).2 h, sur.2 fun x => ?_⟩, he,
    ⟨g, hg, fun g' h' => (unique g (funext hg)).1 g' (funext h')⟩, fun g' h' C => ?_⟩
  · rintro ⟨g, hg⟩
    have h := (hg _).symm.trans ((congrArg g ((proj_eq_iff E).2 pair)).trans (hg _))
    norm_num at h
  · exact ⟨⟨(x.num, x.den), Int.natCast_ne_zero.2 x.den_nz⟩, by
      unfold value
      exact_mod_cast x.num_div_den⟩
  · obtain ⟨p, rfl⟩ := proj_onto rel C
    rw [h', he, he, value_rule]

end Arche.Developments.WhatAMapForgets.Claim1
