import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Foundations.RationalGenerators

/-- x.grp.foundations.rationals-not-finitely-generated.solution, denominator.
Use one factor for each entry, including repetitions. -/
def commonDenominator (rs : List ℚ) : ℕ := (rs.map Rat.den).prod

/-- x.grp.foundations.rationals-not-finitely-generated.solution, denominator.
Scale each numerator by the complementary factor of the product. -/
theorem denominator_spec (rs : List ℚ) :
    0 < commonDenominator rs ∧
    ∀ r ∈ rs, ∃ k : ℤ, r = (k : ℚ) / commonDenominator rs := by
  have pos : 0 < commonDenominator rs := by
    apply List.prod_pos
    intro d hd
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hd
    exact r.den_pos
  refine ⟨pos, ?_⟩
  intro r hr
  have hd : r.den ∣ commonDenominator rs := List.dvd_prod (List.mem_map_of_mem hr)
  obtain ⟨s, hs⟩ := hd
  have sne : s ≠ 0 := by
    intro hz
    exact pos.ne' (by rw [hs, hz, mul_zero])
  refine ⟨r.num * (s : ℤ), ?_⟩
  rw [hs, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast sne : (s : ℚ) ≠ 0), Rat.num_div_den]

/-- x.grp.foundations.rationals-not-finitely-generated.solution, bound.
Zero, addition and negation act on the integer numerators. -/
def multiples (N : ℕ) : AddSubgroup ℚ where
  carrier := {x | ∃ k : ℤ, x = (k : ℚ) / N}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, by rw [Int.cast_add, add_div]⟩
  neg_mem' := by
    rintro _ ⟨k, rfl⟩
    exact ⟨-k, by rw [Int.cast_neg, neg_div]⟩

/-- x.grp.foundations.rationals-not-finitely-generated.solution, bound.
Minimality extends the denominator bound to the generated subgroup. -/
theorem closure_bound (rs : List ℚ)
    (h : ∀ r ∈ rs, ∃ k : ℤ, r = (k : ℚ) / commonDenominator rs) :
    AddSubgroup.closure {r | r ∈ rs} ≤ multiples (commonDenominator rs) := by
  rw [AddSubgroup.closure_le]
  exact fun r hr => h r hr

/-- x.grp.foundations.rationals-not-finitely-generated.solution, escape.
Multiplication by 2N would make one even. -/
theorem half_not_mem (N : ℕ) (hn : N ≠ 0) :
    1 / (2 * (N : ℚ)) ∉ multiples N := by
  rintro ⟨k, hk⟩
  have nz : (N : ℚ) ≠ 0 := by exact_mod_cast hn
  have eq : (1 : ℚ) = 2 * (k : ℚ) := by
    calc
      1 = 1 / (2 * (N : ℚ)) * (2 * N) :=
        (div_mul_cancel₀ _ (mul_ne_zero two_ne_zero nz)).symm
      _ = (k : ℚ) / N * (2 * N) := by rw [hk]
      _ = 2 * (k : ℚ) := by rw [mul_left_comm, div_mul_cancel₀ _ nz]
  have parity : (1 : ℤ) = 2 * k := by exact_mod_cast eq
  omega

/-- x.grp.foundations.rationals-not-finitely-generated.solution, denominator,
bound and escape. Every finite list misses the displayed rational. -/
theorem not_finitely_generated :
    (∀ rs : List ℚ,
      1 / (2 * ((rs.map Rat.den).prod : ℚ)) ∉ AddSubgroup.closure {r | r ∈ rs} ∧
      AddSubgroup.closure {r | r ∈ rs} ≠ ⊤) ∧
    ¬ AddGroup.FG ℚ := by
  have lists : ∀ rs : List ℚ,
      1 / (2 * (commonDenominator rs : ℚ)) ∉ AddSubgroup.closure {r | r ∈ rs} ∧
      AddSubgroup.closure {r | r ∈ rs} ≠ ⊤ := by
    intro rs
    have denominator := denominator_spec rs
    have bound := closure_bound rs denominator.2
    have escape := half_not_mem _ denominator.1.ne'
    refine ⟨fun h => escape (bound h), fun top => escape (bound ?_)⟩
    rw [top]
    exact AddSubgroup.mem_top _
  refine ⟨lists, ?_⟩
  intro fg
  obtain ⟨s, hs, finite⟩ := AddGroup.fg_iff.mp fg
  apply (lists finite.toFinset.toList).2
  rw [show {r | r ∈ finite.toFinset.toList} = s by ext; simp, hs]

/-- x.grp.foundations.rationals-not-finitely-generated.solution, denominator,
bound and escape for the empty list. -/
theorem empty_list :
    commonDenominator [] = 1 ∧
    AddSubgroup.closure {r | r ∈ ([] : List ℚ)} = ⊥ ∧
    (↑(multiples 1) : Set ℚ) = {x | ∃ k : ℤ, x = (k : ℚ)} ∧
    (1 / 2 : ℚ) ∉ AddSubgroup.closure {r | r ∈ ([] : List ℚ)} := by
  refine ⟨rfl, by simp, ?_, ?_⟩
  · ext x
    change (∃ k : ℤ, x = (k : ℚ) / (↑(1 : ℕ) : ℚ)) ↔ ∃ k : ℤ, x = (k : ℚ)
    simp
  · simp


end Arche.Lessons.Foundations.RationalGenerators
