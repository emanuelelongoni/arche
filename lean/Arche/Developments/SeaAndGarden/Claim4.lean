import Arche.Lessons.First.G1Between.RationalWall

set_option autoImplicit false

namespace Arche.Developments.SeaAndGarden.Claim4

open Arche.Lessons.First.G1Between
open Arche.Lessons.First.G1Between.Partition (IsConvex seg pt)

/-!
Certificate for the claim `m4` of `dev.geo.between.wall.sea-and-garden`, stated in the section
"A border that is not there". Segments and convex sets are those of the certificate of
`geo.between.partition`.
-/

/-- The red rational numbers: `x < 0` or `x ^ 2 < 2`. All others are blue. -/
def red : Set ℚ := {x | x < 0 ∨ x ^ 2 < 2}

/-- The blue numbers are the positive ones with a square larger than 2. -/
theorem blue_eq : redᶜ = RationalWall.upper := by
  ext x
  constructor
  · intro h
    exact (RationalWall.fill ▸ Set.mem_univ x : x ∈ RationalWall.lower ∪ _).resolve_left h
  · intro h h'
    exact Set.eq_empty_iff_forall_notMem.1 RationalWall.disjoint x ⟨h', h⟩

theorem no_border (c : ℚ) : (∃ x ∈ red, c < x) ∨ ∃ x ∈ redᶜ, x < c := by
  by_contra! h
  exact RationalWall.no_border c h.1 fun x hx => h.2 x (blue_eq ▸ hx)

/-- In a convex set of real numbers lies every number between two of its elements. -/
theorem between {S : Set ℝ} (hS : IsConvex ℝ S) {x y z : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h1 : x ≤ z) (h2 : z ≤ y) : z ∈ S := by
  rcases h1.eq_or_lt with rfl | h
  · exact hx
  have h3 : 0 < y - x := by linarith
  refine hS x hx y hy ⟨(z - x) / (y - x), div_nonneg (by linarith) h3.le,
    (div_le_one h3).2 (by linarith), ?_⟩
  simp only [pt, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
  rw [div_mul_cancel₀ _ h3.ne']
  ring

/-- If one red number is smaller than one blue number, every red number is smaller than every blue
one. -/
theorem all_left {R : Set ℝ} (hR : IsConvex ℝ R) (hB : IsConvex ℝ Rᶜ) {x y : ℝ} (hx : x ∈ R)
    (hy : y ∈ Rᶜ) (hxy : x < y) : ∀ a ∈ R, ∀ b ∈ Rᶜ, a < b := by
  intro a ha b hb
  by_contra! h
  -- `b < a`: then `b < x`, and `x` is between the blue numbers `b` and `y`
  rcases le_or_gt x b with h1 | h1
  · exact hb (between hR hx ha h1 h)
  · exact between hB hb hy h1.le hxy.le hx

/-- The claim `m4`. -/
theorem certificate :
    -- both colours are convex
    (IsConvex ℚ red ∧ IsConvex ℚ redᶜ) ∧
    -- no rational number is a border
    (¬ ∃ c : ℚ, (∀ x ∈ red, x ≤ c) ∧ ∀ x ∈ redᶜ, c ≤ x) ∧
    -- for every rational number a red one is above it or a blue one below
    (∀ r : ℚ, (∃ x ∈ red, r < x) ∨ ∃ x ∈ redᶜ, x < r) ∧
    -- the real line in two convex colours that both occur
    ∀ R : Set ℝ, IsConvex ℝ R → IsConvex ℝ Rᶜ → R.Nonempty → Rᶜ.Nonempty →
      -- one of the two colours is on the left
      ((∀ a ∈ R, ∀ b ∈ Rᶜ, a < b) ∨ ∀ a ∈ R, ∀ b ∈ Rᶜ, b < a) ∧
      -- if it is red, then red has a least upper bound `c`, and for it every number `< c` is red
      -- and every number `> c` is blue
      ((∀ a ∈ R, ∀ b ∈ Rᶜ, a < b) →
        (∃ c, IsLUB R c) ∧ ∀ c, IsLUB R c → (∀ x < c, x ∈ R) ∧ ∀ x > c, x ∈ Rᶜ) := by
  refine ⟨⟨RationalWall.lower_convex, blue_eq ▸ RationalWall.upper_convex⟩, ?_, no_border, ?_⟩
  · rintro ⟨c, h1, h2⟩
    rcases no_border c with ⟨x, hx, h⟩ | ⟨x, hx, h⟩
    · exact not_lt.2 (h1 x hx) h
    · exact not_lt.2 (h2 x hx) h
  intro R hR hB ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨?_, fun h => ⟨⟨_, isLUB_csSup ⟨x, hx⟩ ⟨y, fun a ha => (h a ha y hy).le⟩⟩,
    fun c hc => ⟨fun z hz => ?_, fun z hz hzR => not_lt.2 (hc.1 hzR) hz⟩⟩⟩
  · rcases lt_trichotomy x y with h | h | h
    · exact Or.inl (all_left hR hB hx hy h)
    · exact absurd (h ▸ hx) hy
    · refine Or.inr fun a ha b hb => ?_
      exact all_left hB (by rwa [compl_compl]) hy (by rwa [compl_compl]) h b hb a
        (by rwa [compl_compl])
  · obtain ⟨a, ha, hza, -⟩ := hc.exists_between hz
    by_contra hzB
    exact lt_asymm hza (h a ha z hzB)

end Arche.Developments.SeaAndGarden.Claim4
