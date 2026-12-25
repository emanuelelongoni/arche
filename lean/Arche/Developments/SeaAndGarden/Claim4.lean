import Arche.Lessons.First.G1Between.RationalWall
import Arche.Lessons.First.G1Between.Separation

set_option autoImplicit false

namespace Arche.Developments.SeaAndGarden.Claim4

open Arche.Lessons.First.G1Between
open Arche.Lessons.First.G1Between.Partition (IsConvex seg pt)

/-!
Certificate for the claim `m4` of `dev.geo.between.wall.sea-and-garden`, stated in the section
"A border that is not there". Segments and convex sets are those of the certificate of
`geo.between.partition`. In `ℝⁿ`, which is `Fin n → ℝ`, convex sets are those of Mathlib.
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

/-- A wall between two convex sets of `ℝⁿ`, from the certificate of geo.between.separation. -/
theorem exists_wall {n : ℕ} {A B : Set (Fin n → ℝ)} (cA : Convex ℝ A) (cB : Convex ℝ B)
    (nA : A.Nonempty) (nB : B.Nonempty) (d : A ∩ B = ∅) :
    ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, (∃ P Q, f P ≠ f Q) ∧ (∀ P ∈ A, f P ≤ 0) ∧ ∀ P ∈ B, 0 ≤ f P := by
  have conv : ∀ {C : Set (Fin n → ℝ)}, Convex ℝ C → Separation.IsConvex C :=
    fun hC P hP Q hQ t h0 h1 => by
      convert hC hP hQ (sub_nonneg.2 h1) h0 (sub_add_cancel 1 t) using 1
      simp only [vsub_eq_sub, vadd_eq_add]
      module
  exact (Separation.separation (n := n) ⟨inferInstance, by simp⟩ (conv cA) (conv cB) nA nB d).1

/-- As near as one likes to a zero of `f` there are points with `f < 0`. -/
theorem near_zero {n : ℕ} (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hf : ∃ P Q, f P ≠ f Q) {x : Fin n → ℝ}
    (hx : f x = 0) : x ∈ closure {y | f y < 0} := by
  -- a direction `v` in which `f` becomes smaller
  obtain ⟨v, hv⟩ : ∃ v, f.linear v < 0 := by
    obtain ⟨P, Q, hPQ⟩ := hf
    have h : f.linear (P - Q) = f P - f Q := f.linear_apply_vsub P Q
    rcases lt_or_gt_of_ne hPQ with h' | h'
    · exact ⟨P - Q, by rw [h]; linarith⟩
    · exact ⟨-(P - Q), by rw [map_neg, h]; linarith⟩
  have hl : Filter.Tendsto (fun t : ℝ => t • v + x) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have : Continuous fun t : ℝ => t • v + x := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hl (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
  have e : f (t • v + x) = t * f.linear v + f x := by
    simpa using f.map_vadd x (t • v)
  change f (t • v + x) < 0
  rw [e, hx, add_zero]
  exact mul_neg_of_pos_of_neg ht hv

/-- If red lies in `f ≤ 0` and blue in `f ≥ 0`, the border of red is the hyperplane `f = 0`. -/
theorem border {n : ℕ} {R : Set (Fin n → ℝ)} (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hf : ∃ P Q, f P ≠ f Q)
    (h1 : ∀ P ∈ R, f P ≤ 0) (h2 : ∀ P ∈ Rᶜ, 0 ≤ f P) : frontier R = {P | f P = 0} := by
  have hc : Continuous f := f.continuous_of_finiteDimensional
  rw [frontier_eq_closure_inter_closure]
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    exact le_antisymm (closure_minimal (t := {P | f P ≤ 0}) h1 (isClosed_le hc continuous_const) hx)
      (closure_minimal (t := {P | 0 ≤ f P}) h2 (isClosed_le continuous_const hc) hx')
  · intro hx
    have hx : f x = 0 := hx
    refine ⟨closure_mono (fun y hy => ?_) (near_zero f hf hx), closure_mono (fun y hy => ?_)
      (near_zero (-f) (hf.imp fun P => Exists.imp fun Q h => by simpa using h) (by simpa using hx))⟩
    · by_contra hyR
      exact (h2 y hyR).not_gt hy
    · intro hyR
      have hy : -f y < 0 := hy
      linarith [h1 y hyR]

/-- The claim `m4`. -/
theorem certificate :
    -- both colours are convex
    (IsConvex ℚ red ∧ IsConvex ℚ redᶜ) ∧
    -- no rational number is a border
    (¬ ∃ c : ℚ, (∀ x ∈ red, x ≤ c) ∧ ∀ x ∈ redᶜ, c ≤ x) ∧
    -- for every rational number a red one is above it or a blue one below
    (∀ r : ℚ, (∃ x ∈ red, r < x) ∨ ∃ x ∈ redᶜ, x < r) ∧
    -- the real line in two convex colours that both occur
    (∀ R : Set ℝ, IsConvex ℝ R → IsConvex ℝ Rᶜ → R.Nonempty → Rᶜ.Nonempty →
      -- one of the two colours is on the left
      ((∀ a ∈ R, ∀ b ∈ Rᶜ, a < b) ∨ ∀ a ∈ R, ∀ b ∈ Rᶜ, b < a) ∧
      -- if it is red, then red has a least upper bound `c`, and for it every number `< c` is red
      -- and every number `> c` is blue
      ((∀ a ∈ R, ∀ b ∈ Rᶜ, a < b) →
        (∃ c, IsLUB R c) ∧ ∀ c, IsLUB R c → (∀ x < c, x ∈ R) ∧ ∀ x > c, x ∈ Rᶜ)) ∧
    -- `ℝⁿ` in two convex colours that both occur: the border is a wall, that is, a hyperplane `f = 0`
    -- with red in `f ≤ 0` and blue in `f ≥ 0`
    ∀ (n : ℕ) (R : Set (Fin n → ℝ)), Convex ℝ R → Convex ℝ Rᶜ → R.Nonempty → Rᶜ.Nonempty →
      ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, (∃ P Q, f P ≠ f Q) ∧ (∀ P ∈ R, f P ≤ 0) ∧ (∀ P ∈ Rᶜ, 0 ≤ f P) ∧
        frontier R = {P | f P = 0} := by
  refine ⟨⟨RationalWall.lower_convex, blue_eq ▸ RationalWall.upper_convex⟩, ?_, no_border, ?_,
    fun n R cR cB nR nB => ?_⟩
  rotate_left 2
  · obtain ⟨f, hf, h1, h2⟩ := exists_wall cR cB nR nB (Set.inter_compl_self R)
    exact ⟨f, hf, h1, h2, border f hf h1 h2⟩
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
