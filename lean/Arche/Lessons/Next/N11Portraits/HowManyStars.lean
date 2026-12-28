import Arche.Lessons.Next.N11Portraits.StarPolygons

/-!
# Drawing stars
-/

namespace Arche.Lessons.Next.N11Portraits.HowManyStars

open Equiv Arche.Lessons.Next.N11Portraits.PolygonGroup
open Arche.Lessons.Next.N11Portraits.StarPolygons

variable {n : ℕ}

/-- The figures of the problem: closed polygons through all points that the turn by one step
does not change. -/
def figures (n : ℕ) : Set (SimpleGraph (ZMod n)) := {G | RoundTrip G ∧ Keeps G (turn 1)}

/-! ## Part (a) -/

theorem mem_figures (hn : 3 ≤ n) (G : SimpleGraph (ZMod n)) :
    G ∈ figures n ↔ ∃ d e : ZMod n, d * e = 1 ∧ G = polygon d := by
  refine (classification hn G).trans ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, rfl⟩, h⟩; exact ⟨u, ↑u⁻¹, u.mul_inv, h⟩
  · rintro ⟨d, e, hd, h⟩; exact ⟨d, IsUnit.of_mul_eq_one e hd, h⟩

theorem seven : figures 7 = {polygon 1, polygon 2, polygon 3} ∧ (figures 7).ncard = 3 := by
  constructor
  · ext G
    rw [mem_figures (by norm_num)]
    constructor
    · rintro ⟨d, e, hd, rfl⟩
      have key : ∀ d e : ZMod 7, d * e = 1 →
          d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 3 ∨ d = -3 := by decide
      rcases key d e hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [polygon_neg]
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, 1, by decide, rfl⟩
      · exact ⟨2, 4, by decide, rfl⟩
      · exact ⟨3, 5, by decide, rfl⟩
  · have h := count (n := 7) (by norm_num)
    have : Nat.totient 7 = 6 := by decide +kernel
    change _ = 2 * (figures 7).ncard at h
    omega

theorem nine : figures 9 = {polygon 1, polygon 2, polygon 4} ∧ (figures 9).ncard = 3 := by
  constructor
  · ext G
    rw [mem_figures (by norm_num)]
    constructor
    · rintro ⟨d, e, hd, rfl⟩
      have key : ∀ d e : ZMod 9, d * e = 1 →
          d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 4 ∨ d = -4 := by decide
      rcases key d e hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [polygon_neg]
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, 1, by decide, rfl⟩
      · exact ⟨2, 5, by decide, rfl⟩
      · exact ⟨4, 7, by decide, rfl⟩
  · have h := count (n := 9) (by norm_num)
    have : Nat.totient 9 = 6 := by decide +kernel
    change _ = 2 * (figures 9).ncard at h
    omega

theorem twelve : figures 12 = {polygon 1, polygon 5} ∧ (figures 12).ncard = 2 := by
  constructor
  · ext G
    rw [mem_figures (by norm_num)]
    constructor
    · rintro ⟨d, e, hd, rfl⟩
      have key : ∀ d e : ZMod 12, d * e = 1 → d = 1 ∨ d = -1 ∨ d = 5 ∨ d = -5 := by
        decide +kernel
      rcases key d e hd with rfl | rfl | rfl | rfl <;> simp [polygon_neg]
    · rintro (rfl | rfl)
      · exact ⟨1, 1, by decide, rfl⟩
      · exact ⟨5, 5, by decide, rfl⟩
  · have h := count (n := 12) (by norm_num)
    have : Nat.totient 12 = 4 := by decide +kernel
    change _ = 2 * (figures 12).ncard at h
    omega

/-! ## Part (b) -/

/-- `φ(n) = 4` exactly if `n` is `5`, `8`, `10` or `12`. -/
theorem totient_eq_four (n : ℕ) : n.totient = 4 ↔ n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by
  constructor
  · intro h
    have h120 : n ∣ 120 := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hpk
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have hb := prime_power_bound hp hk hpk
      rw [h] at hb
      have hp1 : p - 1 ∣ 4 := (Nat.dvd_mul_left _ _).trans hb
      have hp5 : p ≤ 5 := by
        have := Nat.le_of_dvd (by norm_num) hp1
        omega
      have := hp.two_le
      have hle : p ^ (k - 1) ∣ 4 := (Nat.dvd_mul_right _ _).trans hb
      interval_cases p
      · have : k ≤ 3 := by
          by_contra hc
          exact absurd ((pow_dvd_pow 2 (show 3 ≤ k - 1 by omega)).trans hle) (by norm_num)
        exact (pow_dvd_pow 2 this).trans (by norm_num)
      · have : k ≤ 1 := by
          by_contra hc
          exact absurd ((pow_dvd_pow 3 (show 1 ≤ k - 1 by omega)).trans hle) (by norm_num)
        exact (pow_dvd_pow 3 this).trans (by norm_num)
      · exact absurd hp1 (by norm_num)
      · have : k ≤ 1 := by
          by_contra hc
          exact absurd ((pow_dvd_pow 5 (show 1 ≤ k - 1 by omega)).trans hle) (by norm_num)
        exact (pow_dvd_pow 5 this).trans (by norm_num)
    have key : ∀ m ∈ Nat.divisors 120, m.totient = 4 → m = 5 ∨ m = 8 ∨ m = 10 ∨ m = 12 := by
      decide +kernel
    exact key n (Nat.mem_divisors.mpr ⟨h120, by norm_num⟩) h
  · rintro (rfl | rfl | rfl | rfl) <;> decide +kernel

theorem two_figures_iff (hn : 3 ≤ n) :
    (figures n).ncard = 2 ↔ n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by
  have h := count hn
  change _ = 2 * (figures n).ncard at h
  rw [← totient_eq_four, h]
  omega

/-! ## Part (c) -/

/-- The star with six points, drawn as two triangles: the step length is `2`. -/
def twoTriangles : SimpleGraph (ZMod 6) := polygon 2

theorem adj_iff (x y : ZMod 6) :
    twoTriangles.Adj x y ↔ x ≠ y ∧ x.val % 2 = y.val % 2 := by
  revert x y
  change ∀ x y : ZMod 6, (polygon 2).Adj x y ↔ _
  decide

/-- With step length `2` one returns after three points, and some points are never reached. -/
theorem not_one_line :
    (0 + 2 + 2 + 2 : ZMod 6) = 0 ∧ ¬ twoTriangles.Reachable 0 1 ∧ ¬ RoundTrip twoTriangles := by
  have h : ¬ twoTriangles.Reachable 0 1 := fun h => by
    have all : ∀ y, twoTriangles.Reachable 0 y → y.val % 2 = 0 := fun y hy => by
      rw [SimpleGraph.reachable_iff_reflTransGen] at hy
      induction hy with
      | refl => rfl
      | tail _ hyz ih => rw [← ((adj_iff _ _).mp hyz).2, ih]
    exact absurd (all 1 h) (by decide)
  exact ⟨by decide, h, fun hr => h ((hr.connected (by norm_num)).preconnected 0 1)⟩

theorem Keeps.pow {G : SimpleGraph (ZMod n)} {π : Perm (ZMod n)} (h : Keeps G π) (k : ℕ) :
    Keeps G (π ^ k) := by
  induction k with
  | zero => exact fun x y h => h
  | succ k ih => rw [pow_succ']; exact fun x y hxy => h _ _ (ih x y hxy)

/-- The permutations of the six points that preserve the edges of the two triangles. -/
def triangleGroup : Subgroup (Perm (ZMod 6)) where
  carrier := {π | Keeps twoTriangles π}
  one_mem' := fun _ _ h => h
  mul_mem' := fun ha hb x y h => ha _ _ (hb x y h)
  inv_mem' := fun {π} h => by
    have : π⁻¹ = π ^ (orderOf π - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos π),
        pow_orderOf_eq_one]
    change Keeps _ _
    rw [this]
    exact Keeps.pow h _

/-- The six points as two triangles with three corners each. -/
def points : Bool × ZMod 3 ≃ ZMod 6 where
  toFun p := ((2 * p.2.val + if p.1 then 1 else 0 : ℕ) : ZMod 6)
  invFun z := (z.val % 2 == 1, ((z.val / 2 : ℕ) : ZMod 3))
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem adj_points (p q : Bool × ZMod 3) :
    twoTriangles.Adj (points p) (points q) ↔ p ≠ q ∧ p.1 = q.1 := by
  rw [adj_iff]; revert p q; decide

/-- Keep or exchange the two triangles, and permute the corners of each at will. -/
def build (t : Bool × Perm (ZMod 3) × Perm (ZMod 3)) : Perm (Bool × ZMod 3) where
  toFun p := (xor p.1 t.1, (bif p.1 then t.2.2 else t.2.1) p.2)
  invFun q := (xor q.1 t.1, (bif xor q.1 t.1 then t.2.2 else t.2.1).symm q.2)
  left_inv := by rintro ⟨i, x⟩; simp
  right_inv := by rintro ⟨i, x⟩; simp

theorem build_injective : Function.Injective build := by
  rintro ⟨e, p, q⟩ ⟨e', p', q'⟩ h
  have h0 := fun x => Equiv.congr_fun h (false, x)
  have h1 := fun x => Equiv.congr_fun h (true, x)
  simp only [build, Equiv.coe_fn_mk, Prod.mk.injEq, Bool.cond_false, Bool.cond_true] at h0 h1
  have he : e = e' := by simpa using (h0 0).1
  rw [he, show p = p' from Equiv.ext fun x => (h0 x).2, show q = q' from Equiv.ext fun x => (h1 x).2]

/-- A permutation that carries each triangle to a triangle has the form above. -/
theorem exists_build (σ : Perm (Bool × ZMod 3)) (h : ∀ i x y, (σ (i, x)).1 = (σ (i, y)).1) :
    ∃ t, build t = σ := by
  have hinj : ∀ i, Function.Injective fun x => (σ (i, x)).2 := fun i x y hxy =>
    congrArg Prod.snd (σ.injective (Prod.ext (h i x y) hxy))
  let part : Bool → Perm (ZMod 3) := fun i =>
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hinj i))
  have hpart : ∀ i x, part i x = (σ (i, x)).2 := fun _ _ => rfl
  -- the two triangles do not go to the same triangle
  have hne : (σ (true, 0)).1 ≠ (σ (false, 0)).1 := fun he => by
    obtain ⟨⟨i, x⟩, hx⟩ := σ.surjective (!(σ (false, 0)).1, 0)
    have h1 := congrArg Prod.fst hx
    have h2 : (σ (i, x)).1 = (σ (false, 0)).1 := by
      cases i
      · exact h _ _ _
      · exact (h _ _ 0).trans he
    rw [h2] at h1
    simp at h1
  refine ⟨((σ (false, 0)).1, part false, part true), Equiv.ext ?_⟩
  rintro ⟨i, x⟩
  refine Prod.ext ?_ ?_
  · rw [h i x 0]
    cases i
    · simp [build]
    · rw [Bool.eq_not.mpr hne]
      simp [build]
  · cases i <;> rfl

/-- The permutations that preserve the edges, described by the three choices. -/
noncomputable def choices : Bool × Perm (ZMod 3) × Perm (ZMod 3) ≃ triangleGroup := by
  refine Equiv.ofBijective (fun t => ⟨points.permCongr (build t), ?_⟩) ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨p, rfl⟩ := points.surjective x
    obtain ⟨q, rfl⟩ := points.surjective y
    rw [adj_points] at h
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, symm_apply_apply, symm_apply_apply,
      adj_points]
    exact ⟨(build t).injective.ne h.1, congrArg (xor · t.1) h.2⟩
  · intro t t' h
    exact build_injective (points.permCongr.injective (congrArg Subtype.val h))
  · rintro ⟨π, hπ⟩
    obtain ⟨σ, rfl⟩ := points.permCongr.surjective π
    obtain ⟨t, rfl⟩ := exists_build σ fun i x y => by
      by_cases hxy : x = y
      · rw [hxy]
      have := hπ _ _ ((adj_points (i, x) (i, y)).mpr ⟨fun h => hxy (congrArg Prod.snd h), rfl⟩)
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply, symm_apply_apply, symm_apply_apply,
        adj_points] at this
      exact this.2
    exact ⟨t, rfl⟩

/-- `2 · 6 · 6 = 72`. -/
theorem card_triangleGroup : Nat.card triangleGroup = 72 := by
  rw [← Nat.card_congr choices, Nat.card_prod, Nat.card_prod, Nat.card_perm, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_bool]
  rfl

/-- The group contains the `12` elements of `D_6` and is larger: exchanging the corners `0` and `2`
of one triangle is allowed and does not lie in `D_6`. -/
theorem larger :
    polygonGroup 6 < triangleGroup ∧ Nat.card (polygonGroup 6) = 12 ∧
      swap (0 : ZMod 6) 2 ∈ triangleGroup ∧ swap (0 : ZMod 6) 2 ∉ polygonGroup 6 := by
  have h1 : swap (0 : ZMod 6) 2 ∈ triangleGroup := by
    change ∀ x y, (polygon 2).Adj x y → (polygon 2).Adj _ _
    decide
  have h2 : swap (0 : ZMod 6) 2 ∉ polygonGroup 6 := by
    change ¬ ∃ b, (∀ x, _) ∨ ∀ x, _
    decide
  refine ⟨lt_of_le_of_ne (fun π h => keeps_of_mem h) fun h => h2 (h ▸ h1), ?_, h1, h2⟩
  rw [card_polygonGroup (by norm_num)]

/-- Certifies `x.grp.portrait.how-many-stars.solution`. -/
theorem how_many_stars :
    -- (a)
    ((figures 7 = {polygon 1, polygon 2, polygon 3} ∧ (figures 7).ncard = 3) ∧
      (figures 9 = {polygon 1, polygon 2, polygon 4} ∧ (figures 9).ncard = 3) ∧
      (figures 12 = {polygon 1, polygon 5} ∧ (figures 12).ncard = 2)) ∧
    -- (b)
    (∀ n, 3 ≤ n → ((figures n).ncard = 2 ↔ n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12)) ∧
    -- (c)
    ¬ RoundTrip twoTriangles ∧
    Nat.card triangleGroup = 72 ∧
    (∀ π, π ∈ triangleGroup ↔ ∃ t, π = points.permCongr (build t)) ∧
    polygonGroup 6 < triangleGroup :=
  ⟨⟨seven, nine, twelve⟩, fun _ hn => two_figures_iff hn, not_one_line.2.2, card_triangleGroup,
    fun π => ⟨fun h => (choices.surjective ⟨π, h⟩).imp fun _ ht => (congrArg Subtype.val ht).symm,
      fun ⟨t, ht⟩ => ht ▸ (choices t).2⟩, larger.1⟩

end Arche.Lessons.Next.N11Portraits.HowManyStars
