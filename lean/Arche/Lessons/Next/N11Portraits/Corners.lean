import Arche.Lessons.Next.N11Portraits.PolygonGroup

/-!
# The corners of a polygon inside its group
-/

namespace Arche.Lessons.Next.N11Portraits.Corners

open Equiv Arche.Lessons.Next.N11Portraits.PolygonGroup

variable {n : ℕ}

/-- The reflection `s_c : x ↦ 2c - x` through the corner `c`. -/
def mirror (c : ZMod n) : Perm (ZMod n) := reflect (2 * c)

/-- Step 1, the formula. The map `g` is `x ↦ εx + b` with `ε² = 1`, its inverse is
`x ↦ ε(x - b)`, and `g s_c g⁻¹ (x) = 2 g(c) - x`. -/
theorem conj_mirror {g : Perm (ZMod n)} (hg : g ∈ polygonGroup n) (c : ZMod n) :
    g * mirror c * g⁻¹ = mirror (g c) := by
  obtain ⟨ε, b, hε, hgx⟩ : ∃ ε b : ZMod n, ε * ε = 1 ∧ ∀ x, g x = ε * x + b := by
    obtain ⟨b, h | h⟩ := hg
    · exact ⟨1, b, by ring, fun x => by rw [h]; ring⟩
    · exact ⟨-1, b, by ring, fun x => by rw [h]; ring⟩
  have hinv : ∀ x, g⁻¹ x = ε * (x - b) := fun x => by
    rw [Perm.inv_eq_iff_eq, hgx]
    linear_combination (b - x) * hε
  refine Equiv.ext fun x => ?_
  rw [Perm.mul_apply, Perm.mul_apply, hinv, hgx, mirror, mirror, reflect_apply, reflect_apply, hgx]
  linear_combination (b - x) * hε

/-- Step 2: for odd `n` the elements of order `2` are the maps `x ↦ b - x`. -/
theorem orderTwo_odd (hn : 3 ≤ n) (ho : Odd n) (g : Perm (ZMod n)) :
    (g ∈ polygonGroup n ∧ orderOf g = 2) ↔ ∃ b, g = reflect b := by
  constructor
  · rintro ⟨hg, h2⟩
    obtain ⟨b, rfl | rfl⟩ := mem_iff.mp hg
    · exfalso
      have h := pow_orderOf_eq_one (turn b)
      rw [h2, pow_two, turn_mul_turn, ← turn_zero] at h
      have hb := eq_zero_of_add_self_odd ho (turn_injective h)
      rw [hb, turn_zero, orderOf_one] at h2
      omega
    · exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨reflect_mem b, orderOf_reflect hn b⟩

/-- Step 2: for odd `n` the equation `2c = b` has exactly one solution. -/
theorem half_odd (ho : Odd n) (b : ZMod n) : ∃! c : ZMod n, 2 * c = b := by
  have hu : IsUnit ((2 : ℕ) : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).mpr ho.coprime_two_left
  obtain ⟨u, hu⟩ := hu
  have hu' : (2 : ZMod n) = u := by rw [hu]; norm_num
  refine ⟨↑u⁻¹ * b, by simp [hu'], fun c hc => ?_⟩
  rw [← hc, hu']; simp

/-- Step 3: `s_c = s_d` exactly if `2(c - d) = 0`, that is, if `c - d` is `0` or `n/2`. -/
theorem mirror_eq_iff (hn : 3 ≤ n) (he : Even n) (c d : ZMod n) :
    mirror c = mirror d ↔ d = c ∨ d = c + (n / 2 : ℕ) := by
  have h1 : mirror c = mirror d ↔ (d - c) + (d - c) = 0 := by
    rw [mirror, mirror, reflect_injective.eq_iff]
    constructor <;> intro h <;> linear_combination -h
  rw [h1, add_self_eq_zero_even hn he, sub_eq_zero, sub_eq_iff_eq_add']

/-- Step 3: a map `x ↦ b - x` with odd `b` fixes no corner if `n` is even. -/
theorem reflect_odd_fixes_none (he : Even n) (k : ℕ) (x : ZMod n) :
    reflect ((2 * k + 1 : ℕ) : ZMod n) x ≠ x := by
  intro h
  obtain ⟨m, rfl⟩ := he
  have h2 : ZMod.castHom (show 2 ∣ m + m from ⟨m, by ring⟩) (ZMod 2)
      ((2 * k + 1 : ℕ) : ZMod (m + m)) = ZMod.castHom (show 2 ∣ m + m from ⟨m, by ring⟩) (ZMod 2)
      (x + x) := by
    congr 1; rw [reflect_apply] at h; linear_combination h
  rw [map_natCast, map_add, CharTwo.add_self_eq_zero, ZMod.natCast_eq_zero_iff] at h2
  omega

/-- There are `n/2` even and `n/2` odd classes. -/
theorem card_classes (he : Even n) (e : ℕ) (h1 : e ≤ 1) :
    (Set.range fun k : Fin (n / 2) => reflect ((2 * k.val + e : ℕ) : ZMod n)).ncard = n / 2 := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofInjective _ ?_), Nat.card_fin]
  intro k l h
  have h := reflect_injective h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  obtain ⟨m, rfl⟩ := he
  have hk := k.isLt
  have hl := l.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact Fin.ext (by omega)

theorem range_mirror (hn : 3 ≤ n) (he : Even n) :
    Set.range (mirror (n := n)) =
      Set.range fun k : Fin (n / 2) => reflect ((2 * k.val + 0 : ℕ) : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  ext g
  constructor
  · rintro ⟨c, rfl⟩
    have hc := ZMod.val_lt c
    by_cases h : c.val < n / 2
    · exact ⟨⟨c.val, h⟩, by simp [mirror]⟩
    · refine ⟨⟨c.val - n / 2, by obtain ⟨m, rfl⟩ := he; omega⟩, ?_⟩
      have h3 := half_add_half he
      change reflect _ = reflect _
      congr 1
      have h4 : ((c.val - n / 2 : ℕ) : ZMod n) = c - (n / 2 : ℕ) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
      push_cast [h4]
      linear_combination -h3
  · rintro ⟨k, rfl⟩
    exact ⟨(k.val : ZMod n), by simp [mirror]⟩

/-- The other reflections, `x ↦ b - x` with odd `b`. -/
def oddFlips (n : ℕ) : Set (Perm (ZMod n)) := {g | ∃ k : ℕ, g = reflect ((2 * k + 1 : ℕ) : ZMod n)}

theorem oddFlips_eq (hn : 3 ≤ n) (he : Even n) :
    oddFlips n = Set.range fun k : Fin (n / 2) => reflect ((2 * k.val + 1 : ℕ) : ZMod n) := by
  ext g
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨⟨k % (n / 2), Nat.mod_lt _ (by omega)⟩, ?_⟩
    change reflect _ = reflect _
    congr 1
    rw [ZMod.natCast_eq_natCast_iff]
    obtain ⟨m, rfl⟩ := he
    have h := (Nat.mod_modEq k ((m + m) / 2)).mul_left' 2
    rw [show 2 * ((m + m) / 2) = m + m by omega] at h
    exact h.add_right 1
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩

/-- Certifies `grp.portrait.corners-inside.proof`. -/
theorem corners_inside (hn : 3 ≤ n) :
    (∀ c : ZMod n, mirror c ∈ polygonGroup n ∧ orderOf (mirror c) = 2 ∧ mirror c c = c) ∧
    -- (a)
    (∀ g ∈ polygonGroup n, ∀ c, g * mirror c * g⁻¹ = mirror (g c)) ∧
    -- (b)
    (Odd n → Set.BijOn mirror Set.univ {g | g ∈ polygonGroup n ∧ orderOf g = 2}) ∧
    -- (c)
    (Even n →
      (∀ c d : ZMod n, mirror c = mirror d ↔ d = c ∨ d = c + (n / 2 : ℕ)) ∧
      (Set.range (mirror (n := n))).ncard = n / 2 ∧
      (oddFlips n).ncard = n / 2 ∧
      (∀ g ∈ oddFlips n, ∀ x, g x ≠ x) ∧
      Disjoint (Set.range (mirror (n := n))) (oddFlips n) ∧
      Set.range (mirror (n := n)) ∪ oddFlips n = Set.range reflect) := by
  have : NeZero n := ⟨by omega⟩
  have fixes : ∀ c : ZMod n, mirror c c = c := fun c => by rw [mirror, reflect_apply]; ring
  refine ⟨fun c => ⟨reflect_mem _, orderOf_reflect hn _, fixes c⟩, fun g hg c => conj_mirror hg c,
    fun ho => ⟨fun c _ => ⟨reflect_mem _, orderOf_reflect hn _⟩, fun c _ d _ h => ?_, fun g hg => ?_⟩,
    fun he => ?_⟩
  · exact (half_odd ho (2 * d)).unique (reflect_injective h) rfl
  · obtain ⟨b, rfl⟩ := (orderTwo_odd hn ho g).mp hg
    obtain ⟨c, hc, -⟩ := half_odd ho b
    exact ⟨c, trivial, congrArg reflect hc⟩
  · have none : ∀ g ∈ oddFlips n, ∀ x, g x ≠ x := by
      rintro _ ⟨k, rfl⟩ x
      exact reflect_odd_fixes_none he k x
    refine ⟨mirror_eq_iff hn he, ?_, ?_, none, ?_, ?_⟩
    · rw [range_mirror hn he]; exact card_classes he 0 (by omega)
    · rw [oddFlips_eq hn he]; exact card_classes he 1 le_rfl
    · rw [Set.disjoint_left]
      rintro _ ⟨c, rfl⟩ h
      exact none _ h c (fixes c)
    · refine Set.Subset.antisymm ?_ ?_
      · rintro _ (⟨c, rfl⟩ | ⟨k, rfl⟩)
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · rintro _ ⟨b, rfl⟩
        obtain ⟨k, hk⟩ := Nat.even_or_odd' b.val
        rw [← ZMod.natCast_zmod_val b]
        rcases hk with hk | hk
        · exact Or.inl ⟨(k : ZMod n), by rw [hk, mirror]; push_cast; rfl⟩
        · exact Or.inr ⟨k, by rw [hk]⟩

end Arche.Lessons.Next.N11Portraits.Corners
