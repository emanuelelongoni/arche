import Arche.Lessons.Next.N11Portraits.PolygonGroup
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# How many polygons share one group
-/

namespace Arche.Lessons.Next.N11Portraits.StarPolygons

open Equiv Arche.Lessons.Next.N11Portraits.PolygonGroup

variable {n : ℕ}

/-- The figure `P_d`: the neighbours of `x` are `x + d` and `x - d`. -/
def polygon (d : ZMod n) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ (y = x + d ∨ y = x - d)
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm.imp (fun h => by rw [h]; ring) fun h => by rw [h]; ring⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (d : ZMod n) : DecidableRel (polygon d).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (y = x + d ∨ y = x - d)))

/-- A round trip: one closed polygon through all corners. The corners are passed in the order
`v 0, v 1, …, v (n-1), v 0`, and the edges join consecutive ones. -/
def RoundTrip (G : SimpleGraph (ZMod n)) : Prop :=
  ∃ v : Perm (ZMod n), ∀ x y, G.Adj (v x) (v y) ↔ (polygon 1).Adj x y

/-- `π` carries neighbours to neighbours. -/
def Keeps (G : SimpleGraph (ZMod n)) (π : Perm (ZMod n)) : Prop :=
  ∀ x y, G.Adj x y → G.Adj (π x) (π y)

theorem unit_ne_neg (hn : 3 ≤ n) {d : ZMod n} (hd : IsUnit d) : d + d ≠ 0 := fun h => by
  obtain ⟨u, rfl⟩ := hd
  apply one_ne_neg_one hn
  have h1 : (↑u⁻¹ : ZMod n) * u = 1 := u.inv_mul
  linear_combination (↑u⁻¹ : ZMod n) * h - 2 * h1

theorem adj_unit (hn : 3 ≤ n) {d : ZMod n} (hd : IsUnit d) (x y : ZMod n) :
    (polygon d).Adj x y ↔ y = x + d ∨ y = x - d := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  have h0 : d = 0 := by
    rcases h with h | h
    · linear_combination -h
    · linear_combination h
  exact unit_ne_neg hn hd (by rw [h0, add_zero])

/-- In a round trip every corner has two neighbours. -/
theorem RoundTrip.two_neighbours (hn : 3 ≤ n) {G : SimpleGraph (ZMod n)} (h : RoundTrip G)
    (x : ZMod n) : {y | G.Adj x y}.ncard = 2 := by
  obtain ⟨v, hv⟩ := h
  have hne : v (v.symm x + 1) ≠ v (v.symm x - 1) := fun h => by
    exact one_ne_neg_one hn (by linear_combination v.injective h)
  rw [← Set.ncard_pair hne]
  congr 1
  ext y
  have := hv (v.symm x) (v.symm y)
  rw [apply_symm_apply, apply_symm_apply, adj_unit hn isUnit_one] at this
  change G.Adj x y ↔ y = _ ∨ y = _
  rw [this, symm_apply_eq, symm_apply_eq]

/-- In a round trip one reaches every corner by walking along edges. -/
theorem RoundTrip.connected (hn : 3 ≤ n) {G : SimpleGraph (ZMod n)} (h : RoundTrip G) :
    G.Connected := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v, hv⟩ := h
  have all : ∀ k : ℕ, G.Reachable (v 0) (v k) := fun k => by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ((hv _ _).mpr ?_))
      exact (adj_unit hn isUnit_one _ _).mpr (Or.inl (by push_cast; rfl))
  have all' : ∀ y, G.Reachable (v 0) y := fun y => by
    simpa using all (v.symm y).val
  exact ⟨fun x y => (all' x).symm.trans (all' y)⟩

/-- Turning by one step, repeated. -/
theorem shift [NeZero n] {G : SimpleGraph (ZMod n)} (h : Keeps G (turn 1)) (c : ZMod n)
    {x y : ZMod n} (hxy : G.Adj x y) : G.Adj (x + c) (y + c) := by
  have all : ∀ k : ℕ, G.Adj (x + k) (y + k) := fun k => by
    induction k with
    | zero => simpa using hxy
    | succ k ih =>
      have := h _ _ ih
      rw [turn_apply, turn_apply, add_assoc, add_assoc] at this
      exact_mod_cast this
  simpa using all c.val

/-- Step 1: one step length. -/
theorem one_step_length (hn : 3 ≤ n) {G : SimpleGraph (ZMod n)}
    (h2 : ∀ x, {y | G.Adj x y}.ncard = 2) (hk : Keeps G (turn 1)) :
    ∃ d : ZMod n, d + d ≠ 0 ∧ ∀ x y, G.Adj x y ↔ y = x + d ∨ y = x - d := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨d, e, hde, hN⟩ := Set.ncard_eq_two.mp (h2 0)
  have hN : ∀ y, G.Adj 0 y ↔ y = d ∨ y = e := fun y => Set.ext_iff.mp hN y
  have neg : ∀ y, G.Adj 0 y → G.Adj 0 (-y) := fun y hy => by
    have := shift hk (-y) hy
    rw [zero_add, add_neg_cancel] at this
    exact this.symm
  have hd := (hN d).mpr (Or.inl rfl)
  have he := (hN e).mpr (Or.inr rfl)
  have hdd : d + d ≠ 0 := fun h => by
    rcases (hN (-e)).mp (neg e he) with h1 | h1
    · exact hde (by linear_combination h + h1)
    · have h3 : e + e = 0 := by linear_combination -h1
      rcases Nat.even_or_odd n with hev | hod
      · have hd' := ((add_self_eq_zero_even hn hev d).mp h).resolve_left hd.ne'
        have he' := ((add_self_eq_zero_even hn hev e).mp h3).resolve_left he.ne'
        exact hde (hd'.trans he'.symm)
      · exact hd.ne' (eq_zero_of_add_self_odd hod h)
  have hed : -d = e := ((hN (-d)).mp (neg d hd)).resolve_left fun h =>
    hdd (by linear_combination -h)
  refine ⟨d, hdd, fun x y => ?_⟩
  have : G.Adj x y ↔ G.Adj 0 (y - x) := by
    constructor
    · intro h
      simpa [sub_eq_add_neg] using shift hk (-x) h
    · intro h
      simpa using shift hk x h
  rw [this, hN, ← hed, sub_eq_iff_eq_add', sub_eq_iff_eq_add', sub_eq_add_neg]

/-- Step 2: if one reaches all corners with steps `±d`, then `d` is a unit. -/
theorem isUnit_of_connected {G : SimpleGraph (ZMod n)} (hc : G.Connected) {d : ZMod n}
    (h : ∀ x y, G.Adj x y ↔ y = x + d ∨ y = x - d) : IsUnit d := by
  have mult : ∀ y, G.Reachable 0 y → ∃ k, y = k * d := fun y hy => by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hy
    induction hy with
    | refl => exact ⟨0, by ring⟩
    | tail _ hyz ih =>
      obtain ⟨k, rfl⟩ := ih
      rcases (h _ _).mp hyz with rfl | rfl
      · exact ⟨k + 1, by ring⟩
      · exact ⟨k - 1, by ring⟩
  obtain ⟨k, hk⟩ := mult 1 (hc.preconnected 0 1)
  exact IsUnit.of_mul_eq_one k (by rw [mul_comm, ← hk])

/-- Multiplication by a unit carries `P_1` to `P_d`. -/
theorem adj_mul (hn : 3 ≤ n) (u : (ZMod n)ˣ) (x y : ZMod n) :
    (polygon (u : ZMod n)).Adj (u * x) (u * y) ↔ (polygon 1).Adj x y := by
  rw [adj_unit hn u.isUnit, adj_unit hn isUnit_one]
  have e1 : (u : ZMod n) * x + u = u * (x + 1) := by ring
  have e2 : (u : ZMod n) * x - u = u * (x - 1) := by ring
  rw [e1, e2, u.mul_right_inj, u.mul_right_inj]

/-- Step 2: the walk `0, d, 2d, …` passes through every corner once and returns. -/
theorem roundTrip_polygon (hn : 3 ≤ n) {d : ZMod n} (hd : IsUnit d) : RoundTrip (polygon d) := by
  obtain ⟨u, rfl⟩ := hd
  exact ⟨u.mulLeft, fun x y => adj_mul hn u x y⟩

/-- Step 3, the easy half: `±(x + d) + b` and `±x + b` differ by `±d`. -/
theorem keeps_of_mem {d : ZMod n} {π : Perm (ZMod n)} (h : π ∈ polygonGroup n) :
    Keeps (polygon d) π := by
  rintro x y ⟨hne, hxy⟩
  refine ⟨π.injective.ne hne, ?_⟩
  obtain ⟨b, h | h⟩ := h
  · rw [h, h]
    rcases hxy with rfl | rfl
    · left; ring
    · right; ring
  · rw [h, h]
    rcases hxy with rfl | rfl
    · right; ring
    · left; ring

/-- Step 2: the round trips that the turn carries to themselves are the `P_d` with a unit `d`. -/
theorem classification (hn : 3 ≤ n) (G : SimpleGraph (ZMod n)) :
    RoundTrip G ∧ Keeps G (turn 1) ↔ ∃ d, IsUnit d ∧ G = polygon d := by
  constructor
  · rintro ⟨hr, hk⟩
    obtain ⟨d, -, h⟩ := one_step_length hn (hr.two_neighbours hn) hk
    have hd := isUnit_of_connected (hr.connected hn) h
    refine ⟨d, hd, ?_⟩
    ext x y
    rw [h, adj_unit hn hd]
  · rintro ⟨d, hd, rfl⟩
    exact ⟨roundTrip_polygon hn hd, keeps_of_mem (turn_mem 1)⟩

/-- `P_d = P_{-d}`. -/
theorem polygon_neg (d : ZMod n) : polygon (-d) = polygon d := by
  ext x y
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [sub_neg_eq_add, ← sub_eq_add_neg, or_comm]

/-- Step 2: `P_d = P_{d'}` exactly if `d' = ±d`. -/
theorem polygon_eq_iff (hn : 3 ≤ n) {d d' : ZMod n} (hd : IsUnit d) (hd' : IsUnit d') :
    polygon d' = polygon d ↔ d' = d ∨ d' = -d := by
  constructor
  · intro h
    have h1 : (polygon d').Adj 0 d' := (adj_unit hn hd' _ _).mpr (Or.inl (zero_add _).symm)
    rw [h, adj_unit hn hd, zero_add, zero_sub] at h1
    exact h1
  · rintro (rfl | rfl)
    · rfl
    · exact polygon_neg d

/-- Step 2: the units give each round trip twice. -/
theorem count (hn : 3 ≤ n) :
    n.totient = 2 * {G : SimpleGraph (ZMod n) | RoundTrip G ∧ Keeps G (turn 1)}.ncard := by
  have : NeZero n := ⟨by omega⟩
  have h := card_eq_two_mul (fun u : (ZMod n)ˣ => polygon (u : ZMod n)) fun u => by
    have hne : u ≠ -u := fun h => by
      have h := congrArg Units.val h
      rw [Units.val_neg] at h
      exact unit_ne_neg hn u.isUnit (by linear_combination h)
    rw [← Set.ncard_pair hne]
    congr 1
    ext u'
    change polygon (u' : ZMod n) = polygon (u : ZMod n) ↔ u' = u ∨ u' = -u
    rw [polygon_eq_iff hn u.isUnit u'.isUnit, Units.ext_iff, Units.ext_iff, Units.val_neg]
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at h
  rw [h]
  congr 2
  ext G
  refine Iff.trans ?_ (classification hn G).symm
  exact ⟨fun ⟨u, hu⟩ => ⟨u, u.isUnit, hu.symm⟩, fun ⟨_, ⟨u, hu⟩, hG⟩ => ⟨u, by rw [hG, ← hu]⟩⟩

/-- Step 3: the permutations that carry neighbours in `P_d` to neighbours are the maps
`x ↦ ±x + b`. -/
theorem keeps_iff (hn : 3 ≤ n) {d : ZMod n} (hd : IsUnit d) (π : Perm (ZMod n)) :
    Keeps (polygon d) π ↔ π ∈ polygonGroup n := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun h => ?_, keeps_of_mem⟩
  have next : ∀ x, π (x + d) = π x + d ∨ π (x + d) = π x - d := fun x =>
    (adj_unit hn hd _ _).mp (h _ _ ((adj_unit hn hd _ _).mpr (Or.inl rfl)))
  obtain ⟨ε, hε, h1⟩ : ∃ ε : ZMod n, (ε = 1 ∨ ε = -1) ∧ π (0 + d) = π 0 + ε * d := by
    rcases next 0 with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  -- the corner `π((k+2)d)` is a neighbour of `π((k+1)d)` and different from `π(kd)`
  have all : ∀ k : ℕ, π (k * d) = π 0 + ε * (k * d) ∧
      π (k * d + d) = π 0 + ε * (k * d + d) := fun k => by
    induction k with
    | zero => refine ⟨by simp, ?_⟩; simpa using h1
    | succ k ih =>
      obtain ⟨i1, i2⟩ := ih
      have e : ((k + 1 : ℕ) : ZMod n) * d = k * d + d := by push_cast; ring
      rw [e]
      refine ⟨i2, ?_⟩
      have hne : π (k * d + d + d) ≠ π (k * d) := fun h =>
        unit_ne_neg hn hd (by linear_combination π.injective h)
      rw [i1] at hne
      have h3 := next (k * d + d)
      rw [i2] at h3
      rcases hε with rfl | rfl <;> rcases h3 with h3 | h3
      · rw [h3]; ring
      · exact absurd (by rw [h3]; ring) hne
      · exact absurd (by rw [h3]; ring) hne
      · rw [h3]; ring
  obtain ⟨u, rfl⟩ := hd
  have form : ∀ x, π x = π 0 + ε * x := fun x => by
    have := (all (x * ↑u⁻¹).val).1
    rwa [ZMod.natCast_zmod_val, mul_assoc, u.inv_mul, mul_one] at this
  rcases hε with rfl | rfl
  · exact ⟨π 0, Or.inl fun x => by rw [form]; ring⟩
  · exact ⟨π 0, Or.inr fun x => by rw [form]; ring⟩

/-- Step 3: multiplication by `d` carries `x ↦ x + b` to `x ↦ x + db`. -/
theorem mul_conj_turn (u : (ZMod n)ˣ) (b : ZMod n) :
    MulAut.conj (u.mulLeft : Perm (ZMod n)) (turn b) = turn ((u : ZMod n) * b) := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  refine Equiv.ext fun x => ?_
  simp only [Perm.mul_apply, turn_apply, Units.mulLeft_apply]; ring

/-- Step 3: multiplication by `d` carries `x ↦ -x + b` to `x ↦ -x + db`. -/
theorem mul_conj_reflect (u : (ZMod n)ˣ) (b : ZMod n) :
    MulAut.conj (u.mulLeft : Perm (ZMod n)) (reflect b) = reflect ((u : ZMod n) * b) := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  refine Equiv.ext fun x => ?_
  simp only [Perm.mul_apply, reflect_apply, Units.mulLeft_apply]; ring

theorem mul_carries_group (u : (ZMod n)ˣ) :
    (polygonGroup n).map (MulAut.conj (u.mulLeft : Perm (ZMod n))).toMonoidHom =
      polygonGroup n := by
  ext g
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨b, rfl | rfl⟩ := mem_iff.mp hg
    · exact (mul_conj_turn u b).symm ▸ turn_mem _
    · exact (mul_conj_reflect u b).symm ▸ reflect_mem _
  · intro hg
    obtain ⟨b, rfl | rfl⟩ := mem_iff.mp hg
    · exact ⟨turn (↑u⁻¹ * b), turn_mem _, (mul_conj_turn u _).trans (by rw [u.mul_inv_cancel_left])⟩
    · exact ⟨reflect (↑u⁻¹ * b), reflect_mem _,
        (mul_conj_reflect u _).trans (by rw [u.mul_inv_cancel_left])⟩

/-- Step 4: if `p^k` divides `n`, then `p^(k-1) (p-1)` divides `φ(n)`. -/
theorem prime_power_bound {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (h : p ^ k ∣ n) :
    p ^ (k - 1) * (p - 1) ∣ n.totient := by
  rw [← Nat.totient_prime_pow hp hk]
  exact Nat.totient_dvd_of_dvd h

/-- Step 4: `φ(n) = 2` exactly if `n` is `3`, `4` or `6`. -/
theorem totient_eq_two (hn : 3 ≤ n) : n.totient = 2 ↔ n = 3 ∨ n = 4 ∨ n = 6 := by
  constructor
  · intro h
    have h12 : n ∣ 12 := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hpk
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have hb := prime_power_bound hp hk hpk
      rw [h] at hb
      have hp3 : p ≤ 3 := by
        have := Nat.le_of_dvd two_pos ((Nat.dvd_mul_left _ _).trans hb)
        omega
      have := hp.two_le
      have hle : p ^ (k - 1) ∣ 2 := (Nat.dvd_mul_right _ _).trans hb
      interval_cases p
      · have : k ≤ 2 := by
          by_contra hc
          exact absurd ((pow_dvd_pow 2 (show 2 ≤ k - 1 by omega)).trans hle) (by norm_num)
        exact (pow_dvd_pow 2 this).trans (by norm_num)
      · have : k ≤ 1 := by
          by_contra hc
          exact absurd ((pow_dvd_pow 3 (show 1 ≤ k - 1 by omega)).trans hle) (by norm_num)
        exact (pow_dvd_pow 3 this).trans (by norm_num)
    have key : ∀ m ∈ Nat.divisors 12, 3 ≤ m → m.totient = 2 → m = 3 ∨ m = 4 ∨ m = 6 := by
      decide +kernel
    exact key n (Nat.mem_divisors.mpr ⟨h12, by norm_num⟩) hn h
  · rintro (rfl | rfl | rfl) <;> decide +kernel

/-- Certifies `grp.portrait.star-polygons.proof`. -/
theorem star_polygons (hn : 3 ≤ n) :
    -- (a)
    (∀ G : SimpleGraph (ZMod n), RoundTrip G ∧ Keeps G (turn 1) ↔ ∃ d, IsUnit d ∧ G = polygon d) ∧
    2 * {G : SimpleGraph (ZMod n) | RoundTrip G ∧ Keeps G (turn 1)}.ncard = n.totient ∧
    -- (b)
    (∀ G : SimpleGraph (ZMod n), RoundTrip G → Keeps G (turn 1) →
      {π | Keeps G π} = (polygonGroup n : Set (Perm (ZMod n)))) ∧
    -- (c)
    (∀ u : (ZMod n)ˣ,
      (∀ x y, (polygon (u : ZMod n)).Adj (u * x) (u * y) ↔ (polygon 1).Adj x y) ∧
      (polygonGroup n).map (MulAut.conj (u.mulLeft : Perm (ZMod n))).toMonoidHom =
        polygonGroup n) ∧
    -- (d)
    ({G : SimpleGraph (ZMod n) | RoundTrip G ∧ Keeps G (turn 1)}.ncard = 1 ↔
      n = 3 ∨ n = 4 ∨ n = 6) := by
  refine ⟨classification hn, (count hn).symm, fun G hr hk => ?_,
    fun u => ⟨adj_mul hn u, mul_carries_group u⟩, ?_⟩
  · obtain ⟨d, hd, rfl⟩ := (classification hn G).mp ⟨hr, hk⟩
    exact Set.ext (keeps_iff hn hd)
  · rw [← totient_eq_two hn, count hn]
    omega

end Arche.Lessons.Next.N11Portraits.StarPolygons
