import Arche.Drills.Items.PiecesOfActions
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow

/-! Certificates for the fixed drills of `dev.grp.actions.fixed-point-congruence.modulo-p`.
`fixedPoints G X` is the set of the points that the whole group leaves in their places. -/

set_option autoImplicit false

open MulAction

namespace Arche.Drills.Items.ModuloP

open PiecesOfActions (Built IsFour Conj built_card built_stab index_of_card four_exists card_points
  card_orb mem_orb orb)

/-- The number of points that the whole group leaves in their places. -/
noncomputable def stay (G X : Type*) [Group G] [MulAction G X] : ℕ := Nat.card (fixedPoints G X)

/-- A point moves if some element does not leave it in its place. -/
def Moves (G : Type*) {X : Type*} [Group G] [MulAction G X] (x : X) : Prop := ∃ g : G, g • x ≠ x

/-! ### An action with given numbers -/

/-- The points of `a` copies of `G/H`, and `b` single points. -/
inductive Mix {G : Type*} [Group G] (H : Subgroup G) (a b : ℕ)
  | coset (i : Fin a) (q : G ⧸ H)
  | single (j : Fin b)

section Mix

variable {G : Type*} [Group G] (H : Subgroup G) (a b : ℕ)

/-- `G` multiplies the cosets on the left and leaves the single points in their places. -/
instance : MulAction G (Mix H a b) where
  smul g
    | .coset i q => .coset i (g • q)
    | .single j => .single j
  one_smul := by
    rintro (⟨i, q⟩ | j)
    · exact congrArg (Mix.coset i) (one_smul G q)
    · rfl
  mul_smul := by
    rintro g h (⟨i, q⟩ | j)
    · exact congrArg (Mix.coset i) (mul_smul g h q)
    · rfl

theorem mix_coset (g : G) (i : Fin a) (q : G ⧸ H) :
    g • (.coset i q : Mix H a b) = .coset i (g • q) := rfl

/-- The points, as a sum of two sets. -/
def mixEquiv : Mix H a b ≃ (Fin a × G ⧸ H) ⊕ Fin b where
  toFun
    | .coset i q => .inl (i, q)
    | .single j => .inr j
  invFun
    | .inl (i, q) => .coset i q
    | .inr j => .single j
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

theorem mix_card [Finite G] : Nat.card (Mix H a b) = a * H.index + b := by
  rw [Nat.card_congr (mixEquiv H a b), Nat.card_sum, Nat.card_prod]
  simp [Subgroup.index]

theorem mix_index (i : Fin a) (q : G ⧸ H) :
    (stabilizer G (.coset i q : Mix H a b)).index = H.index := by
  have : stabilizer G (.coset i q : Mix H a b) = stabilizer G q := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, mix_coset]
    exact ⟨fun h => (Mix.coset.inj h).2, fun h => by rw [h]⟩
  rw [this, index_stabilizer, orbit_eq_univ, Set.ncard_univ]; rfl

theorem mix_moves (hH : H.index ≠ 1) (x : Mix H a b) :
    Moves G x ↔ ∃ (i : Fin a) (q : G ⧸ H), x = .coset i q := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨i, q⟩ | j := x
    exacts [⟨i, q, rfl⟩, absurd rfl hg]
  · rintro ⟨i, q, rfl⟩
    by_contra h
    simp only [Moves, not_exists, not_not] at h
    apply hH
    rw [← mix_index H a b i q, Subgroup.index_eq_one, eq_top_iff]
    exact fun g _ => h g

theorem mix_stay (hH : H.index ≠ 1) : stay G (Mix H a b) = b := by
  have inj : Function.Injective (Mix.single : Fin b → Mix H a b) := fun _ _ => Mix.single.inj
  have : fixedPoints G (Mix H a b) = Set.range (Mix.single : Fin b → Mix H a b) := by
    ext x
    have h := mix_moves H a b hH x
    constructor
    · intro hx
      obtain ⟨i, q⟩ | j := x
      · obtain ⟨g, hg⟩ := h.2 ⟨i, q, rfl⟩
        exact absurd (hx g) hg
      · exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩ g
      rfl
  rw [stay, this, Nat.card_range_of_injective inj, Nat.card_fin]

theorem mix_moving (hH : H.index ≠ 1) :
    Nat.card {x : Mix H a b // Moves G x} = a * H.index := by
  have inj : Function.Injective (fun q : Fin a × G ⧸ H => (.coset q.1 q.2 : Mix H a b)) :=
    fun _ _ h => Prod.ext (Mix.coset.inj h).1 (Mix.coset.inj h).2
  have : {x : Mix H a b | Moves G x} =
      Set.range (fun q : Fin a × G ⧸ H => (.coset q.1 q.2 : Mix H a b)) := by
    ext x
    exact (mix_moves H a b hH x).trans
      ⟨fun ⟨i, q, h⟩ => ⟨(i, q), h.symm⟩, fun ⟨⟨i, q⟩, h⟩ => ⟨i, q, h.symm⟩⟩
  change Nat.card ({x : Mix H a b | Moves G x} : Set _) = _
  rw [this, Nat.card_range_of_injective inj, Nat.card_prod]
  simp [Subgroup.index]

end Mix

/-! ### What the prime allows -/

/-- If a group of order `p ^ e` acts on a finite set, the number of points and the number of points that
stay leave the same remainder modulo `p`. -/
theorem congruence {p e : ℕ} (hp : p.Prime) (G X : Type*) [Group G] [MulAction G X] [Finite X]
    (hG : Nat.card G = p ^ e) : Nat.card X ≡ stay G X [MOD p] :=
  have : Fact p.Prime := ⟨hp⟩
  (IsPGroup.of_card hG).card_modEq_card_fixedPoints X

/-- A group of order `p ^ (e + 1)` has a subgroup of index `p`. -/
theorem exists_index {p e : ℕ} (hp : p.Prime) (G : Type*) [Group G]
    (hG : Nat.card G = p ^ (e + 1)) : ∃ H : Subgroup G, H.index = p := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : p ^ (e + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ h0)
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := e)
    (hG ▸ pow_dvd_pow p e.le_succ)
  exact ⟨H, index_of_card hG H hH (pow_succ' p e).symm h0⟩

/-- Every group of order `p ^ (e + 1)` acts on `a * p + b` points so that exactly `b` of them stay. -/
theorem attained.{u} {p e : ℕ} (hp : p.Prime) (G : Type u) [Group G]
    (hG : Nat.card G = p ^ (e + 1)) (a b : ℕ) :
    ∃ (X : Type u) (_ : MulAction G X), Nat.card X = a * p + b ∧ stay G X = b := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
  obtain ⟨H, hH⟩ := exists_index hp G hG
  exact ⟨Mix H a b, inferInstance, by rw [mix_card, hH], mix_stay H a b (hH ▸ hp.ne_one)⟩

/-- `k` is the least number of points that stay when a group with `N` elements acts on `m` points: for
every such group and every such action at least `k` points stay, and every such group has an action on
`m` points in which exactly `k` stay. -/
def Fewest.{u, v} (N m k : ℕ) : Prop :=
  ∀ (G : Type u) [Group G], Nat.card G = N →
    (∀ (X : Type v) [MulAction G X], Nat.card X = m → k ≤ stay G X) ∧
    ∃ (X : Type u) (_ : MulAction G X), Nat.card X = m ∧ stay G X = k

/-- The same, when it is known that some point stays. -/
def FewestIfOne.{u, v} (N m k : ℕ) : Prop :=
  ∀ (G : Type u) [Group G], Nat.card G = N →
    (∀ (X : Type v) [MulAction G X], Nat.card X = m → (∃ x : X, ∀ g : G, g • x = x) →
      k ≤ stay G X) ∧
    ∃ (X : Type u) (_ : MulAction G X), Nat.card X = m ∧ (∃ x : X, ∀ g : G, g • x = x) ∧ stay G X = k

/-- The least number is the remainder of the size of the set modulo `p`. -/
theorem fewest.{u, v} {p : ℕ} (hp : p.Prime) (e : ℕ) {m : ℕ} (hm : m ≠ 0) :
    Fewest.{u, v} (p ^ (e + 1)) m (m % p) := by
  intro G _ hG
  refine ⟨fun X _ hX => ?_, ?_⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (hX ▸ hm)
    have h : m % p = stay G X % p := hX ▸ congruence hp G X hG
    exact h ▸ Nat.mod_le _ _
  · obtain ⟨X, i, h1, h2⟩ := attained hp G hG (m / p) (m % p)
    exact ⟨X, i, h1.trans (by rw [mul_comm]; exact Nat.div_add_mod m p), h2⟩

/-- If one point stays, the least number is the least positive `k` with the remainder of the size of
the set. -/
theorem fewest_if_one.{u, v} {p : ℕ} (hp : p.Prime) (e : ℕ) {a k : ℕ} (h0 : 0 < k) (hk : k ≤ p) :
    FewestIfOne.{u, v} (p ^ (e + 1)) (a * p + k) k := by
  intro G _ hG
  refine ⟨fun X _ hX ⟨x, hx⟩ => ?_, ?_⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    have h := congruence hp G X hG
    have pos : 0 < stay G X := by
      have : Nonempty (fixedPoints G X) := ⟨⟨x, hx⟩⟩
      exact Nat.card_pos
    by_contra! hlt
    have h' : k ≡ stay G X [MOD p] := by
      rw [hX] at h
      exact (by simp [Nat.ModEq] : k ≡ a * p + k [MOD p]).trans h
    have := (Nat.modEq_iff_dvd' hlt.le).1 h'.symm
    have := Nat.le_of_dvd (by omega) this
    omega
  · obtain ⟨X, i, h1, h2⟩ := attained hp G hG a k
    refine ⟨X, i, h1, ?_, h2⟩
    have : Nonempty (fixedPoints G X) := (Nat.card_pos_iff.1 (by rw [← stay, h2]; exact h0)).1
    exact ⟨this.some.1, this.some.2⟩

/-- There are cyclic groups with `n` elements, for every `n` (for `n = 0` read: an infinite one). -/
theorem cyclic_exists (n : ℕ) : ∃ (G : Type) (_ : Group G), IsCyclic G ∧ Nat.card G = n :=
  ⟨Multiplicative (ZMod n), inferInstance, inferInstance, by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]⟩

/-- Drill `dev.grp.actions.fixed-point-congruence.modulo-p/fewest-fixed-points`. The least numbers of
points that stay are `2`, `4`, `1` and `0`: every action of every group with the given number of elements
leaves at least so many in their places, and every such group, a cyclic one for instance, has an action
that leaves exactly so many. In general the two numbers leave the same remainder modulo `p`, and the
least number is the remainder of the size of the set. -/
theorem fewest_fixed_points.{u, v} :
    (Fewest.{u, v} 9 20 2 ∧ Fewest.{u, v} 25 24 4 ∧ Fewest.{u, v} 16 17 1 ∧ Fewest.{u, v} 8 12 0) ∧
    (∀ n : ℕ, ∃ (G : Type) (_ : Group G), IsCyclic G ∧ Nat.card G = n) ∧
    (∀ (p e : ℕ), p.Prime → ∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [Finite X],
      Nat.card G = p ^ e → Nat.card X ≡ stay G X [MOD p]) ∧
    ∀ (p e m : ℕ), p.Prime → m ≠ 0 → Fewest.{u, v} (p ^ (e + 1)) m (m % p) :=
  ⟨⟨fewest (p := 3) (by norm_num) 1 (m := 20) (by norm_num),
      fewest (p := 5) (by norm_num) 1 (m := 24) (by norm_num),
      fewest (p := 2) (by norm_num) 3 (m := 17) (by norm_num),
      fewest (p := 2) (by norm_num) 2 (m := 12) (by norm_num)⟩,
    cyclic_exists, fun _ _ hp G X _ _ _ hG => congruence hp G X hG,
    fun _ e _ hp hm => fewest hp e hm⟩

/-- Drill `dev.grp.actions.fixed-point-congruence.modulo-p/one-is-known`. If one point is known that
stays, the least numbers of points that stay are `3`, `1`, `5` and `3`, for every group with the given
number of elements, and every such group has an action with exactly this number. -/
theorem one_is_known.{u, v} :
    (FewestIfOne.{u, v} 27 60 3 ∧ FewestIfOne.{u, v} 32 17 1 ∧ FewestIfOne.{u, v} 25 35 5 ∧
      FewestIfOne.{u, v} 49 52 3) ∧
    ∀ (p e a k : ℕ), p.Prime → 0 < k → k ≤ p → FewestIfOne.{u, v} (p ^ (e + 1)) (a * p + k) k :=
  ⟨⟨fewest_if_one (p := 3) (by norm_num) 2 (a := 19) (k := 3) (by norm_num) (by norm_num),
      fewest_if_one (p := 2) (by norm_num) 4 (a := 8) (k := 1) (by norm_num) (by norm_num),
      fewest_if_one (p := 5) (by norm_num) 1 (a := 6) (k := 5) (by norm_num) (by norm_num),
      fewest_if_one (p := 7) (by norm_num) 1 (a := 7) (k := 3) (by norm_num) (by norm_num)⟩,
    fun _ e _ _ hp h0 hk => fewest_if_one hp e h0 hk⟩

/-! ### The modulus -/

theorem moves_iff_orbit {G X : Type*} [Group G] [MulAction G X] (x : X) :
    Moves G x ↔ Nat.card (orb G x).orbit ≠ 1 := by
  rw [card_orb, Ne, Subgroup.index_eq_one, Moves, Subgroup.eq_top_iff']
  simp

/-- If `d` divides the size of the orbit of every moving point, it divides the number of moving points. -/
theorem dvd_moving {G X : Type*} [Group G] [MulAction G X] [Finite X] (d : ℕ)
    (h : ∀ x : X, Moves G x → d ∣ (stabilizer G x).index) : d ∣ Nat.card {x : X // Moves G x} := by
  classical
  have : Finite (PiecesOfActions.Orbits G X) := Quotient.finite _
  have := Fintype.ofFinite (PiecesOfActions.Orbits G X)
  simp only [moves_iff_orbit] at h ⊢
  rw [card_points (fun ω : PiecesOfActions.Orbits G X => Nat.card ω.orbit ≠ 1)]
  refine Finset.dvd_sum fun ω hω => ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
  have := h x (Finset.mem_filter.1 hω).2
  rwa [← card_orb] at this

/-- A cyclic group whose order is `d * c`, not `0`, has a subgroup of index `d`. -/
theorem cyclic_index {G : Type*} [Group G] [IsCyclic G] {d c : ℕ} (hG : Nat.card G = d * c)
    (h0 : d * c ≠ 0) : ∃ H : Subgroup G, H.index = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have og : orderOf g = d * c := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hG
  have hd : d ≠ 0 := fun h => h0 (by rw [h, zero_mul])
  refine ⟨Subgroup.zpowers (g ^ d), index_of_card hG _ (c := c) ?_ rfl h0⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd hd (og ▸ dvd_mul_right d c), og,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]

/-- Drill `dev.grp.actions.fixed-point-congruence.modulo-p/multiple-of-the-order`. Let a group with `9`
elements act on a finite set. If every element except `e` moves every moving point, the number of moving
points is a multiple of `9` (option 1). None of the other three conditions is sufficient. Every cyclic
group with `9` elements acts on `9` points so that `6` move, in orbits of `3` points, and on `3` points in
a single orbit. Also: the number of moving points is always a multiple of `3`, and under the condition of
option 1 the orbit of a moving point has as many points as the group has elements, in every group. -/
theorem multiple_of_the_order.{u, v} :
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [Finite X], Nat.card G = 9 →
      (∀ g : G, g ≠ 1 → ∀ x : X, Moves G x → g • x ≠ x) → 9 ∣ Nat.card {x : X // Moves G x}) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] [Finite X], Nat.card G = 9 →
      IsCyclic G → 9 ∣ Nat.card {x : X // Moves G x}) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] [Finite X], Nat.card G = 9 →
      9 ∣ Nat.card X → 9 ∣ Nat.card {x : X // Moves G x}) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] [Finite X], Nat.card G = 9 →
      (∀ x y : X, Moves G x → Moves G y → Nat.card (orbit G x) = Nat.card (orbit G y)) →
        9 ∣ Nat.card {x : X // Moves G x}) ∧
    (∀ (G : Type u) [Group G] [IsCyclic G], Nat.card G = 9 →
      (∃ (X : Type u) (_ : MulAction G X), Nat.card X = 9 ∧ Nat.card {x : X // Moves G x} = 6 ∧
        ∀ x : X, Moves G x → Nat.card (orbit G x) = 3) ∧
      ∃ (X : Type u) (_ : MulAction G X), Nat.card X = 3 ∧ ∀ x : X, orbit G x = Set.univ) ∧
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [Finite X], Nat.card G = 9 →
      3 ∣ Nat.card {x : X // Moves G x}) ∧
    ∀ (G : Type u) (X : Type v) [Group G] [MulAction G X],
      (∀ g : G, g ≠ 1 → ∀ x : X, Moves G x → g • x ≠ x) → ∀ x : X, Moves G x →
        stabilizer G x = ⊥ ∧ Nat.card (orbit G x) = Nat.card G := by
  have free : ∀ (G : Type u) (X : Type v) [Group G] [MulAction G X],
      (∀ g : G, g ≠ 1 → ∀ x : X, Moves G x → g • x ≠ x) → ∀ x : X, Moves G x →
        stabilizer G x = ⊥ ∧ Nat.card (orbit G x) = Nat.card G := by
    intro G X _ _ h x hx
    have hb : stabilizer G x = ⊥ :=
      (Subgroup.eq_bot_iff_forall _).2 fun g hg => by_contra fun h1 => h g h1 x hx hg
    refine ⟨hb, ?_⟩
    rw [Nat.card_coe_set_eq, ← index_stabilizer, hb, Subgroup.index_bot]
  have ex : ∀ (G : Type u) [Group G] [IsCyclic G], Nat.card G = 9 →
      (∃ (X : Type u) (_ : MulAction G X), Nat.card X = 9 ∧ Nat.card {x : X // Moves G x} = 6 ∧
        ∀ x : X, Moves G x → Nat.card (orbit G x) = 3) ∧
      ∃ (X : Type u) (_ : MulAction G X), Nat.card X = 3 ∧ ∀ x : X, orbit G x = Set.univ := by
    intro G _ _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨H, hH⟩ := cyclic_index (G := G) (d := 3) (c := 3) hG (by norm_num)
    have h1 : H.index ≠ 1 := by omega
    refine ⟨⟨Mix H 2 3, inferInstance, by rw [mix_card, hH], by rw [mix_moving H 2 3 h1, hH], ?_⟩,
      G ⧸ H, inferInstance, hH, orbit_eq_univ G⟩
    intro x hx
    obtain ⟨i, q, rfl⟩ := (mix_moves H 2 3 h1 x).1 hx
    rw [Nat.card_coe_set_eq, ← index_stabilizer, mix_index, hH]
  have ex0 : ∃ (G X : Type) (_ : Group G) (_ : MulAction G X), IsCyclic G ∧ Nat.card G = 9 ∧
      Nat.card X = 9 ∧ Nat.card {x : X // Moves G x} = 6 ∧
        ∀ x : X, Moves G x → Nat.card (orbit G x) = 3 := by
    obtain ⟨G, _, hc, hG⟩ := cyclic_exists 9
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨H, hH⟩ := cyclic_index (G := G) (d := 3) (c := 3) hG (by norm_num)
    have h1 : H.index ≠ 1 := by omega
    refine ⟨G, Mix H 2 3, _, inferInstance, hc, hG, by rw [mix_card, hH],
      by rw [mix_moving H 2 3 h1, hH], ?_⟩
    intro x hx
    obtain ⟨i, q, rfl⟩ := (mix_moves H 2 3 h1 x).1 hx
    rw [Nat.card_coe_set_eq, ← index_stabilizer, mix_index, hH]
  obtain ⟨G, X, _, _, hc, hG, hX, h6, h3⟩ := ex0
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have no : ¬ 9 ∣ Nat.card {x : X // Moves G x} := by rw [h6]; norm_num
  refine ⟨fun G X _ _ _ hG h => dvd_moving 9 fun x hx => ?_, fun h => no (h G X hG hc),
    fun h => no (h G X hG hX.symm.dvd),
    fun h => no (h G X hG fun x y hx hy => (h3 x hx).trans (h3 y hy).symm), ex, ?_, free⟩
  · rw [(free G X h x hx).1, Subgroup.index_bot, hG]
  · intro G X _ _ _ hG
    refine dvd_moving 3 fun x hx => ?_
    have hd : (stabilizer G x).index ∣ 3 ^ 2 := by
      have := (stabilizer G x).index_dvd_card
      rwa [hG] at this
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (by norm_num)).1 hd
    have h1 : (stabilizer G x).index ≠ 1 := by
      rw [← card_orb]; exact (moves_iff_orbit x).1 hx
    rcases k with _ | k
    · exact absurd hk h1
    · rw [hk]; exact dvd_pow_self 3 k.succ_ne_zero

/-- Drill `dev.grp.actions.fixed-point-congruence.modulo-p/which-primes`. If a group whose order is a
power of a prime `p`, with more than one element, acts on `50` points and exactly `8` stay, then `p` is
`2`, `3` or `7`; so `5` and `11` are impossible. All three occur, and for each of them every group of order
`p ^ e` with `e > 0` has such an action. -/
theorem which_primes.{u, v} :
    (∀ (p e : ℕ) (G : Type u) (X : Type v) [Group G] [MulAction G X], p.Prime →
      Nat.card G = p ^ e → 1 < Nat.card G → Nat.card X = 50 → stay G X = 8 → p = 2 ∨ p = 3 ∨ p = 7) ∧
    {p : ℕ | p.Prime ∧ ∃ (e : ℕ) (G X : Type) (_ : Group G) (_ : MulAction G X), Nat.card G = p ^ e ∧
      1 < Nat.card G ∧ Nat.card X = 50 ∧ stay G X = 8} = {2, 3, 7} ∧
    ∀ p ∈ ({2, 3, 7} : Set ℕ), ∀ (e : ℕ) (G : Type u) [Group G], Nat.card G = p ^ (e + 1) →
      ∃ (X : Type u) (_ : MulAction G X), Nat.card X = 50 ∧ stay G X = 8 := by
  have nec : ∀ (p : ℕ), p.Prime → 50 ≡ 8 [MOD p] → p = 2 ∨ p = 3 ∨ p = 7 := by
    intro p hp h
    have h : p ∣ 2 * 3 * 7 := (Nat.modEq_iff_dvd' (by norm_num)).1 h.symm
    rw [hp.dvd_mul, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num), Nat.prime_dvd_prime_iff_eq hp (by norm_num)] at h
    tauto
  have suf : ∀ p ∈ ({2, 3, 7} : Set ℕ), p.Prime ∧ ∃ a, 50 = a * p + 8 := by
    rintro p (rfl | rfl | rfl)
    exacts [⟨by norm_num, 21, rfl⟩, ⟨by norm_num, 14, rfl⟩, ⟨by norm_num, 6, rfl⟩]
  refine ⟨fun p e G X _ _ hp hG _ hX h8 => ?_, ?_, fun p hp e G _ hG => ?_⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    have h := congruence hp G X hG
    rw [hX, h8] at h
    exact nec p hp h
  · ext p
    constructor
    · rintro ⟨hp, e, G, X, _, _, hG, -, hX, h8⟩
      have : Finite X := Nat.finite_of_card_ne_zero (by omega)
      have h := congruence hp G X hG
      rw [hX, h8] at h
      exact nec p hp h
    · intro h
      obtain ⟨hp, a, ha⟩ := suf p h
      obtain ⟨G, _, -, hG⟩ := cyclic_exists p
      obtain ⟨X, i, h1, h2⟩ := attained (e := 0) hp G (by simpa using hG) a 8
      exact ⟨hp, 1, G, X, _, i, by rw [hG, pow_one], hG ▸ hp.one_lt, h1.trans ha.symm, h2⟩
  · obtain ⟨hp, a, ha⟩ := suf p hp
    obtain ⟨X, i, h1, h2⟩ := attained hp G hG a 8
    exact ⟨X, i, h1.trans ha.symm, h2⟩

/-- Drill `dev.grp.actions.fixed-point-congruence.modulo-p/one-by-one-cyclic`. If each element of a cyclic
group with `8` elements leaves a point of a finite set in its place, some point is left in its place by
the whole group. This holds for every cyclic group and every set: a point that a generator leaves in its
place is left there by all. The group `{e, a, b, c}` with `a² = b² = c² = e` and `ab = c` acts on six points
so that each element leaves one in its place and all together none, and such a group exists. -/
theorem one_by_one_cyclic.{u, v} :
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [IsCyclic G] [Finite X], Nat.card G = 8 →
      (∀ g : G, ∃ x : X, g • x = x) → ∃ x : X, ∀ g : G, g • x = x) ∧
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [IsCyclic G],
      (∀ g : G, ∃ x : X, g • x = x) → ∃ x : X, ∀ g : G, g • x = x) ∧
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] (g : G), (∀ h : G, h ∈ Subgroup.zpowers g) →
      ∀ x : X, g • x = x → ∀ h : G, h • x = x) ∧
    (∀ (G : Type u) [Group G] (a b c : G), IsFour a b c →
      ∃ (X : Type u) (_ : MulAction G X), Nat.card X = 6 ∧ (∀ g : G, ∃ x : X, g • x = x) ∧
        ¬ ∃ x : X, ∀ g : G, g • x = x) ∧
    ∃ (G : Type) (_ : Group G) (a b c : G), IsFour a b c := by
  have gen : ∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] (g : G),
      (∀ h : G, h ∈ Subgroup.zpowers g) → ∀ x : X, g • x = x → ∀ h : G, h • x = x := by
    intro G X _ _ g hg x hx h
    have : Subgroup.zpowers g ≤ stabilizer G x := by rw [Subgroup.zpowers_le]; exact hx
    exact this (hg h)
  have cyc : ∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [IsCyclic G],
      (∀ g : G, ∃ x : X, g • x = x) → ∃ x : X, ∀ g : G, g • x = x := by
    intro G X _ _ _ h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    obtain ⟨x, hx⟩ := h g
    exact ⟨x, gen G X g hg x hx⟩
  refine ⟨fun G X _ _ _ _ _ => cyc G X, cyc, gen, fun G _ a b c h => ?_, _, _, _, _, _, four_exists⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h.card]; norm_num)
  let H : Fin 3 → Subgroup G := ![Subgroup.zpowers a, Subgroup.zpowers b, Subgroup.zpowers c]
  have o : ∀ x : G, x ≠ 1 → x ^ 2 = 1 → (Subgroup.zpowers x).index = 2 := fun x h1 h2 =>
    index_of_card h.card _ (c := 2) ((Nat.card_zpowers _).trans (orderOf_eq_prime h2 h1)) rfl
      (by norm_num)
  have hi : ∀ i, (H i).index = 2 := by
    simp only [Fin.forall_fin_succ]
    exact ⟨o a h.ha h.a2, o b h.hb h.b2, o c h.hc h.c2, fun i => i.elim0⟩
  refine ⟨Built H fun _ => 1, inferInstance, by rw [built_card]; simp [hi], fun g => ?_, ?_⟩
  · have fix : ∀ (i : Fin 3), g ∈ H i → ∃ x : Built H fun _ => 1, g • x = x := fun i hg =>
      ⟨⟨⟨i, 0⟩, ((1 : G) : G ⧸ H i)⟩, by
        have : g • ((1 : G) : G ⧸ H i) = ((1 : G) : G ⧸ H i) := by
          change ((g * 1 : G) : G ⧸ H i) = _
          rw [mul_one]
          exact QuotientGroup.eq.2 (by simpa using hg)
        rw [PiecesOfActions.built_smul, this]⟩
    rcases h.all g with rfl | rfl | rfl | rfl
    exacts [fix 0 (one_mem _), fix 0 (Subgroup.mem_zpowers _), fix 1 (Subgroup.mem_zpowers _),
      fix 2 (Subgroup.mem_zpowers _)]
  · rintro ⟨x, hx⟩
    have h1 := (built_stab H (fun _ => 1) x).index
    rw [hi, Subgroup.index_eq_one.2 (eq_top_iff.2 fun g _ => hx g)] at h1
    omega

/-! ### Large stabilisers -/

/-- If the prime `p` does not divide the number of points and `p ^ n` divides the order of the group, then
`p ^ n` divides the order of the stabiliser of some point. -/
theorem large_stabiliser {p n : ℕ} (hp : p.Prime) {G X : Type*} [Group G] [MulAction G X] [Finite G]
    [Finite X] (hG : p ^ n ∣ Nat.card G) (hX : ¬ p ∣ Nat.card X) :
    ∃ x : X, p ^ n ∣ Nat.card (stabilizer G x) := by
  classical
  have : Finite (PiecesOfActions.Orbits G X) := Quotient.finite _
  have := Fintype.ofFinite (PiecesOfActions.Orbits G X)
  have h : ∃ x : X, ¬ p ∣ (stabilizer G x).index := by
    by_contra! h
    apply hX
    have s := card_points (fun _ : PiecesOfActions.Orbits G X => True)
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)] at s
    rw [s]
    refine Finset.dvd_sum fun ω _ => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
    exact (card_orb (G := G) x).symm ▸ h x
  obtain ⟨x, hx⟩ := h
  refine ⟨x, ((hp.coprime_iff_not_dvd.2 hx).pow_left n).dvd_of_dvd_mul_left ?_⟩
  rwa [Subgroup.index_mul_card]

theorem sizes {G X : Type*} [Group G] [MulAction G X] {x : X} {n d c : ℕ} (hG : Nat.card G = n)
    (hd : (stabilizer G x).index = d) (hc : d * c = n) (h0 : d ≠ 0) :
    Nat.card (orbit G x) = d ∧ Nat.card (stabilizer G x) = c := by
  refine ⟨by rw [Nat.card_coe_set_eq, ← index_stabilizer, hd], ?_⟩
  have := (stabilizer G x).index_mul_card
  rw [hd, hG, ← hc] at this
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) this

/-- A cyclic group with `360` elements acts on `14` points in seven orbits of `2` points. -/
theorem seven_pairs.{u} (G : Type u) [Group G] [IsCyclic G] (hG : Nat.card G = 360) :
    ∃ (X : Type u) (_ : MulAction G X), Nat.card X = 14 ∧ ∀ x : X, Nat.card (orbit G x) = 2 ∧
      Nat.card (stabilizer G x) = 180 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨H, hH⟩ := cyclic_index (G := G) (d := 2) (c := 180) hG (by norm_num)
  refine ⟨Mix H 7 0, inferInstance, by rw [mix_card, hH], ?_⟩
  rintro (⟨i, q⟩ | j)
  · exact sizes hG ((mix_index H 7 0 i q).trans hH) (by norm_num) (by norm_num)
  · exact j.elim0

/-- A cyclic group with `360` elements acts on `14` points in an orbit of `9` and an orbit of `5`. -/
theorem nine_and_five.{u} (G : Type u) [Group G] [IsCyclic G] (hG : Nat.card G = 360) :
    ∃ (X : Type u) (_ : MulAction G X) (y z : X), Nat.card X = 14 ∧
      (∀ x : X, x ∈ orbit G y ∨ x ∈ orbit G z) ∧
      (Nat.card (orbit G y) = 9 ∧ ∀ x ∈ orbit G y, Nat.card (stabilizer G x) = 40) ∧
      (Nat.card (orbit G z) = 5 ∧ ∀ x ∈ orbit G z, Nat.card (stabilizer G x) = 72) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨H, hH⟩ := cyclic_index (G := G) (d := 9) (c := 40) hG (by norm_num)
  obtain ⟨K, hK⟩ := cyclic_index (G := G) (d := 5) (c := 72) hG (by norm_num)
  let L : Fin 2 → Subgroup G := ![H, K]
  let X := Built L fun _ => 1
  let p : Fin 2 → X := fun i => ⟨⟨i, 0⟩, ((1 : G) : G ⧸ L i)⟩
  have hp : ∀ (x : X) (i : Fin 2), x ∈ orbit G (p i) ↔ x.1.1 = i := by
    intro x i
    have h := PiecesOfActions.built_orb L (fun _ => 1) x (p i)
    rw [PiecesOfActions.orb_eq] at h
    refine (show x ∈ orbit G (p i) ↔ _ from h).trans ⟨fun e => congrArg Sigma.fst e, fun e => ?_⟩
    obtain ⟨⟨j, k⟩, q⟩ := x
    obtain rfl : j = i := e
    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  have hx : ∀ x : X, (stabilizer G x).index = (L x.1.1).index := fun x =>
    (built_stab L (fun _ => 1) x).index.symm
  refine ⟨X, inferInstance, p 0, p 1, ?_, fun x => ?_, ⟨?_, fun x h => ?_⟩, ?_, fun x h => ?_⟩
  · rw [built_card, Fin.sum_univ_two]
    change 1 * H.index + 1 * K.index = 14
    rw [hH, hK]
  · rw [hp, hp]
    generalize x.1.1 = i
    revert i; decide
  · exact (sizes hG ((hx (p 0)).trans hH) (c := 40) (by norm_num) (by norm_num)).1
  · have e := hx x
    rw [(hp x 0).1 h] at e
    exact (sizes hG (e.trans hH) (by norm_num) (by norm_num)).2
  · exact (sizes hG ((hx (p 1)).trans hK) (c := 72) (by norm_num) (by norm_num)).1
  · have e := hx x
    rw [(hp x 1).1 h] at e
    exact (sizes hG (e.trans hK) (by norm_num) (by norm_num)).2

/-- Drill `dev.grp.actions.fixed-point-congruence.modulo-p/two-primes-at-once`. If a group with `360`
elements acts on `14` points, `9` divides the order of the stabiliser of some point, and `5` divides the
order of the stabiliser of some point. The numbers `8`, `45` and `7` are not sure to do so, and `7` never
does. Every cyclic group with `360` elements acts on `14` points with stabilisers of `40` elements on an
orbit of `9` points and of `72` elements on an orbit of `5`, and also with stabilisers of `180` elements,
in orbits of `2` points. -/
theorem two_primes_at_once.{u, v} :
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X], Nat.card G = 360 → Nat.card X = 14 →
      (∃ x : X, 9 ∣ Nat.card (stabilizer G x)) ∧ (∃ x : X, 5 ∣ Nat.card (stabilizer G x)) ∧
        ∀ x : X, ¬ 7 ∣ Nat.card (stabilizer G x)) ∧
    (∀ d ∈ ({8, 45, 7} : Set ℕ), ¬ ∀ (G X : Type) [Group G] [MulAction G X], Nat.card G = 360 →
      Nat.card X = 14 → ∃ x : X, d ∣ Nat.card (stabilizer G x)) ∧
    ∀ (G : Type u) [Group G] [IsCyclic G], Nat.card G = 360 →
      (∃ (X : Type u) (_ : MulAction G X), Nat.card X = 14 ∧ ∀ x : X, Nat.card (orbit G x) = 2 ∧
        Nat.card (stabilizer G x) = 180) ∧
      ∃ (X : Type u) (_ : MulAction G X) (y z : X), Nat.card X = 14 ∧
        (∀ x : X, x ∈ orbit G y ∨ x ∈ orbit G z) ∧
        (Nat.card (orbit G y) = 9 ∧ ∀ x ∈ orbit G y, Nat.card (stabilizer G x) = 40) ∧
        (Nat.card (orbit G z) = 5 ∧ ∀ x ∈ orbit G z, Nat.card (stabilizer G x) = 72) := by
  refine ⟨fun G X _ _ hG hX => ?_, ?_, fun G _ _ hG => ⟨seven_pairs G hG, nine_and_five G hG⟩⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    refine ⟨large_stabiliser (p := 3) (n := 2) (by norm_num) (by rw [hG]; norm_num)
        (by rw [hX]; norm_num),
      large_stabiliser (p := 5) (n := 1) (by norm_num) (by rw [hG]; norm_num) (by rw [hX]; norm_num),
      fun x h => ?_⟩
    have := h.trans (stabilizer G x).card_subgroup_dvd_card
    rw [hG] at this
    omega
  · obtain ⟨G, _, _, hG⟩ := cyclic_exists 360
    obtain ⟨X, _, hX, h2⟩ := seven_pairs G hG
    obtain ⟨Y, _, y, z, hY, hyz, ⟨-, hy⟩, -, hz⟩ := nine_and_five G hG
    rintro d (rfl | rfl | rfl) h
    · obtain ⟨x, hx⟩ := h G X hG hX
      rw [(h2 x).2] at hx; omega
    · obtain ⟨x, hx⟩ := h G Y hG hY
      rcases hyz x with e | e
      · rw [hy x e] at hx; omega
      · rw [hz x e] at hx; omega
    · obtain ⟨x, hx⟩ := h G X hG hX
      rw [(h2 x).2] at hx; omega

end Arche.Drills.Items.ModuloP
