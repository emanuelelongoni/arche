import Arche.Lessons.Graphs.Genus

/-! The quotient of a permutation by a group that acts freely and commutes with it
(top.surfaces.symmetries.proof, Step 1).

`Cyc p` is the set of the cycles of `p`, and `z p` of `Graphs/Genus.lean` is its number of elements.
`down p h` is the permutation of the orbits of `G` that `p` induces, and `below p h` sends a cycle of `p`
to the cycle of `down p h` below it. -/

open Equiv Equiv.Perm Finset
open Arche.Lessons.Graphs.Genus
namespace Arche.Lessons.SurfaceWords.Orbits
noncomputable section

variable {D : Type*}

/-- The cycles of a permutation, fixed points included. -/
abbrev Cyc (p : Perm D) := Quotient (SameCycle.setoid p)

/-- The cycle of an element. -/
abbrev cyc (p : Perm D) (x : D) : Cyc p := Quotient.mk (SameCycle.setoid p) x

lemma cyc_eq {p : Perm D} {x y : D} : cyc p x = cyc p y ↔ p.SameCycle x y :=
  Quotient.eq (r := SameCycle.setoid p)

lemma z_eq [Fintype D] [DecidableEq D] (p : Perm D) : z p = Nat.card (Cyc p) := by
  classical
  have e : univ.image (rep p) = univ.image (Quotient.out : Cyc p → D) := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨y, h⟩ => ⟨cyc p y, h⟩, fun ⟨c, h⟩ => ⟨c.out, by
      rw [← h]; exact congrArg _ (Quotient.out_eq c)⟩⟩
  rw [Nat.card_eq_fintype_card, ← card_univ, ← card_image_of_injective _ Quotient.out_injective, ← e]
  rfl

/-- The length of a cycle. -/
def len (p : Perm D) (c : Cyc p) : ℕ := Nat.card {x // cyc p x = c}

lemma len_mk [Finite D] (p : Perm D) (x : D) : len p (cyc p x) = Function.minimalPeriod p x := by
  classical
  have := Fintype.ofFinite D
  have e (y : D) : cyc p y = cyc p x ↔ y ∈ MulAction.orbit (Subgroup.zpowers p) x := by
    rw [cyc_eq, MulAction.mem_orbit_iff]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := h.symm
      exact ⟨⟨_, i, rfl⟩, hi⟩
    · rintro ⟨⟨_, i, rfl⟩, rfl⟩
      exact (show p.SameCycle x _ from ⟨i, rfl⟩).symm
  have k := MulAction.minimalPeriod_eq_card (a := p) (b := x)
  rw [← Nat.card_eq_fintype_card] at k
  exact (Nat.card_congr (Equiv.subtypeEquivRight e)).trans k.symm

variable {G : Type*} [Group G] [MulAction G D]

/-- The orbits of `G`. -/
abbrev Orb (G D : Type*) [Group G] [MulAction G D] := MulAction.orbitRel.Quotient G D

/-- The orbit of an element. -/
abbrev orb (G : Type*) [Group G] [MulAction G D] (x : D) : Orb G D :=
  Quotient.mk (MulAction.orbitRel G D) x

lemma orb_eq {x y : D} : orb G x = orb G y ↔ ∃ g : G, g • y = x := by
  rw [Quotient.eq (r := MulAction.orbitRel G D)]; exact Iff.rfl

/-- `p` commutes with the action of `G`. -/
def Comm (G : Type*) [Group G] [MulAction G D] (p : Perm D) := ∀ (g : G) (x : D), p (g • x) = g • p x

/-- The permutation induced on the orbits. -/
def down (p : Perm D) (h : Comm G p) : Perm (Orb G D) :=
  Quotient.congr p fun x y => by
    change (∃ g : G, g • y = x) ↔ ∃ g : G, g • p y = p x
    exact exists_congr fun g => by rw [← h, p.injective.eq_iff]

lemma down_orb (p : Perm D) (h : Comm G p) (x : D) : down p h (orb G x) = orb G (p x) := rfl

lemma down_mul {p q : Perm D} (hp : Comm G p) (hq : Comm G q) (h : Comm G (p * q)) :
    down (p * q) h = down p hp * down q hq := by
  ext x; induction x using Quotient.inductionOn; rfl

lemma down_iterate (p : Perm D) (h : Comm G p) (n : ℕ) (x : D) :
    (down p h)^[n] (orb G x) = orb G (p^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, down_orb, ih]

lemma down_same [Finite D] {p : Perm D} (h : Comm G p) {x y : D} (s : p.SameCycle x y) :
    (down p h).SameCycle (orb G x) (orb G y) := by
  have := Fintype.ofFinite D
  classical
  obtain ⟨n, rfl⟩ := s.exists_nat_pow_eq
  refine ⟨n, ?_⟩
  rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow, down_iterate]

/-- The cycle below a cycle. -/
def below [Finite D] (p : Perm D) (h : Comm G p) : Cyc p → Cyc (down p h) :=
  Quotient.map (orb G) fun _ _ s => down_same h s

lemma periodic [Finite D] (p : Perm D) (x : D) : x ∈ Function.periodicPts p :=
  ⟨orderOf p, orderOf_pos p, by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl⟩

/-- A map whose fibres all have `s` elements. -/
lemma uniform {A B : Type*} [Finite A] [Finite B] (f : A → B) (s : ℕ)
    (h : ∀ b, Nat.card {a // f a = b} = s) : Nat.card A = Nat.card B * s := by
  have := Fintype.ofFinite B
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, sum_congr rfl fun b _ => h b,
    sum_const, card_univ, Nat.card_eq_fintype_card, smul_eq_mul]

/-- `G` permutes the cycles over a cycle transitively, so they have the same length. -/
lemma same_length [Finite D] {p : Perm D} (h : Comm G p) {x y : D}
    (e : cyc (down p h) (orb G x) = cyc (down p h) (orb G y)) :
    Function.minimalPeriod p x = Function.minimalPeriod p y := by
  have := Fintype.ofFinite D
  have := Fintype.ofFinite (Orb G D)
  classical
  obtain ⟨n, hn⟩ := (cyc_eq.mp e).exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow, down_iterate] at hn
  obtain ⟨g, hg⟩ := orb_eq.mp hn
  have shift (k : ℕ) (u : D) : p^[k] (g • u) = g • p^[k] u := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, h, ih, Function.iterate_succ_apply]
  have a : Function.minimalPeriod p (p^[n] x) = Function.minimalPeriod p x :=
    Function.minimalPeriod_apply_iterate (periodic p x) n
  rw [← a, ← hg]
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [shift]
  exact (MulAction.injective g).eq_iff

/-- top.surfaces.symmetries.proof, Step 1. Over each cycle `c` of the induced permutation there are
`|G| / m` cycles, for some `m ≥ 1`, and each of them has the length `m` times the length of `c`. -/
theorem lift_cycles [Finite D] (free : ∀ (g : G) (x : D), g • x = x → g = 1)
    (p : Perm D) (h : Comm G p) (c : Cyc (down p h)) :
    ∃ m : ℕ, 1 ≤ m ∧ (∀ b, below p h b = c → len p b = len (down p h) c * m) ∧
      Nat.card {b // below p h b = c} * m = Nat.card G := by
  obtain ⟨q, rfl⟩ := Quotient.exists_rep c
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  change ∃ m : ℕ, 1 ≤ m ∧ (∀ b, below p h b = cyc _ (orb G x) → len p b = len (down p h) (cyc _ (orb G x)) * m)
    ∧ Nat.card {b // below p h b = cyc _ (orb G x)} * m = Nat.card G
  have inj (y : D) : Function.Injective fun g : G => g • y := fun g k e => by
    have := free (k⁻¹ * g) y (by rw [mul_smul]; exact inv_smul_eq_iff.mpr e)
    exact (inv_mul_eq_one.mp this).symm
  have : Finite G := Finite.of_injective _ (inj x)
  -- The common length of the cycles over `c` is a multiple of the length of `c`.
  obtain ⟨m, hm⟩ : Function.minimalPeriod (down p h) (orb G x) ∣ Function.minimalPeriod p x := by
    apply Function.IsPeriodicPt.minimalPeriod_dvd
    change (down p h)^[_] (orb G x) = orb G x
    rw [down_iterate, Function.iterate_minimalPeriod]
  have pos := Function.minimalPeriod_pos_of_mem_periodicPts (periodic p x)
  have posl : 0 < Function.minimalPeriod (down p h) (orb G x) :=
    Function.minimalPeriod_pos_of_mem_periodicPts (periodic (down p h) (orb G x))
  have lens (b) (hb : below p h b = cyc _ (orb G x)) :
      len p b = len (down p h) (cyc _ (orb G x)) * m := by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    rw [len_mk (down p h), ← hm, ← same_length h (x := y) (y := x) hb]
    exact len_mk p y
  refine ⟨m, Nat.pos_of_ne_zero (by rintro rfl; omega), lens, ?_⟩
  -- Together these cycles contain `l * |G|` darts.
  let A := {y : D // cyc (down p h) (orb G y) = cyc _ (orb G x)}
  have one : Nat.card A = len (down p h) (cyc (down p h) (orb G x)) * Nat.card G :=
    uniform (A := A) (B := {q // cyc (down p h) q = cyc _ (orb G x)}) (fun a => ⟨orb G a.1, a.2⟩) _
      fun ⟨q, hq⟩ => by
        obtain ⟨y, rfl⟩ := Quotient.exists_rep q
        have o (g : G) : orb G (g • y) = orb G y := orb_eq.mpr ⟨g, rfl⟩
        refine (Nat.card_congr (Equiv.ofBijective
          (fun g : G => ⟨⟨g • y, by rw [o]; exact hq⟩, Subtype.ext (o g)⟩) ⟨?_, ?_⟩)).symm
        · intro g k e
          exact inj y (congrArg (fun a => a.1.1) e)
        · rintro ⟨⟨a, ha⟩, e⟩
          obtain ⟨g, rfl⟩ := orb_eq.mp (congrArg Subtype.val e)
          exact ⟨g, rfl⟩
  have two : Nat.card A = Nat.card {b // below p h b = cyc _ (orb G x)}
      * (len (down p h) (cyc (down p h) (orb G x)) * m) :=
    uniform (A := A) (B := {b // below p h b = cyc _ (orb G x)}) (fun a => ⟨cyc p a.1, a.2⟩) _
      fun ⟨b, hb⟩ => by
        rw [← lens b hb]
        exact Nat.card_congr ⟨fun a => ⟨a.1.1, congrArg Subtype.val a.2⟩,
          fun y => ⟨⟨y.1, (congrArg (below p h) y.2).trans hb⟩, Subtype.ext y.2⟩, fun _ => rfl, fun _ => rfl⟩
  have pl : 0 < len (down p h) (cyc (down p h) (orb G x)) := by rw [len_mk]; exact posl
  apply Nat.eq_of_mul_eq_mul_left pl
  rw [← one, two]; ring

/-- The number of cycles of `p` is the sum of `|G| / m` over the cycles below. -/
lemma count_cycles [Finite D] (free : ∀ (g : G) (x : D), g • x = x → g = 1)
    (p : Perm D) (h : Comm G p) :
    ∃ m : Cyc (down p h) → ℕ, (∀ c, 1 ≤ m c) ∧
      ∀ [Fintype (Cyc (down p h))], (Nat.card (Cyc p) : ℚ) = ∑ c, (Nat.card G : ℚ) / m c := by
  choose m pos _ hm using lift_cycles free p h
  refine ⟨m, pos, ?_⟩
  intro _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (below p h)), Nat.card_sigma, Nat.cast_sum]
  refine sum_congr rfl fun c _ => ?_
  have : (m c : ℚ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (pos c))
  rw [eq_div_iff this]
  exact_mod_cast hm c

/-- `|D| = |G| |D'|` for a free action. -/
lemma card_orbits [Finite D] (free : ∀ (g : G) (x : D), g • x = x → g = 1) :
    Nat.card D = Nat.card (Orb G D) * Nat.card G :=
  uniform (orb G) _ fun q => by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    refine (Nat.card_congr (Equiv.ofBijective
      (fun g : G => ⟨g • y, orb_eq.mpr ⟨g, rfl⟩⟩) ⟨?_, ?_⟩)).symm
    · intro g k e
      have := free (k⁻¹ * g) y (by
        rw [mul_smul]; exact inv_smul_eq_iff.mpr (congrArg Subtype.val e))
      exact (inv_mul_eq_one.mp this).symm
    · rintro ⟨a, e⟩
      obtain ⟨g, rfl⟩ := orb_eq.mp e
      exact ⟨g, rfl⟩

end
end Arche.Lessons.SurfaceWords.Orbits
