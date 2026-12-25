import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.PaperRings.Claim4

/-!
Certificate for the claim `m4` of `dev.top.choices.classes.paper-rings`, stated in the problem
"Discs and joints". The signs `1` and `-1` are the elements of `ℤˣ`.
-/

/-- A graph with the vertices `V` and the edges `E`. Each edge has two ends, which are different;
their order is only a way to write them down. Several edges may have the same ends. -/
structure Graph (V E : Type*) where
  /-- One end of an edge. -/
  fst : E → V
  /-- The other end of an edge. -/
  snd : E → V
  /-- No edge joins a vertex to itself. -/
  ne : ∀ e, fst e ≠ snd e

theorem sq_sign (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

theorem inv_sign (u : ℤˣ) : u⁻¹ = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

variable {V E : Type*} (Γ : Graph V E)

/-- The edge `e` joins `x` and `y`. -/
def Graph.Joins (e : E) (x y : V) : Prop :=
  (Γ.fst e = x ∧ Γ.snd e = y) ∨ (Γ.fst e = y ∧ Γ.snd e = x)

/-- There is a vertex, and one can get from each vertex to each other one along edges. -/
def Graph.Connected : Prop :=
  Nonempty V ∧ ∀ x y : V, Relation.ReflTransGen (fun x y => ∃ e, Γ.Joins e x y) x y

/-- The change by a sign `b i` at each vertex: the sign at an edge between `i` and `j` is multiplied
by `b i * b j`. -/
def Graph.change (b : V → ℤˣ) (ε : E → ℤˣ) : E → ℤˣ :=
  fun e => b (Γ.fst e) * b (Γ.snd e) * ε e

theorem Graph.change_one (ε : E → ℤˣ) : Γ.change 1 ε = ε := by
  funext e; simp [Graph.change]

theorem Graph.change_mul (b b' : V → ℤˣ) (ε : E → ℤˣ) :
    Γ.change (b * b') ε = Γ.change b (Γ.change b' ε) := by
  funext e
  simp only [Graph.change, Pi.mul_apply]
  ac_rfl

/-- The action of the group of sign families on the vertices on the sign families on the edges. -/
@[reducible] def Graph.action : MulAction (V → ℤˣ) (E → ℤˣ) where
  smul := Γ.change
  one_smul := Γ.change_one
  mul_smul := Γ.change_mul

/-- The set of the orbits of this action. -/
def Graph.Orbits : Type _ := @MulAction.orbitRel.Quotient (V → ℤˣ) (E → ℤˣ) _ Γ.action

/-- The orbit of a sign family on the edges. -/
def Graph.orbit (ε : E → ℤˣ) : Γ.Orbits :=
  Quotient.mk (@MulAction.orbitRel (V → ℤˣ) (E → ℤˣ) _ Γ.action) ε

/-- Two sign families are in the same orbit exactly if one is changed into the other. -/
theorem Graph.orbit_eq_iff {ε ε' : E → ℤˣ} :
    Γ.orbit ε = Γ.orbit ε' ↔ ∃ b, Γ.change b ε' = ε :=
  Quotient.eq (r := @MulAction.orbitRel (V → ℤˣ) (E → ℤˣ) _ Γ.action)

/-- The homomorphism from the signs on the vertices to the signs on the edges. -/
def Graph.delta : (V → ℤˣ) →* (E → ℤˣ) :=
  MonoidHom.mk' (fun b e => b (Γ.fst e) * b (Γ.snd e)) fun b b' => by
    funext e
    simp only [Pi.mul_apply]
    ac_rfl

/-- The orbits are the cosets of the image of `delta`. -/
def Graph.orbitsEquiv : Γ.Orbits ≃ (E → ℤˣ) ⧸ Γ.delta.range :=
  Quotient.congr (Equiv.refl _) fun ε ε' => by
    refine Iff.trans (?_ : _ ↔ ∃ b, Γ.change b ε' = ε) (QuotientGroup.leftRel_apply.trans ?_).symm
    · exact Iff.rfl
    · refine exists_congr fun b => ?_
      have h (u : ℤˣ) : u⁻¹ = u := inv_sign u
      constructor
      · intro hb
        funext e
        have := congrFun hb e
        change b (Γ.fst e) * b (Γ.snd e) = (ε e)⁻¹ * ε' e at this
        change b (Γ.fst e) * b (Γ.snd e) * ε' e = ε e
        rw [this, mul_assoc, sq_sign, mul_one, h]
      · intro hb
        funext e
        have := congrFun hb e
        change b (Γ.fst e) * b (Γ.snd e) * ε' e = ε e at this
        change b (Γ.fst e) * b (Γ.snd e) = (ε e)⁻¹ * ε' e
        rw [h, ← this, mul_assoc, sq_sign, mul_one]

/-- In a connected graph the signs on the vertices that change nothing are all equal. -/
theorem Graph.mem_ker_iff (hΓ : Γ.Connected) (b : V → ℤˣ) :
    b ∈ Γ.delta.ker ↔ ∀ x y, b x = b y := by
  have key (u v : ℤˣ) : u * v = 1 ↔ u = v := by
    rw [mul_eq_one_iff_eq_inv, inv_sign]
  rw [MonoidHom.mem_ker]
  constructor
  · intro h x y
    have step (e : E) : b (Γ.fst e) = b (Γ.snd e) := (key _ _).1 (congrFun h e)
    induction hΓ.2 x y with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · exact ih.trans (step e)
      · exact ih.trans (step e).symm
  · intro h
    funext e
    exact (key _ _).2 (h _ _)

theorem Graph.card_ker (hΓ : Γ.Connected) : Nat.card Γ.delta.ker = 2 := by
  obtain ⟨v⟩ := hΓ.1
  have e : Γ.delta.ker ≃ ℤˣ :=
    { toFun := fun b => b.1 v
      invFun := fun u => ⟨fun _ => u, (Γ.mem_ker_iff hΓ _).2 fun _ _ => rfl⟩
      left_inv := fun b => Subtype.ext (funext fun x => (Γ.mem_ker_iff hΓ _).1 b.2 v x)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_units_int]

theorem card_signs (S : Type*) [Fintype S] : Nat.card (S → ℤˣ) = 2 ^ Fintype.card S := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int,
    Nat.card_eq_fintype_card]

/-- The number of orbits, written without a subtraction. -/
theorem Graph.card_orbits_mul [Fintype V] [Fintype E] (hΓ : Γ.Connected) :
    Nat.card Γ.Orbits * 2 ^ Fintype.card V = 2 ^ (Fintype.card E + 1) := by
  have h1 := Γ.delta.range.card_eq_card_quotient_mul_card_subgroup
  have h2 := Γ.delta.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange Γ.delta).toEquiv, Γ.card_ker hΓ] at h2
  rw [← Nat.card_congr Γ.orbitsEquiv] at h1
  rw [← card_signs V, h2, ← mul_assoc, ← h1, card_signs E, pow_succ]

/-- The claim `m4`. The graph has `n` vertices and `e` edges. -/
theorem certificate {V E : Type*} [Fintype V] [Fintype E] (Γ : Graph V E) (hΓ : Γ.Connected)
    (n e : ℕ) (hn : Fintype.card V = n) (he : Fintype.card E = e) :
    -- the sign families on the vertices act on those on the edges
    ((∀ ε, Γ.change 1 ε = ε) ∧
      ∀ b b' ε, Γ.change (b * b') ε = Γ.change b (Γ.change b' ε)) ∧
    -- at an edge between `i` and `j` the sign is multiplied by `b i * b j`
    (∀ b ε k i j, Γ.Joins k i j → Γ.change b ε k = b i * b j * ε k) ∧
    -- two families lie in the same orbit exactly if one is changed into the other
    (∀ ε ε', Γ.orbit ε = Γ.orbit ε' ↔ ∃ b, Γ.change b ε' = ε) ∧
    -- `e - n + 1` is not negative, and there are `2 ^ (e - n + 1)` orbits
    (0 ≤ (e : ℤ) - n + 1 ∧ (Nat.card Γ.Orbits : ℚ) = 2 ^ ((e : ℤ) - n + 1)) ∧
    -- for exactly one orbit all signs can be made 1
    ∃! q : Γ.Orbits, ∀ ε, Γ.orbit ε = q → ∃ b, Γ.change b ε = 1 := by
  subst hn he
  have hc := Γ.card_orbits_mul hΓ
  have made (ε : E → ℤˣ) : (∃ b, Γ.change b ε = 1) ↔ Γ.orbit ε = Γ.orbit 1 :=
    Γ.orbit_eq_iff.symm.trans eq_comm
  refine ⟨⟨Γ.change_one, Γ.change_mul⟩, ?_, fun _ _ => Γ.orbit_eq_iff, ⟨?_, ?_⟩,
    Γ.orbit 1, fun ε => (made ε).2, fun q hq => ?_⟩
  · rintro b ε k i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp only [Graph.change]
      ac_rfl
  · have h := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).1 (Dvd.intro_left _ hc)
    omega
  · have hq : (Nat.card Γ.Orbits : ℚ) * 2 ^ Fintype.card V = 2 ^ (Fintype.card E + 1) := by
      exact_mod_cast hc
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    rw [show (Fintype.card E : ℤ) - Fintype.card V + 1 =
      ((Fintype.card E + 1 : ℕ) : ℤ) - (Fintype.card V : ℕ) by push_cast; ring,
      zpow_sub₀ h2, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ h2)]
    exact hq
  · obtain ⟨ε, rfl⟩ := Quotient.exists_rep q
    exact (made ε).1 (hq ε rfl)

end Arche.Developments.PaperRings.Claim4
