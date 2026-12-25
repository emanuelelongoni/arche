import Mathlib

/-! Certificates for the fixed drills of `grp.actions.torsor`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.Torsor

/-- A `G`-torsor, in the words of the page: a non-empty set on which `G` acts, such that for any
two points exactly one `g` carries the first to the second. -/
def IsTorsor (G X : Type*) [Group G] [MulAction G X] : Prop :=
  Nonempty X ∧ ∀ x y : X, ∃! g : G, g • x = y

/-- The same for a group that is written additively. -/
def IsAddTorsor (G X : Type*) [AddGroup G] [AddAction G X] : Prop :=
  Nonempty X ∧ ∀ x y : X, ∃! g : G, g +ᵥ x = y

/-- Every group is a torsor for itself by left multiplication. -/
theorem self (G : Type*) [Group G] : IsTorsor G G :=
  ⟨⟨1⟩, fun x y => ⟨y * x⁻¹, by simp, fun g h => by simp [← h]⟩⟩

theorem addSelf (G : Type*) [AddGroup G] : IsAddTorsor G G :=
  ⟨⟨0⟩, fun x y => ⟨y - x, by simp, fun g h => by simp [← h]⟩⟩

/-! ### Does it need an origin? -/

/-- `grp.actions.torsor/difference-or-name`: for two different origins each point has exactly one
name from each, and the two names of a point are never the same. The origin `x₀` is called `e` by
the first person and not by the second. Torsors with two different points exist. -/
theorem difference_or_name :
    (∀ (G X : Type*) [Group G] [MulAction G X], IsTorsor G X → ∀ x₀ x₁ : X, x₁ ≠ x₀ →
      (∀ x : X, (∃! g : G, g • x₀ = x) ∧ (∃! g : G, g • x₁ = x)) ∧
      (∀ (x : X) (g g' : G), g • x₀ = x → g' • x₁ = x → g ≠ g') ∧
      (1 : G) • x₀ = x₀ ∧ (1 : G) • x₁ = x₁ ∧ ∀ g : G, g • x₁ = x₀ → g ≠ 1) ∧
    (∃ x₀ x₁ : Equiv.Perm (Fin 3), IsTorsor (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) ∧
      x₁ ≠ x₀) := by
  refine ⟨?_, 1, Equiv.swap 0 1, self _, by decide⟩
  intro G X _ _ h x₀ x₁ hne
  refine ⟨fun x => ⟨h.2 _ _, h.2 _ _⟩, ?_, one_smul _ _, one_smul _ _, ?_⟩
  · rintro x g _ h0 h1 rfl
    exact hne (smul_left_cancel g (h1.trans h0.symm))
  · rintro _ h1 rfl
    exact hne (by simpa using h1)

/-- `grp.actions.torsor/the-mover`: exactly one `g` carries `x` to `y`. If one computes it from the
names of `x` and `y`, every origin gives this same element. -/
theorem the_mover {G X : Type*} [Group G] [MulAction G X] (h : IsTorsor G X) (x y : X) :
    (∃! g : G, g • x = y) ∧ (∀ g g' : G, g • x = y → g' • x = y → g = g') ∧
    (∀ (x₀ x₁ : X) (p q p' q' : G), p • x₀ = x → q • x₀ = y → p' • x₁ = x → q' • x₁ = y →
      (q * p⁻¹) • x = y ∧ q * p⁻¹ = q' * p'⁻¹) := by
  have key : ∀ (x₀ : X) (p q : G), p • x₀ = x → q • x₀ = y → (q * p⁻¹) • x = y := by
    rintro x₀ p q rfl rfl
    simp [mul_smul]
  exact ⟨h.2 x y, fun _ _ a b => (h.2 x y).unique a b, fun x₀ x₁ p q p' q' a b c d =>
    ⟨key _ _ _ a b, (h.2 x y).unique (key _ _ _ a b) (key _ _ _ c d)⟩⟩

/-- `grp.actions.torsor/combinations`: when `c` is added to `x`, `y` and `z`, the second and third
expression change by `c`, the first by `2c` and the last not at all; so the first and the last do
not change as points do. In general a combination changes by `c` for all points and all `c` exactly
when its coefficients have the sum 1, and never changes exactly when they have the sum 0. -/
theorem combinations :
    (∀ x y c : ℝ, 2 * (x + c) - (y + c) = (2 * x - y) + c) ∧
    (∀ x y z c : ℝ, 1 / 3 * ((x + c) + (y + c) + (z + c)) = 1 / 3 * (x + y + z) + c) ∧
    (∀ x y c : ℝ, (x + c) + (y + c) = (x + y) + 2 * c) ∧
    (¬ ∀ x y c : ℝ, (x + c) + (y + c) = (x + y) + c) ∧
    (∀ x y c : ℝ, (x + c) - (y + c) = x - y) ∧
    (¬ ∀ x y c : ℝ, (x + c) - (y + c) = (x - y) + c) ∧
    (∀ (n : ℕ) (r : Fin n → ℝ),
      ((∀ (x : Fin n → ℝ) (c : ℝ), ∑ i, r i * (x i + c) = ∑ i, r i * x i + c) ↔ ∑ i, r i = 1) ∧
      ((∀ (x : Fin n → ℝ) (c : ℝ), ∑ i, r i * (x i + c) = ∑ i, r i * x i) ↔ ∑ i, r i = 0)) := by
  refine ⟨fun _ _ _ => by ring, fun _ _ _ _ => by ring, fun _ _ _ => by ring,
    fun h => ?_, fun _ _ _ => by ring, fun h => ?_, fun n r => ?_⟩
  · have := h 0 0 1; norm_num at this
  · have := h 0 0 1; norm_num at this
  · have e : ∀ (x : Fin n → ℝ) (c : ℝ),
        ∑ i, r i * (x i + c) = ∑ i, r i * x i + (∑ i, r i) * c := by
      intro x c
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    simp only [e]
    constructor
    · exact ⟨fun h => by simpa using h 0 1, fun h x c => by rw [h, one_mul]⟩
    · exact ⟨fun h => by simpa using h 0 1, fun h x c => by rw [h, zero_mul, add_zero]⟩

/-! ### Torsor or not? -/

/-- `grp.actions.torsor/five-points`: if a group with 5 elements acts on a set with 5 points and
there is one orbit, then `g ↦ g • x` is a bijection for each `x`, and the set is a torsor. -/
theorem five_points {G X : Type*} [Group G] [MulAction G X] (hG : Nat.card G = 5)
    (hX : Nat.card X = 5) (one : Nat.card (MulAction.orbitRel.Quotient G X) = 1) :
    (∀ x : X, Function.Bijective fun g : G => g • x) ∧ IsTorsor G X := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have ne : Nonempty X := (Nat.card_pos_iff.mp (by omega)).1
  have sub := (Nat.card_eq_one_iff_unique.mp one).1
  have bij : ∀ x : X, Function.Bijective fun g : G => g • x := by
    intro x
    refine (Nat.bijective_iff_surjective_and_card _).mpr ⟨fun y => ?_, by rw [hG, hX]⟩
    exact MulAction.orbitRel_apply.mp (Quotient.exact (sub.elim
      (Quotient.mk (MulAction.orbitRel G X) y) (Quotient.mk (MulAction.orbitRel G X) x)))
  exact ⟨bij, ne, fun x y => (bij x).existsUnique y⟩

/-- `ℤ` acts on `ℤ/12`: the number `n` moves `x` to `x + n`. -/
@[reducible] def clock : AddAction ℤ (ZMod 12) where
  vadd n x := x + (n : ZMod 12)
  zero_vadd x := by change x + ((0 : ℤ) : ZMod 12) = x; simp
  add_vadd m n x := by
    change x + ((m + n : ℤ) : ZMod 12) = (x + (n : ZMod 12)) + (m : ZMod 12)
    push_cast; ring

/-- `grp.actions.torsor/integers-on-a-clock`: `ℤ/12` is no torsor for `ℤ`. Every point can be
reached from every other, but by infinitely many numbers; 1 and 13 do the same. It is a torsor
for `ℤ/12`. -/
theorem integers_on_a_clock :
    ¬ @IsAddTorsor ℤ (ZMod 12) _ clock ∧
    (∀ x y : ZMod 12, (∃ n : ℤ, x + (n : ZMod 12) = y) ∧
      {n : ℤ | x + (n : ZMod 12) = y}.Infinite) ∧
    (∀ x : ZMod 12, x + ((1 : ℤ) : ZMod 12) = x + ((13 : ℤ) : ZMod 12)) ∧
    IsAddTorsor (ZMod 12) (ZMod 12) := by
  have t : ((12 : ℤ) : ZMod 12) = 0 := by decide
  have same : ∀ x : ZMod 12, x + ((1 : ℤ) : ZMod 12) = x + ((13 : ℤ) : ZMod 12) := by decide
  refine ⟨fun h => ?_, fun x y => ?_, same, addSelf _⟩
  · have := (@IsAddTorsor.eq_1 ℤ (ZMod 12) _ clock ▸ h).2 0 (0 + ((13 : ℤ) : ZMod 12))
    have := this.unique (y₁ := 1) (y₂ := 13) (same 0) rfl
    omega
  · obtain ⟨n, hn⟩ := ZMod.intCast_surjective (y - x)
    have hn' : x + (n : ZMod 12) = y := by rw [hn]; ring
    refine ⟨⟨n, hn'⟩, Set.infinite_of_injective_forall_mem (f := fun k : ℤ => n + 12 * k)
      (fun a b h => by simpa using h) fun k => ?_⟩
    change x + ((n + 12 * k : ℤ) : ZMod 12) = y
    rw [Int.cast_add, Int.cast_mul, t, zero_mul, add_zero, hn']

/-- `grp.actions.torsor/no-solution`: whatever the equation and the group, the solutions are no
torsor if there is none, although an empty set satisfies the condition on pairs of points. If the
solutions form a torsor, there is one. -/
theorem no_solution {G S : Type*} [Group G] (solves : S → Prop) [MulAction G {x // solves x}] :
    ((¬ ∃ x, solves x) → ¬ IsTorsor G {x // solves x} ∧
      ∀ x y : {x // solves x}, ∃! g : G, g • x = y) ∧
    (IsTorsor G {x // solves x} → ∃ x, solves x) :=
  ⟨fun h => ⟨fun t => t.1.elim fun x => h ⟨x.1, x.2⟩, fun x => (h ⟨x.1, x.2⟩).elim⟩,
    fun t => t.1.elim fun x => ⟨x.1, x.2⟩⟩

/-- The permutations of `T` act on the orderings of `T` by permuting the things: the thing in each
place is replaced by its image. -/
instance permuteThings (T : Type*) : MulAction (Equiv.Perm T) (Fin 3 ≃ T) where
  smul s f := f.trans s
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `grp.actions.torsor/triples-of-points`: three things have six orderings, and these are a torsor
for the permutations of the things. The permutation that carries `f` to `f'` is the only one that
sends the first thing of `f` to the first of `f'`, the second to the second, the third to the
third. -/
theorem triples_of_points {T : Type*} (hT : Nat.card T = 3) :
    Nat.card (Fin 3 ≃ T) = 6 ∧ Nat.card (Equiv.Perm T) = 6 ∧
    IsTorsor (Equiv.Perm T) (Fin 3 ≃ T) ∧
    (∀ (f f' : Fin 3 ≃ T) (s : Equiv.Perm T),
      s • f = f' ↔ s (f 0) = f' 0 ∧ s (f 1) = f' 1 ∧ s (f 2) = f' 2) := by
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  have e : Fin 3 ≃ T := (Finite.equivFinOfCardEq hT).symm
  have six : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  refine ⟨by rw [← six]; exact Nat.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm),
    by rw [← six]; exact Nat.card_congr (Equiv.equivCongr e.symm e.symm), ⟨⟨e⟩, ?_⟩, ?_⟩
  · intro f f'
    refine ⟨f.symm.trans f', ?_, ?_⟩
    · ext i; change f' (f.symm (f i)) = f' i; simp
    · rintro s rfl
      ext t; change s t = s (f (f.symm t)); simp
  · intro f f' s
    constructor
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2⟩
      ext i
      change s (f i) = f' i
      fin_cases i
      exacts [h0, h1, h2]

/-! ### Which product? -/

/-- `grp.actions.torsor/two-steps`: if `a` carries `x` to `y` and `b` carries `y` to `z`, then `ba`
carries `x` to `z` and nothing else does. Each of `ab`, `ba⁻¹` and `a⁻¹b` fails in some torsor. -/
theorem two_steps :
    (∀ (G X : Type*) [Group G] [MulAction G X], IsTorsor G X → ∀ (x y z : X) (a b : G),
      a • x = y → b • y = z → (b * a) • x = z ∧ ∀ g : G, g • x = z → g = b * a) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X], IsTorsor G X → ∀ (x y z : X) (a b : G),
      a • x = y → b • y = z → (a * b) • x = z) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X], IsTorsor G X → ∀ (x y z : X) (a b : G),
      a • x = y → b • y = z → (b * a⁻¹) • x = z) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X], IsTorsor G X → ∀ (x y z : X) (a b : G),
      a • x = y → b • y = z → (a⁻¹ * b) • x = z) := by
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rintro G X _ _ h x _ _ a b rfl rfl
    have e : (b * a) • x = b • a • x := mul_smul _ _ _
    exact ⟨e, fun g hg => (h.2 _ _).unique hg e⟩
  · have := h _ _ (self (Equiv.Perm (Fin 3))) 1 _ _ (Equiv.swap 0 1) (Equiv.swap 1 2) rfl rfl
    revert this; decide
  · have := h _ _ (self (Equiv.Perm (Fin 3))) 1 _ _ (finRotate 3) 1 rfl rfl
    revert this; decide
  · have := h _ _ (self (Equiv.Perm (Fin 3))) 1 _ _ (finRotate 3) 1 rfl rfl
    revert this; decide

/-- `grp.actions.torsor/moved-together`: if `a` carries `x` to `y`, then `gag⁻¹` carries `g • x` to
`g • y` and nothing else does; it is `a` exactly when `a` and `g` commute. Each of `a`, `ga` and
`g⁻¹ag` fails in some torsor. -/
theorem moved_together :
    (∀ (G X : Type*) [Group G] [MulAction G X], IsTorsor G X → ∀ (x y : X) (a g : G),
      a • x = y → (g * a * g⁻¹) • g • x = g • y ∧
        (∀ k : G, k • g • x = g • y → k = g * a * g⁻¹) ∧
        (g * a * g⁻¹ = a ↔ a * g = g * a)) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X], IsTorsor G X → ∀ (x y : X) (a g : G),
      a • x = y → a • g • x = g • y) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X], IsTorsor G X → ∀ (x y : X) (a g : G),
      a • x = y → (g * a) • g • x = g • y) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X], IsTorsor G X → ∀ (x y : X) (a g : G),
      a • x = y → (g⁻¹ * a * g) • g • x = g • y) := by
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rintro G X _ _ h x _ a g rfl
    have e : (g * a * g⁻¹) • g • x = g • a • x := by simp [mul_smul]
    exact ⟨e, fun k hk => (h.2 _ _).unique hk e, by rw [mul_inv_eq_iff_eq_mul, eq_comm]⟩
  all_goals
    have := h _ _ (self (Equiv.Perm (Fin 3))) 1 _ (Equiv.swap 0 1) (finRotate 3) rfl
    revert this; decide

end Arche.Drills.Items.Torsor
