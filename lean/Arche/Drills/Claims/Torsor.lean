import Mathlib

/-! Certificates for the claims on the page of `grp.actions.torsor`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Claims.Torsor

/-- A `G`-torsor, in the words of the page: a non-empty set on which `G` acts, such that for any
two points exactly one `g` carries the first to the second. -/
def IsTorsor (G X : Type*) [Group G] [MulAction G X] : Prop :=
  Nonempty X ∧ ∀ x y : X, ∃! g : G, g • x = y

/-- `grp.actions.torsor#origin`: an origin `x₀` gives a bijection `g ↦ g • x₀` from `G` to `X`.
With the origin `x₁ = a • x₀` the point that was called `g` is called `ga⁻¹`, and only that. If two
points are called `g` and `g'`, then `g'g⁻¹` carries the first to the second, and only that; the new
names give the same element. -/
theorem origin {G X : Type*} [Group G] [MulAction G X] (h : IsTorsor G X) (x₀ : X) :
    (Function.Bijective fun g : G => g • x₀) ∧
    (∀ (a : G) (x₁ : X), x₁ = a • x₀ → ∀ g k : G, k • x₁ = g • x₀ ↔ k = g * a⁻¹) ∧
    (∀ g g' k : G, k • g • x₀ = g' • x₀ ↔ k = g' * g⁻¹) ∧
    (∀ a g g' : G, (g' * a⁻¹) * (g * a⁻¹)⁻¹ = g' * g⁻¹) := by
  have key : ∀ g g' k : G, k • g • x₀ = g' • x₀ ↔ k = g' * g⁻¹ := by
    intro g g' k
    have e : (g' * g⁻¹) • g • x₀ = g' • x₀ := by simp [mul_smul]
    exact ⟨fun hk => (h.2 _ _).unique hk e, fun hk => hk ▸ e⟩
  refine ⟨(Function.bijective_iff_existsUnique _).mpr (h.2 x₀), ?_, key, fun a g g' => by group⟩
  rintro a _ rfl g k
  exact key a g k

/-- `grp.actions.torsor#antiderivatives`: a continuous function on `ℝ` has antiderivatives, adding a
constant to one gives one, and any two differ by exactly one constant. -/
theorem antiderivatives (f : ℝ → ℝ) (hf : Continuous f) :
    (∃ F : ℝ → ℝ, ∀ x, HasDerivAt F (f x) x) ∧
    (∀ (F : ℝ → ℝ) (c : ℝ), (∀ x, HasDerivAt F (f x) x) →
      ∀ x, HasDerivAt (fun t => F t + c) (f x) x) ∧
    (∀ F₁ F₂ : ℝ → ℝ, (∀ x, HasDerivAt F₁ (f x) x) → (∀ x, HasDerivAt F₂ (f x) x) →
      ∃! c : ℝ, F₂ = fun x => F₁ x + c) := by
  refine ⟨⟨fun x => ∫ t in (0 : ℝ)..x, f t, fun x => intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt⟩,
    fun F c h x => (h x).add_const c, fun F₁ F₂ h₁ h₂ => ?_⟩
  have d : ∀ x, HasDerivAt (fun t => F₂ t - F₁ t) 0 x := fun x => by
    simpa using (h₂ x).fun_sub (h₁ x)
  have c : ∀ x, F₂ x - F₁ x = F₂ 0 - F₁ 0 := fun x =>
    is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) x 0
  refine ⟨F₂ 0 - F₁ 0, funext fun x => by linarith [c x], fun c' h => ?_⟩
  have := congrFun h 0
  linarith

/-- `grp.actions.torsor#shifted-zero`: if `c` is added to `x`, `y` and `z`, then `y - x` does not
change, `(x + y)/2` and `x + y - z` change by `c`, and `x + y` changes by `2c`. -/
theorem shifted_zero (x y z c : ℝ) :
    (y + c) - (x + c) = y - x ∧ ((x + c) + (y + c)) / 2 = (x + y) / 2 + c ∧
    (x + c) + (y + c) - (z + c) = (x + y - z) + c ∧ (x + c) + (y + c) = (x + y) + 2 * c := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- `grp.actions.torsor#without-exactly-one`: in `S₃` exactly two elements carry 1 to 2, and any
point is carried to any other. If for any two points at most one element of `G` carries the first to
the second, each orbit is a torsor for `G`. -/
theorem without_exactly_one :
    Nat.card {s : Equiv.Perm (Fin 3) // s • (0 : Fin 3) = 1} = 2 ∧
    (∀ x y : Fin 3, ∃ s : Equiv.Perm (Fin 3), s • x = y) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X],
      (∀ (x y : X) (g h : G), g • x = y → h • x = y → g = h) →
      ∀ x : X, IsTorsor G (MulAction.orbit G x)) := by
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide, by decide, ?_⟩
  intro G X _ _ free x
  refine ⟨⟨⟨x, MulAction.mem_orbit_self x⟩⟩, ?_⟩
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  refine ⟨b * a⁻¹, Subtype.ext (by simp [mul_smul]), fun g hg => ?_⟩
  exact free (a • x) (b • x) _ _ (Subtype.ext_iff.mp hg) (by simp [mul_smul])

/-- `grp.actions.torsor#differences`: in a torsor there is exactly one function `δ` such that
`δ y x` carries `x` to `y` for all `x` and `y`, and it satisfies `δ(z, y) δ(y, x) = δ(z, x)` and
`δ(x, y) = δ(y, x)⁻¹`. -/
theorem differences {G X : Type*} [Group G] [MulAction G X] (h : IsTorsor G X) :
    (∃! δ : X → X → G, ∀ x y : X, δ y x • x = y) ∧
    ∀ δ : X → X → G, (∀ x y : X, δ y x • x = y) →
      (∀ x y z : X, δ z y * δ y x = δ z x) ∧ ∀ x y : X, δ x y = (δ y x)⁻¹ := by
  refine ⟨?_, fun δ hδ => ⟨fun x y z => (h.2 x z).unique ?_ (hδ x z),
    fun x y => (h.2 y x).unique (hδ y x) ?_⟩⟩
  · choose d hd using fun x y => (h.2 x y).exists
    exact ⟨fun y x => d x y, hd, fun δ hδ => funext fun y => funext fun x =>
      (h.2 x y).unique (hδ x y) (hd x y)⟩
  · rw [mul_smul, hδ, hδ]
  · rw [inv_smul_eq_iff, hδ]

/-- `grp.actions.torsor#pairs`: a non-empty set with an action of `G` is a torsor exactly when
`(g, x) ↦ (g • x, x)` is a bijection from `G × X` to `X × X`. -/
theorem pairs {G X : Type*} [Group G] [MulAction G X] [ne : Nonempty X] :
    IsTorsor G X ↔ Function.Bijective fun p : G × X => (p.1 • p.2, p.2) := by
  constructor
  · intro h
    constructor
    · rintro ⟨g, x⟩ ⟨g', x'⟩ e
      obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      exact Prod.ext ((h.2 x (g' • x)).unique e1 rfl) rfl
    · rintro ⟨y, x⟩
      obtain ⟨g, hg, -⟩ := h.2 x y
      exact ⟨(g, x), Prod.ext hg rfl⟩
  · rintro ⟨inj, sur⟩
    refine ⟨ne, fun x y => ?_⟩
    obtain ⟨⟨g, x'⟩, e⟩ := sur (y, x)
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    exact ⟨g, e1, fun k hk => (Prod.mk.inj (@inj (k, x') (g, x')
      (Prod.ext (hk.trans e1.symm) rfl))).1⟩

/-- `grp.actions.torsor#coset`: `h • x = xh⁻¹` is an action of `H` on the left coset `aH`, and it
makes `aH` a torsor for `H`. -/
theorem coset {G : Type*} [Group G] (H : Subgroup G) (a : G) :
    ∃ _ : MulAction H (a • (H : Set G) : Set G),
      (∀ (h : H) (x : (a • (H : Set G) : Set G)), ((h • x : (a • (H : Set G) : Set G)) : G) =
        (x : G) * (h : G)⁻¹) ∧
      IsTorsor H (a • (H : Set G) : Set G) := by
  have mem : ∀ x : G, x ∈ a • (H : Set G) ↔ a⁻¹ * x ∈ H := by
    intro x; simp [Set.mem_smul_set_iff_inv_smul_mem]
  let A : MulAction H (a • (H : Set G) : Set G) :=
    { smul := fun h x => ⟨(x : G) * (h : G)⁻¹, by
        rw [mem, ← mul_assoc]; exact H.mul_mem ((mem _).mp x.2) (H.inv_mem h.2)⟩
      one_smul := fun x => Subtype.ext (by change (x : G) * ((1 : H) : G)⁻¹ = x; simp)
      mul_smul := fun h k x => Subtype.ext (by
        change (x : G) * ((h * k : H) : G)⁻¹ = (x : G) * (k : G)⁻¹ * (h : G)⁻¹
        simp [mul_assoc]) }
  have coe : ∀ (h : H) (x : (a • (H : Set G) : Set G)),
      ((h • x : (a • (H : Set G) : Set G)) : G) = (x : G) * (h : G)⁻¹ := fun _ _ => rfl
  refine ⟨A, coe, ⟨⟨a, by rw [mem]; simp⟩⟩, fun x y => ?_⟩
  have hd : (y : G)⁻¹ * x ∈ H := by
    have := H.mul_mem (H.inv_mem ((mem _).mp y.2)) ((mem _).mp x.2)
    simpa [mul_assoc] using this
  refine ⟨⟨_, hd⟩, Subtype.ext (by rw [coe]; simp), fun h e => Subtype.ext ?_⟩
  have e' : (x : G) * (h : G)⁻¹ = y := by rw [← coe, e]
  simp [← e']

/-- `grp.actions.torsor#maps`: a map between two `G`-torsors that respects the action is a
bijection, and two such maps that agree at one point are equal. -/
theorem maps {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] (hX : IsTorsor G X)
    (hY : IsTorsor G Y) :
    (∀ f : X → Y, (∀ (g : G) (x : X), f (g • x) = g • f x) → Function.Bijective f) ∧
    (∀ f f' : X → Y, (∀ (g : G) (x : X), f (g • x) = g • f x) →
      (∀ (g : G) (x : X), f' (g • x) = g • f' x) → (∃ x, f x = f' x) → f = f') := by
  constructor
  · intro f hf
    obtain ⟨x₀⟩ := hX.1
    constructor
    · intro x y e
      obtain ⟨g, rfl, -⟩ := hX.2 x y
      rw [hf] at e
      rw [(hY.2 (f x) (f x)).unique e.symm (one_smul G _), one_smul]
    · intro y
      obtain ⟨g, hg, -⟩ := hY.2 (f x₀) y
      exact ⟨g • x₀, by rw [hf, hg]⟩
  · rintro f f' hf hf' ⟨x₀, e⟩
    funext x
    obtain ⟨g, rfl, -⟩ := hX.2 x₀ x
    rw [hf, hf', e]

/-- `grp.actions.torsor#one-more-solution`: if `Ax = b` and `Ay = b` for a linear map `A`, then
`A(2x - y) = b`, and `A(x + y) = b` exactly when `b = 0`. -/
theorem one_more_solution {R V W : Type*} [Ring R] [AddCommGroup V] [AddCommGroup W] [Module R V]
    [Module R W] (A : V →ₗ[R] W) (b : W) (x y : V) (hx : A x = b) (hy : A y = b) :
    A ((2 : R) • x - y) = b ∧ (A (x + y) = b ↔ b = 0) := by
  rw [map_sub, map_smul, map_add, hx, hy, two_smul]
  exact ⟨by abel, by simp⟩

/-- `grp.actions.torsor#free-not-transitive`: the even numbers form a group that acts on `ℤ` by
adding, at most one of them carries a given number to another, and none carries 0 to 1. -/
theorem free_not_transitive :
    ∃ E : AddSubgroup ℤ, (∀ n : ℤ, n ∈ E ↔ Even n) ∧
      ∃ _ : AddAction E ℤ, (∀ (n : E) (x : ℤ), n +ᵥ x = (n : ℤ) + x) ∧
        (∀ (x y : ℤ) (m n : E), m +ᵥ x = y → n +ᵥ x = y → m = n) ∧
        ¬ ∃ n : E, n +ᵥ (0 : ℤ) = 1 := by
  have act : ∀ (n : AddSubgroup.zmultiples (2 : ℤ)) (x : ℤ), n +ᵥ x = (n : ℤ) + x :=
    fun _ _ => rfl
  refine ⟨AddSubgroup.zmultiples 2, fun n => by
    rw [Int.mem_zmultiples_iff, even_iff_two_dvd], inferInstance, act, ?_, ?_⟩
  · intro x y m n hm hn
    rw [act] at hm hn
    exact Subtype.ext (by omega)
  · rintro ⟨n, hn⟩
    have := Int.mem_zmultiples_iff.mp n.2
    rw [act] at hn
    omega

end Arche.Drills.Claims.Torsor
