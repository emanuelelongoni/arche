import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.BasketsAndPrices

/-!
Certificates for the drills of `library/drills/dev.lin.dual.second.baskets-and-prices.yaml`.

`Module.Dual K V` is the space `V*` of the linear functionals on `V`, and `Module.Dual.eval K V` is the
evaluation `E_V : V → V**`, `E_V(v)(f) = f(v)`. For a linear map `f : V → W`, `f.dualMap` is the dual map
`f* : W* → V*`, `f*(g) = g ∘ f`. For a finite basis `b` the functional `b.coord i` is `b_i*`, the
coordinate at `b_i`. A drill counts from `1` where `Fin 2` counts from `0`.
-/

open Module Polynomial

/-! ### Vectors as measurements -/

/-- Drill `dev.lin.dual.second.baskets-and-prices/find-the-vector`. Let `b` be a basis of a rational
space with two members and `Φ` a functional on the dual space with the values `2` at `b₁*` and `5` at
`b₂*`. There is exactly one `v` with `Φ(f) = f(v)` for all `f`. If `x₁b₁ + x₂b₂` is such a vector, then
`x₁ = b₁*(v) = Φ(b₁*) = 2` and `x₂ = b₂*(v) = Φ(b₂*) = 5`. And `Φ(3b₁* - b₂*) = 3 · 2 - 5 = 1`. -/
theorem find_the_vector {V : Type*} [AddCommGroup V] [Module ℚ V] (b : Basis (Fin 2) ℚ V)
    (Φ : Dual ℚ (Dual ℚ V)) (h₁ : Φ (b.coord 0) = 2) (h₂ : Φ (b.coord 1) = 5) :
    (∃! v : V, ∀ f : Dual ℚ V, Φ f = f v) ∧
    (∀ x₁ x₂ : ℚ, (∀ f : Dual ℚ V, Φ f = f (x₁ • b 0 + x₂ • b 1)) ↔ x₁ = 2 ∧ x₂ = 5) ∧
    (∀ v : V, (∀ f : Dual ℚ V, Φ f = f v) →
      b.repr v 0 = Φ (b.coord 0) ∧ b.repr v 1 = Φ (b.coord 1)) ∧
    Φ (3 • b.coord 0 - b.coord 1) = 3 * 2 - 5 ∧ Φ (3 • b.coord 0 - b.coord 1) = 1 := by
  have key : ∀ f : Dual ℚ V, Φ f = f ((2 : ℚ) • b 0 + (5 : ℚ) • b 1) := by
    intro f
    have hf : f = f (b 0) • b.coord 0 + f (b 1) • b.coord 1 := by
      refine b.ext fun i => ?_
      fin_cases i <;> simp
    have h : Φ f = f (b 0) * 2 + f (b 1) * 5 := by
      conv_lhs => rw [hf]
      rw [map_add, map_smul, map_smul, h₁, h₂, smul_eq_mul, smul_eq_mul]
    rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨⟨_, key, fun w hw => ?_⟩, fun x₁ x₂ => ⟨fun h => ?_, ?_⟩, fun v hv => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (forall_dual_apply_eq_zero_iff ℚ _).1 (fun f => ?_) |> sub_eq_zero.1
    rw [map_sub, ← hw f, ← key f, sub_self]
  · have a := h (b.coord 0)
    have c := h (b.coord 1)
    rw [h₁] at a
    rw [h₂] at c
    simp at a c
    exact ⟨a.symm, c.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact key
  · exact (hv (b.coord 0)).symm
  · exact (hv (b.coord 1)).symm
  · rw [map_sub, map_nsmul, h₁, h₂]; norm_num
  · rw [map_sub, map_nsmul, h₁, h₂]; norm_num

section FourMaps

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The first map, `V → V**`. It sends `v` to the functional `f ↦ ∑ bᵢ*(v) f(bᵢ)`. -/
noncomputable def viaBasis (b : Basis (Fin 2) ℝ V) : V →ₗ[ℝ] Dual ℝ (Dual ℝ V) :=
  ∑ i, (b.coord i).smulRight (Dual.eval ℝ V (b i))

/-- The second map, `V → V*`. It sends `∑ aᵢbᵢ` to `∑ aᵢbᵢ*`. -/
noncomputable def copy (b : Basis (Fin 2) ℝ V) : V →ₗ[ℝ] Dual ℝ V :=
  ∑ i, (b.coord i).smulRight (b.coord i)

/-- The third map, `V* → W*`. It sends a functional to its values on `W`. No basis occurs in it. -/
def restrict (W : Submodule ℝ V) : Dual ℝ V →ₗ[ℝ] Dual ℝ W := W.subtype.dualMap

/-- The fourth map, `V → V`. It sends `v` to `∑ bᵢ*(v) bᵢ`. -/
noncomputable def rebuild (b : Basis (Fin 2) ℝ V) : V →ₗ[ℝ] V :=
  ∑ i, (b.coord i).smulRight (b i)

/-- The basis `2b₁, 2b₂`. -/
noncomputable def doubled (b : Basis (Fin 2) ℝ V) : Basis (Fin 2) ℝ V :=
  b.isUnitSMul (w := fun _ => (2 : ℝ)) fun _ => isUnit_iff_ne_zero.2 two_ne_zero

/-- Drill `dev.lin.dual.second.baskets-and-prices/depends-on-a-basis`. Let `V` be a real space with a
basis `b` of two members (so of dimension `2`) and `W` any subspace.
The first line says that the four maps are the ones of the drill.
The second map changes: for the basis `2b₁, 2b₂` it is a quarter of what it was, and this is another
map. The first map is the evaluation and the fourth is the identity, whatever the basis, so they are the
same for any two bases. The third is described without a basis: its value at `f` is `f` on `W`. -/
theorem depends_on_a_basis (b : Basis (Fin 2) ℝ V) (W : Submodule ℝ V) :
    ((∀ v f, viaBasis b v f = ∑ i, b.coord i v * f (b i)) ∧
      (∀ a : Fin 2 → ℝ, copy b (∑ i, a i • b i) = ∑ i, a i • b.coord i) ∧
      (∀ v, rebuild b v = ∑ i, b.coord i v • b i)) ∧
    ((∀ i, doubled b i = (2 : ℝ) • b i) ∧ copy (doubled b) = (1 / 4 : ℝ) • copy b ∧
      copy (doubled b) ≠ copy b) ∧
    ((∀ c : Basis (Fin 2) ℝ V, viaBasis c = Dual.eval ℝ V) ∧
      ∀ c c' : Basis (Fin 2) ℝ V, viaBasis c = viaBasis c') ∧
    (∀ (f : Dual ℝ V) (w : W), restrict W f w = f w) ∧
    ((∀ c : Basis (Fin 2) ℝ V, rebuild c = LinearMap.id) ∧
      ∀ c c' : Basis (Fin 2) ℝ V, rebuild c = rebuild c') := by
  have hr : ∀ c : Basis (Fin 2) ℝ V, rebuild c = LinearMap.id := fun c => by
    ext v
    have h := c.sum_repr v
    rw [Fin.sum_univ_two] at h
    simpa [rebuild] using h
  have he : ∀ c : Basis (Fin 2) ℝ V, viaBasis c = Dual.eval ℝ V := fun c => by
    ext v f
    have h := congrArg f (c.sum_repr v)
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul] at h
    simpa [viaBasis] using h
  have hd : ∀ i, doubled b i = (2 : ℝ) • b i := fun i => by
    simp [doubled, Basis.isUnitSMul_apply]
  have hc : ∀ i, (doubled b).coord i = (1 / 2 : ℝ) • b.coord i := fun i => by
    refine (doubled b).ext fun j => ?_
    rw [Basis.coord_apply, Basis.repr_self, hd]
    simp
  have hq : copy (doubled b) = (1 / 4 : ℝ) • copy b := by
    ext v w
    simp only [copy, hc, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨⟨fun v f => by simp [viaBasis], fun a => ?_, fun v => by
      simp only [rebuild, LinearMap.sum_apply, LinearMap.smulRight_apply]⟩,
    ⟨hd, hq, fun h => ?_⟩, ⟨he, fun c c' => by rw [he, he]⟩, fun f w => rfl,
    ⟨hr, fun c c' => by rw [hr, hr]⟩⟩
  · ext w
    simp [copy]
  · have h1 : copy b (b 0) (b 0) = 1 := by simp [copy]
    have h2 := congrArg (fun T => T (b 0) (b 0)) (hq.symm.trans h)
    simp only [LinearMap.smul_apply, h1, smul_eq_mul] at h2
    norm_num at h2

end FourMaps

/-! ### Does it fit? -/

/-- Drill `dev.lin.dual.second.baskets-and-prices/threefold`. Let `φ : ℝ → ℝ*` be any isomorphism and
`f(x) = 3x`. Then `f* ∘ φ ∘ f = cφ` holds for `c = 9` and for no other number. One factor `3` comes from
`φ ∘ f = 3φ` and one from `f*(g) = 3g`, so `φ(3x)(3y) = 3 · 3 · φ(x)(y)`. -/
theorem threefold (φ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ) (f : ℝ →ₗ[ℝ] ℝ) (hf : ∀ x, f x = 3 * x) :
    (∀ c : ℝ, f.dualMap ∘ₗ φ.toLinearMap ∘ₗ f = c • φ.toLinearMap ↔ c = 9) ∧
    (∀ x y : ℝ, φ (3 * x) (3 * y) = 3 * 3 * φ x y) ∧
    φ.toLinearMap ∘ₗ f = (3 : ℝ) • φ.toLinearMap ∧ ∀ g : Dual ℝ ℝ, f.dualMap g = (3 : ℝ) • g := by
  have h3 : ∀ x, φ (3 * x) = (3 : ℝ) • φ x := fun x => by rw [← smul_eq_mul, map_smul]
  have hg : ∀ (g : Dual ℝ ℝ) (y : ℝ), g (3 * y) = 3 * g y := fun g y => by
    rw [← smul_eq_mul, map_smul, smul_eq_mul]
  have hk : ∀ x y : ℝ, φ (3 * x) (3 * y) = 3 * 3 * φ x y := fun x y => by
    rw [h3, LinearMap.smul_apply, hg, smul_eq_mul, mul_assoc]
  have hall : ∀ x y : ℝ, (f.dualMap ∘ₗ φ.toLinearMap ∘ₗ f) x y = 9 * φ x y := fun x y => by
    have : (f.dualMap ∘ₗ φ.toLinearMap ∘ₗ f) x y = φ (f x) (f y) := rfl
    rw [this, hf, hf, hk]
    norm_num
  refine ⟨fun c => ⟨fun h => ?_, ?_⟩, hk, ?_, fun g => ?_⟩
  · have hne : φ 1 ≠ 0 := fun h0 => one_ne_zero (φ.map_eq_zero_iff.1 h0)
    obtain ⟨y, hy⟩ : ∃ y, φ 1 y ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (LinearMap.ext hc)
    have h1 := hall 1 y
    rw [h] at h1
    exact mul_right_cancel₀ hy h1
  · rintro rfl
    exact LinearMap.ext fun x => LinearMap.ext fun y => hall x y
  · refine LinearMap.ext fun x => ?_
    change φ (f x) = (3 : ℝ) • φ x
    rw [hf, h3]
  · refine LinearMap.ext fun y => ?_
    change g (f y) = 3 * g y
    rw [hf, hg]

/-- The linear map `f : V → W` fits the isomorphisms `φV : V → V*` and `φW : W → W*` if
`f* ∘ φW ∘ f = φV`. -/
def Fits {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (φV : V ≃ₗ[ℝ] Dual ℝ V) (φW : W ≃ₗ[ℝ] Dual ℝ W) (f : V →ₗ[ℝ] W) : Prop :=
  f.dualMap ∘ₗ φW.toLinearMap ∘ₗ f = φV.toLinearMap

/-- A map fits exactly when `φW(f(x))(f(y)) = φV(x)(y)` for all `x` and `y`. -/
theorem fits_iff {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (φV : V ≃ₗ[ℝ] Dual ℝ V) (φW : W ≃ₗ[ℝ] Dual ℝ W) (f : V →ₗ[ℝ] W) :
    Fits φV φW f ↔ ∀ x y, φW (f x) (f y) = φV x y :=
  ⟨fun h x y => congrArg (fun T => T x y) h,
    fun h => LinearMap.ext fun x => LinearMap.ext fun y => h x y⟩

/-- A map that fits is injective. -/
theorem Fits.injective {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {φV : V ≃ₗ[ℝ] Dual ℝ V} {φW : W ≃ₗ[ℝ] Dual ℝ W} {f : V →ₗ[ℝ] W} (h : Fits φV φW f) :
    Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun x hx => φV.map_eq_zero_iff.1 ?_
  refine LinearMap.ext fun y => ?_
  rw [← (fits_iff φV φW f).1 h x y, hx, map_zero]
  rfl

/-- There is an isomorphism `φ₁ : ℝ → ℝ*` with `φ₁(x)(y) = xy`. -/
theorem exists_line : ∃ φ₁ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ, ∀ x y, φ₁ x y = x * y := by
  let T : ℝ →ₗ[ℝ] Dual ℝ ℝ := LinearMap.mul ℝ ℝ
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x hx => by
    simpa [T] using congrArg (fun g => g 1) hx
  exact ⟨T.linearEquivOfInjective hT Subspace.dual_finrank_eq.symm, fun x y => rfl⟩

/-- There is an isomorphism `φ₂ : ℝ² → (ℝ²)*` with `φ₂(x, x')(y, y') = xy + x'y'`. -/
theorem exists_plane :
    ∃ φ₂ : (ℝ × ℝ) ≃ₗ[ℝ] Dual ℝ (ℝ × ℝ), ∀ x x' y y', φ₂ (x, x') (y, y') = x * y + x' * y' := by
  let T : ℝ × ℝ →ₗ[ℝ] Dual ℝ (ℝ × ℝ) := LinearMap.mk₂ ℝ (fun v w => v.1 * w.1 + v.2 * w.2)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x hx => by
    have h1 := congrArg (fun g => g (1, 0)) hx
    have h2 := congrArg (fun g => g (0, 1)) hx
    ext
    · simpa [T] using h1
    · simpa [T] using h2
  exact ⟨T.linearEquivOfInjective hT Subspace.dual_finrank_eq.symm, fun x x' y y' => rfl⟩

/-- Drill `dev.lin.dual.second.baskets-and-prices/which-maps-can-fit`. The five lines are the five
options. For the maps `x ↦ 0`, `(x, y) ↦ x` and `x ↦ 5x` no choice of the isomorphisms makes them fit.
The map `x ↦ (x, 0)` fits for some choice, and `x ↦ -x` for every one.
Then the reasons: a map that fits is injective, for all real spaces, and the first and the third map are
not injective. For `x ↦ 5x` and any `φ₁` one gets `25φ₁`. And the isomorphisms with `φ₁(x)(y) = xy` and
`φ₂(x, x')(y, y') = xy + x'y'` exist, and `x ↦ (x, 0)` fits any two of this form. -/
theorem which_maps_can_fit.{u, v} :
    ((¬ ∃ φ₁ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ, Fits φ₁ φ₁ (0 : ℝ →ₗ[ℝ] ℝ)) ∧
      (∃ (φ₁ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ) (φ₂ : (ℝ × ℝ) ≃ₗ[ℝ] Dual ℝ (ℝ × ℝ)),
        Fits φ₁ φ₂ (LinearMap.inl ℝ ℝ ℝ)) ∧
      (¬ ∃ (φ₁ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ) (φ₂ : (ℝ × ℝ) ≃ₗ[ℝ] Dual ℝ (ℝ × ℝ)),
        Fits φ₂ φ₁ (LinearMap.fst ℝ ℝ ℝ)) ∧
      ((∃ φ₁ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ, Fits φ₁ φ₁ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ∧
        ∀ φ₁ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ, Fits φ₁ φ₁ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ∧
      (¬ ∃ φ₁ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ, Fits φ₁ φ₁ ((5 : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ))) ∧
    ((∀ {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
        (φV : V ≃ₗ[ℝ] Dual ℝ V) (φW : W ≃ₗ[ℝ] Dual ℝ W) (f : V →ₗ[ℝ] W),
        Fits φV φW f → Function.Injective f) ∧
      ¬ Function.Injective (0 : ℝ →ₗ[ℝ] ℝ) ∧ ¬ Function.Injective (LinearMap.fst ℝ ℝ ℝ)) ∧
    (∀ φ₁ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ,
      ((5 : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ).dualMap ∘ₗ φ₁.toLinearMap ∘ₗ
        ((5 : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) = (25 : ℝ) • φ₁.toLinearMap) ∧
    ((∃ φ₁ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ, ∀ x y, φ₁ x y = x * y) ∧
      (∃ φ₂ : (ℝ × ℝ) ≃ₗ[ℝ] Dual ℝ (ℝ × ℝ),
        ∀ x x' y y', φ₂ (x, x') (y, y') = x * y + x' * y') ∧
      ∀ (φ₁ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ) (φ₂ : (ℝ × ℝ) ≃ₗ[ℝ] Dual ℝ (ℝ × ℝ)),
        (∀ x y, φ₁ x y = x * y) → (∀ x x' y y', φ₂ (x, x') (y, y') = x * y + x' * y') →
        Fits φ₁ φ₂ (LinearMap.inl ℝ ℝ ℝ)) := by
  have h0 : ¬ Function.Injective (0 : ℝ →ₗ[ℝ] ℝ) := fun h =>
    zero_ne_one (h (show (0 : ℝ →ₗ[ℝ] ℝ) 0 = (0 : ℝ →ₗ[ℝ] ℝ) 1 from rfl))
  have hfst : ¬ Function.Injective (LinearMap.fst ℝ ℝ ℝ) := fun h => by
    have := @h (0, 0) (0, 1) rfl
    simp at this
  have hneg : ∀ φ₁ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ, Fits φ₁ φ₁ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) := fun φ₁ =>
    (fits_iff _ _ _).2 fun x y => by simp
  have h25 : ∀ φ₁ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ,
      ((5 : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ).dualMap ∘ₗ φ₁.toLinearMap ∘ₗ
        ((5 : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) = (25 : ℝ) • φ₁.toLinearMap := fun φ₁ => by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change φ₁ ((5 : ℝ) • x) ((5 : ℝ) • y) = 25 * φ₁ x y
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hinl : ∀ (φ₁ : ℝ ≃ₗ[ℝ] Dual ℝ ℝ) (φ₂ : (ℝ × ℝ) ≃ₗ[ℝ] Dual ℝ (ℝ × ℝ)),
      (∀ x y, φ₁ x y = x * y) → (∀ x x' y y', φ₂ (x, x') (y, y') = x * y + x' * y') →
      Fits φ₁ φ₂ (LinearMap.inl ℝ ℝ ℝ) := fun φ₁ φ₂ a c => (fits_iff _ _ _).2 fun x y => by
    rw [LinearMap.inl_apply, LinearMap.inl_apply, a, c, mul_zero, add_zero]
  obtain ⟨p, hp⟩ := exists_line
  obtain ⟨q, hq⟩ := exists_plane
  refine ⟨⟨fun ⟨φ₁, h⟩ => h0 h.injective, ⟨p, q, hinl p q hp hq⟩,
    fun ⟨φ₁, φ₂, h⟩ => hfst h.injective, ⟨⟨p, hneg p⟩, hneg⟩, fun ⟨φ₁, h⟩ => ?_⟩,
    ⟨fun _ _ _ h => h.injective, h0, hfst⟩, h25, ⟨p, hp⟩, ⟨q, hq⟩, hinl⟩
  have h1 : φ₁ 1 = 0 := by
    refine LinearMap.ext fun y => ?_
    have h2 : 25 * φ₁ 1 y = φ₁ 1 y := congrArg (fun T => T 1 y) ((h25 φ₁).symm.trans h)
    change φ₁ 1 y = 0
    linarith
  exact one_ne_zero (φ₁.map_eq_zero_iff.1 h1)

/-! ### Without a finite basis -/

/-- Drill `dev.lin.dual.second.baskets-and-prices/same-evaluation`. The answer is no, over every field
and in every dimension, so in infinite dimension too: no two different vectors have the same value at
every functional. The reason of the drill: if `v ≠ w`, then `v - w` is a member of some basis of `V`, and
some functional has the value `1` at `v - w`. Every such functional tells `v` and `w` apart. -/
theorem same_evaluation {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    (¬ ∃ v w : V, v ≠ w ∧ ∀ f : Dual K V, f v = f w) ∧
    ∀ v w : V, v ≠ w →
      (∃ (s : Set V) (b : Basis s K V) (i : s), b i = v - w) ∧
      (∃ f : Dual K V, f (v - w) = 1) ∧ ∀ f : Dual K V, f (v - w) = 1 → f v ≠ f w := by
  have h : ∀ v w : V, v ≠ w →
      (∃ (s : Set V) (b : Basis s K V) (i : s), b i = v - w) ∧
      (∃ f : Dual K V, f (v - w) = 1) ∧ ∀ f : Dual K V, f (v - w) = 1 → f v ≠ f w := by
    intro v w hvw
    have hb : ∃ (s : Set V) (b : Basis s K V) (i : s), b i = v - w := by
      have hi : LinearIndepOn K id ({v - w} : Set V) :=
        LinearIndepOn.singleton (v := id) (sub_ne_zero.2 hvw)
      exact ⟨_, Basis.extend hi, ⟨v - w, hi.subset_extend _ rfl⟩, by simp⟩
    refine ⟨hb, ?_, fun f hf he => ?_⟩
    · obtain ⟨s, b, i, hi⟩ := hb
      exact ⟨b.coord i, by rw [← hi]; simp⟩
    · rw [map_sub, he, sub_self] at hf
      exact zero_ne_one hf
  refine ⟨?_, h⟩
  rintro ⟨v, w, hvw, hf⟩
  obtain ⟨-, ⟨f, h1⟩, h2⟩ := h v w hvw
  exact h2 f h1 (hf f)

/-- The functional `p ↦ p(1)` on the polynomials with rational coefficients. -/
noncomputable def atOne : Dual ℚ ℚ[X] := Polynomial.leval 1

/-- Drill `dev.lin.dual.second.baskets-and-prices/zero-at-all-coordinates`. The answer is no: there is a
functional `Φ ≠ 0` on the dual space of the polynomials that is `0` at every functional "coefficient of
`xⁿ`" (`lcoeff ℚ n`). The reasons: `p ↦ p(1)` is no combination of these functionals, so they do not span
the dual space. So `Φ` can be chosen with the value `1` at `p ↦ p(1)`. And no such `Φ` is the evaluation
at a polynomial. -/
theorem zero_at_all_coordinates :
    (¬ ∀ Φ : Dual ℚ (Dual ℚ ℚ[X]), (∀ n, Φ (lcoeff ℚ n) = 0) → Φ = 0) ∧
    (∀ p : ℚ[X], atOne p = p.eval 1) ∧
    atOne ∉ Submodule.span ℚ (Set.range (lcoeff ℚ)) ∧
    Submodule.span ℚ (Set.range (lcoeff ℚ)) ≠ ⊤ ∧
    (∃ Φ : Dual ℚ (Dual ℚ ℚ[X]), (∀ n, Φ (lcoeff ℚ n) = 0) ∧ Φ atOne = 1) ∧
    ∀ Φ : Dual ℚ (Dual ℚ ℚ[X]), (∀ n, Φ (lcoeff ℚ n) = 0) → Φ atOne = 1 →
      ¬ ∃ p : ℚ[X], ∀ f : Dual ℚ ℚ[X], Φ f = f p := by
  have h1 : ∀ p : ℚ[X], atOne p = p.eval 1 := fun p => rfl
  have hs : ∀ g ∈ Submodule.span ℚ (Set.range (lcoeff ℚ)),
      ∃ N : ℕ, ∀ n, N ≤ n → g (X ^ n) = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      exact ⟨m + 1, fun n hn => by
        rw [lcoeff_apply, coeff_X_pow, ite_eq_right (by omega)]⟩
    | zero => exact ⟨0, fun _ _ => rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨M, hM⟩ := hx
      obtain ⟨N, hN⟩ := hy
      exact ⟨max M N, fun n hn => by
        rw [LinearMap.add_apply, hM n (le_trans (le_max_left _ _) hn),
          hN n (le_trans (le_max_right _ _) hn), add_zero]⟩
    | smul a x _ hx =>
      obtain ⟨M, hM⟩ := hx
      exact ⟨M, fun n hn => by rw [LinearMap.smul_apply, hM n hn, smul_zero]⟩
  have hn : atOne ∉ Submodule.span ℚ (Set.range (lcoeff ℚ)) := fun h => by
    obtain ⟨N, hN⟩ := hs _ h
    have := hN N le_rfl
    rw [h1] at this
    simp at this
  have hΦ : ∃ Φ : Dual ℚ (Dual ℚ ℚ[X]), (∀ n, Φ (lcoeff ℚ n) = 0) ∧ Φ atOne = 1 := by
    obtain ⟨Ψ, hne, hle⟩ := Submodule.exists_le_ker_of_notMem hn
    refine ⟨(Ψ atOne)⁻¹ • Ψ, fun n => ?_, ?_⟩
    · have : Ψ (lcoeff ℚ n) = 0 := hle (Submodule.subset_span ⟨n, rfl⟩)
      rw [LinearMap.smul_apply, this, smul_zero]
    · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne]
  refine ⟨fun h => ?_, h1, hn, fun h => hn (h ▸ Submodule.mem_top), hΦ, ?_⟩
  · obtain ⟨Φ, h0, h2⟩ := hΦ
    rw [h Φ h0] at h2
    exact zero_ne_one h2
  · rintro Φ h0 h2 ⟨p, hp⟩
    have : p = 0 := leadingCoeff_eq_zero.1 <| by
      rw [leadingCoeff, ← lcoeff_apply, ← hp, h0]
    rw [hp, this, map_zero] at h2
    exact zero_ne_one h2

end Arche.Drills.Items.BasketsAndPrices
