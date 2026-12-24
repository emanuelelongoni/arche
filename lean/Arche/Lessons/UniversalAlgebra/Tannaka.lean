import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-! # A finite group is recovered from its representations

The proof looks at the functions on the group. Mathlib's own theorem on Tannaka duality is not
used. -/

namespace Arche.Lessons.UniversalAlgebra.Tannaka
open TensorProduct
universe u
variable (G K : Type u) [Group G] [Field K]

/-- A linear map `η_V` for each representation `V` of finite dimension, with the three properties:
it commutes with homomorphisms, respects tensor products, and is `1` on the trivial
representation `K`. -/
@[ext] structure Family where
  η : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    Representation K G V → V →ₗ[K] V
  natural : ∀ (V W : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K G V) (τ : Representation K G W) (f : V →ₗ[K] W),
    (∀ g v, f (ρ g v) = τ g (f v)) → f ∘ₗ η V ρ = η W τ ∘ₗ f
  tensor : ∀ (V W : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K G V) (τ : Representation K G W),
    η (V ⊗[K] W) (ρ.tprod τ) = TensorProduct.map (η V ρ) (η W τ)
  unit : η K (Representation.trivial K G K) = LinearMap.id

variable {G K}

/-- The space `A` of all functions on `G`, with `(ga)(x) = a(xg)`. -/
def fun_rep : Representation K G (G → K) where
  toFun g := LinearMap.funLeft K K (fun x => x * g)
  map_one' := by ext; simp [LinearMap.funLeft]
  map_mul' g h := by ext; simp [LinearMap.funLeft, mul_assoc]

@[simp] lemma fun_rep_apply (g : G) (a : G → K) (x : G) : fun_rep g a x = a (x * g) := rfl

section Steps
variable [Finite G] (F : Family G K)

/-- `η_A`. -/
def ηA : (G → K) →ₗ[K] (G → K) := F.η (G → K) fun_rep

/-- Step 1. `η_A` respects products, since the multiplication is a homomorphism `A ⊗ A → A`. -/
lemma ηA_mul (a b : G → K) : ηA F (a * b) = ηA F a * ηA F b := by
  have h := F.natural _ _ (fun_rep.tprod fun_rep) (fun_rep (G := G) (K := K))
    (LinearMap.mul' K (G → K)) (fun g v => by
      induction v with
      | add v w hv hw => simp only [map_add, hv, hw]
      | tmul a b => rfl)
  rw [F.tensor] at h
  exact (LinearMap.congr_fun h (a ⊗ₜ b)).symm

/-- Step 1. `η_A(1) = 1`, since the constant functions form the image of the trivial
representation. -/
lemma ηA_one : ηA F 1 = 1 := by
  let c : K →ₗ[K] (G → K) := LinearMap.toSpanSingleton K _ 1
  have h := F.natural _ _ (Representation.trivial K G K) fun_rep c (fun g v => by
    ext x; simp [c])
  rw [F.unit] at h
  have := LinearMap.congr_fun h 1
  simpa [c, ηA] using this.symm

/-- Step 2. There is a map `π : G → G` with `(η_A a)(x) = a(π(x))`. -/
lemma exists_point : ∃ π : G → G, ∀ a x, ηA F a x = a (π x) := by
  classical
  have := Fintype.ofFinite G
  suffices ∀ x, ∃ y, ∀ a, ηA F a x = a y by
    choose π h using this
    exact ⟨π, fun a x => h x a⟩
  intro x
  let χ : (G → K) →ₗ[K] K := LinearMap.proj x ∘ₗ ηA F
  let δ (y : G) : G → K := Pi.single y 1
  have mul (a b) : χ (a * b) = χ a * χ b := by simp [χ, ηA_mul]
  have one : χ 1 = 1 := by simp [χ, ηA_one]
  have expand (a : G → K) : a = ∑ y, a y • δ y := by
    ext z; simp [δ, Finset.sum_apply, Pi.single_apply]
  have square (y) : χ (δ y) * χ (δ y) = χ (δ y) := by
    rw [← mul]; congr 1; ext z; simp only [δ, Pi.mul_apply, Pi.single_apply]; split_ifs <;> simp
  have orth (y z) (h : y ≠ z) : χ (δ y) * χ (δ z) = 0 := by
    rw [← mul, show δ y * δ z = 0 by
      ext w
      simp only [δ, Pi.mul_apply, Pi.single_apply, Pi.zero_apply]
      by_cases e : w = y
      · rw [ite_eq_right (fun q => h (e.symm.trans q)), mul_zero]
      · rw [ite_eq_right e, zero_mul], map_zero]
  have total : ∑ y, χ (δ y) = 1 := by
    rw [← map_sum, ← one]; congr 1; ext z; simp [δ, Finset.sum_apply, Pi.single_apply]
  -- exactly one of the numbers `χ(δ_y)` is `1`
  obtain ⟨y, -, hy⟩ : ∃ y ∈ Finset.univ, χ (δ y) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [total]; exact one_ne_zero)
  have hy1 : χ (δ y) = 1 := mul_left_cancel₀ hy (by rw [square, mul_one])
  have hz (z) (h : z ≠ y) : χ (δ z) = 0 := (mul_eq_zero.mp (orth z y h)).resolve_right hy
  refine ⟨y, fun a => ?_⟩
  change χ a = a y
  conv_lhs => rw [expand a]
  rw [map_sum, Finset.sum_eq_single y (fun z _ h => by rw [map_smul, hz z h, smul_zero])
    (fun h => absurd (Finset.mem_univ y) h), map_smul, hy1, smul_eq_mul, mul_one]

/-- Step 3. With `g = π(1)` we have `η_A(a) = ga`. -/
lemma exists_element : ∃ g : G, ∀ a, ηA F a = fun_rep g a := by
  classical
  obtain ⟨π, hπ⟩ := exists_point F
  have eq (h x : G) : π (h * x) = h * π x := by
    -- `ℓ_h` commutes with the action and so with `η_A`
    let l : (G → K) →ₗ[K] (G → K) := LinearMap.funLeft K K (fun x => h * x)
    have n := F.natural _ _ fun_rep fun_rep l (fun g a => by
      ext x; simp [l, LinearMap.funLeft, mul_assoc])
    have all (a : G → K) : a (π (h * x)) = a (h * π x) := by
      have t := congrFun (LinearMap.congr_fun n a) x
      change ηA F a (h * x) = ηA F (l a) x at t
      rwa [hπ, hπ] at t
    have t := all (Pi.single (h * π x) (1 : K))
    rw [Pi.single_eq_same, Pi.single_apply] at t
    by_contra ne
    simp [ne] at t
  refine ⟨π 1, fun a => funext fun x => ?_⟩
  rw [hπ, fun_rep_apply, ← eq, mul_one]

/-- Step 4. `η_V(v) = gv` for every representation `V`. -/
lemma acts {g : G} (hg : ∀ a, ηA F a = fun_rep g a) (V : Type u) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Representation K G V) (v : V) : F.η V ρ v = ρ g v := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro l
  -- the homomorphism `c_λ(v)(x) = λ(xv)`
  let c : V →ₗ[K] (G → K) := LinearMap.pi fun x => l ∘ₗ ρ x
  have hc (h : G) (v : V) : c (ρ h v) = fun_rep h (c v) := by
    ext x; simp [c, map_mul]
  have n := LinearMap.congr_fun (F.natural _ _ ρ fun_rep c hc) v
  have t : c (F.η V ρ v) = c (ρ g v) := n.trans ((hg (c v)).trans (hc g v).symm)
  have t := congrFun t 1
  simp only [c, LinearMap.pi_apply, LinearMap.comp_apply, map_one, one_apply_eq_self] at t
  rw [map_sub, t, sub_self]

omit [Finite G] in
/-- Step 5. Elements that act in the same way on `A` are equal. -/
lemma unique {g g' : G} (h : ∀ a : G → K, fun_rep g a = fun_rep g' a) : g = g' := by
  classical
  have t := congrFun (h (Pi.single g 1)) 1
  simp only [fun_rep_apply, one_mul, Pi.single_eq_same, Pi.single_apply] at t
  by_contra ne
  simp [Ne.symm ne] at t
end Steps

/-! ## Step 5: the group of the families -/

/-- The action of `g` on all representations has the three properties. -/
def ofElement (g : G) : Family G K where
  η _ _ _ _ ρ := ρ g
  natural _ _ _ _ _ _ _ _ _ _ _ h := LinearMap.ext (h g)
  tensor _ _ _ _ _ _ _ _ _ _ := rfl
  unit := rfl

/-- Families are composed in each representation. -/
instance : Mul (Family G K) where
  mul F F' :=
    { η := fun V _ _ _ ρ => F.η V ρ ∘ₗ F'.η V ρ
      natural := fun V W _ _ _ _ _ _ ρ τ f h => by
        rw [← LinearMap.comp_assoc, F.natural V W ρ τ f h, LinearMap.comp_assoc,
          F'.natural V W ρ τ f h, LinearMap.comp_assoc]
      tensor := fun V W _ _ _ _ _ _ ρ τ => by
        rw [F.tensor, F'.tensor, TensorProduct.map_comp]
      unit := by rw [F.unit, F'.unit, LinearMap.id_comp] }

instance : One (Family G K) where
  one :=
    { η := fun _ _ _ _ _ => LinearMap.id
      natural := fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl
      tensor := fun _ _ _ _ _ _ _ _ _ _ => TensorProduct.map_id.symm
      unit := rfl }

lemma mul_η (F F' : Family G K) (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) : (F * F').η V ρ = F.η V ρ ∘ₗ F'.η V ρ := rfl

lemma one_η (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) : (1 : Family G K).η V ρ = LinearMap.id := rfl

instance : Monoid (Family G K) where
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

variable (G K)

/-- `grp.chars.tannaka.proof`. For a family with the three properties there is exactly one `g` such
that each `η_V` is the action of `g`; and `g ↦ (action of g on V)_V` is an isomorphism from `G` to
the families under composition, which so form a group. -/
theorem tannaka [Finite G] :
    (∀ F : Family G K, ∃! g : G, ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : Representation K G V) (v : V), F.η V ρ v = ρ g v) ∧
    (∀ F : Family G K, IsUnit F) ∧
    ∃ e : G ≃* Family G K, ∀ g, e g = ofElement g := by
  have ex (F : Family G K) : ∃! g : G, ∀ (V : Type u) [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (ρ : Representation K G V) (v : V), F.η V ρ v = ρ g v := by
    obtain ⟨g, hg⟩ := exists_element F
    refine ⟨g, fun V _ _ _ ρ v => acts F hg V ρ v, fun g' h => unique (K := K) fun a => ?_⟩
    rw [← h (G → K) fun_rep a]
    exact hg a
  let e : G →* Family G K :=
    { toFun := ofElement
      map_one' := by
        ext V _ _ _ ρ v
        exact LinearMap.congr_fun (map_one ρ) v
      map_mul' := fun g h => by
        ext V _ _ _ ρ v
        exact LinearMap.congr_fun (map_mul ρ g h) v }
  have bij : Function.Bijective e := by
    constructor
    · exact fun g g' h => unique (K := K) fun a =>
        congrArg (fun F : Family G K => F.η (G → K) fun_rep a) h
    · intro F
      obtain ⟨g, hg, -⟩ := ex F
      refine ⟨g, ?_⟩
      ext V _ _ _ ρ v
      exact (hg V ρ v).symm
  refine ⟨ex, fun F => ?_, MulEquiv.ofBijective e bij, fun _ => rfl⟩
  obtain ⟨g, rfl⟩ := bij.2 F
  exact (Group.isUnit g).map e

end Arche.Lessons.UniversalAlgebra.Tannaka
