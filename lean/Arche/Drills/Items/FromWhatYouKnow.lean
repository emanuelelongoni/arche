import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.FromWhatYouKnow

/-!
Certificates for the drills of `library/drills/dev.lin.rank.factor.from-what-you-know.yaml`.

`R ∘ₗ T` is the composition in which `T` acts first. "Can be computed" is read in the widest sense:
the options that are wrong cannot be found by any function of what one is told, linear or not, and the
options that are right are found by a linear one.
-/

/-! ### Can it be computed? -/

/-- `q x y z` can be computed from `x - y` and `y - z`: some function, linear or not, finds it for all
rational `x, y, z`. -/
def Computable (q : ℚ → ℚ → ℚ → ℚ) : Prop :=
  ∃ f : ℚ × ℚ → ℚ, ∀ x y z, q x y z = f (x - y, y - z)

/-- `q x y z` can be computed from `x - y` and `y - z` by a linear map. -/
def LinearlyComputable (q : ℚ → ℚ → ℚ → ℚ) : Prop :=
  ∃ f : ℚ × ℚ →ₗ[ℚ] ℚ, ∀ x y z, q x y z = f (x - y, y - z)

/-- A sum `ax + by + cz` can be computed from the two differences, by any function whatever, exactly
if `a + b + c = 0`. -/
theorem computable_iff (a b c : ℚ) :
    Computable (fun x y z => a * x + b * y + c * z) ↔ a + b + c = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    have h0 := hf 0 0 0
    have h1 := hf 1 1 1
    norm_num at h0 h1
    rw [h1, ← h0]
  · intro h
    exact ⟨fun p => a * p.1 - c * p.2, fun x y z => by linear_combination y * h⟩

/-- The same for linear maps. So what can be computed at all can be computed linearly. -/
theorem linearlyComputable_iff (a b c : ℚ) :
    LinearlyComputable (fun x y z => a * x + b * y + c * z) ↔ a + b + c = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    exact (computable_iff a b c).1 ⟨f, hf⟩
  · intro h
    refine ⟨a • LinearMap.fst ℚ ℚ ℚ - c • LinearMap.snd ℚ ℚ ℚ, fun x y z => ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      smul_eq_mul]
    linear_combination y * h

/-- Drill `dev.lin.rank.factor.from-what-you-know/what-can-be-found`. From `x - y` and `y - z` one can
compute `x - z` (option 0), `x - 2y + z` (option 2) and `2x - y - z` (option 3), by linear maps. No
function whatever finds `x + y + z` (option 1) or `y` (option 4). Both differences are `0` exactly for
`x = y = z`. A sum `ax + by + cz` can be computed exactly if it is `0` for all `x = y = z`, that is,
exactly if `a + b + c = 0`. The last part has the three formulas. -/
theorem what_can_be_found :
    (LinearlyComputable (fun x _ z => x - z) ∧
      ¬ Computable (fun x y z => x + y + z) ∧
      LinearlyComputable (fun x y z => x - 2 * y + z) ∧
      LinearlyComputable (fun x y z => 2 * x - y - z) ∧
      ¬ Computable (fun _ y _ => y)) ∧
    (∀ x y z : ℚ, (x - y = 0 ∧ y - z = 0) ↔ (x = y ∧ y = z)) ∧
    (∀ a b c : ℚ,
      (Computable (fun x y z => a * x + b * y + c * z) ↔ ∀ t : ℚ, a * t + b * t + c * t = 0) ∧
      (Computable (fun x y z => a * x + b * y + c * z) ↔ a + b + c = 0) ∧
      (LinearlyComputable (fun x y z => a * x + b * y + c * z) ↔ a + b + c = 0)) ∧
    (∀ x y z : ℚ, x - z = (x - y) + (y - z) ∧ x - 2 * y + z = (x - y) - (y - z) ∧
      2 * x - y - z = 2 * (x - y) + (y - z)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, fun a b c =>
    ⟨?_, computable_iff a b c, linearlyComputable_iff a b c⟩, fun x y z => ⟨?_, ?_, ?_⟩⟩
  · convert (linearlyComputable_iff 1 0 (-1)).2 (by norm_num) using 4; ring
  · rintro ⟨f, hf⟩
    have h0 := hf 0 0 0
    have h1 := hf 1 1 1
    norm_num at h0 h1
    rw [← h0] at h1
    norm_num at h1
  · convert (linearlyComputable_iff 1 (-2) 1).2 (by norm_num) using 4; ring
  · convert (linearlyComputable_iff 2 (-1) (-1)).2 (by norm_num) using 4; ring
  · rintro ⟨f, hf⟩
    have h0 := hf 0 0 0
    have h1 := hf 1 1 1
    norm_num at h0 h1
    rw [← h0] at h1
    norm_num at h1
  · intro x y z
    rw [sub_eq_zero, sub_eq_zero]
  · rw [computable_iff]
    constructor
    · intro h t; linear_combination t * h
    · intro h; linear_combination h 1
  all_goals ring

/-- Drill `dev.lin.rank.factor.from-what-you-know/the-weights`. For fixed rational numbers `r` and `s`
the equation `x + 4y + 3z = r(x + y) + s(y + z)` holds for all rational `x, y, z` exactly if `r = 1` and
`s = 3`. The numbers in front of `x`, `y`, `z` on the right are `r`, `r + s`, `s`. -/
theorem the_weights :
    (∀ r s : ℚ, (∀ x y z : ℚ, x + 4 * y + 3 * z = r * (x + y) + s * (y + z)) ↔ r = 1 ∧ s = 3) ∧
    (∀ r s x y z : ℚ, r * (x + y) + s * (y + z) = r * x + (r + s) * y + s * z) ∧
    (1 + 3 : ℚ) = 4 := by
  refine ⟨fun r s => ⟨fun h => ⟨?_, ?_⟩, ?_⟩, fun r s x y z => by ring, by norm_num⟩
  · linear_combination -h 1 0 0
  · linear_combination -h 0 0 1
  · rintro ⟨rfl, rfl⟩ x y z; ring

/-- Drill `dev.lin.rank.factor.from-what-you-know/how-free-is-r`. Let `S = R ∘ T`, for vector spaces of
any dimension over any field.
If `T` is surjective, then `R` is the only such map, even among all functions from `Y` to `Z`.
If `T` is not surjective and `Z ≠ {0}`, there is another linear map `R'` with `S = R' ∘ T`.
For any `T` and any complement `C` of the image of `T`, the values on `C` can be prescribed by any
linear map `g`, and then there is exactly one such `R'`. -/
theorem how_free_is_r {K V Y Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y]
    [Module K Y] [AddCommGroup Z] [Module K Z] (T : V →ₗ[K] Y) (S : V →ₗ[K] Z) (R : Y →ₗ[K] Z)
    (hR : S = R ∘ₗ T) :
    (Function.Surjective T →
      (∀ R' : Y →ₗ[K] Z, S = R' ∘ₗ T → R' = R) ∧
      (∀ f : Y → Z, (∀ v, S v = f (T v)) → f = R)) ∧
    (¬ Function.Surjective T → Nontrivial Z → ∃ R' : Y →ₗ[K] Z, S = R' ∘ₗ T ∧ R' ≠ R) ∧
    (∀ C : Submodule K Y, IsCompl (LinearMap.range T) C → ∀ g : C →ₗ[K] Z,
      ∃! R' : Y →ₗ[K] Z, S = R' ∘ₗ T ∧ ∀ c : C, R' c = g c) := by
  have all : Function.Surjective T → ∀ f : Y → Z, (∀ v, S v = f (T v)) → f = R := by
    intro hT f hf
    funext y
    obtain ⟨v, rfl⟩ := hT y
    rw [← hf, hR, LinearMap.comp_apply]
  refine ⟨fun hT => ⟨fun R' h => ?_, all hT⟩, fun hT hZ => ?_, fun C hC g => ?_⟩
  · exact DFunLike.coe_injective (all hT R' fun v => by rw [h, LinearMap.comp_apply])
  · obtain ⟨y, hy⟩ := not_forall.1 hT
    obtain ⟨z, hz⟩ := exists_ne (0 : Z)
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem (p := LinearMap.range T) (v := y) hy
    refine ⟨R + f.smulRight z, ?_, fun h => ?_⟩
    · ext v
      have : f (T v) = 0 := hle ⟨v, rfl⟩
      simp [hR, this]
    · have h' := LinearMap.congr_fun h y
      simp [hf, hz] at h'
  · refine ⟨LinearMap.ofIsCompl hC (R.domRestrict _) g, ⟨?_, ?_⟩, ?_⟩
    · ext v
      have := LinearMap.ofIsCompl_apply_left (φ := R.domRestrict (LinearMap.range T)) (ψ := g) hC
        ⟨T v, v, rfl⟩
      simp only [LinearMap.domRestrict_apply] at this
      rw [LinearMap.comp_apply, this, hR, LinearMap.comp_apply]
    · intro c
      exact LinearMap.ofIsCompl_apply_right hC c
    · rintro R' ⟨h1, h2⟩
      refine (LinearMap.ofIsCompl_eq hC ?_ fun c => (h2 c).symm).symm
      rintro ⟨_, v, rfl⟩
      have := LinearMap.congr_fun (hR.symm.trans h1) v
      simpa using this

/-! ### Can it be made? -/

/-- The map `T(a, b) = (a, b, a + b)`. -/
def sumMap : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ × ℚ where
  toFun p := (p.1, p.2, p.1 + p.2)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; congr 2; ring
  map_smul' r p := by simp [mul_add]

/-- The linear map `S(z) = (z·p, z·q, z·r)`. -/
def order (p q r : ℚ) : ℚ →ₗ[ℚ] ℚ × ℚ × ℚ := LinearMap.toSpanSingleton ℚ _ (p, q, r)

/-- `S(z) = (zp, zq, zr)` is `T ∘ R` for a linear `R` exactly if `r = p + q`. -/
theorem order_iff (p q r : ℚ) :
    (∃ R : ℚ →ₗ[ℚ] ℚ × ℚ, order p q r = sumMap ∘ₗ R) ↔ r = p + q := by
  constructor
  · rintro ⟨R, hR⟩
    have h := LinearMap.congr_fun hR 1
    simp only [order, sumMap, LinearMap.toSpanSingleton_apply, one_smul, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
    rw [h.2.2, ← h.1, ← h.2.1]
  · rintro rfl
    refine ⟨LinearMap.toSpanSingleton ℚ _ (p, q), LinearMap.ext fun z => ?_⟩
    simp [order, sumMap, mul_add]

/-- Drill `dev.lin.rank.factor.from-what-you-know/which-orders`. With `T(a, b) = (a, b, a + b)` there is a
linear `R` with `S = T ∘ R` for `S(z) = (z, z, 2z)` (option 0) and `S(z) = (z, -z, 0)` (option 2), and
there is none for `S(z) = (z, z, z)` (option 1) and `S(z) = (0, 0, z)` (option 3). The second part says
that `S` is given by these formulas. The image of `T` consists of the vectors whose third entry is the
sum of the other two; this is so for `(z, z, 2z)` and `(z, -z, 0)` for all `z`, and not for `(1, 1, 1)`
and `(0, 0, 1)`. -/
theorem which_orders :
    ((∃ R : ℚ →ₗ[ℚ] ℚ × ℚ, order 1 1 2 = sumMap ∘ₗ R) ∧
      (¬ ∃ R : ℚ →ₗ[ℚ] ℚ × ℚ, order 1 1 1 = sumMap ∘ₗ R) ∧
      (∃ R : ℚ →ₗ[ℚ] ℚ × ℚ, order 1 (-1) 0 = sumMap ∘ₗ R) ∧
      (¬ ∃ R : ℚ →ₗ[ℚ] ℚ × ℚ, order 0 0 1 = sumMap ∘ₗ R)) ∧
    ((∀ a b : ℚ, sumMap (a, b) = (a, b, a + b)) ∧
      (∀ z : ℚ, order 1 1 2 z = (z, z, 2 * z) ∧ order 1 1 1 z = (z, z, z) ∧
        order 1 (-1) 0 z = (z, -z, 0) ∧ order 0 0 1 z = (0, 0, z))) ∧
    (∀ p q r : ℚ, (p, q, r) ∈ LinearMap.range sumMap ↔ r = p + q) ∧
    ((∀ z : ℚ, (z, z, 2 * z) ∈ LinearMap.range sumMap ∧ (z, -z, 0) ∈ LinearMap.range sumMap) ∧
      ((1, 1, 1) : ℚ × ℚ × ℚ) ∉ LinearMap.range sumMap ∧
      ((0, 0, 1) : ℚ × ℚ × ℚ) ∉ LinearMap.range sumMap) := by
  have im : ∀ p q r : ℚ, (p, q, r) ∈ LinearMap.range sumMap ↔ r = p + q := by
    intro p q r
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      simp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
      rw [← h.1, ← h.2.1, h.2.2]
    · rintro rfl
      exact ⟨(p, q), rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨fun a b => rfl, fun z => ?_⟩, im, fun z => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [order_iff]; norm_num
  · rw [order_iff]; norm_num
  · rw [order_iff]; norm_num
  · rw [order_iff]; norm_num
  · simp [order, mul_comm]
  · rw [im]; ring
  · rw [im]; ring
  · rw [im]; norm_num
  · rw [im]; norm_num

/-- The linear maps `R` with `T(R(y)) = y` for all `y` correspond to the choices of one original for each
vector of a basis of `Y`. -/
noncomputable def planEquiv {K V Y ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] (T : V →ₗ[K] Y) (b : Module.Basis ι K Y) :
    {R : Y →ₗ[K] V // ∀ y, T (R y) = y} ≃ (∀ i, {v : V // T v = b i}) where
  toFun R i := ⟨R.1 (b i), R.2 _⟩
  invFun c := ⟨b.constr K fun i => (c i).1, fun y => by
    have : T ∘ₗ b.constr K (fun i => (c i).1) = LinearMap.id :=
      b.ext fun i => by simp [Module.Basis.constr_basis, (c i).2]
    exact LinearMap.congr_fun this y⟩
  left_inv R := Subtype.ext (b.ext fun i => by simp [Module.Basis.constr_basis])
  right_inv c := funext fun i => Subtype.ext (by simp [Module.Basis.constr_basis])

/-- Drill `dev.lin.rank.factor.from-what-you-know/number-of-plans`. Let `T : V → Y` be linear and
surjective, over any field with `2` elements, with `dim V = 3` and `dim Y = 2`. Then every `y` has
exactly `2` originals, and there are exactly `4` linear maps `R` with `T(R(y)) = y` for all `y`. The
kernel has dimension `1` and `2` elements. For every basis of `Y`, each choice of one original for
each of its two vectors belongs to exactly one such `R`. The last part says that there is such a `T`. -/
theorem number_of_plans :
    (∀ {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y],
      Nat.card K = 2 → Module.finrank K V = 3 → Module.finrank K Y = 2 →
      ∀ T : V →ₗ[K] Y, Function.Surjective T →
        ((∀ y, Nat.card {v : V // T v = y} = 2) ∧
          Nat.card {R : Y →ₗ[K] V // ∀ y, T (R y) = y} = 4) ∧
        (Module.finrank K (LinearMap.ker T) = 1 ∧ Nat.card (LinearMap.ker T) = 2) ∧
        (∀ (b : Module.Basis (Fin 2) K Y) (c : ∀ i, {v : V // T v = b i}),
          ∃! R : Y →ₗ[K] V, (∀ y, T (R y) = y) ∧ ∀ i, R (b i) = c i)) ∧
    (∃ T : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2), Function.Surjective T ∧
      Nat.card (ZMod 2) = 2 ∧ Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 ∧
      Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2) := by
  constructor
  · intro K V Y _ _ _ _ _ hK hV hY T hT
    have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional K Y := Module.finite_of_finrank_pos (by omega)
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have hk : Module.finrank K (LinearMap.ker T) = 1 := by
      have := T.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hT, finrank_top] at this
      omega
    have hc : Nat.card (LinearMap.ker T) = 2 := by
      rw [Module.natCard_eq_pow_finrank (K := K), hK, hk, pow_one]
    have hf : ∀ y, Nat.card {v : V // T v = y} = 2 := by
      intro y
      obtain ⟨w, rfl⟩ := hT y
      rw [← hc]
      refine Nat.card_congr ⟨fun v => ⟨v.1 - w, by simp [v.2]⟩, fun k => ⟨k.1 + w, ?_⟩,
        fun v => Subtype.ext (by simp), fun k => Subtype.ext (by simp)⟩
      have : T k.1 = 0 := k.2
      simp [this]
    refine ⟨⟨hf, ?_⟩, ⟨hk, hc⟩, fun b c => ?_⟩
    · let b : Module.Basis (Fin 2) K Y := Module.finBasisOfFinrankEq K Y hY
      rw [Nat.card_congr (planEquiv T b), Nat.card_pi]
      simp [hf]
    · refine ⟨((planEquiv T b).symm c).1, ⟨((planEquiv T b).symm c).2, fun i => ?_⟩, ?_⟩
      · exact congrArg Subtype.val (congrFun ((planEquiv T b).apply_symm_apply c) i)
      · rintro R ⟨h1, h2⟩
        have : planEquiv T b ⟨R, h1⟩ = c := funext fun i => Subtype.ext (h2 i)
        rw [← this, Equiv.symm_apply_apply]
  · refine ⟨LinearMap.funLeft (ZMod 2) (ZMod 2) Fin.castSucc, ?_, by simp, by simp, by simp⟩
    exact LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castSucc_injective 2)

/-! ### Undo it -/

/-- Drill `dev.lin.rank.factor.from-what-you-know/undo-afterwards`. Let `T(x) = (3x, 2x)` and
`R(a, b) = a + βb`. Then `R(T(x)) = x` for all `x` exactly if `β = -1`, and in this case `R(5, 3) = 2`.
The vector `(5, 3)` is not a value of `T`. The first part says that `T` and `R` are linear maps with
these formulas. -/
theorem undo_afterwards :
    ∃ (T : ℚ →ₗ[ℚ] ℚ × ℚ) (R : ℚ → ℚ × ℚ →ₗ[ℚ] ℚ),
      ((∀ x, T x = (3 * x, 2 * x)) ∧ ∀ β a b, R β (a, b) = a + β * b) ∧
      (∀ β, (∀ x, R β (T x) = x) ↔ β = -1) ∧
      (∀ β, (∀ x, R β (T x) = x) → R β (5, 3) = 2) ∧
      (∀ β x, R β (T x) = 3 * x + 2 * β * x) ∧
      ∀ x, T x ≠ (5, 3) := by
  have hT : ∀ x : ℚ, LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (3, 2) x = (3 * x, 2 * x) := by
    intro x; simp [mul_comm]
  have hR : ∀ β a b : ℚ, (LinearMap.fst ℚ ℚ ℚ + β • LinearMap.snd ℚ ℚ ℚ) (a, b) = a + β * b := by
    intro β a b; simp
  have key : ∀ β : ℚ, (∀ x, (LinearMap.fst ℚ ℚ ℚ + β • LinearMap.snd ℚ ℚ ℚ)
      (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (3, 2) x) = x) ↔ β = -1 := by
    intro β
    simp only [hT, hR]
    constructor
    · intro h; linear_combination h 1 / 2
    · rintro rfl x; ring
  refine ⟨LinearMap.toSpanSingleton ℚ _ (3, 2), fun β => LinearMap.fst ℚ ℚ ℚ + β • LinearMap.snd ℚ ℚ ℚ,
    ⟨hT, hR⟩, key, fun β h => ?_, fun β x => ?_, fun x h => ?_⟩
  · rw [(key β).1 h, hR]; norm_num
  · rw [hT, hR]; ring
  · rw [hT, Prod.mk.injEq] at h
    linarith [h.1, h.2]

/-- Moving a sequence one place to the right, with `0` in front. -/
def right (K : Type*) [Field K] : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun a n := Nat.casesOn n 0 a
  map_add' a b := by ext n; cases n <;> simp
  map_smul' r a := by ext n; cases n <;> simp

/-- Moving a sequence one place to the left, so that the first entry is lost. -/
def left (K : Type*) [Field K] : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun a n := a (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Drill `dev.lin.rank.factor.from-what-you-know/one-side-enough`. Let `R(T(v)) = v` for all `v`, over
any field.
Then `T` is injective, and if it is surjective (option 0), then `T(R(y)) = y` for all `y`, and `R` is the
inverse of `T`. If `dim V = dim Y = 4` (option 2), then `T` is surjective and the same follows.
It does not follow for spaces of finite dimension in general (option 1), nor for `V = Y` in general
(option 3). This is so over every field `K`. The examples are `T(x) = (x, 0)` and `R(a, b) = a`, where
`T(R(0, 1)) = 0`, and for sequences the move to the right as `T` and the move to the left as `R`. -/
theorem one_side_enough.{u, v, w, x} :
    (∀ {K : Type u} {V : Type v} {Y : Type w} [Field K]
      [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
      (T : V →ₗ[K] Y) (R : Y →ₗ[K] V), (∀ v, R (T v) = v) →
        Function.Injective T ∧
        (Function.Surjective T → (∀ y, T (R y) = y) ∧
          ∃ e : V ≃ₗ[K] Y, (∀ v, e v = T v) ∧ ∀ y, e.symm y = R y) ∧
        (Module.finrank K V = 4 → Module.finrank K Y = 4 →
          Function.Surjective T ∧ ∀ y, T (R y) = y)) ∧
    (∀ (K : Type x) [Field K],
      (¬ ∀ (V Y : Type x) [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
        [FiniteDimensional K V] [FiniteDimensional K Y] (T : V →ₗ[K] Y) (R : Y →ₗ[K] V),
        (∀ v, R (T v) = v) → ∀ y, T (R y) = y) ∧
      (¬ ∀ (V : Type x) [AddCommGroup V] [Module K V] (T R : V →ₗ[K] V),
        (∀ v, R (T v) = v) → ∀ y, T (R y) = y)) ∧
    (∀ (K : Type x) [Field K],
      ((∀ x : K, LinearMap.fst K K K (LinearMap.inl K K K x) = x) ∧
        (∀ x : K, LinearMap.inl K K K x = (x, 0)) ∧
        LinearMap.inl K K K (LinearMap.fst K K K (0, 1)) = 0 ∧ ((0, 1) : K × K) ≠ 0) ∧
      ((∀ a, left K (right K a) = a) ∧
        ∀ a, right K (left K a) = a ↔ a 0 = 0)) := by
  have seq : ∀ (K : Type x) [Field K], (∀ a, left K (right K a) = a) ∧
      ∀ a, right K (left K a) = a ↔ a 0 = 0 := by
    intro K _
    refine ⟨fun a => rfl, fun a => ⟨fun h => (congrFun h 0).symm, fun h => ?_⟩⟩
    funext n
    cases n with
    | zero => exact h.symm
    | succ n => rfl
  refine ⟨?_, fun K _ => ⟨fun h => ?_, fun h => ?_⟩, fun K _ => ⟨by simp, seq K⟩⟩
  · intro K V Y _ _ _ _ _ T R h
    have inj : Function.Injective T := Function.LeftInverse.injective h
    have key : Function.Surjective T → ∀ y, T (R y) = y := by
      intro hT y
      obtain ⟨v, rfl⟩ := hT y
      rw [h]
    refine ⟨inj, fun hT => ⟨key hT, ?_⟩, fun hV hY => ?_⟩
    · exact ⟨LinearEquiv.ofLinearMap T R (LinearMap.ext (key hT)) (LinearMap.ext h),
        fun _ => rfl, fun _ => rfl⟩
    · have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
      have : FiniteDimensional K Y := Module.finite_of_finrank_pos (by omega)
      have hT := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hV.trans hY.symm)).1 inj
      exact ⟨hT, key hT⟩
  · have := h K (K × K) (LinearMap.inl K K K) (LinearMap.fst K K K) (fun x => rfl) (0, 1)
    simp at this
  · have := ((seq K).2 fun _ => 1).1 (h (ℕ → K) (right K) (left K) (seq K).1 fun _ => 1)
    exact one_ne_zero this

end Arche.Drills.Items.FromWhatYouKnow
