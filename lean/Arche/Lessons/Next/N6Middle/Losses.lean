import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# What is lost in two steps

Certificate for `x.cat.middle.losses.solution`. The sequence of six kernels and cokernels
(`cat.abelian.quotients` (a)) is written out for linear maps. Mathlib's index of a linear map, its
theorem on the index of a composition and its Euler characteristic of exact sequences are not used.
-/

open Module Function

universe u₀ u₁ u₂ u₃

namespace Arche.Lessons.Next.N6Middle.Losses

/-! ### The sequence of `cat.abelian.quotients` (a) for modules -/

section Six

variable {R X Y Z : Type*} [Ring R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z] (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)

/-- The cokernel. -/
abbrev Coker (f : X →ₗ[R] Y) := Y ⧸ LinearMap.range f

/-- The inclusion of `ker f` in `ker gf`. -/
def d₁ : LinearMap.ker f →ₗ[R] LinearMap.ker (g ∘ₗ f) :=
  Submodule.inclusion (LinearMap.ker_le_ker_comp f g)

/-- The restriction of `f`. -/
def d₂ : LinearMap.ker (g ∘ₗ f) →ₗ[R] LinearMap.ker g :=
  (f ∘ₗ (LinearMap.ker (g ∘ₗ f)).subtype).codRestrict _ fun x => x.2

/-- The composition `ker g → Y → coker f`. -/
def d₃ : LinearMap.ker g →ₗ[R] Coker f := (LinearMap.range f).mkQ ∘ₗ (LinearMap.ker g).subtype

/-- The homomorphism induced by `g`. -/
def d₄ : Coker f →ₗ[R] Coker (g ∘ₗ f) :=
  (LinearMap.range f).mapQ _ g (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)

/-- The projection. -/
def d₅ : Coker (g ∘ₗ f) →ₗ[R] Coker g :=
  (LinearMap.range (g ∘ₗ f)).mapQ _ LinearMap.id (LinearMap.range_comp_le_range f g)

lemma d₄_mk (y : Y) : d₄ f g (Submodule.Quotient.mk y) = Submodule.Quotient.mk (g y) := rfl
lemma d₅_mk (z : Z) : d₅ f g (Submodule.Quotient.mk z) = Submodule.Quotient.mk z := rfl

/-- The sequence `0 → ker f → ker gf → ker g → coker f → coker gf → coker g → 0` is exact. -/
lemma six_exact : Injective (d₁ f g) ∧ Exact (d₁ f g) (d₂ f g) ∧ Exact (d₂ f g) (d₃ f g) ∧
    Exact (d₃ f g) (d₄ f g) ∧ Exact (d₄ f g) (d₅ f g) ∧ Surjective (d₅ f g) := by
  refine ⟨Submodule.inclusion_injective _, fun x => ⟨fun h => ?_, ?_⟩, fun y => ⟨fun h => ?_, ?_⟩,
    fun z => ⟨fun h => ?_, ?_⟩, fun w => ⟨fun h => ?_, ?_⟩, fun w => ?_⟩
  · exact ⟨⟨x.1, congrArg Subtype.val h⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext x.2
  · obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hx]
    exact y.2
  · rintro ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x.1, rfl⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    refine ⟨⟨y - f x, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hx.symm
    · refine (Submodule.Quotient.eq _).2 ⟨-x, ?_⟩
      change f (-x) = (y - f x) - y
      rw [map_neg]
      abel
  · rintro ⟨y, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨0, ?_⟩
    rw [map_zero]
    exact y.2.symm
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    exact ⟨Submodule.Quotient.mk y, by rw [d₄_mk, hy]; rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y, rfl⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    exact ⟨Submodule.Quotient.mk z, rfl⟩

end Six

/-! ### Step 1 -/

section Integers

/-- Multiplication by `n` on `ℤ`. -/
def mul (n : ℕ) : ℤ →ₗ[ℤ] ℤ := LinearMap.mulLeft ℤ (n : ℤ)

lemma mul_apply (n : ℕ) (x : ℤ) : mul n x = n * x := rfl

lemma mul_comp (a b : ℕ) : mul b ∘ₗ mul a = mul (a * b) := by
  ext
  simp [mul_apply, mul_comm]

lemma ker_mul {n : ℕ} (hn : 1 ≤ n) : LinearMap.ker (mul n) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro x y h
  exact mul_left_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)) h

/-- The class of `x` in the cokernel goes to the class of `x` in `ℤ/n`. -/
def toZMod (h : ℤ →ₗ[ℤ] ℤ) (n : ℕ) (e : h = mul n) : Coker h →+ ZMod n :=
  QuotientAddGroup.lift (LinearMap.range h).toAddSubgroup (Int.castAddHom (ZMod n)) (by
    rintro _ ⟨x, rfl⟩
    subst e
    simp [mul_apply])

lemma toZMod_mk (h : ℤ →ₗ[ℤ] ℤ) (n : ℕ) (e : h = mul n) (x : ℤ) :
    toZMod h n e (Submodule.Quotient.mk x) = (x : ZMod n) := rfl

lemma toZMod_bijective (h : ℤ →ₗ[ℤ] ℤ) (n : ℕ) (e : h = mul n) : Bijective (toZMod h n e) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x n).1 hx
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y, by rw [e, mul_apply]⟩
  · intro y
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- `ℤ/a → ℤ/ab`, the class of `x` goes to the class of `bx`. -/
def first (a b : ℕ) : ZMod a →+ ZMod (a * b) :=
  ZMod.lift a ⟨(Int.castAddHom (ZMod (a * b))).comp (AddMonoidHom.mulLeft (b : ℤ)), by
    change (((b : ℤ) * (a : ℤ) : ℤ) : ZMod (a * b)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨1, by push_cast; ring⟩⟩

lemma first_coe (a b : ℕ) (x : ℤ) : first a b (x : ZMod a) = ((b * x : ℤ) : ZMod (a * b)) :=
  ZMod.lift_coe _ _ _

/-- `ℤ/ab → ℤ/b`, the class of `x` goes to the class of `x`. -/
def second (a b : ℕ) : ZMod (a * b) →+ ZMod b :=
  (ZMod.castHom (Dvd.intro_left a rfl) (ZMod b)).toAddMonoidHom

lemma second_coe (a b : ℕ) (x : ℤ) : second a b (x : ZMod (a * b)) = (x : ZMod b) :=
  map_intCast (ZMod.castHom (Dvd.intro_left a rfl) (ZMod b)) x

/-- The two homomorphisms are those of the sequence of six terms. -/
lemma first_square (a b : ℕ) (x : Coker (mul a)) :
    first a b (toZMod (mul a) a rfl x) =
      toZMod (mul b ∘ₗ mul a) (a * b) (mul_comp a b) (d₄ (mul a) (mul b) x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [toZMod_mk, first_coe, d₄_mk, toZMod_mk, mul_apply]

lemma second_square (a b : ℕ) (x : Coker (mul b ∘ₗ mul a)) :
    second a b (toZMod (mul b ∘ₗ mul a) (a * b) (mul_comp a b) x) =
      toZMod (mul b) b rfl (d₅ (mul a) (mul b) x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [toZMod_mk, second_coe, d₅_mk, toZMod_mk]

/-- What remains is `0 → ℤ/a → ℤ/ab → ℤ/b → 0`. -/
lemma short_exact (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    Injective (first a b) ∧ Exact (first a b) (second a b) ∧ Surjective (second a b) := by
  obtain ⟨-, -, -, h3, h4, h5⟩ := six_exact (mul a) (mul b)
  have ea := toZMod_bijective (mul a) a rfl
  have eab := toZMod_bijective (mul b ∘ₗ mul a) (a * b) (mul_comp a b)
  have eb := toZMod_bijective (mul b) b rfl
  refine ⟨?_, fun y => ?_, fun y => ?_⟩
  · -- `ker g = 0`
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := ea.2 x
    rw [first_square] at hx
    obtain ⟨t, rfl⟩ := (h3 x).1 (eab.1 (hx.trans (map_zero _).symm))
    have ht : t = 0 := Subtype.ext (by simpa [ker_mul hb] using t.2)
    rw [ht, map_zero, map_zero]
  · obtain ⟨y, rfl⟩ := eab.2 y
    rw [second_square]
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := (h4 y).1 (eb.1 (h.trans (map_zero _).symm))
      exact ⟨_, first_square a b x⟩
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := ea.2 x
      rw [first_square] at hx
      rw [(h4 y).2 ⟨x, eab.1 hx⟩, map_zero]
  · obtain ⟨y, rfl⟩ := eb.2 y
    obtain ⟨x, rfl⟩ := h5 y
    exact ⟨_, second_square a b x⟩

end Integers

/-! ### Step 2 -/

section Index

variable {k X Y Z : Type*} [DivisionRing k] [AddCommGroup X] [Module k X] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Z] [Module k Z]

/-- The kernel and the cokernel have finite dimension. -/
def Finite (f : X →ₗ[k] Y) : Prop :=
  FiniteDimensional k (LinearMap.ker f) ∧ FiniteDimensional k (Coker f)

/-- `ind f = dim ker f - dim coker f`. -/
noncomputable def ind (f : X →ₗ[k] Y) : ℤ :=
  (finrank k (LinearMap.ker f) : ℤ) - finrank k (Coker f)

/-- A space between two spaces of finite dimension has finite dimension. -/
lemma finite_between (u : X →ₗ[k] Y) (w : Y →ₗ[k] Z) (h : Exact u w) [FiniteDimensional k X]
    [FiniteDimensional k Z] : FiniteDimensional k Y := by
  have h1 : FiniteDimensional k (LinearMap.ker w) := by
    rw [h.linearMap_ker_eq]
    infer_instance
  have h2 : FiniteDimensional k (Y ⧸ LinearMap.ker w) :=
    Module.Finite.equiv w.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker w)

/-- The dimension is the sum of the dimensions of the image that arrives and the image that
leaves. -/
lemma dim_eq (u : X →ₗ[k] Y) (w : Y →ₗ[k] Z) (h : Exact u w) [FiniteDimensional k Y] :
    finrank k Y = finrank k (LinearMap.range u) + finrank k (LinearMap.range w) := by
  rw [← h.linearMap_ker_eq, add_comm]
  exact (w.finrank_range_add_finrank_ker).symm

lemma finite_comp {f : X →ₗ[k] Y} {g : Y →ₗ[k] Z} (hf : Finite f) (hg : Finite g) :
    Finite (g ∘ₗ f) := by
  obtain ⟨-, h1, -, -, h4, -⟩ := six_exact f g
  have := hf.1
  have := hf.2
  have := hg.1
  have := hg.2
  exact ⟨finite_between _ _ h1, finite_between _ _ h4⟩

/-- The alternating sum of the six dimensions is `0`. -/
lemma alternating {f : X →ₗ[k] Y} {g : Y →ₗ[k] Z} (hf : Finite f) (hg : Finite g) :
    (finrank k (LinearMap.ker f) : ℤ) - finrank k (LinearMap.ker (g ∘ₗ f))
      + finrank k (LinearMap.ker g) - finrank k (Coker f) + finrank k (Coker (g ∘ₗ f))
      - finrank k (Coker g) = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := six_exact f g
  have hgf := finite_comp hf hg
  have := hf.1
  have := hf.2
  have := hg.1
  have := hg.2
  have := hgf.1
  have := hgf.2
  have e0 := LinearMap.finrank_range_of_inj h0
  have e1 := dim_eq _ _ h1
  have e2 := dim_eq _ _ h2
  have e3 := dim_eq _ _ h3
  have e4 := dim_eq _ _ h4
  have e5 : finrank k (LinearMap.range (d₅ f g)) = finrank k (Coker g) := by
    rw [LinearMap.range_eq_top.2 h5, finrank_top]
  omega

lemma ind_comp {f : X →ₗ[k] Y} {g : Y →ₗ[k] Z} (hf : Finite f) (hg : Finite g) :
    ind (g ∘ₗ f) = ind f + ind g := by
  have := alternating hf hg
  unfold ind
  omega

/-- An isomorphism has the index `0`. -/
lemma ind_bijective {f : X →ₗ[k] Y} (hf : Bijective f) : Finite f ∧ ind f = 0 := by
  have h1 : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 hf.1
  have : Subsingleton (LinearMap.ker f) := by rw [h1]; infer_instance
  have : Subsingleton (Coker f) :=
    Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hf.2)
  exact ⟨⟨inferInstance, inferInstance⟩, by simp [ind, finrank_zero_of_subsingleton]⟩

end Index

/-! ### Step 3 -/

section Shift

/-- The shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)`. -/
def s : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun x n := Nat.casesOn n 0 x
  map_add' x y := by
    ext n
    cases n <;> simp
  map_smul' c x := by
    ext n
    cases n <;> simp

lemma s_zero (x : ℕ → ℝ) : s x 0 = 0 := rfl
lemma s_succ (x : ℕ → ℝ) (n : ℕ) : s x (n + 1) = x n := rfl

lemma s_injective : Injective s := fun x y h => funext fun n => by
  rw [← s_succ x n, h, s_succ]

/-- The image of `s` consists of the sequences with `x₀ = 0`. -/
lemma range_s : LinearMap.range s = LinearMap.ker (LinearMap.proj 0 : (ℕ → ℝ) →ₗ[ℝ] ℝ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact s_zero y
  · intro h
    refine ⟨fun n => x (n + 1), funext fun n => ?_⟩
    cases n with
    | zero => exact (LinearMap.mem_ker.1 h).symm
    | succ n => rfl

/-- The cokernel of `s` has the dimension `1`. -/
noncomputable def cokerS : Coker s ≃ₗ[ℝ] ℝ :=
  (Submodule.quotEquivOfEq _ _ range_s).trans
    (LinearMap.quotKerEquivOfSurjective _ (LinearMap.proj_surjective 0))

lemma finite_s : Finite s := by
  have : Subsingleton (LinearMap.ker s) := by
    rw [LinearMap.ker_eq_bot.2 s_injective]
    infer_instance
  exact ⟨inferInstance, Module.Finite.equiv cokerS.symm⟩

lemma ind_s : ind s = -1 := by
  rw [ind, cokerS.finrank_eq, LinearMap.ker_eq_bot.2 s_injective, finrank_bot, finrank_self]
  norm_num

lemma ind_pow (n : ℕ) : Finite (s ^ n) ∧ ind (s ^ n) = -n := by
  induction n with
  | zero =>
    obtain ⟨h1, h2⟩ := ind_bijective (f := (1 : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ))) bijective_id
    exact ⟨by rw [pow_zero]; exact h1, by rw [pow_zero, h2]; simp⟩
  | succ n ih =>
    have e : s ^ (n + 1) = (s ^ n) ∘ₗ s := pow_succ s n
    rw [e]
    refine ⟨finite_comp finite_s ih.1, ?_⟩
    rw [ind_comp finite_s ih.1, ih.2, ind_s]
    push_cast
    ring

lemma no_root (r : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) : r ∘ₗ r ≠ s := by
  intro h
  -- `ker r ⊆ ker s = 0`
  have h1 : LinearMap.ker r ≤ LinearMap.ker s := h ▸ LinearMap.ker_le_ker_comp r r
  have := finite_s.1
  have hk : FiniteDimensional ℝ (LinearMap.ker r) := Submodule.finiteDimensional_of_le h1
  -- the image of `r` contains that of `s`
  have h2 : LinearMap.range s ≤ LinearMap.range r := h ▸ LinearMap.range_comp_le_range r r
  have := finite_s.2
  have hc : FiniteDimensional ℝ (Coker r) :=
    Module.Finite.of_surjective _ (Submodule.factor_surjective h2)
  have h3 : ind (r ∘ₗ r) = ind r + ind r := ind_comp ⟨hk, hc⟩ ⟨hk, hc⟩
  rw [h, ind_s] at h3
  omega

end Shift

/-- `x.cat.middle.losses.solution`: parts (a), (b) and (c). -/
theorem losses :
    -- the sequence, for modules over any ring
    (∀ (R : Type u₀) (X : Type u₁) (Y : Type u₂) (Z : Type u₃) [Ring R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
      [AddCommGroup Z] [Module R Z] (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z),
      Injective (d₁ f g) ∧ Exact (d₁ f g) (d₂ f g) ∧ Exact (d₂ f g) (d₃ f g) ∧
      Exact (d₃ f g) (d₄ f g) ∧ Exact (d₄ f g) (d₅ f g) ∧ Surjective (d₅ f g)) ∧
    -- (a)
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (LinearMap.ker (mul a) = ⊥ ∧ LinearMap.ker (mul b ∘ₗ mul a) = ⊥ ∧
        LinearMap.ker (mul b) = ⊥) ∧
      (∃ (α : Coker (mul a) ≃+ ZMod a) (β : Coker (mul b ∘ₗ mul a) ≃+ ZMod (a * b))
        (γ : Coker (mul b) ≃+ ZMod b),
        (∀ x : ℤ, α (Submodule.Quotient.mk x) = x) ∧ (∀ x : ℤ, β (Submodule.Quotient.mk x) = x) ∧
        (∀ x : ℤ, γ (Submodule.Quotient.mk x) = x) ∧
        (∀ x, first a b (α x) = β (d₄ (mul a) (mul b) x)) ∧
        ∀ x, second a b (β x) = γ (d₅ (mul a) (mul b) x)) ∧
      (∀ x : ℤ, first a b (x : ZMod a) = ((b * x : ℤ) : ZMod (a * b))) ∧
      (∀ x : ℤ, second a b (x : ZMod (a * b)) = (x : ZMod b)) ∧
      Injective (first a b) ∧ Exact (first a b) (second a b) ∧ Surjective (second a b)) ∧
    -- (b)
    (∀ (k : Type u₀) (X : Type u₁) (Y : Type u₂) (Z : Type u₃) [Field k] [AddCommGroup X]
      [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z] (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z), Finite f → Finite g →
      Finite (g ∘ₗ f) ∧ ind (g ∘ₗ f) = ind f + ind g) ∧
    -- (c)
    ((∀ x : ℕ → ℝ, s x 0 = 0 ∧ ∀ n, s x (n + 1) = x n) ∧ (∀ n : ℕ, ind (s ^ n) = -n) ∧
      (∀ n : ℕ, 1 ≤ n → ¬ Bijective (s ^ n)) ∧ ∀ r : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ), r ∘ₗ r ≠ s) := by
  refine ⟨fun R X Y Z _ _ _ _ _ _ _ f g => six_exact f g, fun a b ha hb => ⟨⟨ker_mul ha, ?_,
    ker_mul hb⟩, ⟨AddEquiv.ofBijective _ (toZMod_bijective (mul a) a rfl),
      AddEquiv.ofBijective _ (toZMod_bijective (mul b ∘ₗ mul a) (a * b) (mul_comp a b)),
      AddEquiv.ofBijective _ (toZMod_bijective (mul b) b rfl), fun _ => rfl, fun _ => rfl,
      fun _ => rfl, first_square a b, second_square a b⟩, first_coe a b, second_coe a b,
      short_exact a hb⟩,
    fun k X Y Z _ _ _ _ _ _ _ f g hf hg => ⟨finite_comp hf hg, ind_comp hf hg⟩,
    fun x => ⟨s_zero x, s_succ x⟩, fun n => (ind_pow n).2, fun n hn h => ?_, no_root⟩
  · rw [mul_comp]
    exact ker_mul (Nat.mul_pos ha hb)
  · have h1 := (ind_bijective h).2
    rw [(ind_pow n).2] at h1
    omega

end Arche.Lessons.Next.N6Middle.Losses
