import Arche.Lessons.First.L2Nearest.Forms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic

/-! Subspaces that are perpendicular to themselves: the axis of the hyperbola form over any field,
and the lists of zeros and ones in which every entry is repeated. -/

namespace Arche.Lessons.First.L2Nearest.SelfPerp
open Module Matrix Forms
open LinearMap (BilinForm)

/-! ### The form of the hyperbola -/

section Hyperbola
variable (K : Type*) [Field K]

/-- The form `b(x,y) = x₁y₂ + x₂y₁` on `K²`. -/
def hyp : BilinForm K (Fin 2 → K) :=
  LinearMap.mk₂ K (fun x y => x 0 * y 1 + x 1 * y 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The line of `(1,0)`. -/
def axis : Submodule K (Fin 2 → K) := K ∙ ![1, 0]

lemma hyp_apply (x y : Fin 2 → K) : hyp K x y = x 0 * y 1 + x 1 * y 0 := rfl

lemma hyp_symm (x y : Fin 2 → K) : hyp K x y = hyp K y x := by
  rw [hyp_apply, hyp_apply]; ring

lemma hyp_gram : gram (hyp K) (Pi.basisFun K (Fin 2)) = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, hyp_apply]

/-- The Gram matrix is its own inverse. -/
lemma hyp_unit : IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) :=
  IsUnit.of_mul_eq_one !![0, 1; 1, 0] (by simp [Matrix.one_fin_two])

/-- An invertible Gram matrix makes the form nondegenerate. -/
lemma hyp_nondegenerate : perp (hyp K) ⊤ = ⊥ := by
  have h := ((nothing (Pi.basisFun K (Fin 2)) (hyp K)).out 1 2).mp (by
    rw [hyp_gram]; exact hyp_unit K)
  rw [eq_bot_iff]
  intro v hv
  by_contra hne
  exact h ⟨v, hne, fun w => hv w trivial⟩

/-- A vector is perpendicular to `(1,0)` exactly when its second coordinate is `0`. -/
lemma perp_axis_iff (x : Fin 2 → K) : hyp K x ![1, 0] = 0 ↔ x 1 = 0 := by simp [hyp_apply]

lemma mem_axis (x : Fin 2 → K) : x ∈ axis K ↔ x 1 = 0 := by
  rw [axis, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    exact ⟨x 0, by ext i; fin_cases i <;> simp [h]⟩

/-- `U^⊥ = U`. -/
lemma perp_axis : perp (hyp K) (axis K) = axis K := by
  ext x
  rw [mem_axis, ← perp_axis_iff]
  constructor
  · exact fun h => h _ (Submodule.mem_span_singleton_self _)
  · intro h u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul, h, smul_zero]

lemma axis_ne_top : axis K ≠ ⊤ := by
  intro h
  have : ![0, 1] ∈ axis K := h ▸ Submodule.mem_top
  simp [mem_axis] at this

end Hyperbola

/-- What is true: for a real form with `b(v,v) > 0` for all `v ≠ 0` every subspace has a
perpendicular complement, because a vector of `U ∩ U^⊥` is perpendicular to itself. -/
lemma positive {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : BilinForm ℝ V) (hs : ∀ v w, b v w = b w v) (hp : ∀ v, v ≠ 0 → 0 < b v v)
    (U : Submodule ℝ V) : IsCompl U (perp b U) := by
  refine (complement (Or.inl hs) U).mpr (eq_bot_iff.mpr ?_)
  rintro v ⟨hv, hv'⟩
  by_contra hne
  exact (hp v hne).ne' (hv' v hv)

/-- `lin.nearest.false-complement.witness`. Over every field the form `x₁y₂ + x₂y₁` on `K²` is
symmetric and nondegenerate, the line `U` of `(1,0)` has `U^⊥ = U`, and `U + U^⊥ = U` is not `K²`,
although the dimensions add up to `2`. Last two parts: `V = U ⊕ U^⊥` holds exactly when `b` is
nondegenerate on `U`, and always for a positive real form. -/
theorem own_perpendicular (K : Type*) [Field K] :
    ((∀ x y, hyp K x y = x 0 * y 1 + x 1 * y 0) ∧ (∀ x y, hyp K x y = hyp K y x) ∧
      gram (hyp K) (Pi.basisFun K (Fin 2)) = !![0, 1; 1, 0] ∧
      IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) ∧ perp (hyp K) ⊤ = ⊥) ∧
    ((∀ x, hyp K x ![1, 0] = 0 ↔ x 1 = 0) ∧ perp (hyp K) (axis K) = axis K ∧
      axis K ⊔ perp (hyp K) (axis K) = axis K ∧ axis K ≠ ⊤ ∧
      ¬IsCompl (axis K) (perp (hyp K) (axis K))) ∧
    finrank K (axis K) + finrank K (perp (hyp K) (axis K)) = 2 ∧
    (∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (b : BilinForm K V),
      (∀ v w, b v w = b w v) → ∀ U, IsCompl U (perp b U) ↔ U ⊓ perp b U = ⊥) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (b : BilinForm ℝ V),
      (∀ v w, b v w = b w v) → (∀ v, v ≠ 0 → 0 < b v v) → ∀ U, IsCompl U (perp b U) := by
  have hsup : axis K ⊔ perp (hyp K) (axis K) = axis K := by rw [perp_axis, sup_idem]
  refine ⟨⟨hyp_apply K, hyp_symm K, hyp_gram K, hyp_unit K, hyp_nondegenerate K⟩,
    ⟨perp_axis_iff K, perp_axis K, hsup, axis_ne_top K, ?_⟩, ?_, ?_, ?_⟩
  · exact fun h => axis_ne_top K (hsup.symm.trans h.sup_eq_top)
  · rw [(nondegenerate (Or.inl (hyp_symm K)) (hyp_nondegenerate K) _).1, finrank_fin_fun]
  · intro V _ _ _ b hs U
    exact complement (Or.inl hs) U
  · intro V _ _ _ b hs hp U
    exact positive b hs hp U

/-! ### Lists of zeros and ones -/

section Lists
variable (K : Type*) [Field K] (n : ℕ)

/-- The form `b(x,y) = x₁y₁ + ⋯ + xₙyₙ` on `Kⁿ`. -/
def dot : BilinForm K (Fin n → K) :=
  LinearMap.mk₂ K (fun x y => ∑ i, x i * y i)
    (fun _ _ _ => by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.mul_sum, mul_assoc])
    (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.mul_sum, mul_left_comm])

lemma dot_apply (x y : Fin n → K) : dot K n x y = ∑ i, x i * y i := rfl

lemma dot_symm (x y : Fin n → K) : dot K n x y = dot K n y x := by
  simp only [dot_apply, mul_comm]

/-- The form is nondegenerate, because `b(x,eᵢ) = xᵢ`. -/
lemma dot_nondegenerate : perp (dot K n) ⊤ = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  have : ∀ i, dot K n x (Pi.single i 1) = x i := fun i => by simp [dot_apply, Pi.single_apply]
  exact funext fun i => (this i).symm.trans (hx _ trivial)

/-- `dim U + dim U^⊥ = n`. -/
lemma dot_dimensions (U : Submodule K (Fin n → K)) :
    finrank K U + finrank K (perp (dot K n) U) = n := by
  rw [(nondegenerate (Or.inl (dot_symm K n)) (dot_nondegenerate K n) U).1, finrank_fin_fun]

/-- Step 1. Since `0² = 0` and `1² = 1`, `b(x,x)` is the number of ones, read in `K`. -/
lemma ones (x : Fin n → ZMod 2) :
    dot (ZMod 2) n x x = 0 ↔ Even (Finset.univ.filter fun i => x i = 1).card := by
  have square : ∀ a : ZMod 2, a * a = if a = 1 then 1 else 0 := by decide
  rw [dot_apply, Finset.sum_congr rfl fun i _ => square (x i), Finset.sum_boole,
    ZMod.natCast_eq_zero_iff_even]

/-- Step 2: half the dimension. -/
lemma half {U : Submodule K (Fin n → K)} (h : U ≤ perp (dot K n) U) : 2 * finrank K U ≤ n := by
  have := dot_dimensions K n U
  have := Submodule.finrank_mono h
  omega

/-- Step 3: the vectors `(a₁,a₁,a₂,a₂,…,a_k,a_k)`; the entry at the place `i` (counted from `0`)
is `a` at the integral part of `i/2`. -/
def doubled (k : ℕ) : Submodule K (Fin (k * 2) → K) :=
  LinearMap.range (LinearMap.funLeft K K (Fin.divNat : Fin (k * 2) → Fin k))

/-- The doubled vectors are those with equal entries at the places `2i` and `2i + 1`. -/
lemma mem_doubled (k : ℕ) (x : Fin (k * 2) → K) : x ∈ doubled K k ↔
    ∃ a : Fin k → K, ∀ (i : Fin k) (j : Fin 2), x (finProdFinEquiv (i, j)) = a i := by
  have hd : ∀ (i : Fin k) (j : Fin 2), (finProdFinEquiv (i, j)).divNat = i := fun i j =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun i j => by rw [LinearMap.funLeft_apply, hd]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, funext fun m => ?_⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective m
    rw [LinearMap.funLeft_apply, hd, ha]

/-- `U` has the dimension `k`. -/
lemma doubled_dimension (k : ℕ) : finrank K (doubled K k) = k := by
  have hs : Function.Surjective (Fin.divNat : Fin (k * 2) → Fin k) := fun i =>
    ⟨finProdFinEquiv (i, 0), congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, (0 : Fin 2)))⟩
  rw [doubled, LinearMap.finrank_range_of_inj (LinearMap.funLeft_injective_of_surjective K K _ hs),
    finrank_fin_fun]

/-- For two doubled vectors `b` is `2(a₁a₁' + ⋯ + a_ka_k') = 0`. -/
lemma doubled_le (k : ℕ) :
    doubled (ZMod 2) k ≤ perp (dot (ZMod 2) (k * 2)) (doubled (ZMod 2) k) := by
  intro x hx y hy
  obtain ⟨a, ha⟩ := (mem_doubled _ k x).mp hx
  obtain ⟨a', ha'⟩ := (mem_doubled _ k y).mp hy
  have : dot (ZMod 2) (k * 2) x y = 2 * ∑ i, a i * a' i := by
    rw [dot_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_two, ha, ha, ha', ha']; ring
  have two : (2 : ZMod 2) = 0 := by decide
  exact this.trans (mul_eq_zero_of_left two _)

/-- Both have the dimension `k`, so they are equal. -/
lemma doubled_eq (k : ℕ) :
    doubled (ZMod 2) k = perp (dot (ZMod 2) (k * 2)) (doubled (ZMod 2) k) := by
  refine Submodule.eq_of_le_of_finrank_eq (doubled_le k) ?_
  have := dot_dimensions (ZMod 2) (k * 2) (doubled (ZMod 2) k)
  rw [doubled_dimension] at this ⊢
  omega

/-- Step 3: a subspace with `U = U^⊥` exists exactly when `n` is even. -/
lemma even_length : (∃ U, U = perp (dot (ZMod 2) n) U) ↔ Even n := by
  constructor
  · rintro ⟨U, hU⟩
    have := dot_dimensions (ZMod 2) n U
    rw [← hU] at this
    exact ⟨_, this.symm⟩
  · intro h
    obtain ⟨k, rfl⟩ := h.two_dvd
    rw [mul_comm]
    exact ⟨_, doubled_eq k⟩

/-- Over `ℝ` a vector with `b(x,x) = 0` is `0`, so `U = U^⊥` forces `U = 0` and `U^⊥ = ℝⁿ`. -/
lemma real_never (hn : 1 ≤ n) : ¬∃ U, U = perp (dot ℝ n) U := by
  rintro ⟨U, hU⟩
  have zero : ∀ x : Fin n → ℝ, dot ℝ n x x = 0 → x = 0 := fun x hx => funext fun i =>
    mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (x i)).mp
        ((dot_apply ℝ n x x).symm.trans hx) i
        (Finset.mem_univ i))
  have bot : U = ⊥ := eq_bot_iff.mpr fun x hx => zero x ((hU ▸ hx : x ∈ perp (dot ℝ n) U) x hx)
  have top : perp (dot ℝ n) U = ⊤ := by
    refine eq_top_iff.mpr fun x _ u hu => ?_
    rw [bot] at hu
    rw [(Submodule.mem_bot ℝ).mp hu, map_zero]
  have : NeZero n := ⟨by omega⟩
  exact bot_ne_top (bot.symm.trans (hU.trans top))

end Lists

/-- `x.lin.nearest.self-perpendicular.solution`. (a) `b(x,x) = 0` exactly for an even number of
ones; (b) `U ⊆ U^⊥` forces `dim U ≤ n/2`; (c) `U = U^⊥` occurs exactly for even `n`, for `n = 2k`
with the vectors `(a₁,a₁,…,a_k,a_k)`, and never over the real numbers. -/
theorem self_perpendicular (n : ℕ) (hn : 1 ≤ n) :
    (∀ x : Fin n → ZMod 2,
      dot (ZMod 2) n x x = 0 ↔ Even (Finset.univ.filter fun i => x i = 1).card) ∧
    (∀ U : Submodule (ZMod 2) (Fin n → ZMod 2), U ≤ perp (dot (ZMod 2) n) U →
      (finrank (ZMod 2) U : ℚ) ≤ n / 2) ∧
    ((∃ U, U = perp (dot (ZMod 2) n) U) ↔ Even n) ∧
    (∀ k, (∀ x, x ∈ doubled (ZMod 2) k ↔
        ∃ a : Fin k → ZMod 2, ∀ (i : Fin k) (j : Fin 2), x (finProdFinEquiv (i, j)) = a i) ∧
      doubled (ZMod 2) k = perp (dot (ZMod 2) (k * 2)) (doubled (ZMod 2) k)) ∧
    ¬∃ U, U = perp (dot ℝ n) U := by
  refine ⟨ones n, fun U hU => ?_, even_length n,
    fun k => ⟨mem_doubled _ k, doubled_eq k⟩, real_never n hn⟩
  have : (2 * finrank (ZMod 2) U : ℚ) ≤ n := mod_cast half (ZMod 2) n hU
  linarith

end Arche.Lessons.First.L2Nearest.SelfPerp
