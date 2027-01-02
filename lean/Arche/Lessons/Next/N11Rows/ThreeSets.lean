import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Arche.Lessons.Next.N11Rows.SmallestDegree

/-!
Three large sets contain a product, if a finite group has no small representations. The map
`(Lf)(x) = ∑_{a ∈ A} f(a⁻¹x)` has few entries, and a large eigenvalue of `L*L` would occur often.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.ThreeSets
open Module Representation Finset
open Arche.Lessons.GroupProofs
open Arche.Lessons.Next.N11Rows.SmallestDegree (IsTrivialRep)
open scoped InnerProductSpace ComplexConjugate

/-- Every irreducible complex representation of `G` other than the trivial one has dimension at
least `d`. -/
def NoSmall (G : Type*) [Group G] (d : ℝ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
    IsIrreducible ρ → ¬ IsTrivialRep ρ → d ≤ finrank ℂ V

variable {G : Type*} [Group G] [Fintype G]

/-- The space of all functions `G → ℂ`. Mathlib's `⟪f', f⟫` is `∑ f(x) conj f'(x)`, the `⟨f, f'⟩` of
the prose. -/
abbrev H (G : Type*) [Fintype G] := EuclideanSpace ℂ G

/-- The map `(Lf)(x) = ∑_{a ∈ A} f(a⁻¹x)`. -/
def L (A : Finset G) : H G →ₗ[ℂ] H G where
  toFun f := WithLp.toLp 2 fun x => ∑ a ∈ A, f (a⁻¹ * x)
  map_add' f g := by ext x; simp [sum_add_distrib]
  map_smul' c f := by ext x; simp [mul_sum]

lemma L_apply (A : Finset G) (f : H G) (x : G) : L A f x = ∑ a ∈ A, f (a⁻¹ * x) := rfl

/-- The functions with the sum `0`. -/
def S (G : Type*) [Fintype G] : Submodule ℂ (H G) where
  carrier := {f | ∑ x, f x = 0}
  add_mem' {f g} hf hg := by
    change ∑ x, (f x + g x) = 0
    rw [sum_add_distrib, show ∑ x, f x = 0 from hf, show ∑ x, g x = 0 from hg, add_zero]
  zero_mem' := by simp
  smul_mem' c f hf := by
    change ∑ x, c * f x = 0
    rw [← mul_sum, show ∑ x, f x = 0 from hf, mul_zero]

omit [Group G] in
lemma mem_S {f : H G} : f ∈ S G ↔ ∑ x, f x = 0 := Iff.rfl

/-- The constant function. -/
def const (c : ℂ) : H G := WithLp.toLp 2 fun _ => c

omit [Group G] in
/-- `S` is the orthogonal complement of the constants. -/
lemma mem_S_iff {f : H G} : f ∈ S G ↔ ⟪(const 1 : H G), f⟫_ℂ = 0 := by
  simp [mem_S, const, PiLp.inner_apply]

/-- Step 1: `∑ (Lf)(x) = |A| ∑ f(x)`. -/
lemma sum_L (A : Finset G) (f : H G) : ∑ x, L A f x = A.card * ∑ x, f x := by
  simp_rw [L_apply]
  have h (a : G) : ∑ x, f (a⁻¹ * x) = ∑ x, f x := Equiv.sum_comp (Equiv.mulLeft a⁻¹) fun x => f x
  rw [sum_comm, sum_congr rfl fun a _ => h a]
  simp

lemma L_keeps (A : Finset G) {f : H G} (hf : f ∈ S G) : L A f ∈ S G := by
  rw [mem_S, sum_L, mem_S.mp hf, mul_zero]

/-- Step 1: `L` sends constants to constants. -/
lemma L_const (A : Finset G) (c : ℂ) : L A (const c) = const (A.card * c) := by
  ext x; simp [L_apply, const]

/-- Step 1: so `L*` keeps `S` too. -/
lemma adj_keeps (A : Finset G) {f : H G} (hf : f ∈ S G) : LinearMap.adjoint (L A) f ∈ S G := by
  have e : (const (A.card * 1) : H G) = (A.card : ℂ) • const 1 := by ext x; simp [const]
  rw [mem_S_iff, LinearMap.adjoint_inner_right, L_const, e, inner_smul_left, mem_S_iff.mp hf, mul_zero]

/-- The map `L*L`. -/
def T (A : Finset G) : H G →ₗ[ℂ] H G := LinearMap.adjoint (L A) ∘ₗ L A

lemma T_keeps (A : Finset G) {f : H G} (hf : f ∈ S G) : T A f ∈ S G := adj_keeps A (L_keeps A hf)

lemma T_symm (A : Finset G) : (T A).IsSymmetric := fun f g => by
  simp only [T, LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]

/-- `⟨L*Lf, f⟩ = ‖Lf‖²`. -/
lemma inner_T (A : Finset G) (f : H G) : ⟪f, T A f⟫_ℂ = (‖L A f‖ ^ 2 : ℝ) := by
  rw [T, LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Step 1: the matrix of `L` has a `1` in the row `x` and the column `y` if `y = a⁻¹x` with `a ∈ A`,
and `0` elsewhere. -/
lemma entry [DecidableEq G] (A : Finset G) (x y : G) :
    L A (EuclideanSpace.single y 1) x = if x * y⁻¹ ∈ A then 1 else 0 := by
  have h (a : G) : (a⁻¹ * x = y) ↔ x * y⁻¹ = a := by
    rw [inv_mul_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  simp [L_apply, PiLp.single_apply, h]

/-- Step 1: `tr(L*L) = |G||A|`, the sum of the squares of the absolute values of the entries. -/
lemma trace_T (A : Finset G) : LinearMap.trace ℂ (H G) (T A) = Fintype.card G * A.card := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun G ℂ)]
  have h (y : G) : ⟪EuclideanSpace.basisFun G ℂ y, T A (EuclideanSpace.basisFun G ℂ y)⟫_ℂ
      = ∑ x, if x * y⁻¹ ∈ A then (1 : ℂ) else 0 := by
    rw [inner_T, EuclideanSpace.norm_sq_eq]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [EuclideanSpace.basisFun_apply, entry]
    split_ifs <;> simp
  rw [sum_congr rfl fun y _ => h y, sum_comm]
  -- the row of `x` has `|A|` entries `1`
  have row (x : G) : ∑ y, (if x * y⁻¹ ∈ A then (1 : ℂ) else 0) = A.card := by
    refine (Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft x))
      fun z => if z ∈ A then (1 : ℂ) else 0).trans ?_
    simp
  simp [row]

/-- Step 2: the action `(g · f)(x) = f(xg)`. -/
def act (G : Type*) [Group G] [Fintype G] : Representation ℂ G (H G) where
  toFun g :=
    { toFun := fun f => WithLp.toLp 2 fun x => f (x * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by
    ext f x
    exact congrArg f (mul_assoc x g h).symm

lemma act_apply (g : G) (f : H G) (x : G) : act G g f x = f (x * g) := rfl

/-- Step 2: these maps are unitary. -/
lemma act_unitary (g : G) (f f' : H G) : ⟪act G g f, act G g f'⟫_ℂ = ⟪f, f'⟫_ℂ := by
  simp only [PiLp.inner_apply, act_apply]
  exact Equiv.sum_comp (Equiv.mulRight g) fun x => ⟪f x, f' x⟫_ℂ

/-- Step 2: they keep `S`. -/
lemma act_keeps (g : G) {f : H G} (hf : f ∈ S G) : act G g f ∈ S G := by
  rw [mem_S]
  simp only [act_apply]
  exact (Equiv.sum_comp (Equiv.mulRight g) fun x => f x).trans hf

/-- Step 2: they commute with `L`. -/
lemma act_L (A : Finset G) (g : G) (f : H G) : L A (act G g f) = act G g (L A f) := by
  ext x; simp [L_apply, act_apply, mul_assoc]

/-- Step 2: so they commute with `L*L`. -/
lemma act_T (A : Finset G) (g : G) (f : H G) : T A (act G g f) = act G g (T A f) := by
  refine ext_inner_left ℂ fun v => ?_
  have e : v = act G g (act G g⁻¹ v) := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  rw [e, act_unitary]
  simp only [T, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rw [act_L A g, act_L A g, act_unitary]

/-- Step 2: a function that is fixed by all `g` is constant, and in `S` only `0` is constant. -/
lemma no_fixed {f : H G} (hf : f ∈ S G) (fix : ∀ g, act G g f = f) : f = 0 := by
  have c (x : G) : f x = f 1 := by
    have := congrArg (fun k : H G => k 1) (fix x)
    simpa [act_apply] using this
  have s := mem_S.mp hf
  rw [sum_congr rfl fun x _ => c x, sum_const, card_univ, nsmul_eq_mul] at s
  have z : f 1 = 0 := (mul_eq_zero.mp s).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  ext x; rw [c, z]; rfl

/-- Step 2: the trivial representation does not occur in an invariant subspace `E ≠ 0` of `S`, so
`dim E ≥ d`. -/
lemma dimension {d : ℝ} (small : NoSmall G d) (E : Subrepresentation (act G)) (sub : E.toSubmodule ≤ S G)
    (ne : E.toSubmodule ≠ ⊥) : d ≤ finrank ℂ E.toSubmodule := by
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨k, U, irr, -, sup⟩ := ExtensionsCharacters1.CompleteReducibility.induct (act G) _ E rfl
  obtain ⟨i⟩ : Nonempty (Fin k) := by
    by_contra e
    rw [not_nonempty_iff] at e
    exact ne (by rw [← sup, iSup_of_empty])
  have le : (U i).toSubmodule ≤ E.toSubmodule := sup ▸ le_iSup (fun i => (U i).toSubmodule) i
  -- the same representation on `ℂⁿ`
  let e : (U i).toSubmodule ≃ₗ[ℂ] (Fin (finrank ℂ (U i).toSubmodule) → ℂ) :=
    (finBasis ℂ (U i).toSubmodule).equivFun
  let τ : Representation ℂ G (Fin (finrank ℂ (U i).toSubmodule) → ℂ) :=
    { toFun := fun g => e.conj ((U i).toRepresentation g)
      map_one' := by rw [map_one]; exact LinearEquiv.conj_id e
      map_mul' := fun g h => by
        rw [map_mul, Module.End.mul_eq_comp, LinearEquiv.conj_comp]; rfl }
  let φ : (U i).toRepresentation.Equiv τ := Representation.Equiv.mk e fun g => by
    ext v : 1
    simp [τ, LinearEquiv.conj_apply]
  have := irr i
  have irrτ : IsIrreducible τ := ExtensionsCharacters1.Shared.irreducible_of_equiv φ
  have := small _ τ irrτ ?_
  · rw [finrank_fin_fun] at this
    exact this.trans (by exact_mod_cast Submodule.finrank_mono le)
  · rintro ⟨ψ⟩
    -- the vector that goes to `1` would be fixed
    let v : (U i).toSubmodule := φ.symm (ψ.symm 1)
    have fixψ (g : G) : τ g (ψ.symm 1) = ψ.symm 1 := by
      have := IntertwiningMap.isIntertwining _ _ ψ.symm.toIntertwiningMap g (1 : ℂ)
      exact this.symm
    have fix (g : G) : (U i).toRepresentation g v = v := by
      have := IntertwiningMap.isIntertwining _ _ φ.symm.toIntertwiningMap g (ψ.symm 1)
      exact this.symm.trans (congrArg φ.symm (fixψ g))
    have v0 : (v : H G) = 0 := no_fixed (sub (le v.2)) fun g => congrArg Subtype.val (fix g)
    have : v = 0 := Subtype.ext v0
    have h1 : ψ.symm (1 : ℂ) = 0 := by
      have := congrArg φ this
      rwa [show φ v = ψ.symm 1 from φ.apply_symm_apply _, map_zero] at this
    have h2 := congrArg ψ h1
    rw [ψ.apply_symm_apply, map_zero] at h2
    exact one_ne_zero h2

/-- The map `L*L` on `S`. -/
def R (A : Finset G) : S G →ₗ[ℂ] S G := (T A).restrict fun _ hf => T_keeps A hf

lemma R_symm (A : Finset G) : LinearMap.IsSymmetric (𝕜 := ℂ) (E := S G) (R A) := fun f g => T_symm A f g

/-- Step 2: there is `σ ≥ 0` with `dσ² ≤ |G||A|` and `‖Lf‖ ≤ σ‖f‖` for all `f ∈ S`. Here `σ²` is the
largest eigenvalue of `L*L` on `S`. -/
lemma sigma [Nontrivial G] {d : ℝ} (small : NoSmall G d) (A : Finset G) :
    ∃ s : ℝ, 0 ≤ s ∧ d * s ^ 2 ≤ Fintype.card G * A.card ∧ ∀ f ∈ S G, ‖L A f‖ ≤ s * ‖f‖ := by
  classical
  -- `S ≠ 0`, because `|G| > 1`
  have : Nontrivial (S G) := by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    refine ⟨⟨EuclideanSpace.single g 1 - EuclideanSpace.single 1 1, ?_⟩, 0, fun e => ?_⟩
    · simp [mem_S, PiLp.single_apply]
    · have := congrArg (fun k : S G => (k : H G) g) e
      simp [hg] at this
  -- the basis of eigenvectors in `S`
  have symR := R_symm A
  let b := symR.eigenvectorBasis rfl
  let l := symR.eigenvalues rfl
  have hb (i) : R A (b i) = (l i : ℂ) • b i := symR.apply_eigenvectorBasis rfl i
  have : Nonempty (Fin (finrank ℂ (S G))) := ⟨⟨0, finrank_pos⟩⟩
  obtain ⟨m, hm⟩ := Finite.exists_max l
  -- `⟨L*Lf, f⟩ = ‖Lf‖²` in the coordinates of the basis
  have norm (f : S G) : ‖L A f‖ ^ 2 = ∑ i, l i * ‖b.repr f i‖ ^ 2 := by
    have h1 : ⟪f, R A f⟫_ℂ = (‖L A f‖ ^ 2 : ℝ) := inner_T A f
    have h2 : ⟪f, R A f⟫_ℂ = ((∑ i, l i * ‖b.repr f i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← b.repr.inner_map_map, PiLp.inner_apply]
      push_cast
      refine sum_congr rfl fun i _ => ?_
      rw [show b.repr (R A f) i = l i * b.repr f i from symR.eigenvectorBasis_apply_self_apply rfl f i,
        RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    exact_mod_cast h1.symm.trans h2
  have pos (i) : 0 ≤ l i := by
    have := norm (b i)
    rw [sum_eq_single i (fun j _ hj => by simp [b.repr_self, hj])
      (fun h => absurd (mem_univ i) h)] at this
    simp only [b.repr_self, PiLp.single_apply, ite_true, norm_one, one_pow, mul_one] at this
    rw [← this]; positivity
  refine ⟨√(l m), Real.sqrt_nonneg _, ?_, fun f hf => ?_⟩
  · rw [Real.sq_sqrt (pos m)]
    -- the eigenspace `E` in `S`
    let E : Subrepresentation (act G) :=
      ⟨S G ⊓ End.eigenspace (T A) (l m : ℂ), fun g f hf => ⟨act_keeps g hf.1, by
        have := End.mem_eigenspace_iff.mp hf.2
        exact End.mem_eigenspace_iff.mpr (by rw [act_T, this, map_smul])⟩⟩
    have ne : E.toSubmodule ≠ ⊥ := by
      intro e
      have mem : (b m : H G) ∈ E.toSubmodule :=
        ⟨(b m).2, End.mem_eigenspace_iff.mpr (congrArg Subtype.val (hb m))⟩
      rw [e, Submodule.mem_bot] at mem
      exact b.orthonormal.ne_zero m (Subtype.ext mem)
    have dE := dimension small E inf_le_left ne
    -- `σ²` occurs at least `dim E` times among the eigenvalues of `L*L`, and none is negative
    have sym := T_symm A
    have count := sym.card_filter_eigenvalues_eq rfl (l m : ℂ)
    have le : finrank ℂ E.toSubmodule ≤ finrank ℂ (End.eigenspace (T A) (l m : ℂ)) :=
      Submodule.finrank_mono inf_le_right
    have nonneg (i) : 0 ≤ sym.eigenvalues rfl i := by
      have h := inner_T A (sym.eigenvectorBasis rfl i)
      rw [sym.apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
        (sym.eigenvectorBasis rfl).orthonormal.1 i] at h
      have h' : sym.eigenvalues rfl i = ‖L A (sym.eigenvectorBasis rfl i)‖ ^ 2 := by
        have h'' : ((sym.eigenvalues rfl i : ℝ) : ℂ) = (‖L A (sym.eigenvectorBasis rfl i)‖ ^ 2 : ℝ) := by
          rw [← h]; simp
        exact_mod_cast h''
      rw [h']; positivity
    have tr : ∑ i, sym.eigenvalues rfl i = Fintype.card G * A.card := by
      have := (sym.trace_eq_sum_eigenvalues rfl).symm.trans (trace_T A)
      exact Complex.ofReal_injective (this.trans (by push_cast; rfl))
    rw [← tr]
    calc d * l m ≤ (finrank ℂ (End.eigenspace (T A) (l m : ℂ)) : ℝ) * l m :=
          mul_le_mul_of_nonneg_right (dE.trans (by exact_mod_cast le)) (pos m)
      _ = ∑ i ∈ univ.filter (fun i => ((sym.eigenvalues rfl i : ℝ) : ℂ) = l m), sym.eigenvalues rfl i := by
          rw [sum_congr rfl fun i hi => (show sym.eigenvalues rfl i = l m by
            exact_mod_cast (mem_filter.mp hi).2), sum_const, nsmul_eq_mul, ← count]
          rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => nonneg i
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (pos m), norm ⟨f, hf⟩]
    have : ‖f‖ ^ 2 = ∑ i, ‖b.repr ⟨f, hf⟩ i‖ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]; rfl
    rw [this, mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i) (by positivity)

open scoped Classical in
/-- The function that is `1` on `B` and `0` elsewhere. -/
def ind (B : Finset G) : H G := WithLp.toLp 2 fun x => if x ∈ B then 1 else 0

omit [Group G] in
lemma ind_norm (B : Finset G) : ‖ind B‖ ^ 2 = B.card := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  have (x : G) : ‖ind B x‖ ^ 2 = if x ∈ B then 1 else 0 := by
    change ‖(if x ∈ B then 1 else 0 : ℂ)‖ ^ 2 = _
    split_ifs <;> simp
  simp [this]

open scoped Classical in
/-- The triples `(a, b, c)` in `A × B × C` with `ab = c`. -/
def triples (A B C : Finset G) : Finset (G × G × G) :=
  (A ×ˢ B ×ˢ C).filter fun t => t.1 * t.2.1 = t.2.2

/-- Step 3: the number of the triples is `⟨L 1_B, 1_C⟩`. -/
lemma count (A B C : Finset G) : ⟪ind C, L A (ind B)⟫_ℂ = (triples A B C).card := by
  classical
  have val (c : G) : L A (ind B) c = ∑ a ∈ A, if a⁻¹ * c ∈ B then (1 : ℂ) else 0 := by
    rw [L_apply]; exact sum_congr rfl fun a _ => by simp [ind]
  have left : ⟪ind C, L A (ind B)⟫_ℂ = ∑ c ∈ C, ∑ a ∈ A, if a⁻¹ * c ∈ B then (1 : ℂ) else 0 := by
    rw [PiLp.inner_apply]
    simp only [val, RCLike.inner_apply]
    simp [ind]
  have right : ((triples A B C).card : ℂ)
      = ∑ a ∈ A, ∑ c ∈ C, if a⁻¹ * c ∈ B then (1 : ℂ) else 0 := by
    rw [triples, card_filter, sum_product, Nat.cast_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_product_right, Nat.cast_sum]
    refine sum_congr rfl fun c _ => ?_
    have h (b : G) : a * b = c ↔ a⁻¹ * c = b := by rw [inv_mul_eq_iff_eq_mul, eq_comm]
    simp [h]
  rw [left, right, sum_comm]

/-- Step 3: `|N - |A||B||C|/|G|| ≤ √(|G||A||B||C|/d)`. -/
lemma deviation [Nontrivial G] {d : ℝ} (hd : 1 ≤ d) (small : NoSmall G d) (A B C : Finset G) :
    |((triples A B C).card : ℝ) - A.card * B.card * C.card / Fintype.card G| ≤
      √(Fintype.card G * A.card * B.card * C.card / d) := by
  classical
  obtain ⟨s, hs, tr, bound⟩ := sigma small A
  have g0 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let k : H G := const (B.card / Fintype.card G : ℂ)
  let f : H G := ind B - k
  have split : ind B = k + f := by simp [f]
  have hf : f ∈ S G := by
    rw [mem_S]
    simp only [f, k, ind, const, PiLp.sub_apply, sum_sub_distrib]
    simp [mul_div_cancel₀ _ g0]
  -- the constant and `f` are orthogonal
  have orth : ⟪k, f⟫_ℂ = 0 := by
    have : k = (B.card / Fintype.card G : ℂ) • const 1 := by ext x; simp [k, const]
    rw [this, inner_smul_left, mem_S_iff.mp hf, mul_zero]
  have nf : ‖f‖ ≤ √B.card := by
    refine Real.le_sqrt_of_sq_le ?_
    have p := norm_add_sq (𝕜 := ℂ) k f
    rw [orth, ← split, ind_norm] at p
    simp only [map_zero, mul_zero, add_zero] at p
    rw [p]; nlinarith [sq_nonneg ‖k‖]
  have nC : ‖ind C‖ = √C.card := by rw [← ind_norm, Real.sqrt_sq (norm_nonneg _)]
  have main : ((triples A B C).card : ℂ)
      = ((A.card * B.card * C.card / Fintype.card G : ℝ) : ℂ) + ⟪ind C, L A f⟫_ℂ := by
    rw [← count, split, map_add, inner_add_right, L_const]
    congr 1
    rw [PiLp.inner_apply]
    simp [ind, const]
    ring
  have diff : |((triples A B C).card : ℝ) - A.card * B.card * C.card / Fintype.card G|
      = ‖⟪ind C, L A f⟫_ℂ‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    rw [Complex.ofReal_sub, sub_eq_iff_eq_add']
    exact_mod_cast main
  rw [diff]
  have d0 : 0 < d := by linarith
  calc ‖⟪ind C, L A f⟫_ℂ‖ ≤ ‖ind C‖ * ‖L A f‖ := norm_inner_le_norm _ _
    _ ≤ √C.card * (s * √B.card) := by
        rw [nC]
        exact mul_le_mul_of_nonneg_left ((bound f hf).trans (mul_le_mul_of_nonneg_left nf hs))
          (Real.sqrt_nonneg _)
    _ ≤ _ := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
          le_div_iff₀ d0]
        have := mul_le_mul_of_nonneg_right tr
          (by positivity : (0 : ℝ) ≤ B.card * C.card)
        linarith

/-- The first claim: `|A||B||C| > |G|³/d` gives `a, b, c` with `ab = c`. -/
lemma exists_product {d : ℝ} (hd : 1 ≤ d) (small : NoSmall G d) (A B C : Finset G)
    (large : (Fintype.card G : ℝ) ^ 3 / d < A.card * B.card * C.card) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a * b = c := by
  have d0 : 0 < d := by linarith
  have g0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have p0 : (0 : ℝ) < A.card * B.card * C.card := lt_of_le_of_lt (by positivity) large
  rcases subsingleton_or_nontrivial G with one | _
  · -- `|G| = 1`: the sets are not empty
    have ne (X : Finset G) (h : (X.card : ℝ) ≠ 0) : X.Nonempty :=
      card_ne_zero.mp (by exact_mod_cast h)
    obtain ⟨a, ha⟩ := ne A fun h => by simp [h] at p0
    obtain ⟨b, hb⟩ := ne B fun h => by simp [h] at p0
    obtain ⟨c, hc⟩ := ne C fun h => by simp [h] at p0
    exact ⟨a, ha, b, hb, c, hc, Subsingleton.elim _ _⟩
  · by_contra! none
    have N : triples A B C = ∅ := by
      classical
      refine filter_eq_empty_iff.mpr fun t ht => ?_
      simp only [mem_product] at ht
      exact none _ ht.1 _ ht.2.1 _ ht.2.2
    have dev := deviation hd small A B C
    rw [N, card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at dev
    -- squaring and dividing
    set P : ℝ := A.card * B.card * C.card with hP
    have sq := pow_le_pow_left₀ (by positivity) dev 2
    rw [Real.sq_sqrt (by positivity), show (Fintype.card G * A.card * B.card * C.card : ℝ)
      = Fintype.card G * P by rw [hP]; ring, div_pow, div_le_div_iff₀ (by positivity) d0] at sq
    rw [div_lt_iff₀ d0] at large
    have : P * (P * d) ≤ P * (Fintype.card G : ℝ) ^ 3 := by nlinarith
    exact absurd (le_of_mul_le_mul_left this p0) (not_le.mpr large)

/-- Certifies `grp.rows.three-sets.proof`: three large sets contain a product, and a set without
`a, b, c` with `ab = c` has at most `|G| d^(-1/3)` elements. -/
theorem three_sets (G : Type*) [Group G] [Fintype G] (d : ℝ) (hd : 1 ≤ d)
    (small : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
      IsIrreducible ρ → ¬ Nonempty (ρ.Equiv (Representation.trivial ℂ G ℂ)) → d ≤ finrank ℂ V) :
    (∀ A B C : Finset G, (Fintype.card G : ℝ) ^ 3 / d < A.card * B.card * C.card →
      ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a * b = c) ∧
    ∀ A : Finset G, (¬ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a * b = c) →
      (A.card : ℝ) ≤ Fintype.card G * d ^ (-(1 / 3) : ℝ) := by
  refine ⟨exists_product hd small, fun A none => ?_⟩
  have d0 : 0 < d := by linarith
  have le : (A.card * A.card * A.card : ℝ) ≤ (Fintype.card G : ℝ) ^ 3 / d :=
    not_lt.mp fun h => none (exists_product hd small A A A h)
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  have r : (d ^ (-(1 / 3) : ℝ)) ^ 3 = d⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul d0.le, ← Real.rpow_neg_one]; norm_num
  rw [mul_pow, r, ← div_eq_mul_inv]
  calc (A.card : ℝ) ^ 3 = A.card * A.card * A.card := by ring
    _ ≤ _ := le

end Arche.Lessons.Next.N11Rows.ThreeSets
