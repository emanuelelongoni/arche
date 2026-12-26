import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterValues
import Arche.Lessons.Next.N11Rows.Coefficient

/-!
`grp.rows.columns`: orthogonality of the columns, from the two ways to take the trace of `x ↦ a x b⁻¹`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.Columns
open Module Representation Finset
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open Arche.Lessons.GroupProofs.ExtensionsCharacters2
open Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared (perm perm_single)
open Coefficient
open scoped Classical ComplexConjugate

variable {G : Type*} [Group G] [Fintype G]

/-- The map `T(x) = a x b⁻¹` on the group algebra. -/
def T (a b : G) : End ℂ (MonoidAlgebra ℂ G) :=
  LinearMap.mulLeft ℂ (MonoidAlgebra.single a 1) ∘ₗ LinearMap.mulRight ℂ (MonoidAlgebra.single b⁻¹ 1)

omit [Fintype G] in
lemma T_apply (a b : G) (x : MonoidAlgebra ℂ G) :
    T a b x = MonoidAlgebra.single a 1 * x * MonoidAlgebra.single b⁻¹ 1 := (mul_assoc _ _ _).symm

/-- The basis `G` of the group algebra. -/
def basis : Basis G ℂ (MonoidAlgebra ℂ G) := .ofRepr (MonoidAlgebra.coeffLinearEquiv ℂ)

omit [Group G] [Fintype G] in
lemma basis_apply (g : G) : basis g = MonoidAlgebra.single g (1 : ℂ) := rfl

/-! ### Step 1 -/

/-- `T` permutes the basis `G`, so its trace is the number of `g` with `a g b⁻¹ = g`. -/
lemma trace_fixed (a b : G) :
    LinearMap.trace ℂ _ (T a b) = ((univ.filter fun g : G => a = g * b * g⁻¹).card : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ basis, Matrix.trace, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun g _ => ?_
  have e : T a b (basis g) = MonoidAlgebra.single (a * g * b⁻¹) 1 := by
    rw [basis_apply, T_apply, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]; simp
  have i : g = a * g * b⁻¹ ↔ a = g * b * g⁻¹ := by
    rw [eq_comm, mul_inv_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, e]
  change (MonoidAlgebra.single (a * g * b⁻¹) (1 : ℂ)).coeff g = _
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_congr (propext i) (fun _ => rfl) fun _ => rfl]
  split_ifs <;> simp

/-- The number is `|C_G(a)|` if `a` and `b` are conjugate, and `0` otherwise. -/
lemma count (a b : G) : (univ.filter fun g : G => a = g * b * g⁻¹).card =
    if IsConj a b then Nat.card (Subgroup.centralizer {a}) else 0 := by
  split_ifs with h
  · obtain ⟨t, rfl⟩ := isConj_iff.mp h.symm
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_bij' (fun g _ => g * t⁻¹) (fun g _ => g * t) ?_ ?_ (by simp) (by simp)
    · intro g hg
      have hg := (mem_filter.mp hg).2
      refine mem_filter.mpr ⟨mem_univ _, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
      calc
        _ = g * b * g⁻¹ * (g * t⁻¹) := by group
        _ = _ := by rw [← hg]
    · intro g hg
      have hg := Subgroup.mem_centralizer_singleton_iff.mp (mem_filter.mp hg).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      calc
        _ = t * b * t⁻¹ * g * g⁻¹ := by group
        _ = g * (t * b * t⁻¹) * g⁻¹ := by rw [hg]
        _ = _ := by group
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro g _ e
    exact h (isConj_iff.mpr ⟨g, e.symm⟩).symm

/-! ### Step 2 -/

section
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
  [∀ j, FiniteDimensional ℂ (X j)] (τ : ∀ j, Representation ℂ G (X j))

/-- The map `x ↦ (ρ_χ(x))_χ`. -/
def Φ : MonoidAlgebra ℂ G →ₐ[ℂ] ∀ j, End ℂ (X j) := AlgHom.pi fun j => (τ j).asAlgebraHom

omit [Fintype G] in
/-- An isomorphism carries the action of `x` to the action of `x`. -/
lemma equiv_act {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) (x : MonoidAlgebra ℂ G) (v : V) :
    e (ρ.asAlgebraHom x v) = σ.asAlgebraHom x (e v) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [asAlgebraHom_of, asAlgebraHom_of]
    exact IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

omit [Fintype G] in
/-- The action of `x` on an invariant subspace is the restriction of its action. -/
lemma sub_act {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (U : Subrepresentation ρ) (x : MonoidAlgebra ℂ G) (v : U.toSubmodule) :
    ((U.toRepresentation.asAlgebraHom x v : U.toSubmodule) : V) = ρ.asAlgebraHom x v := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [asAlgebraHom_of, asAlgebraHom_of]; rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, ← hx, ← hy]; rfl
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, ← hx]; rfl

variable {τ}

omit [Fintype ι] [∀ j, FiniteDimensional ℂ (X j)] in
/-- If `x` acts as `0` on every irreducible representation, then it acts as `0` on every representation. -/
lemma acts_zero (H : Complete τ) {x : MonoidAlgebra ℂ G} (hx : ∀ j, (τ j).asAlgebraHom x = 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ρ.asAlgebraHom x = 0 := by
  have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  obtain ⟨k, U, dec⟩ := CompleteReducibility.complete_reducibility ne ρ
  have zero (i) (v : (U i).toSubmodule) : ρ.asAlgebraHom x v = 0 := by
    obtain ⟨⟨d, σ, hσ⟩, ⟨e⟩⟩ := CharacterDetermines.coordinates _ (dec.irreducible i)
    obtain ⟨j, ⟨f⟩⟩ := H.all d σ hσ
    have : (U i).toRepresentation.asAlgebraHom x v = 0 := by
      apply (e.trans f).toLinearEquiv.injective
      refine (equiv_act (e.trans f) x v).trans ?_
      rw [hx]; simp
    rw [← sub_act, this]; rfl
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ i, (U i).toSubmodule := dec.internal.submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem i v hv => exact zero i ⟨v, hv⟩
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, hv, hw]; simp

omit [Fintype ι] [∀ j, FiniteDimensional ℂ (X j)] in
/-- The map is injective: `x` acts as `0` on `ℂ[G]`, and `x e = x`. -/
lemma injective (H : Complete τ) : Function.Injective (Φ τ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := acts_zero H (fun j => congrFun hx j) (perm ℂ G G)
  have act (x : MonoidAlgebra ℂ G) : (perm ℂ G G).asAlgebraHom x (Pi.single 1 1) = ⇑x.coeff := by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [asAlgebraHom_of, perm_single]
      funext y
      simp [Pi.single_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
    | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]; rfl
    | smul r x hx => rw [map_smul, LinearMap.smul_apply, hx]; rfl
  have := act x
  rw [h] at this
  exact MonoidAlgebra.ext (Finsupp.ext fun g => (congrFun this g).symm)

/-- Both sides have the dimension `|G|`, so the map is an isomorphism. -/
def iso (H : Complete τ) : MonoidAlgebra ℂ G ≃ₐ[ℂ] ∀ j, End ℂ (X j) :=
  AlgEquiv.ofBijective (Φ τ) <| by
    have : FiniteDimensional ℂ (MonoidAlgebra ℂ G) := basis.finiteDimensional_of_finite
    have dim : finrank ℂ (MonoidAlgebra ℂ G) = finrank ℂ (∀ j, End ℂ (X j)) := by
      rw [finrank_eq_card_basis basis, finrank_pi_fintype, ← Nat.card_eq_fintype_card, ← squares H]
      exact sum_congr rfl fun j _ => by rw [finrank_linearMap, sq]
    exact ⟨injective H, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Φ τ).toLinearMap) dim).mp (injective H)⟩

/-- The map `(X_χ) ↦ (A_χ X_χ B_χ)` on the blocks. -/
def sides (A B : ∀ j, End ℂ (X j)) : End ℂ (∀ j, End ℂ (X j)) :=
  LinearMap.mulLeft ℂ A ∘ₗ LinearMap.mulRight ℂ B

omit [Fintype G] in
/-- The matrix unit `E_{ik}` goes to a matrix with the entry `A_{ii} B_{kk}` at the place `(i, k)`; so the
trace of `X ↦ A X B` is `tr A tr B`, summed over the blocks. -/
lemma trace_sides (A B : ∀ j, End ℂ (X j)) : LinearMap.trace ℂ _ (sides A B) =
    ∑ j, LinearMap.trace ℂ _ (A j) * LinearMap.trace ℂ _ (B j) := by
  let b (j) := finBasis ℂ (X j)
  let M (j) : End ℂ (X j) ≃ₗ[ℂ] Matrix _ _ ℂ := LinearMap.toMatrix (b j) (b j)
  let E (j) : Basis _ ℂ (End ℂ (X j)) := (Matrix.stdBasis ℂ _ _).map (M j).symm
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basis E), Matrix.trace, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [LinearMap.trace_eq_matrix_trace ℂ (b j), LinearMap.trace_eq_matrix_trace ℂ (b j), Matrix.trace,
    Matrix.trace, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  have unit : (Pi.basis E ⟨j, (i, k)⟩) j = (M j).symm (Matrix.single i k 1) := by
    rw [Pi.basis_apply, Pi.single_eq_same, Basis.map_apply, Matrix.stdBasis_eq_single]
  have coord (F : ∀ j, End ℂ (X j)) : (Pi.basis E).repr F ⟨j, (i, k)⟩ = M j (F j) i k := by
    rw [Pi.basis_repr, Basis.map_repr]
    change (Matrix.stdBasis ℂ _ _).repr (M j (F j)) (i, k) = _
    rfl
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, coord]
  change M j (A j * ((Pi.basis E ⟨j, (i, k)⟩) j * B j)) i k = _
  rw [unit]
  change LinearMap.toMatrix (b j) (b j) (A j * ((M j).symm (Matrix.single i k 1) * B j)) i k = _
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul]
  have : LinearMap.toMatrix (b j) (b j) ((M j).symm (Matrix.single i k 1)) = Matrix.single i k 1 :=
    (M j).apply_symm_apply _
  rw [this, ← mul_assoc]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

/-- `tr T = ∑ χ(a) χ(b⁻¹)`. -/
lemma trace_blocks (H : Complete τ) (a b : G) :
    LinearMap.trace ℂ _ (T a b) = ∑ j, (τ j).character a * (τ j).character b⁻¹ := by
  have carry : (iso H).toLinearEquiv.conj (T a b) = sides (fun j => τ j a) fun j => τ j b⁻¹ := by
    refine LinearMap.ext fun F => ?_
    rw [LinearEquiv.conj_apply_apply, T_apply]
    refine (map_mul (iso H) _ _).trans ?_
    rw [map_mul, show iso H ((iso H).toLinearEquiv.symm F) = F from (iso H).apply_symm_apply F, mul_assoc]
    have (g : G) : iso H (MonoidAlgebra.single g 1) = fun j => τ j g :=
      funext fun j => asAlgebraHom_single_one _ _
    rw [this, this]; rfl
  rw [← LinearMap.trace_conj' _ (iso H).toLinearEquiv, carry, trace_sides]; rfl

/-- Certifies `grp.rows.columns.proof`. The columns of the character table are orthogonal. -/
theorem columns (H : Complete τ) (a b : G) :
    ∑ j, (τ j).character a * conj ((τ j).character b) =
      if IsConj a b then (Nat.card (Subgroup.centralizer {a}) : ℂ) else 0 := by
  have values (j) : conj ((τ j).character b) = (τ j).character b⁻¹ :=
    (CharacterValues.inverse (τ j) b).symm
  simp_rw [values]
  rw [← trace_blocks H, trace_fixed, count]
  split_ifs <;> simp

end

end Arche.Lessons.Next.N11Rows.Columns
