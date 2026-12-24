import Arche.Lessons.CStarAlgebras.Bicommutant
import Arche.Lessons.CStarAlgebras.MatrixBlocks
import Arche.Lessons.CStarAlgebras.Representation
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! C*-algebras of finite dimension are finite products of full matrix algebras. -/

namespace Arche.Lessons.CStarAlgebras.Finite

open Bicommutant MatrixBlocks ContinuousLinearMap

universe u

set_option linter.unusedSectionVars false

variable {A : Type u} [CStarAlgebra A]

/-- An irreducible representation: the space is not `0`, and `0` and the space are the only
subspaces that are mapped to themselves. -/
def Irreducible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : A →⋆ₐ[ℂ] (E →L[ℂ] E)) : Prop :=
  Nontrivial E ∧ ∀ S : Submodule ℂ E, (∀ a, ∀ x ∈ S, ρ a x ∈ S) → S = ⊥ ∨ S = ⊤

/-- Equivalent representations: a unitary map commutes with the action. -/
def Equivalent {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (ρ : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (τ : A →⋆ₐ[ℂ] (F →L[ℂ] F)) : Prop :=
  ∃ U : E ≃ₗᵢ[ℂ] F, ∀ a x, U (ρ a x) = τ a (U x)

/-! ### Step 2: maps between irreducible spaces -/

section Schur

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {ρ : A →⋆ₐ[ℂ] (E →L[ℂ] E)} {τ : A →⋆ₐ[ℂ] (F →L[ℂ] F)}

/-- Step 2. An operator on an irreducible space that commutes with the action is a scalar. -/
theorem scalar [FiniteDimensional ℂ E] (h : Irreducible ρ) (T : E →L[ℂ] E)
    (hT : ∀ a x, T (ρ a x) = ρ a (T x)) : ∃ c : ℂ, ∀ x, T x = c • x := by
  have := h.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T.toLinearMap
  refine ⟨c, fun x => ?_⟩
  have inv : ∀ a, ∀ x ∈ Module.End.eigenspace T.toLinearMap c,
      ρ a x ∈ Module.End.eigenspace T.toLinearMap c := by
    intro a x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    exact (hT a x).trans ((congrArg (ρ a) hx).trans (map_smul _ _ _))
  have top := (h.2 _ inv).resolve_left hc
  exact Module.End.mem_eigenspace_iff.mp (top ▸ Submodule.mem_top : x ∈ _)

/-- Step 2. A nonzero map between irreducible spaces that commutes with the action is a multiple of
a unitary map. -/
theorem equivalent_of_ne_zero [FiniteDimensional ℂ E] (hE : Irreducible ρ) (hF : Irreducible τ)
    (T : E →L[ℂ] F) (hT : ∀ a x, T (ρ a x) = τ a (T x)) (h0 : T ≠ 0) : Equivalent ρ τ := by
  -- `T*` commutes with the action too
  have hT' : ∀ a y, adjoint T (τ a y) = ρ a (adjoint T y) := by
    intro a y
    refine ext_inner_right ℂ fun x => ?_
    have s : adjoint (ρ (star a)) = ρ a := by
      rw [map_star, star_eq_adjoint, adjoint_adjoint]
    have s' : adjoint (τ (star a)) = τ a := by
      rw [map_star, star_eq_adjoint, adjoint_adjoint]
    rw [adjoint_inner_left, ← s, adjoint_inner_left, adjoint_inner_left, hT, ← s',
      adjoint_inner_left]
  obtain ⟨c, hc⟩ := scalar hE (adjoint T ∘L T) fun a x => by
    change adjoint T (T (ρ a x)) = ρ a (adjoint T (T x)); rw [hT, hT']
  have sq (x : E) : ((‖T x‖ ^ 2 : ℝ) : ℂ) = c * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := adjoint_inner_right T x (T x)
    rw [show adjoint T (T x) = c • x from hc x, inner_smul_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at h1
    push_cast; exact h1.symm
  obtain ⟨x₀, hx₀⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h; exact h0 (ContinuousLinearMap.ext h)
  have x0 : x₀ ≠ 0 := by rintro rfl; exact hx₀ (map_zero T)
  -- the scalar is a positive number `r²`
  let r := ‖T x₀‖ / ‖x₀‖
  have r0 : 0 < r := div_pos (norm_pos_iff.mpr hx₀) (norm_pos_iff.mpr x0)
  have cr : c = ((r ^ 2 : ℝ) : ℂ) := by
    have h := sq x₀
    have n : ((‖x₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos (norm_pos_iff.mpr x0) 2).ne'
    rw [eq_comm, div_pow, Complex.ofReal_div, div_eq_iff n]; exact h
  have norm (x : E) : ‖T x‖ = r * ‖x‖ := by
    have h := sq x
    rw [cr, ← Complex.ofReal_mul] at h
    have h' : ‖T x‖ ^ 2 = (r * ‖x‖) ^ 2 := by rw [mul_pow]; exact_mod_cast h
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h'
  let U₀ : E →ₗᵢ[ℂ] F :=
    { toLinearMap := (((r⁻¹ : ℝ) : ℂ) • T).toLinearMap
      norm_map' := fun x => by
        change ‖((r⁻¹ : ℝ) : ℂ) • T x‖ = ‖x‖
        rw [norm_smul, Complex.norm_real, norm, Real.norm_of_nonneg (inv_pos.mpr r0).le,
          inv_mul_cancel_left₀ r0.ne'] }
  have comm (a : A) (x : E) : U₀ (ρ a x) = τ a (U₀ x) := by
    change ((r⁻¹ : ℝ) : ℂ) • T (ρ a x) = τ a (((r⁻¹ : ℝ) : ℂ) • T x)
    rw [hT, map_smul]
  -- its image is mapped to itself and is not `0`
  have onto : Function.Surjective U₀ := by
    have := hE.1
    have inv : ∀ a, ∀ y ∈ LinearMap.range U₀.toLinearMap, τ a y ∈ LinearMap.range U₀.toLinearMap := by
      rintro a _ ⟨x, rfl⟩; exact ⟨ρ a x, comm a x⟩
    rcases hF.2 _ inv with h | h
    · exfalso
      have : U₀ x₀ = 0 := (Submodule.mem_bot ℂ).mp (h ▸ ⟨x₀, rfl⟩)
      exact x0 (U₀.injective (this.trans (map_zero U₀).symm))
    · exact LinearMap.range_eq_top.mp h
  exact ⟨LinearIsometryEquiv.ofSurjective U₀ onto, comm⟩

end Schur

/-! ### Step 4: the commutant on the sum of the different irreducible spaces -/

section Sum

variable {k : ℕ} {E : Fin k → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)] [∀ i, CompleteSpace (E i)]

/-- The operator on `H' = E₁ ⊕ ⋯ ⊕ E_k` that is `T i` on `E i`. -/
noncomputable def diagonal (T : ∀ i, E i →L[ℂ] E i) : PiLp 2 E →L[ℂ] PiLp 2 E :=
  (PiLp.continuousLinearEquiv 2 ℂ E).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => T i ∘L PiLp.proj 2 E i)

theorem diagonal_apply (T : ∀ i, E i →L[ℂ] E i) (x : PiLp 2 E) (i : Fin k) :
    diagonal T x i = T i (x i) := rfl

theorem diagonal_star (T : ∀ i, E i →L[ℂ] E i) :
    star (diagonal T) = diagonal fun i => star (T i) := by
  refine ((eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  simp only [PiLp.inner_apply, diagonal_apply]
  exact Finset.sum_congr rfl fun i _ => adjoint_inner_left _ _ _

/-- The embedding of `E j`. -/
noncomputable def put (j : Fin k) : E j →L[ℂ] PiLp 2 E :=
  (PiLp.continuousLinearEquiv 2 ℂ E).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ E j

theorem put_same (j : Fin k) (x : E j) : put j x j = x := Pi.single_eq_same (M := E) j x

theorem put_ne {i j : Fin k} (h : i ≠ j) (x : E j) : put j x i = 0 :=
  Pi.single_eq_of_ne (M := E) h x

theorem diagonal_put (T : ∀ i, E i →L[ℂ] E i) (j : Fin k) (x : E j) :
    diagonal T (put j x) = put j (T j x) := by
  ext i
  rw [diagonal_apply]
  by_cases h : i = j
  · subst h; rw [put_same, put_same]
  · rw [put_ne h, put_ne h, map_zero]

theorem sum_put (x : PiLp 2 E) : ∑ j, put j (x j) = x := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · exact put_same i _
  · exact fun j _ h => put_ne h.symm _
  · exact fun h => absurd (Finset.mem_univ i) h

/-- Step 4. If the representations on the `E i` are irreducible and pairwise not equivalent, every
family of operators on the `E i` comes from an element of `A`. -/
theorem full (ρ : ∀ i, A →⋆ₐ[ℂ] (E i →L[ℂ] E i)) (irr : ∀ i, Irreducible (ρ i))
    (ne : ∀ i j, i ≠ j → ¬ Equivalent (ρ i) (ρ j)) (T : ∀ i, E i →L[ℂ] E i) :
    ∃ a, ∀ i, ρ i a = T i := by
  let M : Set (PiLp 2 E →L[ℂ] PiLp 2 E) := Set.range fun a => diagonal fun i => ρ i a
  have hM : OperatorAlgebra M :=
    { one := ⟨1, by ext x i; rw [diagonal_apply, map_one]; rfl⟩
      add := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        exact ⟨a + b, by ext x i; simp only [diagonal_apply, map_add]; rfl⟩
      mul := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        exact ⟨a * b, by ext x i; simp only [diagonal_apply, map_mul]; rfl⟩
      star := by
        rintro _ ⟨a, rfl⟩
        exact ⟨star a, by simp only [diagonal_star, map_star]⟩
      smul := by
        rintro c _ ⟨a, rfl⟩
        exact ⟨c • a, by ext x i; simp only [diagonal_apply, map_smul]; rfl⟩ }
  -- the diagonal operators are in the bicommutant
  have mem : diagonal T ∈ commutant (commutant M) := by
    intro R hR
    -- the entries of `R` commute with the action
    let r (i j : Fin k) : E j →L[ℂ] E i := PiLp.proj 2 E i ∘L R ∘L put j
    have entry (i j) (a : A) (x : E j) : r i j (ρ j a x) = ρ i a (r i j x) := by
      have h := congrArg (fun z : PiLp 2 E => z i) (DFunLike.congr_fun (hR _ ⟨a, rfl⟩) (put j x))
      change diagonal (fun i => ρ i a) (R (put j x)) i =
        R (diagonal (fun i => ρ i a) (put j x)) i at h
      rw [diagonal_put, diagonal_apply] at h
      exact h.symm
    have off (i j) (h : i ≠ j) : r i j = 0 := by
      by_contra h0
      exact ne j i h.symm (equivalent_of_ne_zero (irr j) (irr i) (r i j) (entry i j) h0)
    -- so `R` is a scalar on each `E j`
    have key (j) : ∃ c : ℂ, ∀ x, R (put j x) = c • put j x := by
      obtain ⟨c, hc⟩ := scalar (irr j) (r j j) (entry j j)
      refine ⟨c, fun x => ?_⟩
      ext i
      change r i j x = c • put j x i
      by_cases h : i = j
      · subst h; rw [put_same]; exact hc x
      · rw [off i j h, put_ne h, smul_zero]; rfl
    ext1 x
    change R (diagonal T x) = diagonal T (R x)
    conv_lhs => rw [← sum_put x]
    conv_rhs => rw [← sum_put x]
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨c, hc⟩ := key j
    rw [diagonal_put, hc, hc, map_smul, diagonal_put]
  rw [Bicommutant.finite hM] at mem
  obtain ⟨a, ha⟩ := mem
  refine ⟨a, fun i => ?_⟩
  ext x
  have := congrArg (fun z : PiLp 2 E => z i) (DFunLike.congr_fun ha (put i x))
  change diagonal (fun i => ρ i a) (put i x) i = diagonal T (put i x) i at this
  rwa [diagonal_apply, diagonal_apply, put_same] at this

end Sum

/-! ### Steps 1 and 3: splitting into irreducible spaces -/

section Split

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- A subspace that is mapped to itself by `A`. -/
def Invariant (E : Submodule ℂ H) : Prop := ∀ a, ∀ x ∈ E, π a x ∈ E

variable {π}

/-- Step 1. The orthogonal complement is mapped to itself. -/
theorem Invariant.perp {E : Submodule ℂ H} (h : Invariant π E) : Invariant π Eᗮ := by
  intro a y hy
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro x hx
  rw [← adjoint_inner_left, ← star_eq_adjoint, ← map_star]
  exact hy _ (h (star a) x hx)

variable [FiniteDimensional ℂ H]

/-- The action on such a subspace. -/
noncomputable def restrict (E : Submodule ℂ H) (h : Invariant π E) : A →⋆ₐ[ℂ] (E →L[ℂ] E) where
  toFun a := (π a ∘L E.subtypeL).codRestrict E fun x => h a x x.2
  map_one' := by ext x; exact DFunLike.congr_fun (map_one π) (x : H)
  map_mul' a b := by ext x; exact DFunLike.congr_fun (map_mul π a b) (x : H)
  map_zero' := by ext x; exact DFunLike.congr_fun (map_zero π) (x : H)
  map_add' a b := by ext x; exact DFunLike.congr_fun (map_add π a b) (x : H)
  commutes' c := by
    ext x
    have := DFunLike.congr_fun (AlgHomClass.commutes π c) (x : H)
    rw [Algebra.algebraMap_eq_smul_one] at this ⊢
    rw [Algebra.algebraMap_eq_smul_one] at this ⊢
    exact this
  map_star' a := by
    refine (eq_adjoint_iff _ _).mpr fun x y => ?_
    change inner ℂ (π (star a) (x : H)) (y : H) = inner ℂ (x : H) (π a (y : H))
    rw [map_star]; exact adjoint_inner_left _ _ _

theorem restrict_apply (E : Submodule ℂ H) (h : Invariant π E) (a : A) (x : E) :
    (restrict E h a x : H) = π a x := rfl

/-- Step 1. Every invariant subspace is a sum of invariant subspaces on which `A` acts
irreducibly; they are pairwise orthogonal. -/
theorem split (d : ℕ) : ∀ E : Submodule ℂ H, Module.finrank ℂ E ≤ d → Invariant π E →
    ∃ s : Set (Submodule ℂ H), s.Finite ∧ sSup s = E ∧ s.Pairwise (fun F G => F ⟂ G) ∧
      ∀ F ∈ s, ∃ h : Invariant π F, Irreducible (restrict F h) := by
  induction d with
  | zero =>
    intro E hd _
    have : E = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hd)
    exact ⟨∅, Set.finite_empty, by rw [sSup_empty, this], Set.pairwise_empty _, by simp⟩
  | succ d ih =>
    intro E hd hE
    by_cases bot : E = ⊥
    · exact ⟨∅, Set.finite_empty, by rw [sSup_empty, bot], Set.pairwise_empty _, by simp⟩
    by_cases irr : Irreducible (restrict E hE)
    · exact ⟨{E}, Set.finite_singleton E, sSup_singleton, Set.pairwise_singleton _ _, by
        rintro _ rfl; exact ⟨hE, irr⟩⟩
    -- a proper invariant subspace `F` and its complement in `E`
    have nt : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr bot
    obtain ⟨S, hS, S0, S1⟩ : ∃ S : Submodule ℂ E, (∀ a, ∀ x ∈ S, restrict E hE a x ∈ S) ∧
        S ≠ ⊥ ∧ S ≠ ⊤ := by
      by_contra! h
      exact irr ⟨nt, fun S hS => or_iff_not_imp_left.mpr (h S hS)⟩
    let F := S.map E.subtype
    have FE : F ≤ E := Submodule.map_subtype_le E S
    have hF : Invariant π F := by
      rintro a _ ⟨x, hx, rfl⟩; exact ⟨_, hS a x hx, rfl⟩
    have F0 : F ≠ ⊥ := fun h => S0
      (Submodule.map_injective_of_injective E.subtype_injective (h.trans (Submodule.map_bot E.subtype).symm))
    have F1 : F ≠ E := fun h => S1 (by
      refine Submodule.map_injective_of_injective E.subtype_injective ?_
      change F = _
      rw [h, Submodule.map_subtype_top])
    let G := Fᗮ ⊓ E
    have hG : Invariant π G := fun a x hx => ⟨hF.perp a x hx.1, hE a x hx.2⟩
    have sum : F ⊔ G = E := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection FE
    have G1 : G ≠ E := by
      intro h
      refine F0 ((Submodule.eq_bot_iff F).mpr fun x hx => ?_)
      have : x ∈ G := h ▸ FE hx
      exact inner_self_eq_zero.mp (this.1 x hx)
    have dF : Module.finrank ℂ F < Module.finrank ℂ E := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne FE F1)
    have dG : Module.finrank ℂ G < Module.finrank ℂ E := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inf_le_right : G ≤ E) G1)
    obtain ⟨s, sf, ss, sp, si⟩ := ih F (by omega) hF
    obtain ⟨t, tf, ts, tp, ti⟩ := ih G (by omega) hG
    have FG : F ⟂ G := (Submodule.isOrtho_orthogonal_right F).mono_right inf_le_left
    refine ⟨s ∪ t, sf.union tf, by rw [sSup_union, ss, ts, sum], ?_, ?_⟩
    · have o : ∀ K ∈ s, ∀ L ∈ t, K ⟂ L := fun K hK L hL =>
        FG.mono (ss ▸ le_sSup hK) (ts ▸ le_sSup hL)
      exact Set.pairwise_union.mpr ⟨sp, tp, fun K hK L hL _ => ⟨o K hK L hL, (o K hK L hL).symm⟩⟩
    · rintro K (hK | hK)
      · exact si K hK
      · exact ti K hK

end Split

/-- Equivalent representations have the same kernel. -/
theorem Equivalent.zero {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ρ : A →⋆ₐ[ℂ] (E →L[ℂ] E)} {τ : A →⋆ₐ[ℂ] (F →L[ℂ] F)} (h : Equivalent ρ τ) {a : A}
    (ha : ρ a = 0) : τ a = 0 := by
  obtain ⟨U, hU⟩ := h
  ext y
  obtain ⟨x, rfl⟩ := U.surjective y
  rw [← hU, ha]; exact map_zero U

/-- Step 3. There are finitely many irreducible representations on spaces of finite dimension,
pairwise not equivalent, such that `A` acts injectively on their sum. -/
theorem pieces (A : Type u) [CStarAlgebra A] [Nontrivial A] [FiniteDimensional ℂ A] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (k : ℕ) (E : Fin k → Submodule ℂ H)
      (ρ : ∀ i, A →⋆ₐ[ℂ] (E i →L[ℂ] E i)), (∀ i, Irreducible (ρ i)) ∧
      (∀ i j, i ≠ j → ¬ Equivalent (ρ i) (ρ j)) ∧ ∀ a, (∀ i, ρ i a = 0) → a = 0 := by
  obtain ⟨R, hf, inj⟩ := Representation.exists_finiteDimensional (A := A)
  obtain ⟨s, sf, ss, -, si⟩ := split (π := R.π) _ ⊤ le_rfl fun _ _ _ => trivial
  have := sf.to_subtype
  -- one piece of each type
  let r : Setoid s :=
    { r := fun F G => Equivalent (restrict F.1 (si F F.2).1) (restrict G.1 (si G G.2).1)
      iseqv :=
        { refl := fun _ => ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩
          symm := by
            rintro F G ⟨U, h⟩
            exact ⟨U.symm, fun a x => U.injective (by
              rw [h, U.apply_symm_apply, U.apply_symm_apply])⟩
          trans := by
            rintro F G K ⟨U, h⟩ ⟨V, h'⟩
            exact ⟨U.trans V, fun a x => (congrArg V (h a x)).trans (h' a _)⟩ } }
  have := Fintype.ofFinite (Quotient r)
  let e := (Fintype.equivFin (Quotient r)).symm
  let P (i : Fin (Fintype.card (Quotient r))) : s := (e i).out
  refine ⟨R.H, _, _, hf, _, fun i => (P i).1, fun i => restrict (P i).1 (si _ (P i).2).1,
    fun i => (si _ (P i).2).2, fun i j hij h => hij ?_, fun a ha => ?_⟩
  · have h' : (⟦P i⟧ : Quotient r) = ⟦P j⟧ := Quotient.sound h
    rw [Quotient.out_eq, Quotient.out_eq] at h'
    exact e.injective h'
  · have all : ∀ F : s, restrict F.1 (si F F.2).1 a = 0 := by
      intro F
      obtain ⟨i, hi⟩ := e.surjective ⟦F⟧
      have eqv : Equivalent (restrict (P i).1 (si _ (P i).2).1) (restrict F.1 (si F F.2).1) :=
        Quotient.exact ((Quotient.out_eq (e i)).trans hi)
      exact eqv.zero (ha i)
    have top : (⊤ : Submodule ℂ R.H) ≤ LinearMap.ker (R.π a).toLinearMap := by
      rw [← ss]
      refine sSup_le fun F hF x hx => ?_
      exact congrArg Subtype.val (DFunLike.congr_fun (all ⟨F, hF⟩) (⟨x, hx⟩ : F))
    refine inj ?_
    rw [map_zero]
    ext x
    exact top (Submodule.mem_top : x ∈ _)

open scoped Matrix.Norms.L2Operator

/-- Step 4. The isomorphism with a product of matrix algebras. -/
theorem product (A : Type u) [CStarAlgebra A] [Nontrivial A] [FiniteDimensional ℂ A] :
    ∃ (k : ℕ) (n : Fin k → ℕ), 1 ≤ k ∧ (∀ i, 1 ≤ n i) ∧
      ∃ F : A ≃⋆ₐ[ℂ] Blocks n, ∀ a, ‖F a‖ = ‖a‖ := by
  obtain ⟨H, _, _, _, k, E, ρ, irr, ne, inj⟩ := pieces A
  let n (i : Fin k) := Module.finrank ℂ (E i)
  -- the operators on `E i` are matrices
  let m (i : Fin k) : (E i →L[ℂ] E i) ≃⋆ₐ[ℂ] Matrix (Fin (n i)) (Fin (n i)) ℂ :=
    ((stdOrthonormalBasis ℂ (E i)).repr.conjStarAlgEquiv).trans
      (Matrix.toEuclideanCLM (n := Fin (n i)) (𝕜 := ℂ)).symm
  let F₀ : A →⋆ₐ[ℂ] Blocks n :=
    { toFun := fun a i => m i (ρ i a)
      map_one' := funext fun i => by rw [map_one, map_one]; rfl
      map_mul' := fun a b => funext fun i => by rw [map_mul, map_mul]; rfl
      map_zero' := funext fun i => by rw [map_zero, map_zero]; rfl
      map_add' := fun a b => funext fun i => by rw [map_add, map_add]; rfl
      commutes' := fun c => funext fun i => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, map_one,
          Algebra.algebraMap_eq_smul_one]; rfl
      map_star' := fun a => funext fun i => by rw [map_star, map_star]; rfl }
  have F₀_apply (a i) : F₀ a i = m i (ρ i a) := rfl
  have injective : Function.Injective F₀ := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => inj a fun i => ?_
    have := congrFun ha i
    rw [F₀_apply] at this
    exact (m i).injective (this.trans (map_zero (m i)).symm)
  have surjective : Function.Surjective F₀ := by
    intro B
    obtain ⟨a, ha⟩ := full ρ irr ne fun i => (m i).symm (B i)
    refine ⟨a, funext fun i => ?_⟩
    rw [F₀_apply, ha, (m i).apply_symm_apply]
  have k0 : 1 ≤ k := by
    rw [Nat.one_le_iff_ne_zero]
    rintro rfl
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    exact hab (injective (funext fun i => i.elim0))
  refine ⟨k, n, k0, fun i => ?_, StarAlgEquiv.ofBijective F₀ ⟨injective, surjective⟩,
    fun a => NonUnitalStarAlgHom.norm_map F₀ injective a⟩
  have := (irr i).1
  exact Module.finrank_pos

/-- ana.cstar.finite.proof. A C*-algebra of finite dimension is isomorphic to a finite product of
matrix algebras with the operator norm; the sizes are determined up to order by the algebra; its
dimension is `∑ nᵢ²`; if it is commutative, all `nᵢ` are `1` and it is isomorphic to `ℂ^k`. -/
theorem finiteAlgebra (A : Type u) [CStarAlgebra A] [Nontrivial A] [FiniteDimensional ℂ A] :
    ∃ (k : ℕ) (n : Fin k → ℕ), 1 ≤ k ∧ (∀ i, 1 ≤ n i) ∧
      (∃ F : A ≃⋆ₐ[ℂ] (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ), ∀ a, ‖F a‖ = ‖a‖) ∧
      (∀ (l : ℕ) (m : Fin l → ℕ), (∀ i, 1 ≤ m i) →
        Nonempty (A ≃⋆ₐ[ℂ] (∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ)) →
        ∃ σ : Fin k ≃ Fin l, ∀ i, m (σ i) = n i) ∧
      Module.finrank ℂ A = ∑ i, n i ^ 2 ∧
      ((∀ a b : A, a * b = b * a) → (∀ i, n i = 1) ∧ Nonempty (A ≃⋆ₐ[ℂ] (Fin k → ℂ))) := by
  obtain ⟨k, n, hk, hn, F, hF⟩ := product A
  refine ⟨k, n, hk, hn, ⟨F, hF⟩, fun l m hm ⟨G⟩ =>
    sizes hn hm (F.symm.trans G).toAlgEquiv, ?_, fun comm => ?_⟩
  · rw [F.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => by rw [Module.finrank_matrix]; simp [sq]
  · have one : ∀ i, n i = 1 := by
      intro i
      by_contra h
      have h2 : 1 < n i := lt_of_le_of_ne (hn i) (Ne.symm h)
      let p : Fin (n i) := ⟨0, hn i⟩
      let q : Fin (n i) := ⟨1, h2⟩
      have pq : p ≠ q := by simp [p, q, Fin.ext_iff]
      let X : Blocks n := Pi.single i (Matrix.single p q 1)
      let Y : Blocks n := Pi.single i (Matrix.single q p 1)
      have c : X * Y = Y * X := by
        have := congrArg F (comm (F.symm X) (F.symm Y))
        rwa [map_mul, map_mul, F.apply_symm_apply, F.apply_symm_apply] at this
      have := congrFun (congrFun (congrFun c i) p) p
      simp [X, Y, pq] at this
    refine ⟨one, ?_⟩
    obtain rfl : n = fun _ => 1 := funext one
    let G : Blocks (fun _ : Fin k => 1) ≃⋆ₐ[ℂ] (Fin k → ℂ) :=
      { toFun := fun B i => B i 0 0
        invFun := fun c i => Matrix.of fun _ _ => c i
        left_inv := fun B => by
          funext i; ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; rfl
        right_inv := fun c => rfl
        map_mul' := fun B C => by funext i; simp [Matrix.mul_apply]
        map_add' := fun B C => rfl
        map_star' := fun B => rfl
        map_smul' := fun c B => rfl }
    exact ⟨F.trans G⟩

end Arche.Lessons.CStarAlgebras.Finite
