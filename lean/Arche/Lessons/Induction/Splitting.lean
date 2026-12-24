import Arche.Lessons.Induction.Brauer

/-!
# Representations over a field with enough roots of unity (`grp.induction.splitting`)
-/
noncomputable section
namespace Arche.Lessons.Induction.Splitting
open Representation Module Support _root_.Arche.Lessons.Induction.Brauer
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

universe u
variable {G : Type u} [Group G] [Finite G] (K : Subfield ℂ)

/-- A function with values in `K`, read as a complex function. -/
def ext {X : Type*} (f : X → K) : X → ℂ := fun x => (f x : ℂ)

lemma ind_ext {H : Type*} [Group H] [Finite H] (i : H →* G) (φ : H → K) :
    ind i (ext K φ) = ext K (ind i φ) := by
  ext x
  simp only [ind, ext]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  split_ifs <;> simp

lemma pr_ext (a b : G → K) : pr (ext K a) (ext K b) = (pr a b : K) := by
  simp only [pr, ext]
  push_cast
  rfl

/-- Step 1. Every complex character is a sum with integer coefficients of characters of
representations over `K`: a character of degree `1` has roots of unity as values. -/
lemma over_field {m : ℕ} (hm : ∀ g : G, g ^ m = 1) (hK : ∀ z : ℂ, z ^ m = 1 → z ∈ K)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ f ∈ Virt K G, ext K f = ρ.character := by
  have key : ∀ s ∈ AddSubgroup.closure (LinInd fun E : Subgroup G => Elementary E),
      ∃ f ∈ Virt K G, ext K f = s := by
    intro s hs
    induction hs using AddSubgroup.closure_induction with
    | mem s hs =>
      obtain ⟨E, -, L, rfl⟩ := hs
      have val (h : E) (z : ℂ) : L h z = L h 1 * z := by
        have := (L h).map_smul z 1
        simpa [mul_comm] using this
      have root (h : E) : L h 1 ∈ K := by
        apply hK
        have : ∀ n : ℕ, (L (h ^ n)) 1 = (L h 1) ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, map_mul, mul_apply_eq_comp, val (h ^ n), ih, pow_succ]
        rw [← this, show h ^ m = 1 from Subtype.ext (hm h.1), map_one L]; rfl
      let M : Representation K E K :=
        { toFun := fun h => LinearMap.mulLeft K ⟨L h 1, root h⟩
          map_one' := by ext; simp
          map_mul' := fun a b => by
            ext
            simp only [LinearMap.mulLeft_apply, mul_apply_eq_comp, mul_one, map_mul]
            rw [val a (L b 1)]; rfl }
      have hM : ext K M.character = L.character := by
        ext h
        have h1 : LinearMap.trace K K (M h) = ⟨L h 1, root h⟩ := by
          rw [LinearMap.trace_eq_matrix_trace K (Basis.singleton Unit K)]
          simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
            Finset.univ_unique, Finset.sum_singleton]
          change (Basis.singleton Unit K).repr (⟨L h 1, root h⟩ * Basis.singleton Unit K ()) () = _
          simp
        have h2 : LinearMap.trace ℂ ℂ (L h) = L h 1 := by
          rw [LinearMap.trace_eq_matrix_trace ℂ (Basis.singleton Unit ℂ)]
          simp [Matrix.trace, LinearMap.toMatrix_apply]
        exact (congrArg Subtype.val h1).trans h2.symm
      exact ⟨ind E.subtype M.character, AddSubgroup.subset_closure (chars_ind _ (char_mem M)), by
        rw [← ind_ext, hM, coind_character]⟩
    | zero => exact ⟨0, zero_mem _, by ext; simp [ext]⟩
    | add a b _ _ ha hb =>
      obtain ⟨f, hf, rfl⟩ := ha
      obtain ⟨g, hg, rfl⟩ := hb
      exact ⟨f + g, add_mem hf hg, by ext; simp [ext]⟩
    | neg a _ ha =>
      obtain ⟨f, hf, rfl⟩ := ha
      exact ⟨-f, neg_mem hf, by ext; simp [ext]⟩
  exact key _ (brauer ρ)

/-- The elements of `G` act by matrices with entries in `K` in a suitable basis. -/
def Written {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ g i j, LinearMap.toMatrix b b (ρ g) i j ∈ K

/-- Step 2. An irreducible character is one of the irreducible characters over `K`. -/
lemma irreducible {m : ℕ} (hm : ∀ g : G, g ^ m = 1) (hK : ∀ z : ℂ, z ^ m = 1 → z ∈ K)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [IsIrreducible ρ] : Written K ρ := by
  obtain ⟨f, hf, e⟩ := over_field K hm hK ρ
  have norm : pr f f = 1 := by
    apply Subtype.ext
    rw [← pr_ext, e]
    exact pr_self (irr_mem ρ)
  have deg : f 1 = (finrank ℂ V : ℕ) := by
    apply Subtype.ext
    have := congrFun e 1
    rw [char_one] at this
    rw [show ((f 1 : K) : ℂ) = ext K f 1 from rfl, this]; simp
  obtain ⟨n, τ, _, hτ⟩ := irr_of_norm hf norm deg
  -- the same matrices, over `ℂ`
  let A : G →* Matrix (Fin n) (Fin n) ℂ :=
    (K.subtype.mapMatrix.toMonoidHom).comp ((LinearMap.toMatrixAlgEquiv'.toMonoidHom).comp τ)
  let σ : Representation ℂ G (Fin n → ℂ) := (Matrix.toLinAlgEquiv'.toMonoidHom).comp A
  have hσ : σ.character = ρ.character := by
    rw [← e, ← hτ]
    ext g
    change LinearMap.trace ℂ _ (Matrix.toLin' (A g)) = ((LinearMap.trace K _ (τ g) : K) : ℂ)
    rw [show Matrix.toLin' (A g) = (A g).mulVecLin from rfl, Matrix.trace_mulVecLin_eq, LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n))]
    simp only [Matrix.trace, Matrix.diag_apply]
    push_cast
    rfl
  obtain ⟨E⟩ := iso_of_char ρ σ hσ
  have dim : n = finrank ℂ V := by rw [E.toLinearEquiv.finrank_eq]; simp
  subst dim
  let b : Basis (Fin (finrank ℂ V)) ℂ V :=
    (Pi.basisFun ℂ (Fin (finrank ℂ V))).map E.toLinearEquiv.symm
  refine ⟨b, fun g i j => ?_⟩
  have h1 : LinearMap.toMatrix b b (ρ g) i j = A g i j := by
    rw [LinearMap.toMatrix_apply]
    change E (ρ g (E.toLinearEquiv.symm (Pi.basisFun ℂ _ j))) i = _
    have h2 : E (ρ g (E.toLinearEquiv.symm (Pi.basisFun ℂ _ j))) =
        σ g (E (E.toLinearEquiv.symm (Pi.basisFun ℂ _ j))) := E.toIntertwiningMap.isIntertwining _ _ g _
    rw [h2, show E (E.toLinearEquiv.symm (Pi.basisFun ℂ _ j)) = Pi.basisFun ℂ _ j from
      E.toLinearEquiv.apply_symm_apply _]
    change Matrix.toLin' (A g) (Pi.basisFun ℂ _ j) i = _
    simp
  rw [h1]
  exact (LinearMap.toMatrixAlgEquiv' (τ g) i j).2

/-- `grp.induction.splitting.proof`. Let `g ^ m = 1` for all `g ∈ G`, and let `K ⊆ ℂ` be a field
with all `m`-th roots of unity. Then every complex representation of `G` has a basis in which all
elements of `G` act by matrices with entries in `K`. -/
theorem splitting {m : ℕ} (hm : ∀ g : G, g ^ m = 1) (hK : ∀ z : ℂ, z ^ m = 1 → z ∈ K)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ g i j, LinearMap.toMatrix b b (ρ g) i j ∈ K := by
  -- put bases of irreducible summands together
  obtain ⟨n, S, p, j, hS, _, hj⟩ := splitSimple ρ
  have hb (i : Fin n) := (have := hS i; irreducible K hm hK (S i).toRepresentation)
  choose b hb using hb
  let I := (i : Fin n) × Fin (finrank ℂ (S i).toSubmodule)
  let v : I → V := fun x => j x.1 (b x.1 x.2)
  have card : Fintype.card I = finrank ℂ V := by
    have := splitTrace (fun i => (p i).toLinearMap) (fun i => (j i).toLinearMap) hj LinearMap.id
    have h2 (i : Fin n) : (p i).toLinearMap.comp (LinearMap.id.comp (j i).toLinearMap) =
        LinearMap.id := LinearMap.ext fun x => ‹∀ i x, p i (j i x) = x› i x
    simp only [h2, LinearMap.trace_id] at this
    have h3 : finrank ℂ V = ∑ i, finrank ℂ (S i).toSubmodule := by exact_mod_cast this
    rw [h3, ← Nat.card_eq_fintype_card, Nat.card_sigma]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  have span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    rw [← hj x]
    refine sum_mem fun i _ => ?_
    rw [← (b i).sum_repr (p i x), map_sum]
    refine sum_mem fun a _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, a⟩, rfl⟩)
  let B := basisOfTopLeSpanOfCardEqFinrank v span card
  have hB (x : I) : B x = v x := by simp [B]
  let c := B.reindex (Fintype.equivFinOfCardEq card)
  refine ⟨c, fun g s t => ?_⟩
  let e := Fintype.equivFinOfCardEq card
  have act : ρ g (c t) = ∑ a, LinearMap.toMatrix (b (e.symm t).1) (b (e.symm t).1)
      ((S (e.symm t).1).toRepresentation g) a (e.symm t).2 • B ⟨(e.symm t).1, a⟩ := by
    have h1 : c t = v (e.symm t) := by rw [← hB]; simp [c, e]
    rw [h1]
    change ρ g (j _ (b _ _)) = _
    rw [← (j (e.symm t).1).isIntertwining, ← (b (e.symm t).1).sum_repr
      ((S (e.symm t).1).toRepresentation g (b _ (e.symm t).2)), map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, hB, LinearMap.toMatrix_apply]
  rw [LinearMap.toMatrix_apply, act, map_sum, sum_apply]
  refine sum_mem fun a _ => ?_
  rw [map_smul, smul_apply, smul_eq_mul]
  refine mul_mem (hb _ _ _ _) ?_
  rw [show B ⟨(e.symm t).1, a⟩ = c (e ⟨(e.symm t).1, a⟩) by simp [c, e], Basis.repr_self,
    Finsupp.single_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _
end Arche.Lessons.Induction.Splitting
