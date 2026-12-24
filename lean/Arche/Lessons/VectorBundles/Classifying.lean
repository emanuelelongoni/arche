import Arche.Lessons.VectorBundles.Homotopy
import Mathlib.LinearAlgebra.Trace

/-! top.bundles.classifying.proof. -/

noncomputable section
open Set Topology Matrix unitInterval
namespace Arche.Lessons.VectorBundles.Classifying
open Shared Shared.VBundle Cocycles Projections

universe u v t
variable {K : Type t} [RCLike K] {k N : ℕ}

/-! ### The Grassmannian -/

/-- `G_k(K^N)`: the orthogonal projections of trace `k`, as a subspace of the matrices. -/
abbrev Gr (K : Type t) [RCLike K] (k N : ℕ) :=
  {q : Matrix (Fin N) (Fin N) K // q * q = q ∧ qᴴ = q ∧ q.trace = k}

/-- The inclusion of `G_k(K^N)` into the matrices. -/
def incl (K : Type t) [RCLike K] (k N : ℕ) : C(Gr K k N, Matrix (Fin N) (Fin N) K) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- The bundle `γ` over the Grassmannian. Its fibre at `q` is the image of `q`. -/
def γ (K : Type t) [RCLike K] (k N : ℕ) : VBundle K (Gr K k N) := proj (incl K k N) fun q => q.2.1

/-- The trace of a projection is the dimension of its image. -/
lemma trace_eq {q : Matrix (Fin N) (Fin N) K} (hq : q * q = q) :
    q.trace = (Module.finrank K (fix q) : K) := by
  have h : LinearMap.IsProj (fix q) q.mulVecLin :=
    ⟨fun v => by rw [mem_fix, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hq], fun v hv => hv⟩
  rw [← h.trace, Matrix.trace_mulVecLin_eq]

lemma finrank_fix (q : Gr K k N) : Module.finrank K (fix q.1) = k := by
  have := (trace_eq q.2.1).symm.trans q.2.2.2
  exact_mod_cast this

lemma γ_rank : (γ K k N).HasRank k := finrank_fix

/-- Vectors of `K^(2N)` as pairs. -/
def pair (v w : Fin N → K) : Fin (N + N) → K := (appendL K N N).symm (v, w)

lemma pair_eq_iff {v w v' w' : Fin N → K} : pair v w = pair v' w' ↔ v = v' ∧ w = w' := by
  rw [pair, pair, (appendL K N N).symm.injective.eq_iff, Prod.mk.injEq]

lemma pair_surj (y : Fin (N + N) → K) : ∃ v w : Fin N → K, pair v w = y :=
  ⟨_, _, (appendL K N N).symm_apply_apply y⟩

lemma continuous_pair {Z : Type*} [TopologicalSpace Z] {f g : Z → Fin N → K} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun z => pair (f z) (g z) :=
  (continuous_appendL_symm N N).comp (hf.prodMk hg)

/-- The block matrix with the blocks `q` and `0`. -/
def block (q : Matrix (Fin N) (Fin N) K) : Matrix (Fin (N + N)) (Fin (N + N)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks q 0 0 0)

lemma pair_comp (v w : Fin N → K) : pair v w ∘ finSumFinEquiv = Sum.elim v w := by
  have h := (appendL K N N).apply_symm_apply (v, w)
  funext s
  rcases s with i | i
  · exact congrFun (congrArg Prod.fst h) i
  · exact congrFun (congrArg Prod.snd h) i

lemma block_mulVec (q : Matrix (Fin N) (Fin N) K) (v w : Fin N → K) :
    block q *ᵥ pair v w = pair (q *ᵥ v) 0 := by
  have h : (block q *ᵥ pair v w) ∘ finSumFinEquiv = Sum.elim (q *ᵥ v) 0 := by
    rw [block, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    rw [Function.comp_assoc]
    simp [pair_comp, Matrix.fromBlocks_mulVec]
  rw [← pair_comp] at h
  exact finSumFinEquiv.surjective.injective_comp_right h

lemma mem_fix_block (q : Matrix (Fin N) (Fin N) K) (v w : Fin N → K) :
    pair v w ∈ fix (block q) ↔ v ∈ fix q ∧ w = 0 := by
  rw [mem_fix, block_mulVec, pair_eq_iff, mem_fix, eq_comm (a := (0 : Fin N → K))]

/-- The map `j : G_k(K^N) → G_k(K^(2N))`. -/
def j (K : Type t) [RCLike K] (k N : ℕ) : C(Gr K k N, Gr K k (N + N)) :=
  ⟨fun q => ⟨block q.1, by
    refine ⟨?_, ?_, ?_⟩
    · apply Matrix.mulVec_injective
      funext y
      obtain ⟨v, w, rfl⟩ := pair_surj y
      rw [← Matrix.mulVec_mulVec, block_mulVec, block_mulVec, Matrix.mulVec_mulVec, q.2.1]
    · rw [block, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
        Matrix.fromBlocks_conjTranspose, q.2.2.1]
      simp
    · have h : (block q.1).trace = (Matrix.fromBlocks q.1 0 0 0).trace :=
        Equiv.sum_comp finSumFinEquiv.symm fun i => Matrix.fromBlocks q.1 0 0 0 i i
      rw [h, Matrix.trace_fromBlocks, q.2.2.2]
      simp⟩, by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_subtypeVal.matrix_fromBlocks continuous_const continuous_const
      continuous_const).matrix_reindex _ _)⟩

variable {X : Type u} [TopologicalSpace X]

/-- `f^*γ` is the bundle `E_f` of the family `f` of projections. -/
def pullIso (f : C(X, Gr K k N)) :
    Iso ((γ K k N).pull f) (proj ((incl K k N).comp f) fun x => (f x).2.1) :=
  Homotopy.pullProj (incl K k N) (fun q => q.2.1) f

/-! ### Step 1: every bundle comes from a map -/

/-- top.bundles.classifying.proof, step 1. For an empty `X` one takes `N = k`. -/
theorem exists_map [CompactSpace X] [T2Space X] (E : VBundle.{u, v} K X) (hE : E.HasRank k) :
    ∃ N, k ≤ N ∧ ∃ f : C(X, Gr K k N), Isom E ((γ K k N).pull f) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · let f : C(X, Gr K k k) := ⟨fun x => hX.elim x, continuous_iff_continuousAt.2 fun x => hX.elim x⟩
    exact ⟨k, le_rfl, f, isom_of_bijective ⟨fun x => hX.elim x, continuous_iff_continuousAt.2
      fun e => hX.elim e.base⟩ fun x => hX.elim x⟩
  obtain ⟨N, ⟨p, hp, hs, hi⟩, -⟩ := Complement.complement E
  have hr : ∀ x, Module.finrank K (fix (p x)) = k := hi.hasRank hE
  let f : C(X, Gr K k N) := ⟨fun x => ⟨p x, hp x, hs x, by rw [trace_eq (hp x), hr]⟩,
    p.continuous.subtype_mk _⟩
  refine ⟨N, ?_, f, hi.trans (Isom.symm ⟨pullIso f⟩)⟩
  rw [← hr x₀]
  exact (Submodule.finrank_le _).trans (Module.finrank_fin_fun K).le

/-! ### Step 2: homotopic maps -/

/-- The map `v ↦ (v, 0)` is an isomorphism `γ ≅ j^*γ'`. -/
lemma isom_j : Isom (γ K k N) ((γ K k (N + N)).pull (j K k N)) := by
  let h : Hom (γ K k N) (proj ((incl K k (N + N)).comp (j K k N)) fun q => (j K k N q).2.1) :=
    { lin := fun q => (((appendL K N N).symm.toLinearMap ∘ₗ LinearMap.inl K _ _) ∘ₗ
          (fix q.1).subtype).codRestrict (fix (block q.1))
            fun v => (mem_fix_block q.1 v.1 0).2 ⟨v.2, rfl⟩
      cont := by
        have h := proj_continuous_iff (p := incl K k N) (hp := fun q => q.2.1).1 continuous_id
        exact proj_continuous_iff.2 ⟨h.1, continuous_pair h.2 continuous_const⟩ }
  refine (isom_of_bijective h fun q => ⟨fun v w hvw => ?_, fun y => ?_⟩).trans
    (Isom.symm ⟨pullIso (j K k N)⟩)
  · exact Subtype.ext (pair_eq_iff.1 (congrArg Subtype.val hvw)).1
  · obtain ⟨v, w, hy⟩ := pair_surj y.1
    have h2 : y.1 ∈ fix (block q.1) := y.2
    rw [← hy, mem_fix_block] at h2
    obtain ⟨hv, rfl⟩ := h2
    exact ⟨⟨v, hv⟩, Subtype.ext hy⟩

/-- top.bundles.classifying.proof, step 2. -/
theorem isom_of_homotopic [CompactSpace X] [T2Space X] (f g : C(X, Gr K k N))
    (h : ((j K k N).comp f).Homotopic ((j K k N).comp g)) :
    Isom ((γ K k N).pull f) ((γ K k N).pull g) := by
  have hj : ∀ f : C(X, Gr K k N), Isom ((γ K k N).pull f)
      ((γ K k (N + N)).pull ((j K k N).comp f)) := fun f =>
    (isom_j.pull f).trans (Isom.symm ⟨pullComp _ (j K k N) f⟩)
  exact ((hj f).trans (Homotopy.homotopic h _)).trans (hj g).symm

/-! ### Step 3: isomorphic bundles -/

variable {E : VBundle.{u, v} K X}

/-- The orthogonal projections onto the images of a bundle map that is injective on each fibre form,
by top.bundles.projections (c), a continuous map to the Grassmannian. -/
def image (hE : E.HasRank k) (f : Hom E (trivial K X N)) (hf : ∀ x, Function.Injective (f.lin x)) :
    C(X, Gr K k N) :=
  ⟨fun x => ⟨orth (LinearMap.range (f.lin x)), (orth_spec _).1, (orth_spec _).2.1, by
    rw [trace_eq (orth_spec _).1, (orth_spec _).2.2]
    exact congrArg Nat.cast ((LinearMap.finrank_range_of_inj (hf x)).trans (hE x))⟩,
    (isom_orth f hf).1.subtype_mk _⟩

/-- The bundle map `v ↦ (cos t · a(v), sin t · b(v))` over `X × [0, π/2]`; the parameter is
`t = πs/2` with `s ∈ [0,1]`. -/
def turn (a b : Hom E (trivial K X N)) :
    Hom (E.pull (⟨Prod.fst, continuous_fst⟩ : C(X × I, X))) (trivial K (X × I) (N + N)) where
  lin z := (appendL K N N).symm.toLinearMap ∘ₗ
    (((Real.cos (Real.pi / 2 * z.2) : ℝ) : K) • a.lin z.1).prod
      (((Real.sin (Real.pi / 2 * z.2) : ℝ) : K) • b.lin z.1)
  cont := by
    have h := pull_continuous_iff (E := E) (h := (⟨Prod.fst, continuous_fst⟩ : C(X × I, X))).1
      continuous_id
    have ha := (trivial_continuous_iff.1 (a.cont.comp h.2)).2
    have hb := (trivial_continuous_iff.1 (b.cont.comp h.2)).2
    have ht : Continuous fun z : (E.pull (⟨Prod.fst, continuous_fst⟩ : C(X × I, X))).Total =>
        Real.pi / 2 * (z.base.2 : ℝ) :=
      continuous_const.mul (continuous_subtypeVal.comp (continuous_snd.comp h.1))
    exact trivial_continuous_iff.2 ⟨h.1, continuous_pair
      ((RCLike.continuous_ofReal.comp (Real.continuous_cos.comp ht)).smul ha)
      ((RCLike.continuous_ofReal.comp (Real.continuous_sin.comp ht)).smul hb)⟩

lemma turn_apply (a b : Hom E (trivial K X N)) (z : X × I) (e : E.Fib z.1) :
    (turn a b).lin z e = pair (((Real.cos (Real.pi / 2 * z.2) : ℝ) : K) • a.lin z.1 e)
      (((Real.sin (Real.pi / 2 * z.2) : ℝ) : K) • b.lin z.1 e) := rfl

/-- It is injective on each fibre, because `cos t` and `sin t` are not both `0`. -/
lemma turn_injective {a b : Hom E (trivial K X N)} (ha : ∀ x, Function.Injective (a.lin x))
    (hb : ∀ x, Function.Injective (b.lin x)) (z : X × I) :
    Function.Injective ((turn a b).lin z) := by
  intro e e' h
  have h := pair_eq_iff.1 ((turn_apply a b z e).symm.trans (h.trans (turn_apply a b z e')))
  by_cases hc : Real.cos (Real.pi / 2 * z.2) = 0
  · have hs : Real.sin (Real.pi / 2 * z.2) ≠ 0 := fun hs => by
      have := Real.sin_sq_add_cos_sq (Real.pi / 2 * z.2)
      rw [hs, hc] at this; norm_num at this
    exact hb z.1 (smul_right_injective _ (RCLike.ofReal_ne_zero.2 hs) h.2)
  · exact ha z.1 (smul_right_injective _ (RCLike.ofReal_ne_zero.2 hc) h.1)

/-- The turning subspaces give a homotopy from `a(E_x) ⊕ 0` to `0 ⊕ b(E_x)`. -/
theorem homotopic_turn (hE : E.HasRank k) {a b : Hom E (trivial K X N)}
    (ha : ∀ x, Function.Injective (a.lin x)) (hb : ∀ x, Function.Injective (b.lin x))
    (F G : C(X, Gr K k (N + N)))
    (hF : ∀ x y, y ∈ fix (F x).1 ↔ ∃ e, pair (a.lin x e) 0 = y)
    (hG : ∀ x y, y ∈ fix (G x).1 ↔ ∃ e, pair 0 (b.lin x e) = y) : F.Homotopic G := by
  let H := image (hE.pull _) (turn a b) (turn_injective ha hb)
  have key : ∀ z (q : Gr K k (N + N)),
      (∀ y, y ∈ fix q.1 ↔ ∃ e, (turn a b).lin z e = y) → H z = q := fun z q h => by
    refine Subtype.ext (eq_orth q.2.1 q.2.2.1 ?_).symm
    ext y
    exact (h y).trans LinearMap.mem_range.symm
  refine ⟨{ toFun := fun z => H (z.2, z.1)
            continuous_toFun := H.continuous.comp continuous_swap
            map_zero_left := fun x => key _ _ fun y => (hF x y).trans ?_
            map_one_left := fun x => key _ _ fun y => (hG x y).trans ?_ }⟩
  · refine exists_congr fun e => ?_
    rw [turn_apply]; simp; exact Iff.rfl
  · refine exists_congr fun e => ?_
    rw [turn_apply]; simp; exact Iff.rfl

/-- The inclusion of `E_f` into the trivial bundle. -/
def sub (p : C(X, Matrix (Fin N) (Fin N) K)) (hp : ∀ x, p x * p x = p x) :
    Hom (proj p hp) (trivial K X N) where
  lin x := (fix (p x)).subtype
  cont := trivial_continuous_iff.2 (proj_continuous_iff.1 continuous_id)

/-- top.bundles.classifying.proof, step 3. -/
theorem homotopic_of_isom (f g : C(X, Gr K k N)) (h : Isom ((γ K k N).pull f) ((γ K k N).pull g)) :
    ((j K k N).comp f).Homotopic ((j K k N).comp g) := by
  let pf := (incl K k N).comp f
  let pg := (incl K k N).comp g
  have hf : ∀ x, pf x * pf x = pf x := fun x => (f x).2.1
  have hg : ∀ x, pg x * pg x = pg x := fun x => (g x).2.1
  obtain ⟨α⟩ : Isom (proj pf hf) (proj pg hg) :=
    (Isom.symm ⟨pullIso f⟩).trans (h.trans ⟨pullIso g⟩)
  let b : Hom (proj pf hf) (trivial K X N) :=
    ⟨fun x => (sub pg hg).lin x ∘ₗ (α.lin x).toLinearMap, (sub pg hg).cont.comp α.cont⟩
  -- the map that sends `x` to `0 ⊕ g(x) K^N`
  have hb : ∀ x, Function.Injective (b.lin x) := fun x =>
    Subtype.val_injective.comp (α.lin x).injective
  have hE : (proj pf hf).HasRank k := fun x => finrank_fix (f x)
  have hE' : (proj pg hg).HasRank k := fun x => finrank_fix (g x)
  have left : ∀ (q : Gr K k N) (y : Fin (N + N) → K),
      y ∈ fix (j K k N q).1 ↔ ∃ e : fix q.1, pair e.1 0 = y := fun q y => by
    obtain ⟨v, w, rfl⟩ := pair_surj y
    refine (mem_fix_block q.1 v w).trans ⟨?_, ?_⟩
    · rintro ⟨hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨e, he⟩
      obtain ⟨rfl, rfl⟩ := pair_eq_iff.1 he
      exact ⟨e.2, rfl⟩
  let H := image (hE'.pull _) (turn (sub pg hg) (sub pg hg))
    (turn_injective (fun x => Subtype.val_injective) fun x => Subtype.val_injective)
  let mid : C(X, Gr K k (N + N)) := H.comp ⟨fun x => (x, 1), by fun_prop⟩
  have hmid : ∀ x y, y ∈ fix (mid x).1 ↔ ∃ e : fix (pg x), pair 0 e.1 = y := fun x y => by
    have h1 : fix (mid x).1 = LinearMap.range ((turn (sub pg hg) (sub pg hg)).lin (x, 1)) :=
      (orth_spec _).2.2
    have h2 : y ∈ fix (mid x).1 ↔ ∃ e, (turn (sub pg hg) (sub pg hg)).lin (x, 1) e = y :=
      iff_of_eq (congrArg (fun S : Submodule K (Fin (N + N) → K) => y ∈ S) h1)
    refine h2.trans (exists_congr fun (e : fix (pg x)) => ?_)
    have h3 : pair (((Real.cos (Real.pi / 2 * ((1 : I) : ℝ)) : ℝ) : K) • e.1)
        (((Real.sin (Real.pi / 2 * ((1 : I) : ℝ)) : ℝ) : K) • e.1) = pair 0 e.1 := by simp
    exact iff_of_eq (congrArg (· = y) h3)
  have h1 : ((j K k N).comp f).Homotopic mid :=
    homotopic_turn hE (a := sub pf hf) (b := b) (fun x => Subtype.val_injective) hb _ _
      (fun x y => left (f x) y) fun x y => (hmid x y).trans
        ⟨fun ⟨e, he⟩ => ⟨(α.lin x).symm e, by
          rw [← he]; exact congrArg (fun e => pair 0 (Subtype.val e)) ((α.lin x).apply_symm_apply e)⟩,
        fun ⟨e, he⟩ => ⟨α.lin x e, he⟩⟩
  have h2 : ((j K k N).comp g).Homotopic mid :=
    homotopic_turn hE' (a := sub pg hg) (b := sub pg hg) (fun x => Subtype.val_injective)
      (fun x => Subtype.val_injective) _ _ (fun x y => left (g x) y) hmid
  exact h1.trans h2.symm

/-- top.bundles.classifying.proof. Parts (a) and (b), and the rank of `γ`. -/
theorem classifying (K : Type t) [RCLike K] (k : ℕ) (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    (∀ N, (γ K k N).HasRank k) ∧
    (∀ E : VBundle.{u, v} K X, E.HasRank k →
      ∃ N, k ≤ N ∧ ∃ f : C(X, Gr K k N), Isom E ((γ K k N).pull f)) ∧
    ∀ (N : ℕ) (f g : C(X, Gr K k N)), Isom ((γ K k N).pull f) ((γ K k N).pull g) ↔
      ((j K k N).comp f).Homotopic ((j K k N).comp g) :=
  ⟨fun _ => γ_rank, exists_map, fun _ f g => ⟨homotopic_of_isom f g, isom_of_homotopic f g⟩⟩

end Arche.Lessons.VectorBundles.Classifying
