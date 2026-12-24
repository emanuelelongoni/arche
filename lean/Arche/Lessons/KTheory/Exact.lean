import Arche.Lessons.KTheory.Maps
import Arche.Lessons.CompactSpaces.Tietze
import Mathlib.Algebra.Exact.Basic

/-! `top.bundles.k-exact.proof`: the exact sequence of a closed subset.  The space `X/A` is `Coll A`
from `Shared`, with the projection `collMap A`. -/

namespace Arche.Lessons.KTheory.Exact

open Set Topology Matrix
open Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.VectorBundles.Cocycles Arche.Lessons.VectorBundles.Projections
open Shared Arche.Lessons.KTheory.Ring Maps

universe u

variable {X : Type u} [TopologicalSpace X] {A : Set X}

/-! ### Step 1: the quotient space -/

/-- The preimage of `q(U)` is `U` if `U` contains `A` or no point of `A`. -/
lemma preimage_image {U : Set X} (h : Disjoint U A ∨ A ⊆ U) :
    collMap A ⁻¹' (collMap A '' U) = U := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro x ⟨y, hy, hxy⟩
  rcases collMap_eq_iff.1 hxy with rfl | ⟨ha, hb⟩
  · exact hy
  · exact h.elim (fun h => absurd ha (disjoint_left.1 h hy)) fun h => h hb

/-- So `q(U)` is open for such an open set `U`. -/
lemma isOpen_image {U : Set X} (hU : IsOpen U) (h : Disjoint U A ∨ A ⊆ U) :
    IsOpen (collMap A '' U) := by
  rw [← (isQuotientMap_collMap A).isOpen_preimage, preimage_image h]; exact hU

/-- The images of disjoint sets of this kind are disjoint. -/
lemma disjoint_image {U V : Set X} (hV : Disjoint V A ∨ A ⊆ V) (h : Disjoint U V) :
    Disjoint (collMap A '' U) (collMap A '' V) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hy
  have : x ∈ collMap A ⁻¹' (collMap A '' V) := hy
  rw [preimage_image hV] at this
  exact disjoint_left.1 h hx this

instance compact_coll [CompactSpace X] : CompactSpace (Coll A) :=
  inferInstanceAs (CompactSpace (Quotient (collapse A)))

/-- A point outside of `A` and the point `a₀` have disjoint neighbourhoods. -/
lemma separate_point [CompactSpace X] [T2Space X] (hA : IsClosed A) {x a : X} (hx : x ∉ A)
    (ha : a ∈ A) : ∃ U V : Set (Coll A), IsOpen U ∧ IsOpen V ∧ collMap A x ∈ U ∧ collMap A a ∈ V ∧
      Disjoint U V := by
  obtain ⟨U, V, hU, hV, hxU, hAV, h⟩ := normal_separation
    (isClosed_singleton (x := x)) hA (disjoint_singleton_left.2 hx)
  have hUA : Disjoint U A := h.mono_right hAV
  exact ⟨_, _, isOpen_image hU (.inl hUA), isOpen_image hV (.inr hAV),
    mem_image_of_mem _ (hxU rfl), mem_image_of_mem _ (hAV ha), disjoint_image (.inr hAV) h⟩

/-- `top.bundles.k-exact.proof`, part (a). -/
theorem t2_coll [CompactSpace X] [T2Space X] (hA : IsClosed A) : T2Space (Coll A) := by
  refine ⟨fun c d hcd => ?_⟩
  obtain ⟨x, rfl⟩ := collMap_surjective A c
  obtain ⟨y, rfl⟩ := collMap_surjective A d
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ A
    · exact absurd (collMap_eq_iff.2 (.inr ⟨hx, hy⟩)) hcd
    · obtain ⟨U, V, hU, hV, h1, h2, h⟩ := separate_point hA hy hx
      exact ⟨V, U, hV, hU, h2, h1, h.symm⟩
  · by_cases hy : y ∈ A
    · exact separate_point hA hx hy
    · -- `q` maps the open set `X ∖ A` homeomorphically onto an open set
      obtain ⟨U, V, hU, hV, hxU, hyV, h⟩ := t2_separation fun e : x = y => hcd (e ▸ rfl)
      have hd : ∀ W : Set X, Disjoint (W ∩ Aᶜ) A := fun W =>
        disjoint_compl_left.mono_left inter_subset_right
      exact ⟨_, _, isOpen_image (hU.inter hA.isOpen_compl) (.inl (hd U)),
        isOpen_image (hV.inter hA.isOpen_compl) (.inl (hd V)), mem_image_of_mem _ ⟨hxU, hx⟩,
        mem_image_of_mem _ ⟨hyV, hy⟩, disjoint_image (.inl (hd V))
          (h.mono inter_subset_left inter_subset_left)⟩

/-! ### Step 2: extending the frame -/

/-- A continuous family of complex matrices on `A` is the restriction of one on `X`: Tietze's theorem
for the real and the imaginary part of each entry. -/
lemma extend_matrix [CompactSpace X] [T2Space X] (hA : IsClosed A) {N n : ℕ}
    (s : C(A, Matrix (Fin N) (Fin n) ℂ)) :
    ∃ S : C(X, Matrix (Fin N) (Fin n) ℂ), ∀ x : A, S x = s x := by
  have hs : ∀ i j, Continuous fun x => s x i j := fun i j => s.continuous.matrix_elem i j
  choose R hR using fun i j => (CompactSpaces.Tietze.extensions hA).2
    ⟨fun x => (s x i j).re, Complex.continuous_re.comp (hs i j)⟩
  choose I hI using fun i j => (CompactSpaces.Tietze.extensions hA).2
    ⟨fun x => (s x i j).im, Complex.continuous_im.comp (hs i j)⟩
  refine ⟨⟨fun x => Matrix.of fun i j => (R i j x : ℂ) + I i j x * Complex.I,
    continuous_matrix fun i j => ?_⟩, fun x => ?_⟩
  · exact (Complex.continuous_ofReal.comp (R i j).continuous).add
      ((Complex.continuous_ofReal.comp (I i j).continuous).mul continuous_const)
  · ext i j
    change (R i j x : ℂ) + I i j x * Complex.I = s x i j
    rw [hR, hI]; exact Complex.re_add_im _

lemma continuous_toTotal (W : Set X) (n : ℕ) :
    Continuous fun q : W × (Fin n → ℂ) => (⟨q.1, q.2⟩ : (triv W n).Total) :=
  trivial_continuous_iff.2 ⟨continuous_fst, continuous_snd⟩

/-- An isomorphism `W × ℂⁿ → E|_W` is a frame over `W`. -/
def frameOfIso {E : Bun X} {W : Set X} {n : ℕ} (f : Iso (triv W n) (E.restr W)) : E.FrameOn W n where
  equiv x := f.lin x
  cont := (continuous_pull_total E _).comp (f.cont.comp (continuous_toTotal W n))
  cont_symm := by
    have hc : Continuous fun e : {e : E.Total // e.base ∈ W} =>
        (⟨⟨e.1.base, e.2⟩, e.1.vec⟩ : (E.restr W).Total) :=
      pull_continuous_iff.2 ⟨(E.cont_base.comp continuous_subtypeVal).subtype_mk _,
        continuous_subtypeVal⟩
    exact (trivial_continuous_iff.1 (f.cont_symm.comp hc)).2

/-- The rank is locally constant. -/
lemma isOpen_rank (E : Bun X) (n : ℕ) : IsOpen {x | Module.finrank ℂ (E.Fib x) = n} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hxU, k, ⟨φ⟩⟩ := E.exists_frame x
  refine Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy => ?_
  exact (φ.finrank_eq hy).trans ((φ.finrank_eq hxU).symm.trans hx)

/-- `top.bundles.k-exact.proof`, step 2: a frame over `A` extends to an open set `W ⊇ A`. -/
theorem extend_frame [CompactSpace X] [T2Space X] (hA : IsClosed A) (E : Bun X) {n : ℕ}
    (ψ : Iso (triv A n) (E.restr A)) :
    ∃ W : Set X, IsOpen W ∧ A ⊆ W ∧ ∃ ψ' : E.FrameOn W n, ∀ (x : A) (hx : (x : X) ∈ W) v,
      ψ'.equiv ⟨x, hx⟩ v = ψ.lin x v := by
  obtain ⟨N, ⟨p, hp, -, ⟨g⟩⟩, -⟩ := VectorBundles.Complement.complement.{u, 0, 0} E
  -- the matrices `s(x)` with `ψ(x, v) = (x, s(x) v)` for `x ∈ A`
  let j : ∀ x : A, (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ) := fun x =>
    (fix (p x)).subtype ∘ₗ (g.lin x).toLinearMap ∘ₗ (ψ.lin x).toLinearMap
  have h1 : Continuous fun q : A × (Fin n → ℂ) => (⟨q.1, ψ.lin q.1 q.2⟩ : E.Total) :=
    (continuous_pull_total E _).comp (ψ.cont.comp (continuous_toTotal A n))
  have h2 : Continuous fun q : A × (Fin n → ℂ) =>
      (⟨q.1, g.lin q.1 (ψ.lin q.1 q.2)⟩ : (proj p hp).Total) := g.cont.comp h1
  have hj : Continuous fun q : A × (Fin n → ℂ) => j q.1 q.2 := (proj_continuous_iff.1 h2).2
  have hjk : ∀ (i : Fin N) (v : Fin n → ℂ), Continuous fun x : A => j x v i := fun i v =>
    continuous_pi_iff.1 (hj.comp (f := fun x : A => (x, v)) (by fun_prop)) i
  let s : C(A, Matrix (Fin N) (Fin n) ℂ) := ⟨fun x => LinearMap.toMatrix' (j x),
    continuous_matrix fun i k => by
      simp only [LinearMap.toMatrix'_apply]
      exact hjk i _⟩
  have hs : ∀ (x : A) v, s x *ᵥ v = j x v := fun x v => LinearMap.toMatrix'_mulVec (j x) v
  obtain ⟨S, hS⟩ := extend_matrix hA s
  let t : X → Matrix (Fin N) (Fin n) ℂ := fun x => p x * S x
  have ht : Continuous t := p.continuous.matrix_mul S.continuous
  have htA : ∀ (x : A) v, t x *ᵥ v = j x v := fun x v => by
    change (p x * S x) *ᵥ v = _
    rw [← Matrix.mulVec_mulVec, hS, hs]
    exact (g.lin x (ψ.lin x v)).2
  let W : Set X := {x | Module.finrank ℂ (E.Fib x) = n} ∩ {x | ((t x)ᴴ * t x).det ≠ 0}
  have hW : IsOpen W := (isOpen_rank E n).inter (isOpen_ne_fun
    ((ht.matrix_conjTranspose.matrix_mul ht).matrix_det) continuous_const)
  have hAW : A ⊆ W := fun x hx => by
    refine ⟨(ψ.lin ⟨x, hx⟩).finrank_eq.symm.trans (Module.finrank_fin_fun ℂ), ?_⟩
    refine ((isUnit_iff_isUnit_det _).1 (isUnit_gram fun v w h => ?_)).ne_zero
    have h : t x *ᵥ v = t x *ᵥ w := h
    rw [htA ⟨x, hx⟩, htA ⟨x, hx⟩] at h
    exact (ψ.lin ⟨x, hx⟩).injective ((g.lin x).injective (Subtype.ext h))
  -- over `W` the map `t(x) : ℂⁿ → E_x` is bijective
  have hmem : ∀ x v, t x *ᵥ v ∈ fix (p x) := fun x v => by
    rw [mem_fix, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hp]
  let L : ∀ x : W, (Fin n → ℂ) →ₗ[ℂ] E.Fib x := fun x => (g.lin x).symm.toLinearMap ∘ₗ
    (t x).mulVecLin.codRestrict (fix (p x)) (hmem x)
  have hL : ∀ (x : W) v, (g.lin x (L x v)).1 = t x *ᵥ v := fun x v =>
    congrArg Subtype.val ((g.lin x).apply_symm_apply _)
  have hinj : ∀ x : W, Function.Injective (L x) := fun x => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h0 : t x *ᵥ v = 0 := by rw [← hL, hv, map_zero]; rfl
    refine Matrix.eq_zero_of_mulVec_eq_zero x.2.2 ?_
    rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hbij : ∀ x : W, Function.Bijective (L x) := fun x =>
    ⟨hinj x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((Module.finrank_fin_fun ℂ).trans x.2.1.symm)).1 (hinj x)⟩
  let f : Hom (triv W n) (E.restr W) :=
    { lin := L
      cont := by
        have hi := trivial_continuous_iff (K := ℂ) (X := W) (k := n).1 continuous_id
        have h3 : Continuous fun e : (triv W n).Total =>
            (⟨e.base, ⟨t e.base *ᵥ e.vec, hmem _ _⟩⟩ : (proj p hp).Total) :=
          proj_continuous_iff.2 ⟨continuous_subtypeVal.comp hi.1,
            (ht.comp (continuous_subtypeVal.comp hi.1)).matrix_mulVec hi.2⟩
        exact pull_continuous_iff.2 ⟨hi.1, g.cont_symm.comp h3⟩ }
  obtain ⟨i, hi⟩ := iso_of_bijective f hbij
  refine ⟨W, hW, hAW, frameOfIso i, fun x hx v => ?_⟩
  refine (hi ⟨x, hx⟩ v).trans ?_
  exact (g.lin x).injective (Subtype.ext ((hL ⟨x, hx⟩ v).trans (htA x v)))

/-! ### Step 3: collapsing -/

section Collapse

/-- A representative of a point of `X/A`; for a point `q(x)` with `x ∉ A` it is `x`. -/
noncomputable def rep (c : Coll A) : X := (collMap_surjective A c).choose

lemma collMap_rep (c : Coll A) : collMap A (rep c) = c := (collMap_surjective A c).choose_spec

lemma rep_collMap {x : X} (hx : x ∉ A) : rep (collMap A x) = x :=
  (collMap_eq_iff.1 (collMap_rep (collMap A x))).resolve_right fun h => hx h.2

lemma rep_mem {x : X} (hx : x ∈ A) : rep (collMap A x) ∈ A := by
  rcases collMap_eq_iff.1 (collMap_rep (collMap A x)) with h | h
  · rw [h]; exact hx
  · exact h.1

/-- For a set `U` that contains `A` or no point of `A`, this is `q(U)`. -/
lemma rep_mem_iff {U : Set X} (h : Disjoint U A ∨ A ⊆ U) {x : X} :
    rep (collMap A x) ∈ U ↔ x ∈ U := by
  have h1 : ∀ y, y ∈ U ↔ collMap A y ∈ collMap A '' U := fun y => by
    rw [← mem_preimage, preimage_image h]
  rw [h1, h1 x, collMap_rep]

lemma isOpen_rep {U : Set X} (hU : IsOpen U) (h : Disjoint U A ∨ A ⊆ U) :
    IsOpen {c : Coll A | rep c ∈ U} := by
  rw [← (isQuotientMap_collMap A).isOpen_preimage]
  convert hU using 1
  ext x; exact rep_mem_iff h

/-- On the part of `X/A` over an open set without points of `A` the inverse of `q` is
continuous. -/
lemma continuousOn_rep (hA : IsClosed A) : ContinuousOn (rep (A := A)) {c | rep c ∉ A} := by
  have hd : ∀ W : Set X, Disjoint (W ∩ Aᶜ) A := fun W =>
    disjoint_compl_left.mono_left inter_subset_right
  rw [continuousOn_iff']
  intro V hV
  refine ⟨_, isOpen_rep (hV.inter hA.isOpen_compl) (.inl (hd V)), ?_⟩
  ext c
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_compl_iff]
  tauto

variable {E : Bun X} {n : ℕ} {W : Set X}

/-- The frames of `E` over open sets without points of `A`, and the frame `ψ'` over `W ⊇ A`. -/
structure Chart (A : Set X) (E : Bun X) {W : Set X} (ψ' : E.FrameOn W n) where
  U : Set X
  isOpen : IsOpen U
  k : ℕ
  φ : E.FrameOn U k
  kind : Disjoint U A ∨ (⟨U, k, φ⟩ : Σ U : Set X, Σ k, E.FrameOn U k) = ⟨W, n, ψ'⟩

variable {ψ' : E.FrameOn W n}

lemma Chart.sat (hAW : A ⊆ W) (i : Chart A E ψ') : Disjoint i.U A ∨ A ⊆ i.U :=
  i.kind.imp_right fun h => by
    have h : i.U = W := congrArg Sigma.fst h
    rw [h]; exact hAW

lemma exists_chart (hA : IsClosed A) (hW : IsOpen W) (hAW : A ⊆ W) (x : X) :
    ∃ i : Chart A E ψ', x ∈ i.U := by
  by_cases hx : x ∈ A
  · exact ⟨⟨W, hW, n, ψ', .inr rfl⟩, hAW hx⟩
  · obtain ⟨U, hU, hxU, k, ⟨φ⟩⟩ := E.exists_frame x
    exact ⟨⟨U ∩ Aᶜ, hU.inter hA.isOpen_compl, k, φ.restrict inter_subset_left,
      .inl (disjoint_compl_left.mono_left inter_subset_right)⟩, hxU, hx⟩

/-- Two charts that meet in a point of `A` are both `ψ'`. -/
lemma Chart.eq_of_mem {i j : Chart A E ψ'} {x : X} (hx : x ∈ A) (hi : x ∈ i.U) (hj : x ∈ j.U) :
    i = j := by
  have h1 := i.kind.resolve_left fun h => disjoint_left.1 h hi hx
  have h2 := j.kind.resolve_left fun h => disjoint_left.1 h hj hx
  obtain ⟨U, hU, k, φ, _⟩ := i
  obtain ⟨V, hV, l, χ, _⟩ := j
  have h := h1.trans h2.symm
  cases h
  rfl

/-- The charts of `E'`.  The fibre of `E'` at `c` is the fibre of `E` at the representative of `c`;
at `q(x)`, `x ∉ A`, this is `E_x`, and at `a₀` it is identified with `ℂⁿ` by `ψ'`. -/
noncomputable def collAtlas (hA : IsClosed A) (hW : IsOpen W) (hAW : A ⊆ W) (ψ' : E.FrameOn W n) :
    Atlas ℂ (fun c : Coll A => E.Fib (rep c)) (Chart A E ψ') where
  U i := {c | rep c ∈ i.U}
  isOpen i := isOpen_rep i.isOpen (i.sat hAW)
  cover c := exists_chart hA hW hAW (rep c)
  k i := i.k
  e i c := i.φ.equiv ⟨rep c.1, c.2⟩
  trans i j := by
    by_cases hij : i = j
    · subst hij
      exact ⟨fun _ => 1, continuous_const, fun c v => by rw [Matrix.one_mulVec]⟩
    · -- the charts are compared outside of `A`, by the same matrices as for `E`
      have hc : ∀ c : ↥({c : Coll A | rep c ∈ i.U} ∩ {c | rep c ∈ j.U}), rep c.1 ∉ A :=
        fun c h => hij (Chart.eq_of_mem h c.2.1 c.2.2)
      have hr : Continuous fun c : ↥({c : Coll A | rep c ∈ i.U} ∩ {c | rep c ∈ j.U}) => rep c.1 :=
        (continuousOn_rep hA).comp_continuous continuous_subtypeVal hc
      exact ⟨fun c => matrixOf (Iso.refl E).toHom (j.φ.restrict inter_subset_right)
          (i.φ.restrict inter_subset_left) ⟨rep c.1, c.2⟩,
        (continuous_matrixOf _ _ _).comp (hr.subtype_mk _), fun c v =>
          matrixOf_spec (Iso.refl E).toHom (j.φ.restrict inter_subset_right)
            (i.φ.restrict inter_subset_left) ⟨rep c.1, c.2⟩ v⟩

/-- `top.bundles.k-exact.proof`, step 3: a bundle with a frame over an open set `W ⊇ A` comes from
`X/A`. -/
lemma exists_of_frame (hA : IsClosed A) (hW : IsOpen W) (hAW : A ⊆ W) (ψ' : E.FrameOn W n) :
    ∃ E' : Bun (Coll A), Isom (E'.pull (collMap A)) E := by
  let T := collAtlas hA hW hAW ψ'
  let E' : Bun (Coll A) := T.bundle
  have cover := exists_chart (E := E) (ψ' := ψ') hA hW hAW
  have hm : ∀ (i : Chart A E ψ') {x : X}, x ∈ i.U → rep (collMap A x) ∈ i.U := fun i _ hx =>
    (rep_mem_iff (i.sat hAW)).2 hx
  -- the map `κ`, in each chart the identity of `ℂᵏ`
  let L : ∀ (i : Chart A E ψ') (x : i.U), E.Fib x →ₗ[ℂ] (E'.pull (collMap A)).Fib x := fun i x =>
    (i.φ.equiv ⟨rep (collMap A x), hm i x.2⟩).toLinearMap ∘ₗ (i.φ.equiv x).symm.toLinearMap
  have hL : ∀ i x, L i x ∘ₗ (i.φ.equiv x).toLinearMap =
      (i.φ.equiv ⟨rep (collMap A x), hm i x.2⟩).toLinearMap := fun i x =>
    LinearMap.ext fun v => congrArg (i.φ.equiv ⟨rep (collMap A x), hm i x.2⟩)
      ((i.φ.equiv x).symm_apply_apply v)
  -- outside of `A` it is the identity of `E_x`, and two charts that meet in `A` are equal
  have key : ∀ (i j : Chart A E ψ') (x y : X) (_ : y = x) (hi : x ∈ i.U) (hj : x ∈ j.U)
      (hi' : y ∈ i.U) (hj' : y ∈ j.U) (e : E.Fib x),
      i.φ.equiv ⟨y, hi'⟩ ((i.φ.equiv ⟨x, hi⟩).symm e) =
        j.φ.equiv ⟨y, hj'⟩ ((j.φ.equiv ⟨x, hj⟩).symm e) := by
    rintro i j x _ rfl hi hj hi' hj' e
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨κ, hκ⟩ := glue cover L fun i j x hi hj => by
    by_cases hx : x ∈ A
    · obtain rfl := Chart.eq_of_mem hx hi hj; rfl
    · exact LinearMap.ext fun e => key i j x _ (rep_collMap hx) hi hj _ _ e
  let f : Hom E (E'.pull (collMap A)) := ⟨κ, continuous_of_matrices κ fun x => by
    obtain ⟨i, hi⟩ := cover x
    have hs : i.U ⊆ collMap A ⁻¹' T.U i := fun y hy => hm i hy
    let χ : (E'.pull (collMap A)).FrameOn (collMap A ⁻¹' T.U i) i.k :=
      pullFrame (collMap A) (E := E') (T.frame i)
    refine ⟨i.U, i.isOpen, hi, i.k, i.k, i.φ, χ.restrict hs, fun _ => 1, continuous_const,
      fun y v => ?_⟩
    rw [Matrix.one_mulVec, hκ i y]
    exact LinearMap.congr_fun (hL i y) v⟩
  refine ⟨E', (isom_of_bijective f fun x => ?_).symm⟩
  obtain ⟨i, hi⟩ := cover x
  change Function.Bijective (κ x)
  rw [hκ i ⟨x, hi⟩]
  exact ((i.φ.equiv ⟨x, hi⟩).symm.trans (i.φ.equiv ⟨rep (collMap A x), hm i hi⟩)).bijective

end Collapse

/-- `top.bundles.k-exact.proof`, part (b). -/
theorem exists_collapse [CompactSpace X] [T2Space X] (hA : IsClosed A) (E : Bun X)
    (h : (E.restr A).IsTrivial) : ∃ E' : Bun (Coll A), Isom (E'.pull (collMap A)) E := by
  obtain ⟨n, h⟩ := h
  obtain ⟨ψ⟩ := h.symm
  obtain ⟨W, hW, hAW, ψ', -⟩ := extend_frame hA E ψ
  exact exists_of_frame hA hW hAW ψ'

/-! ### Step 4: exactness -/

/-- The inclusion `i : A → X`. -/
def inclusion (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtypeVal⟩

/-- The map of the reduced groups for `h : Y → X` with the points `y₀` and `h(y₀)`. -/
noncomputable def redMap {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] (h : C(Y, Z))
    (y₀ : Y) : reduced (h y₀) →+ reduced y₀ :=
  ((pullHom h : KRing Z →+ KRing Y).comp (reduced (h y₀)).toAddSubmonoid.subtype).codRestrict
    (reduced y₀) fun ξ => pullHom_mem_reduced h ξ.2

/-- `i^* q^* η = dim_{a₀}(η) [1]`, because `q ∘ i` is constant. -/
lemma restrict_pull (x₀ : A) (η : KRing (Coll A)) :
    pullHom (inclusion A) (pullHom (collMap A) η) = rankAt (collMap A x₀) η • 1 := by
  have hc : (collMap A).comp (inclusion A) = ContinuousMap.const A (collMap A x₀) :=
    ContinuousMap.ext fun a => collMap_eq_iff.2 (.inr ⟨a.2, x₀.2⟩)
  rw [← RingHom.comp_apply, ← pullHom_comp, hc]
  have : ((pullHom (ContinuousMap.const A (collMap A x₀)) : KRing (Coll A) →+ KRing A)) =
      ((Int.castRingHom (KRing A)).comp (rankAt (collMap A x₀)) : KRing (Coll A) →+* KRing A) :=
    hom_ext fun E => by
      change pullHom _ (cls E) = Int.castRingHom _ (rankAt _ (cls E))
      rw [pullHom_cls, rankAt_cls]
      obtain ⟨k, hk⟩ := VectorBundles.Homotopy.isTrivial_pull_const (Y := A) E (collMap A x₀)
      have h2 : Module.finrank ℂ (E.Fib (collMap A x₀)) = k :=
        hk.elim fun f => (f.lin x₀).finrank_eq.trans (Module.finrank_fin_fun ℂ)
      rw [cls_isom hk, cls_triv, h2]; simp
  exact (DFunLike.congr_fun this η).trans (zsmul_one _).symm

/-- `top.bundles.k-exact.proof`, part (c): the image of `q^*` is the kernel of `i^*`. -/
theorem exact [CompactSpace X] [T2Space X] (hA : IsClosed A) (x₀ : A) :
    Function.Exact (redMap (collMap A) (x₀ : X)) (redMap (inclusion A) x₀) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  intro ξ
  constructor
  · intro h
    have h : pullHom (inclusion A) ξ.1 = 0 := congrArg Subtype.val h
    obtain ⟨ξ, hξ⟩ := ξ
    dsimp only at h
    obtain ⟨E, rfl⟩ := exists_reduced hξ
    generalize hn : Module.finrank ℂ (E.Fib (x₀ : X)) = n at *
    rw [map_sub, pullHom_cls, pullHom_cls, sub_eq_zero, cls_isom ⟨pullTrivial (inclusion A) n⟩,
      cls_eq_iff] at h
    obtain ⟨m, h⟩ := h
    -- replace `E` by `E ⊕ m` and `n` by `n + m`
    let F : Bun X := E.sum (triv X m)
    have hF : Isom (F.restr A) (triv A (n + m)) :=
      (Isom.trans ⟨pullSum E (triv X m) (inclusion A)⟩ (Isom.sum (Isom.refl _)
        ⟨pullTrivial (inclusion A) m⟩)).trans (h.trans (trivSum n m))
    obtain ⟨E', hE'⟩ := exists_collapse hA F ⟨_, hF⟩
    have hr : Module.finrank ℂ (E'.Fib (collMap A x₀)) = n + m := by
      refine (hE'.elim fun f => (f.lin (x₀ : X)).finrank_eq).trans ?_
      exact Module.finrank_prod.trans (by rw [hn, trivial_hasRank (K := ℂ) m (x₀ : X)])
    refine ⟨⟨cls E' - cls (triv _ (n + m)), ?_⟩, Subtype.ext ?_⟩
    · rw [mem_reduced, map_sub, rankAt_cls, rankAt_cls, hr,
        trivial_hasRank (K := ℂ) (n + m) (collMap A x₀), sub_self]
    · change pullHom (collMap A) (cls E' - cls (triv _ (n + m))) = cls E - cls (triv X n)
      rw [map_sub, pullHom_cls, pullHom_cls, cls_isom hE', cls_sum,
        cls_isom ⟨pullTrivial (collMap A) (n + m)⟩, ← cls_isom (trivSum n m), cls_sum]
      abel
  · rintro ⟨η, rfl⟩
    refine Subtype.ext ?_
    change pullHom (inclusion A) (pullHom (collMap A) η.1) = 0
    rw [restrict_pull x₀, mem_reduced.1 η.2, zero_smul]

/-- `top.bundles.k-exact.proof`: parts (a), (b) and (c). -/
theorem kExact (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : Set X)
    (hA : IsClosed A) (x₀ : A) :
    (CompactSpace (Coll A) ∧ T2Space (Coll A)) ∧
    (∀ E : Bun X, (E.restr A).IsTrivial → ∃ E' : Bun (Coll A), Isom (E'.pull (collMap A)) E) ∧
    (∀ ξ, (redMap (collMap A) (x₀ : X) ξ).1 = pullHom (collMap A) ξ.1) ∧
    (∀ ξ, (redMap (inclusion A) x₀ ξ).1 = pullHom (inclusion A) ξ.1) ∧
    (redMap (collMap A) (x₀ : X)).range = (redMap (inclusion A) x₀).ker :=
  ⟨⟨inferInstance, t2_coll hA⟩, exists_collapse hA, fun _ => rfl, fun _ => rfl,
    ((AddMonoidHom.exact_iff).1 (exact hA x₀)).symm⟩

end Arche.Lessons.KTheory.Exact
