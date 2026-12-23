import Arche.Lessons.Forms.Basics
import Arche.Lessons.Forms.Cancellation

/-! Witt's extension theorem. The quadratic form is `q v = B v v` for a symmetric bilinear
form `B` over a field with `1 + 1 ≠ 0`. -/

namespace Arche.Lessons.LinearSecond.Witt
open LinearMap Module Arche.Lessons.Forms
open Arche.Lessons.Forms.Basics (perp regular splitSpace)
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {B : LinearMap.BilinForm K V}

omit [FiniteDimensional K V] in
lemma nondegenerate_of_regular (s : B.IsSymm) (U : Submodule K V) (h : regular B U) :
    (B.restrict U).Nondegenerate :=
  ⟨fun x hx => Subtype.ext (h x x.property fun y hy => hx ⟨y, hy⟩),
   fun x hx => Subtype.ext (h x x.property fun y hy => (s.eq _ _).trans (hx ⟨y, hy⟩))⟩

/-! ### Step 1. Partners -/

variable {k : ℕ}

/-- Null vectors `r₁, …, r_k`, independent and orthogonal to each other and to the
nondegenerate space `U₀`, have partners `s₁, …, s_k`. -/
theorem partners [Invertible (2 : K)] (s : B.IsSymm) (nd : regular B ⊤) (U₀ : Submodule K V)
    (reg : regular B U₀) (r : Fin k → V) (ind : LinearIndependent K r)
    (hr : ∀ i, r i ∈ perp B U₀) (rr : ∀ i j, B (r i) (r j) = 0) :
    ∃ p : Fin k → V, (∀ i, p i ∈ perp B U₀) ∧
      (∀ i j, B (r i) (p j) = if i = j then 1 else 0) ∧ ∀ i j, B (p i) (p j) = 0 := by
  have nd₀ := nondegenerate_of_regular s _ ((splitSpace B U₀ reg).2 nd)
  -- every functional on `V₀` is given by a vector of `V₀`
  have dual (j : Fin k) : ∃ t ∈ perp B U₀, ∀ i, B (r i) t = if i = j then 1 else 0 := by
    obtain ⟨g, hg⟩ := ((Finsupp.linearCombination K (Pi.single j (1 : K))).comp ind.repr).exists_extend
    let t := (BilinForm.toDual _ nd₀).symm (g.comp (perp B U₀).subtype)
    refine ⟨t, t.property, fun i => ?_⟩
    have a : B t (r i) = g (r i) := by
      have e := DFunLike.congr_fun
        ((BilinForm.toDual _ nd₀).apply_symm_apply (g.comp (perp B U₀).subtype)) ⟨r i, hr i⟩
      rwa [BilinForm.toDual_def] at e
    have mem : r i ∈ Submodule.span K (Set.range r) := Submodule.subset_span ⟨i, rfl⟩
    have b := DFunLike.congr_fun hg ⟨r i, mem⟩
    change g (r i) = Finsupp.linearCombination K _ (ind.repr ⟨r i, mem⟩) at b
    rw [ind.repr_eq_single i ⟨r i, mem⟩ rfl, Finsupp.linearCombination_single, one_smul,
      Pi.single_apply] at b
    exact (s.eq _ _).trans (a.trans b)
  choose t ht rt using dual
  let c (j : Fin k) : V := ∑ i, B (t i) (t j) • r i
  have rc (i j) : B (r i) (c j) = 0 := by simp [c, rr]
  have tc (i j) : B (t i) (c j) = B (t i) (t j) := by
    have tr (l) : B (t i) (r l) = if l = i then 1 else 0 := (s.eq _ _).trans (rt i l)
    simp [c, tr]
  have ct (i j) : B (c i) (t j) = B (t i) (t j) :=
    (s.eq _ _).trans ((tc j i).trans (s.eq _ _))
  have cc (i j) : B (c i) (c j) = 0 := by
    simp only [c, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, rr, smul_zero,
      Finset.sum_const_zero]
  refine ⟨fun j => t j - (⅟2 : K) • c j, ?_, ?_, ?_⟩
  · intro j
    exact (perp B U₀).sub_mem (ht j) ((perp B U₀).smul_mem _
      ((perp B U₀).sum_mem fun i _ => (perp B U₀).smul_mem _ (hr i)))
  · intro i j
    rw [map_sub, map_smul, rc, smul_zero, sub_zero, rt]
  · intro i j
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      tc, ct, cc]
    linear_combination (-B (t i) (t j)) * invOf_mul_self (2 : K)

/-! ### Step 2. Extension -/

/-- `(u, a, c) ↦ j u + ∑ aᵢ rᵢ + ∑ cᵢ pᵢ`. -/
def glue {W : Type*} [AddCommGroup W] [Module K W] (j : W →ₗ[K] V) (r p : Fin k → V) :
    W × (Fin k → K) × (Fin k → K) →ₗ[K] V :=
  j.coprod ((Fintype.linearCombination K r).coprod (Fintype.linearCombination K p))

omit [FiniteDimensional K V] in
lemma glue_apply {W : Type*} [AddCommGroup W] [Module K W] (j : W →ₗ[K] V) (r p : Fin k → V)
    (x : W × (Fin k → K) × (Fin k → K)) :
    glue j r p x = j x.1 + (∑ i, x.2.1 i • r i + ∑ i, x.2.2 i • p i) := by
  simp [glue, Fintype.linearCombination_apply]

omit [FiniteDimensional K V] in
/-- The matrix of the form: the sum of the form on `U₀` and of the blocks `(0 1; 1 0)`. -/
lemma glue_form (s : B.IsSymm) {W : Type*} [AddCommGroup W] [Module K W] (j : W →ₗ[K] V)
    (r p : Fin k → V) (jr : ∀ w i, B (r i) (j w) = 0) (jp : ∀ w i, B (p i) (j w) = 0)
    (rr : ∀ i l, B (r i) (r l) = 0) (rp : ∀ i l, B (r i) (p l) = if i = l then 1 else 0)
    (pp : ∀ i l, B (p i) (p l) = 0) (x y : W × (Fin k → K) × (Fin k → K)) :
    B (glue j r p x) (glue j r p y) =
      B (j x.1) (j y.1) + (∑ i, x.2.1 i * y.2.2 i + ∑ i, x.2.2 i * y.2.1 i) := by
  have rj (w i) : B (j w) (r i) = 0 := (s.eq _ _).trans (jr w i)
  have pj (w i) : B (j w) (p i) = 0 := (s.eq _ _).trans (jp w i)
  have pr (i l) : B (p i) (r l) = if l = i then 1 else 0 := (s.eq _ _).trans (rp l i)
  simp [glue_apply, jr, jp, rj, pj, rr, rp, pp, pr]

/-- Two maps into `V` that pull the form back to the same nondegenerate form differ by an
isometry of `V`: their images are nondegenerate subspaces. -/
lemma carry [Invertible (2 : K)] (s : B.IsSymm) {M : Type*} [AddCommGroup M] [Module K M]
    (f g : M →ₗ[K] V) (same : ∀ x y, B (f x) (f y) = B (g x) (g y))
    (reg : ∀ x, (∀ y, B (f x) (f y) = 0) → x = 0) :
    ∃ F : V ≃ₗ[K] V, (∀ v, B (F v) (F v) = B v v) ∧ ∀ x, F (f x) = g x := by
  have fi : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx =>
    reg x fun y => by rw [hx]; simp
  have gi : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun x hx =>
    reg x fun y => by rw [same, hx]; simp
  have rf : regular B (LinearMap.range f) := by
    rintro _ ⟨x, rfl⟩ h
    rw [reg x fun y => h _ ⟨y, rfl⟩, map_zero]
  have rg : regular B (LinearMap.range g) := by
    rintro _ ⟨x, rfl⟩ h
    rw [reg x fun y => (same x y).trans (h _ ⟨y, rfl⟩), map_zero]
  let a := LinearEquiv.ofInjective f fi
  let b := LinearEquiv.ofInjective g gi
  have ab (x) : ((a.symm.trans b) (a x)).val = g x := by
    rw [LinearEquiv.trans_apply, a.symm_apply_apply]; rfl
  obtain ⟨F, iso, ext⟩ := Cancellation.extend s (nondegenerate_of_regular s _ rf)
    (nondegenerate_of_regular s _ rg) (a.symm.trans b) (by
      intro u
      obtain ⟨x, rfl⟩ := a.surjective u
      rw [ab]
      exact (same x x).symm)
  exact ⟨F, iso, fun x => (ext (a x)).trans (ab x)⟩

theorem extension [Invertible (2 : K)] (s : B.IsSymm) (nd : regular B ⊤)
    (U U' : Submodule K V) (T : U ≃ₗ[K] U') (h : ∀ u, B (T u) (T u) = B u u) :
    ∃ F : V ≃ₗ[K] V, (∀ v, B (F v) (F v) = B v v) ∧ ∀ u : U, F u = T u := by
  have pol (u v : U) : B (T u) (T v) = B u v :=
    Reflections.polar (Cancellation.symRes s U) (Cancellation.symRes s U') T h u v
  -- the radical of `U`, a basis of it, and a complement
  let R : Submodule K U := LinearMap.ker (B.restrict U)
  have memR (x : U) (hx : x ∈ R) (y : U) : B x y = 0 := DFunLike.congr_fun hx y
  obtain ⟨C, hC⟩ := R.exists_isCompl
  let ρ := Module.finBasis K R
  let r₀ (i : Fin (finrank K R)) : U := (ρ i).val
  have ind₀ : LinearIndependent K r₀ := ρ.linearIndependent.map' R.subtype R.ker_subtype
  -- a vector of the complement orthogonal to the complement is orthogonal to `U`
  have regC (x : C) (hx : ∀ y : C, B x.val.val y.val.val = 0) : x = 0 := by
    have inR : x.val ∈ R := by
      apply LinearMap.ext
      intro y
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp
        (show y ∈ R ⊔ C by simp [hC.sup_eq_top])
      change B x.val.val (a.val + c.val) = 0
      rw [map_add, hx ⟨c, hc⟩, add_zero]
      exact (s.eq _ _).trans (memR a ha x.val)
    exact Subtype.ext (Submodule.disjoint_def.mp hC.disjoint _ inR x.property)
  let j : C →ₗ[K] V := U.subtype.comp C.subtype
  let j' : C →ₗ[K] V := U'.subtype.comp (T.toLinearMap.comp C.subtype)
  have jj (x y : C) : B (j' x) (j' y) = B (j x) (j y) := pol _ _
  have regj : regular B (LinearMap.range j) := by
    rintro _ ⟨x, rfl⟩ hx
    rw [regC x fun y => hx _ ⟨y, rfl⟩, map_zero]
  have regj' : regular B (LinearMap.range j') := by
    rintro _ ⟨x, rfl⟩ hx
    rw [regC x fun y => (jj x y).symm.trans (hx _ ⟨y, rfl⟩), map_zero]
  let r (i) : V := (r₀ i).val
  let r' (i) : V := (T (r₀ i)).val
  have rR (i) (y : U) : B (r i) y = 0 := memR _ (ρ i).property y
  have rR' (i) (y : U) : B (r' i) (T y) = 0 := (pol _ _).trans (rR i y)
  obtain ⟨p, hp, rp, pp⟩ := partners s nd _ regj r
    (ind₀.map' U.subtype U.ker_subtype)
    (by rintro i _ ⟨x, rfl⟩; exact rR i x) (fun i l => rR i (r₀ l))
  obtain ⟨p', hp', rp', pp'⟩ := partners s nd _ regj' r'
    ((ind₀.map' T.toLinearMap T.ker).map' U'.subtype U'.ker_subtype)
    (by rintro i _ ⟨x, rfl⟩; exact rR' i x) (fun i l => rR' i (r₀ l))
  have form := glue_form s j r p (fun w i => rR i w) (fun w i => hp i _ ⟨w, rfl⟩)
    (fun i l => rR i (r₀ l)) rp pp
  have form' := glue_form s j' r' p' (fun w i => rR' i w) (fun w i => hp' i _ ⟨w, rfl⟩)
    (fun i l => rR' i (r₀ l)) rp' pp'
  obtain ⟨F, iso, ext⟩ := carry s (glue j r p) (glue j' r' p')
    (fun x y => by rw [form, form', jj]) (by
      rintro ⟨x, a, c⟩ hx
      have x0 : x = 0 := regC x fun y => by
        have e := hx (y, 0, 0)
        rw [form] at e
        exact (by simpa using e : B (j x) (j y) = 0)
      have a0 : a = 0 := funext fun i => by simpa [form, Pi.single_apply] using hx (0, 0, Pi.single i 1)
      have c0 : c = 0 := funext fun i => by simpa [form, Pi.single_apply] using hx (0, Pi.single i 1, 0)
      rw [x0, a0, c0]; rfl)
  refine ⟨F, iso, fun u => ?_⟩
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp (show u ∈ R ⊔ C by simp [hC.sup_eq_top])
  let α := ρ.repr ⟨a, ha⟩
  have sum : ∑ i, α i • r₀ i = a := by
    have e := congrArg R.subtype (ρ.sum_repr ⟨a, ha⟩)
    rw [map_sum] at e
    exact e
  have left : glue j r p (⟨c, hc⟩, α, 0) = (a + c : U).val := by
    rw [glue_apply, ← sum]
    simp [r, j, add_comm]
  have right : glue j' r' p' (⟨c, hc⟩, α, 0) = (T (a + c)).val := by
    rw [glue_apply, ← sum]
    simp [r', j', add_comm]
  rw [← left, ext, right]

/-! ### Step 3. Null spaces -/

/-- `q` is `0` on `W`. -/
def Null (B : LinearMap.BilinForm K V) (W : Submodule K V) : Prop := ∀ x ∈ W, B x x = 0

/-- `W` is a subspace of the greatest dimension on which `q` is `0`. -/
def Greatest (B : LinearMap.BilinForm K V) (W : Submodule K V) : Prop :=
  Null B W ∧ ∀ N, Null B N → finrank K N ≤ finrank K W

omit [FiniteDimensional K V] in
lemma exists_greatest [FiniteDimensional K V] (B : LinearMap.BilinForm K V) :
    ∃ M, Greatest B M := by
  let S := {d | ∃ N, Null B N ∧ finrank K N = d}
  have bound : BddAbove S := ⟨finrank K V, by rintro _ ⟨N, _, rfl⟩; exact N.finrank_le⟩
  have ne : S.Nonempty := ⟨_, ⊥, by intro x hx; simp [(Submodule.mem_bot K).mp hx], rfl⟩
  obtain ⟨M, hM, e⟩ := Nat.sSup_mem ne bound
  exact ⟨M, hM, fun N hN => by rw [e]; exact le_csSup bound ⟨N, hN, rfl⟩⟩

/-- An isometry carries `U` into `M`. -/
lemma into [Invertible (2 : K)] (s : B.IsSymm) (nd : regular B ⊤) (U M : Submodule K V)
    (hU : Null B U) (hM : Greatest B M) :
    ∃ S : V ≃ₗ[K] V, (∀ v, B (S v) (S v) = B v v) ∧ U.map S.toLinearMap ≤ M := by
  obtain ⟨f, fi⟩ : ∃ f : U →ₗ[K] M, Function.Injective f :=
    finrank_le_iff_exists_linearMap.mp (hM.2 U hU)
  let g := M.subtype.comp f
  have gi : Function.Injective g := Subtype.val_injective.comp fi
  have gM (u) : g u ∈ M := (f u).property
  obtain ⟨S, iso, ext⟩ := extension s nd U (LinearMap.range g) (LinearEquiv.ofInjective g gi)
    (fun u => (hM.1 _ (gM u)).trans (hU u u.property).symm)
  refine ⟨S, iso, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (ext ⟨u, hu⟩).symm ▸ gM ⟨u, hu⟩

/-- lin.second.witt.proof. An isometry between subspaces extends to the whole space; two null
subspaces of the greatest dimension are carried to each other by an isometry; and every null
subspace lies in one of the greatest dimension. -/
theorem witt (two : (1 : K) + 1 ≠ 0) (s : B.IsSymm) (nd : B.Nondegenerate) :
    (∀ (U U' : Submodule K V) (T : U ≃ₗ[K] U'), (∀ u, B (T u) (T u) = B u u) →
      ∃ F : V ≃ₗ[K] V, (∀ v, B (F v) (F v) = B v v) ∧ ∀ u : U, F u = T u) ∧
    (∀ M M' : Submodule K V, Greatest B M → Greatest B M' →
      ∃ S : V ≃ₗ[K] V, (∀ v, B (S v) (S v) = B v v) ∧ M.map S.toLinearMap = M') ∧
    ∀ U : Submodule K V, Null B U → ∃ M, Greatest B M ∧ U ≤ M := by
  have : Invertible (2 : K) := invertibleOfNonzero (by rwa [← one_add_one_eq_two])
  have reg : regular B ⊤ := fun x _ h => nd.1 x fun y => h y trivial
  refine ⟨extension s reg, ?_, ?_⟩
  · intro M M' hM hM'
    obtain ⟨S, iso, le⟩ := into s reg M M' hM.1 hM'
    refine ⟨S, iso, Submodule.eq_of_le_of_finrank_eq le ?_⟩
    rw [LinearEquiv.finrank_map_eq]
    exact le_antisymm (hM'.2 M hM.1) (hM.2 M' hM'.1)
  · intro U hU
    obtain ⟨M, hM⟩ := exists_greatest B
    obtain ⟨S, iso, le⟩ := into s reg U M hU hM
    -- the space `S⁻¹M`
    let N := M.map S.symm.toLinearMap
    refine ⟨N, ⟨?_, fun P hP => ?_⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have e := iso (S.symm x)
      rw [S.apply_symm_apply] at e
      exact e.symm.trans (hM.1 x hx)
    · rw [LinearEquiv.finrank_map_eq]
      exact hM.2 P hP
    · intro u hu
      exact ⟨S u, le ⟨u, hu, rfl⟩, S.symm_apply_apply u⟩

end
end Arche.Lessons.LinearSecond.Witt
