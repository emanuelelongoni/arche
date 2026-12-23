import Arche.Lessons.Quivers.Shared
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Bars. The representation `thin P` has the field at the vertices with `P` and identities between
them. A representation is a direct sum of such representations if and only if it has a family of
vectors that is adapted to the bars: at each vertex the vectors of the living bars are a basis, and
the maps of the arrows send the vector of a bar to the vector of the same bar, or to `0`. -/

namespace Arche.Lessons.Quivers

universe u
variable {K : Type u} [Field K] {I A : Type} {Q : Quiv I A}

open Classical in
/-- The field `K` at the vertices with `P`, the space `0` at the others, and the identity on the
arrows between vertices with `P`. -/
@[reducible] noncomputable def Rep.thin (Q : Quiv I A) (P : I → Prop) : Rep K Q where
  obj k := {_u : Unit // P k} → K
  map a := LinearMap.pi fun _ =>
    if h : P (Q.src a) then LinearMap.proj (⟨(), h⟩ : {_u : Unit // P (Q.src a)}) else 0

/-- The dual spaces and the transposed maps are a representation of the turned quiver. -/
@[reducible] def Rep.dual (V : Rep K Q) : Rep K Q.op where
  obj i := Module.Dual K (V.obj i)
  map a := (V.map a).dualMap

/-- The vectors `v x k` are adapted to the bars `x`, where `al x k` says that the bar `x` lives at
the vertex `k`. Only the vertices of `S` and the arrows between them are considered. -/
structure Adapted (V : Rep K Q) (S : I → Prop) {ι : Type} [Fintype ι] (al : ι → I → Prop)
    (v : ι → ∀ k, V.obj k) : Prop where
  dead : ∀ x k, ¬ al x k → v x k = 0
  indep : ∀ k, S k → ∀ c : ι → K, ∑ x, c x • v x k = 0 → ∀ x, al x k → c x = 0
  span : ∀ k, S k → ∀ y : V.obj k, ∃ c : ι → K, ∑ x, c x • v x k = y
  map : ∀ a, S (Q.src a) → S (Q.tgt a) → ∀ x, al x (Q.src a) →
    V.map a (v x (Q.src a)) = v x (Q.tgt a)

namespace Adapted

open Rep

variable {V : Rep K Q} {S : I → Prop} {ι : Type} [Fintype ι] {al : ι → I → Prop}
  {v : ι → ∀ k, V.obj k}

open Classical in
/-- The coordinate of a vector of `thin P`, with the value `0` where the space is `0`. -/
noncomputable def ext (P : I → Prop) (k : I) : ((thin Q P : Rep K Q).obj k) →ₗ[K] K :=
  if h : P k then LinearMap.proj (⟨(), h⟩ : {_u : Unit // P k}) else 0

lemma ext_of {P : I → Prop} {k : I} (h : P k) (z : (thin Q P : Rep K Q).obj k) :
    ext P k z = z ⟨(), h⟩ := by simp [ext, h]

lemma ext_map {P : I → Prop} (a : A) (z : (thin Q P : Rep K Q).obj (Q.src a))
    (h : P (Q.tgt a)) : ext P (Q.tgt a) ((thin Q P : Rep K Q).map a z) = ext P (Q.src a) z := by
  rw [ext_of h]
  by_cases h' : P (Q.src a) <;> simp [ext, h']

/-- Adapted vectors give a decomposition into bars. -/
theorem iso_dsum (h : Adapted V (fun _ => True) al v) : V.Iso (dsum fun x => thin Q (al x)) := by
  classical
  refine Iso.symm (Iso.of_bijective (f := fun k => ∑ x, (LinearMap.toSpanSingleton K _ (v x k)) ∘ₗ
    ext (Q := Q) (al x) k ∘ₗ LinearMap.proj x) ?_ fun k => ⟨?_, ?_⟩)
  · intro a z
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      LinearMap.proj_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hs : al x (Q.src a)
    · rw [h.map a trivial trivial x hs]
      by_cases ht : al x (Q.tgt a)
      · exact congrArg (· • v x (Q.tgt a)) (ext_map a (z x) ht).symm
      · rw [h.dead x _ ht, smul_zero, smul_zero]
    · rw [h.dead x _ hs, map_zero, smul_zero]
      by_cases ht : al x (Q.tgt a)
      · refine Eq.trans ?_ (congrArg (· • v x (Q.tgt a)) (ext_map a (z x) ht).symm)
        simp [ext, hs]
      · rw [h.dead x _ ht, smul_zero]
  · rw [injective_iff_map_eq_zero]
    intro z hz
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      LinearMap.proj_apply] at hz
    funext x ⟨_, hx⟩
    have := h.indep k trivial _ hz x hx
    rwa [ext_of hx] at this
  · intro y
    obtain ⟨c, hc⟩ := h.span k trivial y
    refine ⟨fun x _ => c x, ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      LinearMap.proj_apply]
    rw [← hc]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : al x k
    · rw [ext_of hx]
    · rw [h.dead x k hx, smul_zero, smul_zero]

/-- A decomposition into bars gives adapted vectors. -/
theorem of_iso (h : V.Iso (dsum fun x => thin Q (al x))) :
    ∃ v : ι → ∀ k, V.obj k, Adapted V (fun _ => True) al v := by
  classical
  obtain ⟨e, he⟩ := h.symm
  let w (x : ι) (k : I) : (dsum fun x => (thin Q (al x) : Rep K Q)).obj k := Pi.single x fun _ => 1
  have hw (c : ι → K) (k : I) : ∑ x, c x • w x k = fun x _ => c x := by
    funext y u
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single y]
    · simp [w]
    · intro x _ hxy; simp [w, Pi.single_eq_of_ne hxy.symm]
    · simp
  have hs (c : ι → K) (k : I) : ∑ x, c x • e k (w x k) = e k (fun x _ => c x) := by
    rw [← hw, map_sum]; simp
  refine ⟨fun x k => e k (w x k), ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x k hx
    have : w x k = 0 := by
      funext y u
      by_cases hy : y = x
      · subst hy; exact absurd u.2 hx
      · simp only [w, Pi.single_eq_of_ne hy]; rfl
    rw [this, map_zero]
  · intro k _ c hc x hx
    rw [hs, LinearEquiv.map_eq_zero_iff] at hc
    exact congrFun (congrFun hc x) ⟨(), hx⟩
  · intro k _ y
    let z := (e k).symm y
    refine ⟨fun x => ext (al x) k (z x), ?_⟩
    rw [hs, ← LinearEquiv.eq_symm_apply]
    funext x ⟨_, hx⟩
    exact ext_of hx _
  · intro a _ _ x hx
    refine (he a (w x _)).trans (congrArg _ ?_)
    funext y ⟨_, hy'⟩
    by_cases hy : y = x
    · subst hy; simp [w, hx]
    · simp [w, Pi.single_eq_of_ne hy]

/-- Adapted vectors of the dual representation give adapted vectors: take the dual bases. -/
theorem of_dual {v : ι → ∀ k, V.dual.obj k} (h : Adapted V.dual S al v) :
    ∃ w : ι → ∀ k, V.obj k, Adapted V S al w := by
  classical
  -- the dual basis at each vertex of `S`
  have key : ∀ k, ∃ w : ι → V.obj k, (∀ x, ¬ al x k → w x = 0) ∧
      (S k → (∀ x y, al x k → v y k (w x) = if y = x then 1 else 0) ∧
        ∀ y : V.obj k, (∀ x, v x k y = 0) → y = 0) := by
    intro k
    by_cases hk : S k
    swap
    · exact ⟨0, fun _ _ => rfl, fun h => absurd h hk⟩
    have sep (y : V.obj k) (hy : ∀ x, v x k y = 0) : y = 0 := by
      refine (Module.forall_dual_apply_eq_zero_iff K y).1 fun φ => ?_
      obtain ⟨c, rfl⟩ := h.span k hk φ
      rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun x _ => by rw [LinearMap.smul_apply, hy, smul_zero]
    -- the coefficients of the functionals
    let Φ : ({x // al x k} → K) →ₗ[K] Module.Dual K (V.obj k) :=
      ∑ x : {x // al x k}, (LinearMap.toSpanSingleton K _ (v x k)) ∘ₗ LinearMap.proj x
    have hΦ c : Φ c = ∑ x, (if hx : al x k then c ⟨x, hx⟩ else 0) • v x k := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun x => al x k),
        Finset.sum_eq_zero (s := (Finset.univ : Finset {x // ¬ al x k})) (fun x _ => by
          rw [dite_eq_right x.2, zero_smul]), add_zero]
      simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.proj_apply]
      exact Finset.sum_congr rfl fun x _ => by rw [dite_eq_left x.2]
    have inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      rw [hΦ] at hc
      funext x
      have := h.indep k hk _ hc x x.2
      simpa [x.2] using this
    let Ψ : V.obj k →ₗ[K] ({x // al x k} → K) := LinearMap.pi fun x => v x k
    have hΨ : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      refine sep y fun x => ?_
      by_cases hx : al x k
      · exact congrFun hy ⟨x, hx⟩
      · rw [h.dead x k hx]; rfl
    have hd : Module.finrank K (V.obj k) = Module.finrank K ({x // al x k} → K) :=
      le_antisymm (LinearMap.finrank_le_finrank_of_injective hΨ)
        (Subspace.dual_finrank_eq (K := K) (V := V.obj k) ▸
          LinearMap.finrank_le_finrank_of_injective inj)
    have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hΨ
    choose g hg using surj
    refine ⟨fun x => if hx : al x k then g (Pi.single ⟨x, hx⟩ 1) else 0,
      fun x hx => by simp [hx], fun _ => ⟨fun x y hx => ?_, sep⟩⟩
    simp only [dite_eq_left hx]
    by_cases hy : al y k
    · have := congrFun (hg (Pi.single ⟨x, hx⟩ 1)) ⟨y, hy⟩
      change v y k _ = _ at this
      rw [this, Pi.single_apply]
      simp
    · rw [h.dead y k hy, ite_eq_right (by rintro rfl; exact hy hx)]; rfl
  choose w hdead hw using key
  have pair k (hk : S k) (c : ι → K) (y : ι) (hy : al y k) :
      v y k (∑ x, c x • w k x) = c y := by
    rw [map_sum, Finset.sum_eq_single y]
    · rw [map_smul, (hw k hk).1 y y hy]; simp
    · intro x _ hxy
      by_cases hx : al x k
      · rw [map_smul, (hw k hk).1 x y hx, ite_eq_right hxy.symm, smul_zero]
      · rw [hdead k x hx, smul_zero, map_zero]
    · simp
  refine ⟨fun x k => w k x, ⟨fun x k => hdead k x, ?_, ?_, ?_⟩⟩
  · intro k hk c hc x hx
    rw [← pair k hk c x hx, hc, map_zero]
  · intro k hk y
    refine ⟨fun x => v x k y, ?_⟩
    rw [← sub_eq_zero]
    refine (hw k hk).2 _ fun x => ?_
    by_cases hx : al x k
    · rw [map_sub, pair k hk _ x hx, sub_self]
    · rw [h.dead x k hx]; rfl
  · intro a hs ht x hx
    rw [← sub_eq_zero]
    refine (hw _ ht).2 _ fun y => ?_
    by_cases hy : al y (Q.tgt a)
    · -- the transposed map sends the functional of `y` to the functional of `y`
      have h1 : v y (Q.tgt a) (V.map a (w _ x)) = v y (Q.src a) (w _ x) :=
        LinearMap.congr_fun (h.map a ht hs y hy) (w _ x)
      rw [map_sub, h1, (hw _ hs).1 x y hx]
      by_cases hx' : al x (Q.tgt a)
      · rw [(hw _ ht).1 x y hx', sub_self]
      · rw [hdead _ x hx', map_zero, ite_eq_right (by rintro rfl; exact hx' hy), sub_zero]
    · rw [h.dead y _ hy]; rfl

end Adapted

end Arche.Lessons.Quivers
