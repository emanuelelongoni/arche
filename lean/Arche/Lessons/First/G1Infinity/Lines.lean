import Arche.Lessons.First.G1Affine.Lines
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.First.G1Infinity.Lines

open scoped LinearAlgebra.Projectivization
open Projectivization

/-!
Steps 1 and 2 of `geo.infinity.lines.proof`, the fundamental theorem of projective geometry. Steps
3 to 6 and the whole statement are in `LinesTwo.lean`.

The projective space `ℙ(W)` is Mathlib's `ℙ K W`, and `mk K w hw` is the point `K w` for `w ≠ 0`.
The two spaces `W`, `W'` have different fields `K`, `K'`.
-/

/-- The flat `ℙ(U)` of a subspace `U`: the points `K w` that are contained in `U`. -/
def flat {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (U : Submodule K W) :
    Set (ℙ K W) := {p | p.submodule ≤ U}

/-- A line of `ℙ(W)` is a flat `ℙ(U)` with `dim U = 2`. -/
def IsLine (K : Type*) {W : Type*} [Field K] [AddCommGroup W] [Module K W] (s : Set (ℙ K W)) :
    Prop := ∃ U : Submodule K W, Module.finrank K U = 2 ∧ s = flat U

/-- The image of every line of `ℙ(W)` is a line of `ℙ(W')`. -/
def KeepsLines {K K' W W' : Type*} [Field K] [AddCommGroup W] [Module K W] [Field K']
    [AddCommGroup W'] [Module K' W'] (f : ℙ K W → ℙ K' W') : Prop :=
  ∀ s : Set (ℙ K W), IsLine K s → IsLine K' (f '' s)

section OneSpace
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

theorem mk_mem_flat {U : Submodule K W} {w : W} (hw : w ≠ 0) : mk K w hw ∈ flat U ↔ w ∈ U := by
  change (mk K w hw).submodule ≤ U ↔ _
  rw [submodule_mk, Submodule.span_singleton_le_iff_mem]

/-- Two vectors are independent iff their points are different. -/
theorem indep_iff {v w : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    LinearIndependent K ![v, w] ↔ mk K v hv ≠ mk K w hw := by
  rw [LinearIndependent.pair_iff' hv, ne_comm, Ne, mk_eq_mk_iff']
  push Not
  rfl

theorem finrank_pair {v w : W} (h : LinearIndependent K ![v, w]) :
    Module.finrank K (Submodule.span K {v, w}) = 2 := by
  have h1 := finrank_span_eq_card h
  rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at h1

/-- A subspace of dimension 2 is spanned by any two independent vectors in it. -/
theorem eq_span {U : Submodule K W} (hU : Module.finrank K U = 2) {v w : W}
    (h : LinearIndependent K ![v, w]) (hv : v ∈ U) (hw : w ∈ U) : U = Submodule.span K {v, w} := by
  have : FiniteDimensional K U := Module.finite_of_finrank_pos (by omega)
  refine (Submodule.eq_of_le_of_finrank_eq ?_ (by rw [finrank_pair h, hU])).symm
  rw [Submodule.span_le]
  rintro x (rfl | rfl)
  exacts [hv, hw]

theorem exists_pair {U : Submodule K W} (hU : Module.finrank K U = 2) :
    ∃ v w : W, LinearIndependent K ![v, w] ∧ v ∈ U ∧ w ∈ U := by
  have : FiniteDimensional K U := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq K U hU
  refine ⟨b 0, b 1, ?_, (b 0).2, (b 1).2⟩
  have h := b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  convert h using 1
  ext i
  fin_cases i <;> rfl

/-- `geo.infinity.dimension` for a line and a hyperplane: a linear map to `K` has a zero different
from 0 on each subspace of dimension 2. -/
theorem line_meets (l : W →ₗ[K] K) {U : Submodule K W} (hU : Module.finrank K U = 2) :
    ∃ x ∈ U, x ≠ 0 ∧ l x = 0 := by
  obtain ⟨v, w, h, hv, hw⟩ := exists_pair hU
  by_cases h0 : l v = 0
  · exact ⟨v, hv, h.ne_zero 0, h0⟩
  refine ⟨(-l w) • v + l v • w, U.add_mem (U.smul_mem _ hv) (U.smul_mem _ hw), fun h1 => ?_, ?_⟩
  · exact h0 (LinearIndependent.pair_iff.1 h _ _ h1).2
  · simp only [map_add, map_smul, smul_eq_mul]
    ring

end OneSpace

section TwoSpaces
variable {K K' W W' : Type*} [Field K] [AddCommGroup W] [Module K W] [Field K'] [AddCommGroup W']
  [Module K' W'] {f : ℙ K W → ℙ K' W'}

/-- The image of the line through two different points is the line through their images. -/
theorem image_through (hf : Function.Injective f) (hl : KeepsLines f) {v w : W} {v' w' : W'}
    (h : LinearIndependent K ![v, w]) {hv : v ≠ 0} {hw : w ≠ 0} {hv' : v' ≠ 0} {hw' : w' ≠ 0}
    (h1 : f (mk K v hv) = mk K' v' hv') (h2 : f (mk K w hw) = mk K' w' hw') :
    LinearIndependent K' ![v', w'] ∧
      f '' flat (Submodule.span K {v, w}) = flat (Submodule.span K' {v', w'}) := by
  have h3 : LinearIndependent K' ![v', w'] := by
    rw [indep_iff hv' hw', ← h1, ← h2]
    exact hf.ne ((indep_iff hv hw).1 h)
  obtain ⟨U', hU', hs⟩ := hl _ ⟨_, finrank_pair h, rfl⟩
  refine ⟨h3, ?_⟩
  rw [hs, eq_span hU' h3]
  · rw [← mk_mem_flat hv', ← hs, ← h1]
    exact ⟨_, (mk_mem_flat hv).2 (Submodule.subset_span (by simp)), rfl⟩
  · rw [← mk_mem_flat hw', ← hs, ← h2]
    exact ⟨_, (mk_mem_flat hw).2 (Submodule.subset_span (by simp)), rfl⟩

/-- The inverse of `f` also sends lines to lines: every line of `ℙ(W')` is the image of a line. -/
theorem line_is_image (hf : Function.Bijective f) (hl : KeepsLines f) {s' : Set (ℙ K' W')}
    (hs : IsLine K' s') : ∃ s, IsLine K s ∧ f '' s = s' := by
  obtain ⟨U', hU', rfl⟩ := hs
  obtain ⟨v', w', h', hv', hw'⟩ := exists_pair hU'
  obtain ⟨p, hp⟩ := hf.2 (mk K' v' (h'.ne_zero 0))
  obtain ⟨q, hq⟩ := hf.2 (mk K' w' (h'.ne_zero 1))
  induction p with | h v hv =>
  induction q with | h w hw =>
  have h : LinearIndependent K ![v, w] := by
    rw [indep_iff hv hw]
    intro e
    rw [e, hq] at hp
    exact (indep_iff (h'.ne_zero 0) (h'.ne_zero 1)).1 h' hp.symm
  exact ⟨_, ⟨_, finrank_pair h, rfl⟩, by
    rw [(image_through hf.1 hl h hp hq).2, eq_span hU' h' hv' hw']⟩

/-- From `dim W ≥ 3`, or already from `dim W ≥ 2`: there are two independent vectors. -/
theorem exists_indep (hW : 3 ≤ Module.rank K W) : ∃ v w : W, LinearIndependent K ![v, w] := by
  have h2 : 2 ≤ Module.rank K W := le_trans (by norm_num) hW
  have := G1Affine.Lines.nontrivial_of_rank h2
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  obtain ⟨u, hu⟩ := G1Affine.Lines.exists_outside h2 v
  exact ⟨v, u, (LinearIndependent.pair_iff' hv).2 hu⟩

/-! ### Step 1: a field with two elements -/

/-- Over a field with two elements a point is the same as a vector different from 0. -/
theorem mk_inj_two (hK : ∀ a : K, a = 0 ∨ a = 1) {v w : W} {hv : v ≠ 0} {hw : w ≠ 0}
    (h : mk K v hv = mk K w hw) : v = w := by
  obtain ⟨a, rfl⟩ := (mk_eq_mk_iff' K v w hv hw).1 h
  rcases hK a with rfl | rfl
  · exact absurd (zero_smul K w) hv
  · rw [one_smul]

/-- The line through `v` and `w` has only the three points `v`, `w`, `v + w`. So a point of the
image line that is neither `f(v)` nor `f(w)` is the image of `v + w`. -/
theorem third_point (hK : ∀ a : K, a = 0 ∨ a = 1) (hf : Function.Injective f) (hl : KeepsLines f)
    {v w : W} {v' w' : W'} (h : LinearIndependent K ![v, w]) {hv : v ≠ 0} {hw : w ≠ 0}
    {hv' : v' ≠ 0} {hw' : w' ≠ 0} (h1 : f (mk K v hv) = mk K' v' hv')
    (h2 : f (mk K w hw) = mk K' w' hw') (hvw : v + w ≠ 0) {c : K'} (hc : c ≠ 0)
    (h0 : v' + c • w' ≠ 0) : f (mk K (v + w) hvw) = mk K' (v' + c • w') h0 := by
  obtain ⟨h', himg⟩ := image_through hf hl h h1 h2
  have h3 : mk K' (v' + c • w') h0 ∈ f '' flat (Submodule.span K {v, w}) := by
    rw [himg, mk_mem_flat, Submodule.mem_span_pair]
    exact ⟨1, c, by rw [one_smul]⟩
  obtain ⟨p, hp, hpe⟩ := h3
  induction p with | h x hx =>
  rw [mk_mem_flat, Submodule.mem_span_pair] at hp
  obtain ⟨a, b, rfl⟩ := hp
  rcases hK a with rfl | rfl <;> rcases hK b with rfl | rfl
  · simp at hx
  · -- the point `w`
    exfalso
    simp only [zero_smul, one_smul, zero_add] at hpe
    rw [h2, eq_comm, mk_eq_mk_iff'] at hpe
    obtain ⟨a, ha⟩ := hpe
    have h4 : (1 : K') • v' + (c - a) • w' = 0 := by
      rw [sub_smul, ha]
      module
    exact one_ne_zero (LinearIndependent.pair_iff.1 h' _ _ h4).1
  · -- the point `v`
    exfalso
    simp only [zero_smul, one_smul, add_zero] at hpe
    rw [h1, eq_comm, mk_eq_mk_iff'] at hpe
    obtain ⟨a, ha⟩ := hpe
    have h4 : (1 - a) • v' + c • w' = 0 := by
      rw [sub_smul, ha]
      module
    exact hc (LinearIndependent.pair_iff.1 h' _ _ h4).2
  · rw [← hpe]
    simp only [one_smul]

/-- The lines of `ℙ(W')` have three points, so `K'` has two elements. -/
theorem two_elements (hW : 3 ≤ Module.rank K W) (hK : ∀ a : K, a = 0 ∨ a = 1)
    (hf : Function.Injective f) (hl : KeepsLines f) (c : K') : c = 0 ∨ c = 1 := by
  by_contra! hc
  obtain ⟨v, w, h⟩ := exists_indep hW
  have hv := h.ne_zero 0
  have hw := h.ne_zero 1
  obtain ⟨v', hv', h1⟩ : ∃ v' hv', f (mk K v hv) = mk K' v' hv' := ⟨_, _, (mk_rep _).symm⟩
  obtain ⟨w', hw', h2⟩ : ∃ w' hw', f (mk K w hw) = mk K' w' hw' := ⟨_, _, (mk_rep _).symm⟩
  have hi := (image_through hf hl h h1 h2).1
  have hvw : v + w ≠ 0 := fun e => one_ne_zero
    (LinearIndependent.pair_iff.1 h 1 1 (by rw [one_smul, one_smul, e])).1
  have h0 : ∀ d : K', v' + d • w' ≠ 0 := fun d e => one_ne_zero
    (LinearIndependent.pair_iff.1 hi 1 d (by rw [one_smul, e])).1
  -- the points `v' + w'` and `v' + c w'` are both the third point
  have h3 := (third_point hK hf hl h h1 h2 hvw one_ne_zero (h0 1)).symm.trans
    (third_point hK hf hl h h1 h2 hvw hc.1 (h0 c))
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K' _ _ _ _).1 h3
  have h4 : (a - 1) • v' + (a * c - 1) • w' = 0 := by
    rw [sub_smul, sub_smul, mul_smul, sub_add_sub_comm, ← smul_add, ha, one_smul, one_smul, sub_self]
  obtain ⟨h5, h6⟩ := LinearIndependent.pair_iff.1 hi _ _ h4
  rw [sub_eq_zero.1 h5, one_mul] at h6
  exact hc.2 (sub_eq_zero.1 h6)

theorem one_add_one_two (hK : ∀ a : K, a = 0 ∨ a = 1) : (1 : K) + 1 = 0 := by
  rcases hK (1 + 1) with h | h
  · exact h
  · exact absurd (add_eq_left.1 h) one_ne_zero

/-- The only map `σ` with `σ(0) = 0` and `σ(1) = 1` is an isomorphism of fields. -/
theorem exists_sigma (hK : ∀ a : K, a = 0 ∨ a = 1) (hK' : ∀ a : K', a = 0 ∨ a = 1) :
    Nonempty (K ≃+* K') := by
  classical
  let s : K → K' := fun a => if a = 0 then 0 else 1
  have s0 : s 0 = 0 := ite_eq_left rfl
  have s1 : s 1 = 1 := ite_eq_right one_ne_zero
  have h2 := one_add_one_two hK
  have h2' := one_add_one_two hK'
  have hbij : Function.Bijective s := by
    constructor
    · intro a b hab
      rcases hK a with rfl | rfl <;> rcases hK b with rfl | rfl <;> simp_all
    · intro b
      rcases hK' b with rfl | rfl
      exacts [⟨0, s0⟩, ⟨1, s1⟩]
  refine ⟨{ Equiv.ofBijective s hbij with
    map_mul' := fun a b => ?_, map_add' := fun a b => ?_ }⟩
  · change s (a * b) = s a * s b
    rcases hK a with rfl | rfl <;> rcases hK b with rfl | rfl <;> simp [s0, s1]
  · change s (a + b) = s a + s b
    rcases hK a with rfl | rfl <;> rcases hK b with rfl | rfl <;> simp [s0, s1, h2, h2']

/-- Step 1. Part (a) of `geo.infinity.lines` if `K` has only two elements. -/
theorem step1 (hW : 3 ≤ Module.rank K W) (hK : ∀ a : K, a = 0 ∨ a = 1)
    (hf : Function.Bijective f) (hl : KeepsLines f) :
    ∃ (σ : K ≃+* K') (g : W → W'), Function.Bijective g ∧ (∀ v w, g (v + w) = g v + g w) ∧
      (∀ (a : K) (v : W), g (a • v) = σ a • g v) ∧
      ∀ (w : W) (hw : w ≠ 0), ∃ hw' : g w ≠ 0, f (mk K w hw) = mk K' (g w) hw' := by
  classical
  have hK' : ∀ c : K', c = 0 ∨ c = 1 := two_elements hW hK hf.1 hl
  obtain ⟨σ⟩ := exists_sigma hK hK'
  let g : W → W' := fun w => if hw : w = 0 then 0 else (f (mk K w hw)).rep
  have g0 : g 0 = 0 := dite_eq_left rfl
  have g1 : ∀ (w : W) (hw : w ≠ 0), ∃ hw' : g w ≠ 0, f (mk K w hw) = mk K' (g w) hw' := by
    intro w hw
    have h : g w = (f (mk K w hw)).rep := dite_eq_right hw
    refine ⟨h ▸ rep_ne_zero _, ?_⟩
    simp only [h, mk_rep]
  have dbl : ∀ v : W, v + v = 0 := fun v => by
    rw [← one_smul K v, ← add_smul, one_add_one_two hK, zero_smul]
  have dbl' : ∀ v : W', v + v = 0 := fun v => by
    rw [← one_smul K' v, ← add_smul, one_add_one_two hK', zero_smul]
  refine ⟨σ, g, ⟨fun v w h => ?_, fun w' => ?_⟩, fun v w => ?_, fun a v => ?_, g1⟩
  · by_cases hv : v = 0
    · by_contra hne
      have hw : w ≠ 0 := fun e => hne (hv.trans e.symm)
      exact (g1 w hw).1 (by rw [← h, hv, g0])
    by_cases hw : w = 0
    · exact absurd (by rw [h, hw, g0]) (g1 v hv).1
    · obtain ⟨_, h1⟩ := g1 v hv
      obtain ⟨_, h2⟩ := g1 w hw
      refine mk_inj_two hK (hf.1 (h1.trans (Eq.trans ?_ h2.symm)))
      simp only [h]
  · by_cases hw' : w' = 0
    · exact ⟨0, g0.trans hw'.symm⟩
    obtain ⟨p, hp⟩ := hf.2 (mk K' w' hw')
    induction p with | h w hw =>
    obtain ⟨_, h1⟩ := g1 w hw
    exact ⟨w, mk_inj_two hK' (h1.symm.trans hp)⟩
  · by_cases hv : v = 0
    · rw [hv, zero_add, g0, zero_add]
    by_cases hw : w = 0
    · rw [hw, add_zero, g0, add_zero]
    by_cases hvw : v = w
    · rw [hvw, dbl, dbl', g0]
    obtain ⟨hv', h1⟩ := g1 v hv
    obtain ⟨hw', h2⟩ := g1 w hw
    have hi : LinearIndependent K ![v, w] := (indep_iff hv hw).2 fun e => hvw (mk_inj_two hK e)
    have hs : v + w ≠ 0 := fun e => hvw (add_right_cancel (e.trans (dbl w).symm))
    obtain ⟨_, h3⟩ := g1 (v + w) hs
    have h0 : g v + (1 : K') • g w ≠ 0 := fun e => one_ne_zero (LinearIndependent.pair_iff.1
      (image_through hf.1 hl hi h1 h2).1 1 1 (by rw [one_smul K' (g v), e])).1
    have h4 := mk_inj_two hK' (h3.symm.trans (third_point hK hf.1 hl hi h1 h2 hs one_ne_zero h0))
    rw [h4, one_smul]
  · rcases hK a with rfl | rfl
    · rw [zero_smul, map_zero, zero_smul, g0]
    · rw [one_smul, map_one, one_smul]

/-! ### Step 2: the image of a hyperplane is a hyperplane -/

/-- The set `U'` of all vectors in the points of `f(ℙ(U))`, together with 0, is a subspace, because
`f(ℙ(U))` contains the line through any two of its points. -/
def imageSpace (hf : Function.Bijective f) (hl : KeepsLines f) (U : Submodule K W) :
    Submodule K' W' where
  carrier := {x | ∀ hx : x ≠ 0, mk K' x hx ∈ f '' flat U}
  zero_mem' := fun h => absurd rfl h
  smul_mem' := by
    intro c x hx hcx
    have hx0 : x ≠ 0 := fun e => hcx (by rw [e, smul_zero])
    rw [show mk K' (c • x) hcx = mk K' x hx0 from (mk_eq_mk_iff' K' _ _ _ _).2 ⟨c, rfl⟩]
    exact hx hx0
  add_mem' := by
    intro x y hx hy hxy
    by_cases hx0 : x = 0
    · subst hx0
      simp only [zero_add] at hxy ⊢
      exact hy hxy
    by_cases hy0 : y = 0
    · subst hy0
      simp only [add_zero] at hxy ⊢
      exact hx hxy
    by_cases hi : mk K' x hx0 = mk K' y hy0
    · obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K' _ _ _ _).1 hi
      rw [show mk K' (x + y) hxy = mk K' y hy0 from
        (mk_eq_mk_iff' K' _ _ _ _).2 ⟨a + 1, by rw [add_smul, ha, one_smul]⟩]
      exact hy hy0
    obtain ⟨p, hp, hpx⟩ := hx hx0
    obtain ⟨q, hq, hqy⟩ := hy hy0
    induction p with | h v hv =>
    induction q with | h w hw =>
    have h : LinearIndependent K ![v, w] := by
      rw [indep_iff hv hw]
      intro e
      exact hi (by rw [← hpx, ← hqy, e])
    have h1 : mk K' (x + y) hxy ∈ f '' flat (Submodule.span K {v, w}) := by
      rw [(image_through hf.1 hl h hpx hqy).2, mk_mem_flat, Submodule.mem_span_pair]
      exact ⟨1, 1, by rw [one_smul, one_smul]⟩
    refine Set.image_mono (fun r hr => le_trans (show r.submodule ≤ _ from hr) ?_) h1
    rw [Submodule.span_le]
    rintro z (rfl | rfl)
    exacts [(mk_mem_flat hv).1 hp, (mk_mem_flat hw).1 hq]

theorem mem_imageSpace (hf : Function.Bijective f) (hl : KeepsLines f) {U : Submodule K W} {x : W'}
    (hx : x ≠ 0) : x ∈ imageSpace hf hl U ↔ mk K' x hx ∈ f '' flat U :=
  ⟨fun h => h hx, fun h _ => h⟩

/-- Step 2. The image of the hyperplane `ℙ(ker l)` is a hyperplane `ℙ(ker l')`. If `K w` is a point
outside the first and `f(K w) = K' w'`, then `w'` is outside `ker l'`, and `l'` can be chosen with
`l'(w') = 1`. -/
theorem step2 (hf : Function.Bijective f) (hl : KeepsLines f) (l : W →ₗ[K] K) {w : W} {w' : W'}
    (hlw : l w ≠ 0) {hw : w ≠ 0} {hw' : w' ≠ 0} (h : f (mk K w hw) = mk K' w' hw') :
    ∃ l' : W' →ₗ[K'] K', l' w' = 1 ∧ f '' flat (LinearMap.ker l) = flat (LinearMap.ker l') := by
  set U' := imageSpace hf hl (LinearMap.ker l) with hU'
  -- `U'` is not everything
  have hout : w' ∉ U' := by
    rw [hU', mem_imageSpace hf hl hw', ← h, hf.1.mem_set_image, mk_mem_flat]
    exact hlw
  -- `W' = K' w' + U'`
  have hsum : ∀ x : W', ∃ t : K', x - t • w' ∈ U' := by
    intro x
    by_cases hx : ∃ t : K', t • w' = x
    · obtain ⟨t, rfl⟩ := hx
      exact ⟨t, by rw [sub_self]; exact U'.zero_mem⟩
    push Not at hx
    have hi : LinearIndependent K' ![w', x] := (LinearIndependent.pair_iff' hw').2 hx
    obtain ⟨_, ⟨S, hS, rfl⟩, hs⟩ := line_is_image hf hl ⟨_, finrank_pair hi, rfl⟩
    obtain ⟨y, hyS, hy0, hly⟩ := line_meets l hS
    obtain ⟨z, hz, hyz⟩ : ∃ z hz, f (mk K y hy0) = mk K' z hz := ⟨_, _, (mk_rep _).symm⟩
    have h1 : z ∈ Submodule.span K' {w', x} := by
      rw [← mk_mem_flat hz, ← hs, ← hyz]
      exact ⟨_, (mk_mem_flat hy0).2 hyS, rfl⟩
    have h2 : z ∈ U' := (mem_imageSpace hf hl hz).2 ⟨_, (mk_mem_flat hy0).2 hly, hyz⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 h1
    have hb : b ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at h2 hz
      have ha : a ≠ 0 := fun e => hz (by rw [e, zero_smul])
      exact hout ((U'.smul_mem_iff ha).1 h2)
    refine ⟨-(b⁻¹ * a), ?_⟩
    have h3 := U'.smul_mem b⁻¹ h2
    rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, add_comm,
      ← sub_neg_eq_add, ← neg_smul] at h3
  -- the sum is direct
  have huniq : ∀ {x : W'} {s t : K'}, x - s • w' ∈ U' → x - t • w' ∈ U' → s = t := by
    intro x s t hs ht
    by_contra hne
    have h1 := U'.sub_mem ht hs
    rw [sub_sub_sub_cancel_left, ← sub_smul] at h1
    exact hout ((U'.smul_mem_iff (sub_ne_zero.2 hne)).1 h1)
  choose t ht using hsum
  let l' : W' →ₗ[K'] K' :=
    { toFun := t
      map_add' := fun x y => huniq (ht _) (by
        have := U'.add_mem (ht x) (ht y)
        rwa [sub_add_sub_comm, ← add_smul] at this)
      map_smul' := fun c x => huniq (ht _) (by
        have := U'.smul_mem c (ht x)
        rwa [smul_sub, smul_smul] at this) }
  have hker : ∀ x, x ∈ LinearMap.ker l' ↔ x ∈ U' := by
    intro x
    constructor
    · intro hx
      have h1 := ht x
      rwa [show t x = 0 from hx, zero_smul, sub_zero] at h1
    · intro hx
      exact huniq (ht x) (by rwa [zero_smul, sub_zero])
  refine ⟨l', huniq (ht w') (by rw [one_smul, sub_self]; exact U'.zero_mem), ?_⟩
  ext p
  induction p with | h x hx =>
  rw [mk_mem_flat, hker, hU', mem_imageSpace hf hl hx]

end TwoSpaces

end Arche.Lessons.First.G1Infinity.Lines
