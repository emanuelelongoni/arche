import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic
import Arche.Lessons.First.G1Affine.Averages

set_option autoImplicit false

/-!
Affine maps are the projective maps that keep infinity.

The points of the projective space `ℙ K W` are Mathlib's classes `mk K w hw` of vectors `w ≠ 0` up to
a factor, that is, the lines `K w`. An affine space `X` over `K` with the direction `V` is Mathlib's
`AddTorsor V X`. After the choice of an origin `O` its completion is `ℙ K (K × V)`.
-/

namespace Arche.Lessons.First.G1Infinity.AffineMaps

open Projectivization
open scoped LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Affine.Averages (IsAffine)

section Definitions
variable {K W W' V X : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
  [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The map `ℙ(A)`, `K w ↦ K A(w)`, of a linear bijection `A`. -/
def pmap (A : W ≃ₗ[K] W') : ℙ K W → ℙ K W' := Projectivization.map A.toLinearMap A.injective

/-- A projective map is a map `ℙ(A)` with a linear bijection `A`. -/
def IsProjective (g : ℙ K W → ℙ K W') : Prop := ∃ A : W ≃ₗ[K] W', g = pmap A

/-- The flat `ℙ(U)` of `ℙ(W)`: the points `K w` that are contained in the subspace `U`. -/
def flat (U : Submodule K W) : Set (ℙ K W) := {p | p.submodule ≤ U}

variable (K V) in
/-- The hyperplane at infinity `ℙ({0} × V)` of the completion `ℙ(K × V)`. -/
def infinity : Set (ℙ K (K × V)) := flat ((⊥ : Submodule K K).prod ⊤)

variable (K) in
omit [Module K V] in
theorem height_one_ne_zero (v : V) : ((1, v) : K × V) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)

variable (K) in
omit [Module K V] in
theorem height_zero_ne_zero {v : V} (hv : v ≠ 0) : ((0, v) : K × V) ≠ 0 :=
  fun h => hv (congrArg Prod.snd h)

variable (K) in
/-- The point `K (1, P - O)` of the completion that belongs to the point `P` of `X`. -/
def pt (O P : X) : ℙ K (K × V) := mk K (1, P -ᵥ O) (height_one_ne_zero K _)

variable (K) in
/-- The point at infinity `K (0, v)`. -/
def dirPt (v : V) (hv : v ≠ 0) : ℙ K (K × V) := mk K (0, v) (height_zero_ne_zero K hv)

theorem pmap_mk (A : W ≃ₗ[K] W') (w : W) (hw : w ≠ 0) :
    pmap A (mk K w hw) = mk K (A w) (A.map_ne_zero_iff.2 hw) := rfl

theorem mk_mem_flat {U : Submodule K W} {w : W} (hw : w ≠ 0) : mk K w hw ∈ flat U ↔ w ∈ U := by
  change (mk K w hw).submodule ≤ U ↔ _
  rw [submodule_mk, Submodule.span_singleton_le_iff_mem]

theorem mk_mem_infinity {w : K × V} (hw : w ≠ 0) : mk K w hw ∈ infinity K V ↔ w.1 = 0 := by
  rw [infinity, mk_mem_flat]; simp [Submodule.mem_prod]

/-- Equal vectors, or a vector and a multiple of it, give the same point. -/
theorem mk_eq_of_smul {w w' : W} (hw : w ≠ 0) (hw' : w' ≠ 0) (a : K) (h : a • w' = w) :
    mk K w hw = mk K w' hw' := (mk_eq_mk_iff' K _ _ hw hw').2 ⟨a, h⟩

/-- Proportional linear bijections give the same projective map. -/
theorem pmap_eq_of_smul (A B : W ≃ₗ[K] W') (a : K) (h : ∀ w, A w = a • B w) : pmap A = pmap B := by
  funext p
  induction p using Projectivization.ind with | h w hw =>
  exact mk_eq_of_smul _ _ a (h w).symm

end Definitions

variable {K V V' X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
  [AddCommGroup V'] [Module K V'] [AddTorsor V' Y]

/-- Step 1. The linear bijection `A(t, v) = (t, t c + L(v))` with its inverse
`(t, v') ↦ (t, L⁻¹(v' - t c))`. -/
def lift (L : V ≃ₗ[K] V') (c : V') : (K × V) ≃ₗ[K] (K × V') where
  toFun p := (p.1, p.1 • c + L p.2)
  map_add' p q := by ext <;> simp [add_smul]; abel
  map_smul' a p := by ext <;> simp [mul_smul]
  invFun q := (q.1, L.symm (q.2 - q.1 • c))
  left_inv p := by simp
  right_inv q := by simp

/-- The linear part of a bijective affine map is bijective. -/
theorem linear_bijective {f : X → Y} (hf : Function.Bijective f) (L : V →ₗ[K] V')
    (hL : ∀ (P : X) (v : V), f (v +ᵥ P) = L v +ᵥ f P) (O : X) : Function.Bijective L := by
  refine ⟨fun v w h => ?_, fun v' => ?_⟩
  · have h1 : f (v +ᵥ O) = f (w +ᵥ O) := by rw [hL, hL, h]
    exact vadd_right_cancel O (hf.1 h1)
  · obtain ⟨Q, hQ⟩ := hf.2 (v' +ᵥ f O)
    refine ⟨Q -ᵥ O, vadd_right_cancel (f O) ?_⟩
    rw [← hL, vsub_vadd, hQ]

/-- Step 1. A bijective affine map has a projective extension, and this sends `K (0, v)` to
`K (0, L(v))`. -/
theorem extension (O : X) (O' : Y) {f : X → Y} (hf : Function.Bijective f) (L : V →ₗ[K] V')
    (hL : ∀ (P : X) (v : V), f (v +ᵥ P) = L v +ᵥ f P) :
    ∃ g : ℙ K (K × V) → ℙ K (K × V'), IsProjective g ∧ (∀ P, g (pt K O P) = pt K O' (f P)) ∧
      ∀ (v : V) (hv : v ≠ 0), ∃ hLv : L v ≠ 0, g (dirPt K v hv) = dirPt K (L v) hLv := by
  have hb := linear_bijective hf L hL O
  -- `f(O) = O' + c`
  let c : V' := f O -ᵥ O'
  let A := lift (LinearEquiv.ofBijective L hb) c
  refine ⟨pmap A, ⟨A, rfl⟩, fun P => ?_, fun v hv => ?_⟩
  · have h1 : f P -ᵥ O' = c + L (P -ᵥ O) := by
      have h := hL O (P -ᵥ O)
      rw [vsub_vadd] at h
      rw [h, vadd_vsub_assoc, add_comm]
    have h2 : A (1, P -ᵥ O) = (1, f P -ᵥ O') := by simp [A, lift, h1]
    rw [pt, pmap_mk, pt]
    simp only [h2]
  · have h0 : L v ≠ 0 := fun h => hv (hb.1 (h.trans (map_zero L).symm))
    refine ⟨h0, ?_⟩
    have h2 : A (0, v) = (0, L v) := by simp [A, lift]
    rw [dirPt, pmap_mk, dirPt]
    simp only [h2]

/-- Step 2, the main point. If a linear map `C` multiplies every vector `(1, v)` by a number
`l v ≠ 0`, it is the multiplication by `l 0`. -/
theorem scalar_of_height_one (C : (K × V) →ₗ[K] (K × V)) (l : V → K) (hl : ∀ v, l v ≠ 0)
    (hC : ∀ v, C (1, v) = l v • (1, v)) (w : K × V) : C w = l 0 • w := by
  have h1 : ∀ v, l v = l 0 := fun v => by
    by_cases hv : v = 0
    · rw [hv]
    by_cases hK : ∃ m : K, m ≠ 0 ∧ m ≠ 1
    · obtain ⟨m, hm0, hm1⟩ := hK
      have h2 : ((1, m • v) : K × V) = (1 - m) • (1, 0) + m • (1, v) := by ext <;> simp
      have h3 : C (1, m • v) = ((1 - m) * l 0 + m * l v, (m * l v) • v) := by
        rw [h2, map_add, map_smul, map_smul, hC, hC]
        ext <;> simp [mul_smul]
      -- this is a multiple of `(1, m v)`
      rw [hC] at h3
      have h4 : l (m • v) = (1 - m) * l 0 + m * l v := by simpa using congrArg Prod.fst h3
      have h5 : l (m • v) = l v := by
        have h6 : (l (m • v) * m) • v = (m * l v) • v := by
          simpa [mul_smul] using congrArg Prod.snd h3
        have h7 := smul_left_injective K hv h6
        exact mul_right_cancel₀ hm0 (h7.trans (mul_comm _ _))
      have h8 : (1 - m) * (l 0 - l v) = 0 := by rw [h5] at h4; linear_combination -h4
      exact (sub_eq_zero.1 ((mul_eq_zero.1 h8).resolve_left (sub_ne_zero.2 hm1.symm))).symm
    · -- only the elements 0 and 1
      push Not at hK
      rw [hK _ (hl v), hK _ (hl 0)]
  -- the vectors `(1, v)` generate `K × V`
  have h2 : w = (1, w.2) + (w.1 - 1) • (1, 0) := by ext <;> simp
  rw [h2, map_add, map_smul, hC, hC, h1 w.2, smul_add, smul_comm]

/-- Step 2. Two projective maps that agree on the points of `X` are equal. -/
theorem unique_extension (O : X) (A B : (K × V) ≃ₗ[K] (K × V'))
    (h : ∀ P : X, pmap A (pt K O P) = pmap B (pt K O P)) : pmap A = pmap B := by
  have h1 : ∀ v : V, ∃ a : K, a ≠ 0 ∧ A (1, v) = a • B (1, v) := fun v => by
    have h2 := h (v +ᵥ O)
    simp only [pt, vadd_vsub, pmap_mk] at h2
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ _ _).1 h2
    refine ⟨a, fun h0 => ?_, ha.symm⟩
    rw [h0, zero_smul] at ha
    exact height_one_ne_zero K v (A.map_eq_zero_iff.1 ha.symm)
  choose l hl0 hl using h1
  -- `C = B⁻¹ A`
  have h3 := scalar_of_height_one ((A.trans B.symm).toLinearMap) l hl0 fun v => by simp [hl]
  refine pmap_eq_of_smul A B (l 0) fun w => ?_
  have h4 := congrArg B (h3 w)
  simpa using h4

/-- Step 3 for a linear bijection `A` that maps `{0} × V` onto `{0} × V'` and has `A(1, 0) = (1, c)`. -/
theorem affine_of_normed (O : X) (O' : Y) (A : (K × V) ≃ₗ[K] (K × V')) (c : V')
    (hc : A (1, 0) = (1, c)) (h0 : ∀ v, (A (0, v)).1 = 0) (hon : ∀ v', ∃ v, A (0, v) = (0, v')) :
    ∃ f : X → Y, Function.Bijective f ∧ IsAffine K f ∧ ∀ P, pmap A (pt K O P) = pt K O' (f P) := by
  let L : V →ₗ[K] V' := LinearMap.snd K K V' ∘ₗ A.toLinearMap ∘ₗ LinearMap.inr K K V
  have hL : ∀ v, A (0, v) = (0, L v) := fun v => Prod.ext (h0 v) rfl
  have hinj : Function.Injective L := fun v w h =>
    congrArg Prod.snd (A.injective ((hL v).trans ((congrArg _ h).trans (hL w).symm)))
  have hsur : Function.Surjective L := fun v' => by
    obtain ⟨v, hv⟩ := hon v'
    exact ⟨v, congrArg Prod.snd hv⟩
  have hA : ∀ v, A (1, v) = (1, c + L v) := fun v => by
    have h1 : ((1, v) : K × V) = (1, 0) + (0, v) := by ext <;> simp
    rw [h1, map_add, hc, hL]; ext <;> simp
  refine ⟨fun P => (c + L (P -ᵥ O)) +ᵥ O', ⟨fun P Q h => ?_, fun R => ?_⟩, ⟨L, fun P v => ?_⟩,
    fun P => ?_⟩
  · exact vsub_left_cancel (hinj (add_left_cancel (vadd_right_cancel O' h)))
  · obtain ⟨v, hv⟩ := hsur ((R -ᵥ O') - c)
    exact ⟨v +ᵥ O, by simp [hv]⟩
  · simp only [vadd_vsub_assoc, map_add, vadd_vadd]
    congr 1; abel
  · simp only [pt, pmap_mk, hA, vadd_vsub]

/-- Step 3. A projective map that sends the hyperplane at infinity onto the hyperplane at infinity
comes from a bijective affine map. -/
theorem affine_of_infinity (O : X) (O' : Y) (A : (K × V) ≃ₗ[K] (K × V'))
    (h : pmap A '' infinity K V = infinity K V') :
    ∃ f : X → Y, Function.Bijective f ∧ IsAffine K f ∧ ∀ P, pmap A (pt K O P) = pt K O' (f P) := by
  -- `A` maps `{0} × V` onto `{0} × V'`
  have h0 : ∀ v, (A (0, v)).1 = 0 := fun v => by
    by_cases hv : v = 0
    · rw [hv, Prod.mk_zero_zero, map_zero]; rfl
    have h1 : pmap A (dirPt K v hv) ∈ infinity K V' :=
      h ▸ Set.mem_image_of_mem _ ((mk_mem_infinity _).2 rfl)
    exact (mk_mem_infinity _).1 h1
  have hon : ∀ v', ∃ v, A (0, v) = (0, v') := fun v' => by
    by_cases hv : v' = 0
    · exact ⟨0, by rw [hv, Prod.mk_zero_zero, map_zero, Prod.mk_zero_zero]⟩
    have h1 : dirPt K v' hv ∈ pmap A '' infinity K V := h ▸ (mk_mem_infinity _).2 rfl
    obtain ⟨p, hp, hpv⟩ := h1
    induction p using Projectivization.ind with | h w hw =>
    have hw1 := (mk_mem_infinity hw).1 hp
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ _ _).1 hpv.symm
    refine ⟨a • w.2, ?_⟩
    have h2 : ((0, a • w.2) : K × V) = a • w := by ext <;> simp [hw1]
    rw [h2, map_smul]; exact ha
  -- `A(1, 0) = (s, c)` with `s ≠ 0`
  have hs : (A (1, 0)).1 ≠ 0 := fun hs => by
    obtain ⟨v, hv⟩ := hon (A (1, 0)).2
    have h1 : A (0, v) = A (1, 0) := by rw [hv]; exact Prod.ext hs.symm rfl
    exact zero_ne_one (congrArg Prod.fst (A.injective h1))
  -- pass to `s⁻¹ A`
  let s := (A (1, 0)).1
  let B := A.trans (LinearEquiv.smulOfNeZero K (K × V') s⁻¹ (inv_ne_zero hs))
  have hB : ∀ w, B w = s⁻¹ • A w := fun w => rfl
  rw [show pmap A = pmap B from (pmap_eq_of_smul B A s⁻¹ hB).symm]
  refine affine_of_normed O O' B (s⁻¹ • (A (1, 0)).2) ?_ (fun v => ?_) fun v' => ?_
  · rw [hB]; exact Prod.ext (inv_mul_cancel₀ hs) rfl
  · rw [hB, Prod.smul_fst, h0, smul_zero]
  · obtain ⟨v, hv⟩ := hon (s • v')
    refine ⟨v, ?_⟩
    rw [hB, hv]
    ext
    · simp
    · exact inv_smul_smul₀ hs v'

/-- Certifies `geo.infinity.affine-maps.proof`. The first part is (a): a bijective affine map `f` has
exactly one projective extension `g`, and if `L` is the linear part of `f`, then
`g(K (0, v)) = K (0, L(v))`. The second part is (b). -/
theorem affine_maps (O : X) (O' : Y) :
    (∀ f : X → Y, Function.Bijective f → IsAffine K f →
      ∃ g : ℙ K (K × V) → ℙ K (K × V'),
        (IsProjective g ∧ ∀ P, g (pt K O P) = pt K O' (f P)) ∧
        (∀ g', IsProjective g' → (∀ P, g' (pt K O P) = pt K O' (f P)) → g' = g) ∧
        ∀ L : V →ₗ[K] V', (∀ (P : X) (v : V), f (v +ᵥ P) = L v +ᵥ f P) →
          ∀ (v : V) (hv : v ≠ 0), ∃ hLv : L v ≠ 0, g (dirPt K v hv) = dirPt K (L v) hLv) ∧
    (∀ g : ℙ K (K × V) → ℙ K (K × V'), IsProjective g → g '' infinity K V = infinity K V' →
      ∃ f : X → Y, Function.Bijective f ∧ IsAffine K f ∧ ∀ P, g (pt K O P) = pt K O' (f P)) := by
  refine ⟨fun f hf ⟨L, hL⟩ => ?_, fun g ⟨A, hA⟩ hg => ?_⟩
  · have huniq : ∀ g g' : ℙ K (K × V) → ℙ K (K × V'), IsProjective g → IsProjective g' →
        (∀ P, g (pt K O P) = pt K O' (f P)) → (∀ P, g' (pt K O P) = pt K O' (f P)) → g' = g := by
      rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩ h h'
      exact unique_extension O B A fun P => (h' P).trans (h P).symm
    obtain ⟨g, hg, hgf, -⟩ := extension O O' hf L hL
    refine ⟨g, ⟨hg, hgf⟩, fun g' hg' h' => huniq g g' hg hg' hgf h', fun M hM => ?_⟩
    obtain ⟨g₁, hg₁, hgf₁, h₁⟩ := extension O O' hf M hM
    rw [huniq g₁ g hg₁ hg hgf₁ hgf]
    exact h₁
  · subst hA
    exact affine_of_infinity O O' A hg

end Arche.Lessons.First.G1Infinity.AffineMaps
