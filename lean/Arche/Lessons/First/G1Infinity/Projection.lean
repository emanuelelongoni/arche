import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Arche.Lessons.First.G1Infinity.AffineMaps

set_option autoImplicit false

/-!
Central projection from a point `z` between two hyperplanes `ℙ(U)` and `ℙ(U')` of `ℙ(W)`.

A hyperplane is given by the kernel of a linear form that is not 0. The points of `ℙ(U)` are the
elements of `ℙ K U`; `incl U` is the inclusion into `ℙ K W`. The dimension may be infinite.
-/

namespace Arche.Lessons.First.G1Infinity.Projection

open Projectivization
open scoped LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Affine.Averages (IsAffine)
open Arche.Lessons.First.G1Infinity.AffineMaps

section General
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- `U` is the kernel of a linear form that is not 0, so `ℙ(U)` is a hyperplane of `ℙ(W)`. -/
def IsHyper (U : Submodule K W) : Prop := ∃ h : W →ₗ[K] K, h ≠ 0 ∧ LinearMap.ker h = U

/-- The line `ℙ(Kv + Kw)` through the points `p = Kv` and `q = Kw`, for `p ≠ q`. -/
def line (p q : ℙ K W) : Set (ℙ K W) := flat (p.submodule ⊔ q.submodule)

/-- The inclusion of `ℙ(U)` into `ℙ(W)`. -/
def incl (U : Submodule K W) : ℙ K U → ℙ K W := Projectivization.map U.subtype U.subtype_injective

theorem incl_mk {U : Submodule K W} (u : U) (hu : u ≠ 0) :
    incl U (mk K u hu) = mk K (u : W) (fun h => hu (Subtype.ext h)) := rfl

/-- The points of the flat `ℙ(U)` are exactly the images under the inclusion. -/
theorem range_incl (U : Submodule K W) : Set.range (incl U) = flat U := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Projectivization.ind with | h u hu =>
    exact (mk_mem_flat _).2 u.2
  · induction p using Projectivization.ind with | h w hw =>
    intro h
    exact ⟨mk K ⟨w, (mk_mem_flat hw).1 h⟩ (fun h0 => hw (congrArg Subtype.val h0)), rfl⟩

theorem mk_mem_line {u v w : W} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    mk K w hw ∈ line (mk K u hu) (mk K v hv) ↔ ∃ a b : K, a • u + b • v = w := by
  rw [line, mk_mem_flat, submodule_mk, submodule_mk, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨a, b, h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨_, Submodule.smul_mem _ a (Submodule.mem_span_singleton_self u), _,
      Submodule.smul_mem _ b (Submodule.mem_span_singleton_self v), h⟩

/-- Step 1. If `U'` is the kernel of `h` and `h(e) ≠ 0`, then `u + a e` is in `U'` exactly for
`a = -h(u)/h(e)`. -/
theorem in_kernel_iff {U' : Submodule K W} {h : W →ₗ[K] K} (hU : LinearMap.ker h = U') {e : W}
    (he : h e ≠ 0) (u : W) (a : K) : u + a • e ∈ U' ↔ a = -(h u / h e) := by
  rw [← hU, LinearMap.mem_ker, map_add, map_smul, smul_eq_mul]
  constructor
  · intro h1; field_simp; linear_combination h1
  · rintro rfl; field_simp; ring

/-- Step 1. For every vector `u` there is exactly one vector of `U'` that differs from `u` by a
multiple of `e`. -/
theorem unique_shift {U' : Submodule K W} (hU : IsHyper U') {e : W} (he : e ∉ U') (u : W) :
    ∃! w : U', ∃ a : K, (w : W) = u + a • e := by
  obtain ⟨h, -, hk⟩ := hU
  have he' : h e ≠ 0 := fun h0 => he (hk ▸ LinearMap.mem_ker.2 h0)
  refine ⟨⟨_, (in_kernel_iff hk he' u _).2 rfl⟩, ⟨_, rfl⟩, ?_⟩
  rintro ⟨w, hw⟩ ⟨a, ha⟩
  apply Subtype.ext
  change w = u + a • e at ha
  subst ha
  change u + a • e = _
  rw [(in_kernel_iff hk he' u a).1 hw]

/-- Step 1. The map `π : U → U'` with `π(u) - u ∈ K e` is a linear bijection. -/
theorem exists_pi {U U' : Submodule K W} (hU : IsHyper U) (hU' : IsHyper U') {e : W} (he : e ∉ U)
    (he' : e ∉ U') : ∃ π : U ≃ₗ[K] U', ∀ u : U, ∃ a : K, (π u : W) = (u : W) + a • e := by
  obtain ⟨h, h0, hk⟩ := hU'
  have hhe : h e ≠ 0 := fun h1 => he' (hk ▸ LinearMap.mem_ker.2 h1)
  -- `π(u) = u - (h(u)/h(e)) e` is linear in `u`
  let p : U →ₗ[K] U' :=
    { toFun := fun u => ⟨u + (-(h u / h e)) • e, (in_kernel_iff hk hhe _ _).2 rfl⟩
      map_add' := fun u v => by
        apply Subtype.ext
        simp only [Submodule.coe_add, map_add]
        module
      map_smul' := fun a u => by
        apply Subtype.ext
        simp only [Submodule.coe_smul, map_smul, smul_eq_mul, RingHom.id_apply]
        module }
  have hp : ∀ u : U, (p u : W) = u + (-(h u / h e)) • e := fun u => rfl
  -- the other direction: exactly one vector of `U` differs from `u'` by a multiple of `e`
  have hb : Function.Bijective p := by
    refine ⟨fun u v huv => ?_, fun u' => ?_⟩
    · refine (unique_shift hU he (p u : W)).unique ⟨h u / h e, ?_⟩ ⟨h v / h e, ?_⟩
      · rw [hp]; module
      · rw [huv, hp]; module
    · obtain ⟨u, ⟨a, ha⟩, -⟩ := unique_shift hU he (u' : W)
      refine ⟨u, (unique_shift ⟨h, h0, hk⟩ he' (u : W)).unique ⟨_, hp u⟩ ⟨-a, ?_⟩⟩
      rw [ha]; module
  exact ⟨LinearEquiv.ofBijective p hb, fun u => ⟨_, hp u⟩⟩

/-- Steps 1 to 3, the main statement on central projections. For every `p` in `ℙ(U)` the line through
`z` and `p` meets `ℙ(U')` in exactly one point `g(p)`, the map `g` is projective, and it fixes the
common points. -/
theorem central_projection {U U' : Submodule K W} (hU : IsHyper U) (hU' : IsHyper U') (z : ℙ K W)
    (hz : z ∉ flat U) (hz' : z ∉ flat U') :
    ∃ g : ℙ K U → ℙ K U', (∀ p q, incl U' q ∈ line z (incl U p) ↔ q = g p) ∧ IsProjective g ∧
      ∀ p, incl U p ∈ flat U' → incl U' (g p) = incl U p := by
  induction z using Projectivization.ind with | h e he0 =>
  rw [mk_mem_flat] at hz hz'
  obtain ⟨π, hπ⟩ := exists_pi hU hU' hz hz'
  refine ⟨pmap π, fun p q => ?_, ⟨π, rfl⟩, fun p => ?_⟩
  · -- Step 2
    induction p using Projectivization.ind with | h u hu =>
    induction q using Projectivization.ind with | h u' hu' =>
    obtain ⟨a, ha⟩ := hπ u
    rw [incl_mk, incl_mk, mk_mem_line, pmap_mk]
    constructor
    · rintro ⟨c, b, h⟩
      -- the point is not `z`, so `b ≠ 0`, and it is `K (u + (c / b) e)`
      have hb : b ≠ 0 := by
        rintro rfl
        rw [zero_smul, add_zero] at h
        by_cases hc : c = 0
        · rw [hc, zero_smul] at h; exact hu' (Subtype.ext h.symm)
        · exact hz' ((U'.smul_mem_iff hc).1 (h ▸ u'.2))
      refine mk_eq_of_smul _ _ b ?_
      have h1 : b⁻¹ • u' = π u := by
        refine (unique_shift hU' hz' (u : W)).unique ⟨b⁻¹ * c, ?_⟩ ⟨a, ha⟩
        rw [Submodule.coe_smul, ← h, smul_add, smul_smul, inv_smul_smul₀ hb, add_comm]
      rw [← h1, smul_inv_smul₀ hb]
    · intro h
      obtain ⟨b, hb⟩ := (mk_eq_mk_iff' K _ _ _ _).1 h
      refine ⟨b * a, b, ?_⟩
      rw [← hb, Submodule.coe_smul, ha]
      module
  · -- Step 3
    induction p using Projectivization.ind with | h u hu =>
    rw [incl_mk, mk_mem_flat, pmap_mk, incl_mk]
    intro h
    have h1 : π u = ⟨u, h⟩ :=
      (unique_shift hU' hz' (u : W)).unique (hπ u) ⟨0, by simp⟩
    simp only [h1]

/-- If `q ≠ z` is on the line through `z` and `p`, then `p` is on the line through `z` and `q`. -/
theorem line_symm {z p q : ℙ K W} (hq : q ≠ z) (h : q ∈ line z p) : p ∈ line z q := by
  induction z using Projectivization.ind with | h e he =>
  induction p using Projectivization.ind with | h u hu =>
  induction q using Projectivization.ind with | h w hw =>
  rw [mk_mem_line] at h ⊢
  obtain ⟨a, b, h⟩ := h
  have hb : b ≠ 0 := by
    rintro rfl
    exact hq (mk_eq_of_smul _ _ a (by rw [← h, zero_smul, add_zero]))
  refine ⟨-(b⁻¹ * a), b⁻¹, ?_⟩
  rw [← h, smul_add, inv_smul_smul₀ hb]
  module

/-- The line through two points of a flat lies in the flat. -/
theorem line_subset {U : Submodule K W} {p q : ℙ K W} (hp : p ∈ flat U) (hq : q ∈ flat U) :
    line p q ⊆ flat U := by
  intro r hr
  have hs : p.submodule ⊔ q.submodule ≤ U := sup_le hp hq
  exact le_trans (show r.submodule ≤ _ from hr) hs

end General

section Parallel
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The subspace `K (1, P - O) + ({0} × U)`. The flat `P + U` of `X` has the completion `ℙ` of this
subspace. -/
def cone (O P : X) (U : Submodule K V) : Submodule K (K × V) :=
  Submodule.span K {((1, P -ᵥ O) : K × V)} ⊔ (⊥ : Submodule K K).prod U

theorem mem_cone {O P : X} {U : Submodule K V} {w : K × V} :
    w ∈ cone O P U ↔ w.2 - w.1 • (P -ᵥ O) ∈ U := by
  rw [cone, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h0 : y.1 = 0 := hy.1
    simpa [h0] using hy.2
  · intro h
    exact ⟨w.1 • (1, P -ᵥ O), Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (0, w.2 - w.1 • (P -ᵥ O)), ⟨rfl, h⟩, by ext <;> simp⟩

/-- The completion of a hyperplane of `X` is a hyperplane of the completion of `X`. -/
theorem cone_isHyper (O P : X) {U : Submodule K V} (hU : IsHyper U) : IsHyper (cone O P U) := by
  obtain ⟨h, h0, rfl⟩ := hU
  refine ⟨h ∘ₗ LinearMap.snd K K V - h (P -ᵥ O) • LinearMap.fst K K V, fun h1 => h0 ?_, ?_⟩
  · ext v
    simpa using LinearMap.congr_fun h1 ((0, v) : K × V)
  · ext w
    simp [mem_cone, mul_comm]

/-- The completion of the affine space `E` itself is `ℙ(K × U)`, where `U` is the direction of `E`. It
is identified with the flat `ℙ(cone)` by the linear bijection
`(t, u) ↦ t (1, P - O) + (0, u)`. -/
def coneEquiv (O P : X) (U : Submodule K V) : (K × U) ≃ₗ[K] cone O P U where
  toFun x := ⟨(x.1, x.1 • (P -ᵥ O) + x.2), mem_cone.2 (by simp)⟩
  map_add' x y := by
    apply Subtype.ext
    ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; module
  map_smul' a x := by
    apply Subtype.ext
    ext
    · simp
    · simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]
      module
  invFun w := (w.1.1, ⟨_, mem_cone.1 w.2⟩)
  left_inv x := by ext <;> simp
  right_inv w := by apply Subtype.ext; ext <;> simp

theorem coneEquiv_apply (O P : X) (U : Submodule K V) (x : K × U) :
    (coneEquiv O P U x : K × V) = (x.1, x.1 • (P -ᵥ O) + x.2) := rfl

/-- The lines of `X` whose completion goes through the point at infinity `K (0, e)` are parallel:
the points of the line through `K (0, e)` and `Q` that are not at infinity are the points `Q + a e`. -/
theorem ray_iff (O Q R : X) {e : V} (he : e ≠ 0) :
    pt K O R ∈ line (dirPt K e he) (pt K O Q) ↔ ∃ a : K, R = (a • e) +ᵥ Q := by
  rw [pt, dirPt, pt, mk_mem_line]
  constructor
  · rintro ⟨a, b, h⟩
    have h1 : b = 1 := by simpa using congrArg Prod.fst h
    have h2 : a • e + (Q -ᵥ O) = R -ᵥ O := by simpa [h1] using congrArg Prod.snd h
    exact ⟨a, vsub_left_cancel (h2.symm.trans (vadd_vsub_assoc _ _ _).symm)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, 1, by ext <;> simp [vadd_vsub_assoc]⟩

/-- Step 4, points at infinity. If `z` is at infinity, the image of a point at infinity is at
infinity, since the whole line is. -/
theorem infinity_to_infinity {U U' : Submodule K (K × V)} {z : ℙ K (K × V)}
    (hz : z ∈ infinity K V) {p : ℙ K U} {q : ℙ K U'} (hp : incl U p ∈ infinity K V)
    (hq : incl U' q ∈ line z (incl U p)) : incl U' q ∈ infinity K V := line_subset hz hp hq

/-- Step 4. Let `E` and `E'` be hyperplanes of `X`, let `z = K (0, e)` be a point at infinity that is on
neither completion, and let `g` be the central projection from `z`. There is a bijective affine map
`f : E → E'` with `g(Q) = f(Q)` for the points `Q` of `E`. -/
theorem parallel_projection (O : X) (E E' : AffineSubspace K X) [Nonempty E] [Nonempty E']
    (hE : IsHyper E.direction) (hE' : IsHyper E'.direction) (P : E) (P' : E') {e : V} (he : e ≠ 0)
    (hz : dirPt K e he ∉ flat (cone O (P : X) E.direction))
    (hz' : dirPt K e he ∉ flat (cone O (P' : X) E'.direction))
    (g : ℙ K (cone O (P : X) E.direction) → ℙ K (cone O (P' : X) E'.direction))
    (hg : ∀ p, incl _ (g p) ∈ line (dirPt K e he) (incl _ p)) :
    ∃ f : E → E', Function.Bijective f ∧ IsAffine K f ∧
      ∀ Q : E, ∃ p, incl _ p = pt K O (Q : X) ∧ incl _ (g p) = pt K O (f Q : X) := by
  have hH := cone_isHyper O (P : X) hE
  have hH' := cone_isHyper O (P' : X) hE'
  have hzi : dirPt K e he ∈ infinity K V := (mk_mem_infinity _).2 rfl
  -- `g` is the projective map of Step 2, and there is a central projection `g₂` in the other direction
  obtain ⟨g₁, h₁, ⟨A, hA⟩, -⟩ := central_projection hH hH' _ hz hz'
  obtain ⟨g₂, h₂, -, -⟩ := central_projection hH' hH _ hz' hz
  have hgg : g = g₁ := funext fun p => (h₁ p _).1 (hg p)
  have hinv : ∀ q, incl _ q ∈ line (dirPt K e he) (incl _ (g₂ q)) := fun q =>
    line_symm (fun h0 => hz (h0 ▸ range_incl (cone O (P : X) E.direction) ▸ ⟨_, rfl⟩))
      ((h₂ q _).2 rfl)
  -- the same map on the completions `ℙ(K × U)` and `ℙ(K × U')` of `E` and `E'`
  let j := coneEquiv O (P : X) E.direction
  let j' := coneEquiv O (P' : X) E'.direction
  let B := (j.trans A).trans j'.symm
  have hB : ∀ p, pmap j' (pmap B p) = g (pmap j p) := fun p => by
    induction p using Projectivization.ind with | h w hw =>
    rw [hgg, hA]
    simp only [pmap_mk]
    congr 1
    simp [B]
  have hj : ∀ p, incl _ (pmap j p) ∈ infinity K V ↔ p ∈ infinity K E.direction := fun p => by
    induction p using Projectivization.ind with | h w hw =>
    rw [pmap_mk, incl_mk, mk_mem_infinity, mk_mem_infinity]; rfl
  have hj' : ∀ p, incl _ (pmap j' p) ∈ infinity K V ↔ p ∈ infinity K E'.direction := fun p => by
    induction p using Projectivization.ind with | h w hw =>
    rw [pmap_mk, incl_mk, mk_mem_infinity, mk_mem_infinity]; rfl
  -- it sends the points at infinity of `E` onto those of `E'`
  have hinf : pmap B '' infinity K E.direction = infinity K E'.direction := by
    apply Set.Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      rw [← hj', hB]
      exact infinity_to_infinity hzi ((hj p).2 hp) (hg _)
    · intro q hq
      have h3 : incl _ (g₂ (pmap j' q)) ∈ infinity K V :=
        infinity_to_infinity hzi ((hj' q).2 hq) ((h₂ _ _).2 rfl)
      have hsj : pmap j (pmap j.symm (g₂ (pmap j' q))) = g₂ (pmap j' q) := by
        generalize g₂ (pmap j' q) = r
        induction r using Projectivization.ind with | h w hw =>
        simp only [pmap_mk, LinearEquiv.apply_symm_apply]
      refine ⟨pmap j.symm (g₂ (pmap j' q)), (hj _).1 (by rw [hsj]; exact h3), ?_⟩
      have h4 : pmap j' (pmap B (pmap j.symm (g₂ (pmap j' q)))) = pmap j' q := by
        rw [hB, hsj, hgg]
        exact ((h₁ _ _).1 (hinv _)).symm
      exact Projectivization.map_injective _ j'.injective h4
  -- part (b) of `geo.infinity.affine-maps`
  obtain ⟨f, hfb, hfa, hf⟩ := (affine_maps P P').2 (pmap B) ⟨B, rfl⟩ hinf
  have hpt : ∀ Q : E, incl _ (pmap j (pt K P Q)) = pt K O (Q : X) := fun Q => by
    rw [pt, pmap_mk, incl_mk, pt]
    congr 1
    rw [coneEquiv_apply]
    ext
    · rfl
    · simp only [one_smul, AffineSubspace.coe_vsub]
      rw [add_comm, vsub_add_vsub_cancel]
  have hpt' : ∀ Q : E', incl _ (pmap j' (pt K P' Q)) = pt K O (Q : X) := fun Q => by
    rw [pt, pmap_mk, incl_mk, pt]
    congr 1
    rw [coneEquiv_apply]
    ext
    · rfl
    · simp only [one_smul, AffineSubspace.coe_vsub]
      rw [add_comm, vsub_add_vsub_cancel]
  refine ⟨f, hfb, hfa, fun Q => ⟨pmap j (pt K P Q), hpt Q, ?_⟩⟩
  rw [← hB, hf, hpt']

end Parallel

/-- Certifies `geo.infinity.projection.proof`. First part: for hyperplanes `ℙ(U)`, `ℙ(U')` and a point
`z` on neither of them, the line through `z` and a point `p` of `ℙ(U)` meets `ℙ(U')` in exactly one
point `g(p)`, and `g` is a projective map that fixes the common points. Second part: for the
completions of two hyperplanes `E`, `E'` of an affine space `X` and a point at infinity
`z = K (0, e)`, the completions are hyperplanes, the lines through `z` and the points `Q` of `X`
are the parallel lines `Q + K e`, and the central projection is a bijective affine map on `E`. -/
theorem projection {K : Type*} [Field K] :
    (∀ {W : Type*} [AddCommGroup W] [Module K W] (U U' : Submodule K W), IsHyper U → IsHyper U' →
      ∀ z : ℙ K W, z ∉ flat U → z ∉ flat U' →
        (∀ p ∈ flat U, ∃! p', p' ∈ line z p ∧ p' ∈ flat U') ∧
        ∀ g : ℙ K U → ℙ K U', (∀ p, incl U' (g p) ∈ line z (incl U p)) →
          IsProjective g ∧ ∀ p, incl U p ∈ flat U' → incl U' (g p) = incl U p) ∧
    (∀ {V X : Type*} [AddCommGroup V] [Module K V] [AddTorsor V X] (O : X)
      (E E' : AffineSubspace K X) [Nonempty E] [Nonempty E'], IsHyper E.direction →
      IsHyper E'.direction → ∀ (P : E) (P' : E') (e : V) (he : e ≠ 0),
      dirPt K e he ∉ flat (cone O (P : X) E.direction) →
      dirPt K e he ∉ flat (cone O (P' : X) E'.direction) →
        IsHyper (cone O (P : X) E.direction) ∧ IsHyper (cone O (P' : X) E'.direction) ∧
        (∀ Q R : X, pt K O R ∈ line (dirPt K e he) (pt K O Q) ↔ ∃ a : K, R = (a • e) +ᵥ Q) ∧
        ∀ g : ℙ K (cone O (P : X) E.direction) → ℙ K (cone O (P' : X) E'.direction),
          (∀ p, incl _ (g p) ∈ line (dirPt K e he) (incl _ p)) →
          ∃ f : E → E', Function.Bijective f ∧ IsAffine K f ∧
            ∀ Q : E, ∃ p, incl _ p = pt K O (Q : X) ∧ incl _ (g p) = pt K O (f Q : X)) := by
  refine ⟨fun U U' hU hU' z hz hz' => ?_, fun O E E' _ _ hE hE' P P' e he hz hz' =>
    ⟨cone_isHyper O _ hE, cone_isHyper O _ hE', fun Q R => ray_iff O Q R he,
      parallel_projection O E E' hE hE' P P' he hz hz'⟩⟩
  obtain ⟨g₁, h₁, hp, hfix⟩ := central_projection hU hU' z hz hz'
  refine ⟨fun p hpU => ?_, fun g hg => ?_⟩
  · rw [← range_incl] at hpU
    obtain ⟨p, rfl⟩ := hpU
    refine ⟨incl U' (g₁ p), ⟨(h₁ p _).2 rfl, range_incl U' ▸ ⟨_, rfl⟩⟩, ?_⟩
    rintro q ⟨hq, hqU⟩
    rw [← range_incl] at hqU
    obtain ⟨q, rfl⟩ := hqU
    rw [(h₁ p q).1 hq]
  · have hgg : g = g₁ := funext fun p => (h₁ p _).1 (hg p)
    exact hgg ▸ ⟨hp, hfix⟩

end Arche.Lessons.First.G1Infinity.Projection
