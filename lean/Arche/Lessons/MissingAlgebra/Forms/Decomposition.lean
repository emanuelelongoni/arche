import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic
import Arche.Lessons.Forms.Basics
import Arche.Lessons.MissingAlgebra.Forms.Shared

namespace Arche.Lessons.MissingAlgebra.Forms.Decomposition
open Module Shared Arche.Lessons.Forms.Cancellation
open LinearMap (BilinForm)

noncomputable section
universe u
variable {K : Type*} [Field K]

section Plane
variable {V : Type*} [AddCommGroup V] [Module K V] {b : BilinForm K V}

/-- Step 1. A vector `v ≠ 0` with `q(v) = 0` lies in a plane that is isometric to `H`. -/
lemma nullPlane (two : (2 : K) ≠ 0) (s : b.IsSymm) (nd : b.Nondegenerate) {v : V} (hv : v ≠ 0)
    (null : b v v = 0) : ∃ P : Submodule K V, v ∈ P ∧ finrank K P = 2 ∧
      Isom (plane K) (b.restrict P) := by
  -- A vector `w` with `b(v, w) = 1/2`.
  obtain ⟨u, hu⟩ : ∃ u, b v u ≠ 0 := by
    by_contra! h
    exact hv (nd.1 v h)
  let w := (2⁻¹ * (b v u)⁻¹) • u
  have hw : b v w = 2⁻¹ := by simp [w, hu]
  have hw' : b w v = 2⁻¹ := (s.eq w v).trans hw
  -- The partner `f`.
  let f := w - b w w • v
  have vf : b v f = 2⁻¹ := by simp [f, null, hw]
  have fv : b f v = 2⁻¹ := (s.eq f v).trans vf
  have ff : b f f = 0 := by
    simp only [f, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hw,
      hw', null]
    field_simp
    ring
  let g : K × K →ₗ[K] V := (LinearMap.toSpanSingleton K V v).coprod (LinearMap.toSpanSingleton K V f)
  have gx (x : K × K) : g x = x.1 • v + x.2 • f := by simp [g]
  have inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [gx] at hx
    have h1 : b (x.1 • v + x.2 • f) f = 0 := by rw [hx]; simp
    have h2 : b (x.1 • v + x.2 • f) v = 0 := by rw [hx]; simp
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, vf, ff, fv,
      null, mul_zero, add_zero, zero_add, mul_eq_zero, inv_eq_zero, two, or_false] at h1 h2
    exact Prod.ext h1 h2
  refine ⟨LinearMap.range g, ⟨(1, 0), by simp [gx]⟩, ?_, LinearEquiv.ofInjective g inj, fun x => ?_⟩
  · rw [LinearMap.finrank_range_of_inj inj]; simp
  · change b (g x) (g x) = _
    rw [plane_self two, gx]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, vf, ff, fv,
      null]
    field_simp
    ring

/-- A space is the orthogonal sum of a nondegenerate subspace and its orthogonal space. -/
lemma split (s : b.IsSymm) (nd : b.Nondegenerate) (P : Submodule K V) [FiniteDimensional K P]
    (hP : (b.restrict P).Nondegenerate) : ∃ Q : Submodule K V, IsCompl P Q ∧
      (b.restrict Q).Nondegenerate ∧ Isom (orthSum (b.restrict P) (b.restrict Q)) b := by
  have reg : Arche.Lessons.Forms.Basics.regular b P := fun x hx h =>
    congrArg Subtype.val (hP.1 ⟨x, hx⟩ fun y => h y y.2)
  obtain ⟨c, h⟩ := Arche.Lessons.Forms.Basics.splitSpace b P reg
  let Q := Arche.Lessons.Forms.Basics.perp b P
  refine ⟨Q, c, nondegenerate_of (symRes s Q) fun x hx => ?_, P.prodEquivOfIsCompl Q c, ?_⟩
  · exact Subtype.ext (h (fun x _ hx => nd.1 x fun y => hx y trivial) x x.2 fun y hy => hx ⟨y, hy⟩)
  · rintro ⟨x, y⟩
    have z : b y x = 0 := y.2 x x.2
    have z' : b x y = 0 := (s.eq x y).trans z
    simp [z, z']

end Plane

/-- Step 2, part (a). -/
lemma existence (two : (2 : K) ≠ 0) (n : ℕ) : ∀ {V : Type u} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {b : BilinForm K V}, finrank K V = n → b.IsSymm → b.Nondegenerate →
    ∃ (r : ℕ) (W : Type u) (_ : AddCommGroup W) (_ : Module K W) (c : BilinForm K W),
      FiniteDimensional K W ∧ c.IsSymm ∧ Aniso c ∧ Isom b (orthSum (hyp K r) c) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ b dim s nd
    by_cases an : Aniso b
    · exact ⟨0, V, _, _, b, inferInstance, s, an, sum_zero _ _⟩
    obtain ⟨v, hv, null⟩ : ∃ v, v ≠ 0 ∧ b v v = 0 := by simpa [Aniso] using an
    obtain ⟨P, _, dP, iP⟩ := nullPlane two s nd hv null
    obtain ⟨Q, c, nQ, iQ⟩ := split s nd P
      (iP.nondegenerate two plane_symm (symRes s P) (plane_nondegenerate two))
    have := Submodule.finrank_add_eq_of_isCompl c
    obtain ⟨r, W, _, _, c, fW, sc, ac, ic⟩ := ih _ (by omega) (b := b.restrict Q) rfl (symRes s Q) nQ
    refine ⟨r + 1, W, _, _, c, fW, sc, ac, ?_⟩
    exact iQ.symm.trans ((iP.symm.sum ic).trans
      ((sum_assoc _ _ _).symm.trans ((hyp_succ r).symm.sum (Isom.refl c))))

section Unique
variable {W W' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
  {c : BilinForm K W} {c' : BilinForm K W'}

/-- Step 3 with `r ≤ s`. -/
lemma cancelled (two : (2 : K) ≠ 0) (sc : c.IsSymm) (sc' : c'.IsSymm) (an : Aniso c) {r k : ℕ}
    (h : Isom (orthSum (hyp K r) c) (orthSum (hyp K (r + k)) c')) : k = 0 ∧ Isom c c' := by
  let := invertibleOfNonzero two
  -- Remove `r` planes from both sides.
  obtain ⟨T, hT⟩ := h.trans (((hyp_add r k).sum (Isom.refl c')).trans (sum_assoc _ _ _))
  have i : Isom c (orthSum (hyp K k) c') :=
    cancel (hyp_symm r) sc (symSum (hyp_symm k) sc') (hyp_nondegenerate two r) T hT
  -- If a plane is left on the right side, it contains a null vector.
  have k0 : k = 0 := by
    by_contra ne
    have : NeZero k := ⟨ne⟩
    let e : Fin k → K × K := Pi.single 0 (1, 0)
    refine i.aniso an (e, 0) (fun h => ?_) ?_
    · have := congrFun (congrArg Prod.fst h) 0
      simp [e] at this
    · rw [orth_apply, copies_apply, Finset.sum_eq_zero, zero_add]
      · simp
      · intro j _
        rw [plane_self two]
        by_cases hj : j = 0
        · subst hj; simp [e]
        · simp [e, hj]
  subst k0
  exact ⟨rfl, i.trans (sum_zero _ _).symm⟩

/-- Step 3, part (b). -/
lemma uniqueness (two : (2 : K) ≠ 0) (sc : c.IsSymm) (sc' : c'.IsSymm) (an : Aniso c)
    (an' : Aniso c') {r s : ℕ} (h : Isom (orthSum (hyp K r) c) (orthSum (hyp K s) c')) :
    r = s ∧ Isom c c' := by
  rcases le_total r s with le | le
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨rfl, i⟩ := cancelled two sc sc' an h
    exact ⟨rfl, i⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨rfl, i⟩ := cancelled two sc' sc an' h.symm
    exact ⟨rfl, i.symm⟩

end Unique

section Null
variable {W : Type*} [AddCommGroup W] [Module K W] {c : BilinForm K W}

/-- The coordinates in the span `E` of the vectors `e` and in the span `F` of the vectors `f`. -/
def onE (r : ℕ) : (Fin r → K × K) × W →ₗ[K] Fin r → K :=
  (LinearMap.pi fun i => LinearMap.fst K K K ∘ₗ LinearMap.proj i) ∘ₗ LinearMap.fst K _ _
def onF (r : ℕ) : (Fin r → K × K) × W →ₗ[K] Fin r → K :=
  (LinearMap.pi fun i => LinearMap.snd K K K ∘ₗ LinearMap.proj i) ∘ₗ LinearMap.fst K _ _

lemma onE_apply (r : ℕ) (x : (Fin r → K × K) × W) (i : Fin r) : onE r x i = (x.1 i).1 := rfl
lemma onF_apply (r : ℕ) (x : (Fin r → K × K) × W) (i : Fin r) : onF r x i = (x.1 i).2 := rfl

/-- Subspaces of `K^r` that are orthogonal for `∑ x_i z_i` have dimensions with a sum `≤ r`. -/
lemma orthogonal_dims {r : ℕ} (A B : Submodule K (Fin r → K))
    (h : ∀ x ∈ A, ∀ z ∈ B, ∑ i, x i * z i = 0) : finrank K A + finrank K B ≤ r := by
  classical
  let D : BilinForm K (Fin r → K) := Matrix.toBilin' 1
  have hD (x z) : D x z = ∑ i, x i * z i := by simp [D, Matrix.toBilin'_apply', dotProduct]
  have nd : D.Nondegenerate := nondegenerate_of ⟨fun x y => by simp [hD, mul_comm]⟩ fun x hx => by
    funext i
    simpa [hD, Pi.single_apply] using hx (Pi.single i 1)
  have le : B ≤ D.orthogonal A := fun z hz x hx => (hD x z).trans (h x hx z hz)
  have := Submodule.finrank_mono le
  rw [LinearMap.BilinForm.finrank_orthogonal nd] at this
  have := A.finrank_le
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at *
  omega

/-- Step 4. A subspace on which `q` is `0` has at most the dimension `r`. -/
lemma nullBound [FiniteDimensional K W] (two : (2 : K) ≠ 0) (sc : c.IsSymm) (an : Aniso c) (r : ℕ)
    (N : Submodule K ((Fin r → K × K) × W)) (null : ∀ x ∈ N, orthSum (hyp K r) c x x = 0) :
    finrank K N ≤ r := by
  let b := orthSum (hyp K r) c
  have sb : b.IsSymm := symSum (hyp_symm r) sc
  -- `b` is `0` on `N × N`.
  have zero (x y) (hx : x ∈ N) (hy : y ∈ N) : b x y = 0 := by
    have h := null _ (add_mem hx hy)
    change b (x + y) (x + y) = 0 at h
    have e1 : b x x = 0 := null x hx
    have e2 : b y y = 0 := null y hy
    simp only [map_add, LinearMap.add_apply, e1, e2, zero_add, add_zero] at h
    rw [show b y x = b x y from sb.eq y x, ← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left two
  -- The projection to `F` with its image `N'` and its kernel.
  let p := (onF (W := W) r).domRestrict N
  let N' := LinearMap.range p
  -- An element of `N` in `E + V_an` lies in `E`.
  have inE (x) (hx : x ∈ N) (hF : onF r x = 0) : x.2 = 0 := by
    by_contra ne
    apply an _ ne
    have h := null x hx
    rw [orth_apply, copies_apply, Finset.sum_eq_zero, zero_add] at h
    · exact h
    · intro i _
      rw [plane_self two, ← onF_apply, hF, Pi.zero_apply, mul_zero]
  let q : LinearMap.ker p →ₗ[K] Fin r → K :=
    ((onE (W := W) r).domRestrict N).domRestrict (LinearMap.ker p)
  have injq : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x, hx⟩, hk⟩ h0
    have hF : onF r x = 0 := hk
    have hE : onE r x = 0 := h0
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (funext fun i => Prod.ext (congrFun hE i) (congrFun hF i)) (inE x hx hF)
  -- `N ∩ E` is orthogonal to `N'`.
  have orth := orthogonal_dims (LinearMap.range q) N' (by
    rintro _ ⟨⟨⟨x, hx⟩, hk⟩, rfl⟩ _ ⟨⟨n, hn⟩, rfl⟩
    have hF : onF r x = 0 := hk
    have h := zero x n hx hn
    simp only [b, orth_apply, copies_apply, plane_apply, inE x hx hF, map_zero, LinearMap.zero_apply,
      add_zero, ← onF_apply, hF, Pi.zero_apply, zero_mul, ← Finset.mul_sum, mul_eq_zero,
      inv_eq_zero, two, false_or] at h
    exact h)
  rw [LinearMap.finrank_range_of_inj injq] at orth
  have := LinearMap.finrank_range_add_finrank_ker p
  change finrank K N' + _ = _ at this
  omega

/-- Step 4, the vectors `e` of the `r` planes. -/
lemma nullSpace (r : ℕ) : ∃ N : Submodule K ((Fin r → K × K) × W),
    finrank K N = r ∧ ∀ x ∈ N, orthSum (hyp K r) c x x = 0 := by
  let g : (Fin r → K) →ₗ[K] (Fin r → K × K) × W :=
    LinearMap.inl K _ _ ∘ₗ LinearMap.pi fun i => LinearMap.inl K K K ∘ₗ LinearMap.proj i
  have inj : Function.Injective g := fun x y h =>
    funext fun i => congrArg Prod.fst (congrFun (congrArg Prod.fst h) i)
  refine ⟨LinearMap.range g, by rw [LinearMap.finrank_range_of_inj inj]; simp, ?_⟩
  rintro _ ⟨x, rfl⟩
  simp [g, plane_apply]

end Null

/-- lin.witt.decomposition.proof. Existence, uniqueness, and the Witt index as the greatest
dimension of a subspace on which `q` is `0`. A quadratic form is given by its symmetric bilinear
map `b`, and `hyp K r` is the sum of `r` copies of the hyperbolic plane. -/
theorem decomposition (two : (1 + 1 : K) ≠ 0) {V : Type u} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (b : BilinForm K V) (s : b.IsSymm) (nd : b.Nondegenerate) :
    (∀ v, plane K v v = v.1 * v.2) ∧ Isom (orthSum (line K 1) (line K (-1))) (plane K) ∧
    (∃ (r : ℕ) (W : Type u) (_ : AddCommGroup W) (_ : Module K W) (c : BilinForm K W),
      FiniteDimensional K W ∧ c.IsSymm ∧ Aniso c ∧ Isom b (orthSum (hyp K r) c)) ∧
    (∀ (r r' : ℕ) (W W' : Type u) [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
      (c : BilinForm K W) (c' : BilinForm K W'), c.IsSymm → c'.IsSymm → Aniso c → Aniso c' →
      Isom b (orthSum (hyp K r) c) → Isom b (orthSum (hyp K r') c') → r = r' ∧ Isom c c') ∧
    (∀ (r : ℕ) (W : Type u) [AddCommGroup W] [Module K W] (c : BilinForm K W),
      c.IsSymm → Aniso c → Isom b (orthSum (hyp K r) c) →
      IsGreatest {d | ∃ N : Submodule K V, finrank K N = d ∧ ∀ v ∈ N, b v v = 0} r) := by
  rw [one_add_one_eq_two] at two
  refine ⟨plane_self two, line_neg two one_ne_zero, existence two _ rfl s nd, ?_, ?_⟩
  · intro r r' W W' _ _ _ _ c c' sc sc' an an' h h'
    exact uniqueness two sc sc' an an' (h.symm.trans h')
  · rintro r W _ _ c sc an ⟨T, hT⟩
    constructor
    · obtain ⟨N, dN, hN⟩ := nullSpace (c := c) r
      refine ⟨N.map T.symm.toLinearMap, ?_, ?_⟩
      · exact (LinearEquiv.finrank_map_eq T.symm N).trans dN
      · rintro _ ⟨x, hx, rfl⟩
        rw [← hT]
        simpa using hN x hx
    · rintro _ ⟨N, rfl, hN⟩
      have fin : FiniteDimensional K ((Fin r → K × K) × W) := Module.Finite.equiv T
      have : FiniteDimensional K W :=
        Module.Finite.of_surjective (LinearMap.snd K (Fin r → K × K) W) LinearMap.snd_surjective
      rw [← LinearEquiv.finrank_map_eq T N]
      refine nullBound two sc an r _ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hT x).trans (hN x hx)

end
end Arche.Lessons.MissingAlgebra.Forms.Decomposition
