import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic
import Arche.Lessons.First.G1Affine.Thales

set_option autoImplicit false

/-!
Certificate for `geo.infinity.cross-ratio-kept.proof`.

The projective space `ℙ(W)` is Mathlib's `ℙ K W`. The point `P` is also the subspace `P.submodule` of
dimension 1, so that `P.submodule ≤ U` says that `P` lies on the flat `ℙ(U)`. A line is a flat `ℙ(L)`
with `finrank K L = 2`, and the line through two different points `P`, `Q` is given by the subspace
`P.submodule ⊔ Q.submodule`. A projective map is `Projectivization.map` of a linear bijection.

The completion of an affine space `X` with the direction `V` and the origin `O` is `ℙ K (K × V)`; the
point `P` of `X` becomes `K (1, P - O)`, and the points at infinity are the points `K (0, v)`.
-/

namespace Arche.Lessons.First.G1Infinity.CrossRatio

open scoped LinearAlgebra.Projectivization OnePoint
open Module Arche.Lessons.First.G1Affine.Thales

section Points
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- `P = K w`: the vector `w` is not `0` and belongs to the point `P`. -/
def IsPt (P : ℙ K W) (w : W) : Prop := ∃ h : w ≠ 0, P = Projectivization.mk K w h

theorem IsPt.exists (P : ℙ K W) : ∃ w, IsPt P w := ⟨P.rep, P.rep_ne_zero, P.mk_rep.symm⟩

theorem IsPt.ne_zero {P : ℙ K W} {w : W} (h : IsPt P w) : w ≠ 0 := h.1

theorem IsPt.submodule {P : ℙ K W} {w : W} (h : IsPt P w) :
    P.submodule = Submodule.span K {w} := by
  obtain ⟨h0, rfl⟩ := h
  exact Projectivization.submodule_mk w h0

theorem IsPt.le_iff {P : ℙ K W} {w : W} (h : IsPt P w) (U : Submodule K W) :
    P.submodule ≤ U ↔ w ∈ U := by
  rw [h.submodule, Submodule.span_singleton_le_iff_mem]

theorem IsPt.eq {P Q : ℙ K W} {w : W} (h : IsPt P w) (h' : IsPt Q w) : P = Q := by
  obtain ⟨h0, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

/-- A multiple by a factor different from `0` belongs to the same point. -/
theorem IsPt.smul {P : ℙ K W} {w : W} (h : IsPt P w) {c : K} (hc : c ≠ 0) : IsPt P (c • w) := by
  obtain ⟨h0, rfl⟩ := h
  exact ⟨smul_ne_zero hc h0, ((Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, rfl⟩).symm⟩

theorem IsPt.of_smul {P : ℙ K W} {c : K} {w : W} (h : IsPt P (c • w)) : IsPt P w := by
  have hc : c ≠ 0 := fun h0 => h.1 (by rw [h0, zero_smul])
  simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul (inv_ne_zero hc)

/-- Two vectors of one point differ by a factor different from `0`. -/
theorem IsPt.exists_smul {P : ℙ K W} {v w : W} (h : IsPt P v) (h' : IsPt P w) :
    ∃ c : K, c ≠ 0 ∧ w = c • v := by
  obtain ⟨h0, rfl⟩ := h
  obtain ⟨h1, h2⟩ := h'
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h2.symm
  exact ⟨c, fun h => h1 (by rw [← hc, h, zero_smul]), hc.symm⟩

/-- Vectors of two different points are linearly independent. -/
theorem IsPt.indep {P Q : ℙ K W} {v w : W} (h : IsPt P v) (h' : IsPt Q w) (hPQ : P ≠ Q)
    {s t : K} (e : s • v + t • w = 0) : s = 0 ∧ t = 0 := by
  have hs : s = 0 := by
    by_contra hs
    have e1 : s • v = (-t) • w := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left e
    have ht : -t ≠ 0 := fun h0 => smul_ne_zero hs h.1 (by rw [e1, h0, zero_smul])
    exact hPQ ((h.smul hs).eq (e1 ▸ h'.smul ht))
  subst hs
  rw [zero_smul, zero_add] at e
  exact ⟨rfl, (smul_eq_zero.1 e).resolve_right h'.1⟩

/-- Points with linearly independent vectors are different. -/
theorem IsPt.ne {P Q : ℙ K W} {v w : W} (h : IsPt P v) (h' : IsPt Q w)
    (hvw : ∀ s t : K, s • v + t • w = 0 → s = 0 ∧ t = 0) : P ≠ Q := by
  rintro rfl
  obtain ⟨c, -, hc⟩ := h.exists_smul h'
  have := (hvw c (-1) (by rw [hc]; module)).2
  simp at this

theorem IsPt.sup {P Q : ℙ K W} {v w : W} (h : IsPt P v) (h' : IsPt Q w) :
    P.submodule ⊔ Q.submodule = Submodule.span K {v, w} := by
  rw [h.submodule, h'.submodule, Submodule.span_insert]

/-- The points of the line through `K v` and `K w` belong to the combinations of `v` and `w`. -/
theorem IsPt.le_sup_iff {P Q R : ℙ K W} {u v w : W} (hR : IsPt R u) (h : IsPt P v) (h' : IsPt Q w) :
    R.submodule ≤ P.submodule ⊔ Q.submodule ↔ ∃ s t : K, s • v + t • w = u := by
  rw [hR.le_iff, h.sup h', Submodule.mem_span_pair]

/-- Two different points span a line. -/
theorem finrank_sup {P Q : ℙ K W} (hPQ : P ≠ Q) :
    finrank K ↥(P.submodule ⊔ Q.submodule) = 2 := by
  obtain ⟨v, hv⟩ := IsPt.exists P
  obtain ⟨w, hw⟩ := IsPt.exists Q
  have hli : LinearIndependent K ![v, w] :=
    LinearIndependent.pair_iff.2 fun s t e => hv.indep hw hPQ e
  have := finrank_span_eq_card hli
  rw [hv.sup hw]
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at this

/-- Through two different points there is exactly one line. -/
theorem eq_sup {L : Submodule K W} (hL : finrank K L = 2) {P Q : ℙ K W} (hP : P.submodule ≤ L)
    (hQ : Q.submodule ≤ L) (hPQ : P ≠ Q) : L = P.submodule ⊔ Q.submodule := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
  exact (Submodule.eq_of_le_of_finrank_eq (sup_le hP hQ) ((finrank_sup hPQ).trans hL.symm)).symm

end Points

section Definition
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The definition of the cross ratio as a relation: `x = ∞` and `D = A`, or `A = K a`, `B = K b`,
`C = K (a + b)`, `D = K (t a + b)` for some vectors `a`, `b`, and `x = t`. -/
def HasCrossRatio (A B C D : ℙ K W) (x : OnePoint K) : Prop :=
  (x = ∞ ∧ D = A) ∨
    ∃ (t : K) (a b : W), x = (t : OnePoint K) ∧ IsPt A a ∧ IsPt B b ∧ IsPt C (a + b) ∧
      IsPt D (t • a + b)

/-- Three different points of a line choose the vectors `a` and `b`. -/
theorem exists_frame {L : Submodule K W} (hL : finrank K L = 2) {A B C : ℙ K W}
    (hA : A.submodule ≤ L) (hB : B.submodule ≤ L) (hC : C.submodule ≤ L)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ∃ a b : W, IsPt A a ∧ IsPt B b ∧ IsPt C (a + b) := by
  obtain ⟨a₁, ha⟩ := IsPt.exists A
  obtain ⟨b₁, hb⟩ := IsPt.exists B
  obtain ⟨c, hc⟩ := IsPt.exists C
  rw [eq_sup hL hA hB hAB, hc.le_sup_iff ha hb] at hC
  obtain ⟨α, β, rfl⟩ := hC
  have hα : α ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hc
    exact hBC ((hb.smul (fun h => hc.1 (by rw [h, zero_smul]))).eq hc)
  have hβ : β ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hc
    exact hAC ((ha.smul hα).eq hc)
  exact ⟨α • a₁, β • b₁, ha.smul hα, hb.smul hβ, hc⟩

/-- The vectors `a` and `b` are unique up to a common factor. -/
theorem frame_unique {A B C : ℙ K W} (hAB : A ≠ B) {a b a' b' : W} (ha : IsPt A a) (hb : IsPt B b)
    (hc : IsPt C (a + b)) (ha' : IsPt A a') (hb' : IsPt B b') (hc' : IsPt C (a' + b')) :
    ∃ m : K, m ≠ 0 ∧ a' = m • a ∧ b' = m • b := by
  obtain ⟨r, -, rfl⟩ := ha.exists_smul ha'
  obtain ⟨s, -, rfl⟩ := hb.exists_smul hb'
  obtain ⟨m, hm, e⟩ := hc.exists_smul hc'
  have := ha.indep hb hAB (s := r - m) (t := s - m) (by
    linear_combination (norm := module) e)
  exact ⟨m, hm, by rw [sub_eq_zero.1 this.1], by rw [sub_eq_zero.1 this.2]⟩

/-- Four points have at most one cross ratio. -/
theorem HasCrossRatio.unique {A B C D : ℙ K W} (hAB : A ≠ B) {x y : OnePoint K}
    (hx : HasCrossRatio A B C D x) (hy : HasCrossRatio A B C D y) : x = y := by
  have key : ∀ (t : K) (a b : W), IsPt A a → IsPt B b → IsPt D (t • a + b) → D ≠ A := by
    rintro t a b ha hb hd rfl
    obtain ⟨c, -, hc⟩ := ha.exists_smul hd
    have := (ha.indep hb hAB (s := t - c) (t := 1) (by linear_combination (norm := module) hc)).2
    exact one_ne_zero this
  rcases hx with ⟨rfl, hx⟩ | ⟨t, a, b, rfl, ha, hb, hc, hd⟩ <;>
    rcases hy with ⟨rfl, hy⟩ | ⟨t', a', b', rfl, ha', hb', hc', hd'⟩
  · rfl
  · exact absurd hx (key _ _ _ ha' hb' hd')
  · exact absurd hy (key _ _ _ ha hb hd)
  · obtain ⟨m, hm, rfl, rfl⟩ := frame_unique hAB ha hb hc ha' hb' hc'
    obtain ⟨n, -, e⟩ := hd.exists_smul hd'
    have := ha.indep hb hAB (s := t' * m - n * t) (t := m - n) (by
      linear_combination (norm := module) e)
    have hmn : m = n := sub_eq_zero.1 this.2
    have h1 := this.1
    rw [← hmn, mul_comm t' m, ← mul_sub] at h1
    rw [sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hm)]

/-- Four points of a line, the first three different, have a cross ratio. -/
theorem exists_hasCrossRatio {L : Submodule K W} (hL : finrank K L = 2) {A B C D : ℙ K W}
    (hA : A.submodule ≤ L) (hB : B.submodule ≤ L) (hC : C.submodule ≤ L) (hD : D.submodule ≤ L)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) : ∃ x, HasCrossRatio A B C D x := by
  by_cases hDA : D = A
  · exact ⟨∞, Or.inl ⟨rfl, hDA⟩⟩
  obtain ⟨a, b, ha, hb, hc⟩ := exists_frame hL hA hB hC hAB hAC hBC
  obtain ⟨d, hd⟩ := IsPt.exists D
  rw [eq_sup hL hA hB hAB, hd.le_sup_iff ha hb] at hD
  obtain ⟨s, t, rfl⟩ := hD
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hd
    exact hDA (hd.eq (ha.smul (fun h => hd.1 (by rw [h, zero_smul]))))
  refine ⟨((t⁻¹ * s : K) : OnePoint K), Or.inr ⟨_, a, b, rfl, ha, hb, hc, ?_⟩⟩
  have := hd.smul (inv_ne_zero ht)
  rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul] at this

open Classical in
/-- The cross ratio `cr(A, B, C, D)` as a value in `K ∪ {∞}`: the only `x` with `HasCrossRatio A B C D x`.
If there is none, the value `∞` has no meaning. -/
noncomputable def cr (A B C D : ℙ K W) : OnePoint K :=
  if h : ∃ x, HasCrossRatio A B C D x then h.choose else ∞

theorem HasCrossRatio.cr_eq {A B C D : ℙ K W} (hAB : A ≠ B) {x : OnePoint K}
    (hx : HasCrossRatio A B C D x) : cr A B C D = x := by
  have h : ∃ x, HasCrossRatio A B C D x := ⟨x, hx⟩
  rw [cr, dite_eq_left h]
  exact h.choose_spec.unique hAB hx

/-- The cross ratio is computed from any two suitable vectors. -/
theorem cr_eq {A B C D : ℙ K W} (hAB : A ≠ B) {a b : W} {t : K} (ha : IsPt A a) (hb : IsPt B b)
    (hc : IsPt C (a + b)) (hd : IsPt D (t • a + b)) : cr A B C D = (t : OnePoint K) :=
  HasCrossRatio.cr_eq hAB (Or.inr ⟨t, a, b, rfl, ha, hb, hc, hd⟩)

theorem cr_self {A B C : ℙ K W} (hAB : A ≠ B) : cr A B C A = ∞ :=
  HasCrossRatio.cr_eq hAB (Or.inl ⟨rfl, rfl⟩)

/-- For points of a line `cr` has the property that defines it. -/
theorem cr_spec {L : Submodule K W} (hL : finrank K L = 2) {A B C D : ℙ K W}
    (hA : A.submodule ≤ L) (hB : B.submodule ≤ L) (hC : C.submodule ≤ L) (hD : D.submodule ≤ L)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) : HasCrossRatio A B C D (cr A B C D) := by
  obtain ⟨x, hx⟩ := exists_hasCrossRatio hL hA hB hC hD hAB hAC hBC
  rwa [hx.cr_eq hAB]

/-- The cross ratio with three different points determines the fourth point. -/
theorem HasCrossRatio.point_unique {A B C D D' : ℙ K W} (hAB : A ≠ B) {x : OnePoint K}
    (h : HasCrossRatio A B C D x) (h' : HasCrossRatio A B C D' x) : D = D' := by
  rcases h with ⟨rfl, h⟩ | ⟨t, a, b, rfl, ha, hb, hc, hd⟩ <;>
    rcases h' with ⟨h1, h'⟩ | ⟨t', a', b', h1, ha', hb', hc', hd'⟩
  · rw [h, h']
  · exact absurd h1 (OnePoint.infty_ne_coe _)
  · exact absurd h1 (OnePoint.coe_ne_infty _)
  · obtain rfl := OnePoint.coe_injective h1
    obtain ⟨m, hm, rfl, rfl⟩ := frame_unique hAB ha hb hc ha' hb' hc'
    refine (hd.smul hm).eq ?_
    rwa [smul_add, smul_comm m t a]

end Definition

section Maps
variable {K W W' : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

/-- The projective map `ℙ(T)` of a linear bijection `T`. -/
def pmap (T : W ≃ₗ[K] W') : ℙ K W → ℙ K W' := Projectivization.map T.toLinearMap T.injective

theorem IsPt.pmap {P : ℙ K W} {w : W} (h : IsPt P w) (T : W ≃ₗ[K] W') :
    IsPt (pmap T P) (T w) := by
  obtain ⟨h0, rfl⟩ := h
  exact ⟨fun e => h0 (T.injective (e.trans T.map_zero.symm)), rfl⟩

theorem pmap_injective (T : W ≃ₗ[K] W') : Function.Injective (pmap T) :=
  Projectivization.map_injective _ T.injective

/-- Step 1: a linear bijection carries suitable vectors to suitable vectors. -/
theorem HasCrossRatio.pmap (T : W ≃ₗ[K] W') {A B C D : ℙ K W} {x : OnePoint K}
    (h : HasCrossRatio A B C D x) :
    HasCrossRatio (pmap T A) (pmap T B) (pmap T C) (pmap T D) x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨t, a, b, rfl, ha, hb, hc, hd⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨t, T a, T b, rfl, ha.pmap T, hb.pmap T, ?_, ?_⟩
    · simpa using hc.pmap T
    · simpa using hd.pmap T

/-- Step 1, part (a). -/
theorem cr_pmap (T : W ≃ₗ[K] W') {L : Submodule K W} (hL : finrank K L = 2) {A B C D : ℙ K W}
    (hA : A.submodule ≤ L) (hB : B.submodule ≤ L) (hC : C.submodule ≤ L) (hD : D.submodule ≤ L)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    cr (pmap T A) (pmap T B) (pmap T C) (pmap T D) = cr A B C D :=
  ((cr_spec hL hA hB hC hD hAB hAC hBC).pmap T).cr_eq ((pmap_injective T).ne hAB)

/-- The point `K u` of `ℙ(U)` as a point of `ℙ(W)`. -/
def incl (U : Submodule K W) : ℙ K U → ℙ K W := Projectivization.map U.subtype U.injective_subtype

theorem IsPt.incl {U : Submodule K W} {P : ℙ K U} {u : U} (h : IsPt P u) :
    IsPt (incl U P) (u : W) := by
  obtain ⟨h0, rfl⟩ := h
  exact ⟨fun e => h0 (Subtype.ext e), rfl⟩

/-- A central projection is a projective map (used in Step 1). The hyperplanes are the kernels of the
linear functions `φ` and `ψ`, the centre `z` lies on neither of them, and `g p` lies on the line
through `z` and `p`. The linear bijection is `u ↦ u - (ψ u / ψ z) z`. -/
theorem central_projection {φ ψ : W →ₗ[K] K} {z : ℙ K W}
    (hzφ : ¬ z.submodule ≤ LinearMap.ker φ) (hzψ : ¬ z.submodule ≤ LinearMap.ker ψ)
    (g : ℙ K (LinearMap.ker φ) → ℙ K (LinearMap.ker ψ))
    (hg : ∀ p, (incl _ (g p)).submodule ≤ z.submodule ⊔ (incl _ p).submodule) :
    ∃ T : LinearMap.ker φ ≃ₗ[K] LinearMap.ker ψ, g = pmap T := by
  obtain ⟨w, hw⟩ := IsPt.exists z
  rw [hw.le_iff, LinearMap.mem_ker] at hzφ hzψ
  let T : LinearMap.ker φ ≃ₗ[K] LinearMap.ker ψ :=
    { toFun := fun u => ⟨(u : W) - (ψ u * (ψ w)⁻¹) • w, by simp [hzψ]⟩
      map_add' := fun u v => Subtype.ext (by simp only [Submodule.coe_add, map_add]; module)
      map_smul' := fun c u => Subtype.ext (by
        simp only [Submodule.coe_smul, map_smul, smul_eq_mul, RingHom.id_apply]; module)
      invFun := fun u => ⟨(u : W) - (φ u * (φ w)⁻¹) • w, by simp [hzφ]⟩
      left_inv := fun u => Subtype.ext (by
        have hu : φ u = 0 := u.2
        simp [hu, hzφ])
      right_inv := fun u => Subtype.ext (by
        have hu : ψ u = 0 := u.2
        simp [hu, hzψ]) }
  refine ⟨T, funext fun p => ?_⟩
  obtain ⟨u, hu⟩ := IsPt.exists p
  obtain ⟨v, hv⟩ := IsPt.exists (g p)
  obtain ⟨s, t, e⟩ := (hv.incl.le_sup_iff hw hu.incl).1 (hg p)
  have h0 : ψ v = 0 := v.2
  have h1 : s = -(t * (ψ u * (ψ w)⁻¹)) := by
    rw [← e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
    field_simp
    linear_combination h0
  have h2 : v = t • T u := Subtype.ext (by
    change (v : W) = t • ((u : W) - (ψ u * (ψ w)⁻¹) • w)
    rw [← e, h1]; module)
  have ht : t ≠ 0 := by
    rintro rfl
    exact hv.1 (by rw [h2, zero_smul])
  exact hv.eq (h2 ▸ (hu.pmap T).smul ht)

end Maps

section Affine
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The point `K (1, P - O)` of the completion that belongs to the point `P` of the affine space. -/
def hat (O P : X) : ℙ K (K × V) :=
  Projectivization.mk K ((1 : K), P -ᵥ O) fun h => one_ne_zero (congrArg Prod.fst h)

/-- `I` is the point at infinity of the line `l`: it is `K (0, v)` with `v ≠ 0` in the direction. -/
def IsInfinityOf (I : ℙ K (K × V)) (l : AffineSubspace K X) : Prop :=
  ∃ v ∈ l.direction, IsPt I ((0 : K), v)

theorem isPt_hat (O P : X) : IsPt (hat (K := K) O P) ((1 : K), P -ᵥ O) := ⟨_, rfl⟩

theorem hat_injective (O : X) : Function.Injective (hat (K := K) (V := V) O) := by
  intro P Q h
  obtain ⟨c, -, hc⟩ := (isPt_hat (K := K) O P).exists_smul (h ▸ isPt_hat O Q)
  have h1 : c = 1 := by simpa using (congrArg Prod.fst hc).symm
  have h2 := congrArg Prod.snd hc
  rw [h1, one_smul] at h2
  exact (vsub_left_injective O h2).symm

theorem infinity_ne_hat {I : ℙ K (K × V)} {v : V} (hI : IsPt I ((0 : K), v)) (O P : X) :
    I ≠ hat O P := by
  rintro rfl
  obtain ⟨c, hc0, hc⟩ := (isPt_hat (K := K) O P).exists_smul hI
  exact hc0 (by simpa using (congrArg Prod.fst hc).symm)

/-- Step 2, part (b): with the point at infinity in the first place the cross ratio is the ratio. -/
theorem cr_infinity (O : X) {l : AffineSubspace K X} (hl : IsLine l) {I : ℙ K (K × V)}
    (hI : IsInfinityOf I l) {B C D : X} (hB : B ∈ l) (hC : C ∈ l) (hD : D ∈ l) (hBC : B ≠ C) :
    ∃ t : K, IsRatio (D -ᵥ B) (C -ᵥ B) t ∧ cr I (hat O B) (hat O C) (hat O D) = (t : OnePoint K) := by
  obtain ⟨t, ht⟩ := hl.exists_ratio hB hC hD hBC
  refine ⟨t, ht, ?_⟩
  obtain ⟨v, hv, hIv⟩ := hI
  -- the vector `(0, C - B)` belongs to the point at infinity
  rw [hl.direction_eq hB hC hBC, Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  have hc : c ≠ 0 := by
    rintro rfl
    exact hIv.1 (by simp)
  have ha : IsPt I ((0 : K), C -ᵥ B) := by
    have := hIv.smul (inv_ne_zero hc)
    simpa [smul_smul, inv_mul_cancel₀ hc] using this
  refine cr_eq (infinity_ne_hat hIv O B) ha (isPt_hat O B) ?_ ?_
  · convert isPt_hat (K := K) O C using 1
    simp
  · convert isPt_hat (K := K) O D using 1
    simp [← ht.2]

/-- Step 3, part (c): four points of an affine line. The two ratios are `s` and `t`. -/
theorem cr_affine (O : X) {l : AffineSubspace K X} (hl : IsLine l) {A B C D : X} (hA : A ∈ l)
    (hB : B ∈ l) (hC : C ∈ l) (hD : D ∈ l) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hDA : D ≠ A) :
    ∃ s t : K, IsRatio (D -ᵥ B) (C -ᵥ B) s ∧ IsRatio (C -ᵥ A) (D -ᵥ A) t ∧
      cr (hat O A) (hat O B) (hat O C) (hat O D) = ((s * t : K) : OnePoint K) := by
  -- a vector `v` of the direction and the coordinates `β`, `γ`, `δ`
  obtain ⟨v, hv0, hv⟩ : ∃ v : V, v ≠ 0 ∧ ∀ P ∈ l, ∃ r : K, P -ᵥ A = r • v := by
    refine ⟨B -ᵥ A, fun h => hAB (vsub_eq_zero_iff_eq.1 h).symm, fun P hP => ?_⟩
    obtain ⟨r, hr⟩ := hl.exists_ratio hA hB hP hAB
    exact ⟨r, hr.2⟩
  obtain ⟨β, hβ⟩ := hv B hB
  obtain ⟨γ, hγ⟩ := hv C hC
  obtain ⟨δ, hδ⟩ := hv D hD
  have ne0 : ∀ {P : X} {r : K}, P -ᵥ A = r • v → A ≠ P → r ≠ 0 := by
    rintro P r h hP rfl
    rw [zero_smul] at h
    exact hP (vsub_eq_zero_iff_eq.1 h).symm
  have hβ0 := ne0 hβ hAB
  have hγ0 := ne0 hγ hAC
  have hδ0 := ne0 hδ hDA.symm
  have hCB : C -ᵥ B = (γ - β) • v := by rw [← vsub_sub_vsub_cancel_right C B A, hγ, hβ, sub_smul]
  have hDB : D -ᵥ B = (δ - β) • v := by rw [← vsub_sub_vsub_cancel_right D B A, hδ, hβ, sub_smul]
  have hγβ : γ - β ≠ 0 := by
    intro h
    rw [h, zero_smul] at hCB
    exact hBC (vsub_eq_zero_iff_eq.1 hCB).symm
  have hβγ : β - γ ≠ 0 := fun h => hγβ (by linear_combination -h)
  have eq0 : ∀ {P : X} {r : K}, P -ᵥ A = r • v → P -ᵥ O = (A -ᵥ O) + r • v := by
    intro P r h
    rw [← h, add_comm, vsub_add_vsub_cancel]
  refine ⟨(δ - β) / (γ - β), γ / δ, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hCB]; exact smul_ne_zero hγβ hv0
  · rw [hDB, hCB, smul_smul, div_mul_cancel₀ _ hγβ]
  · rw [hδ]; exact smul_ne_zero hδ0 hv0
  · rw [hγ, hδ, smul_smul, div_mul_cancel₀ _ hδ0]
  -- the vectors `a = (β - γ) a₁` and `b = γ b₁`
  refine cr_eq ((hat_injective O).ne hAB) ((isPt_hat O A).smul hβγ) ((isPt_hat O B).smul hγ0) ?_ ?_
  · convert (isPt_hat (K := K) O C).smul hβ0 using 1
    rw [eq0 hβ, eq0 hγ]
    ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd]; module
  · -- the combination for `D`, divided by `δ / γ`
    have hq : β * γ / δ ≠ 0 := div_ne_zero (mul_ne_zero hβ0 hγ0) hδ0
    convert (isPt_hat (K := K) O D).smul hq using 1
    have e : (δ - β) / (γ - β) * (γ / δ) * (β - γ) = (β - δ) * (γ / δ) := by
      field_simp; ring
    rw [smul_smul, e, eq0 hβ, eq0 hδ]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd]
      match_scalars
      · field_simp; ring
      · field_simp

end Affine

section Converse
variable {K W W' : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

/-- On a projective line there are three different points. -/
theorem exists_three (hW : finrank K W = 2) :
    ∃ A B C : ℙ K W, A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  let e := finBasisOfFinrankEq K W hW
  have hi : ∀ s t : K, s • e 0 + t • e 1 = 0 → s = 0 ∧ t = 0 := by
    have := e.linearIndependent
    rw [show (e : Fin 2 → W) = ![e 0, e 1] by ext i; fin_cases i <;> rfl] at this
    exact LinearIndependent.pair_iff.1 this
  have h2 : e 0 + e 1 ≠ 0 := fun h => one_ne_zero (hi 1 1 (by simpa using h)).1
  have pa : IsPt (Projectivization.mk K (e 0) (e.ne_zero 0)) (e 0) := ⟨_, rfl⟩
  have pb : IsPt (Projectivization.mk K (e 1) (e.ne_zero 1)) (e 1) := ⟨_, rfl⟩
  have pc : IsPt (Projectivization.mk K (e 0 + e 1) h2) (e 0 + e 1) := ⟨_, rfl⟩
  refine ⟨_, _, _, pa.ne pb hi, pa.ne pc fun s t h => ?_, pb.ne pc fun s t h => ?_⟩
  · have := hi (s + t) t (by rw [← h]; module)
    exact ⟨by linear_combination this.1 - this.2, this.2⟩
  · have := hi t (s + t) (by rw [← h]; module)
    exact ⟨by linear_combination this.2 - this.1, this.1⟩

/-- Two suitable vectors of a projective line are a basis: there is a linear bijection that carries
them to two given independent vectors of another line. -/
theorem exists_equiv (hW : finrank K W = 2) (hW' : finrank K W' = 2) {a b : W} {a' b' : W'}
    (h : LinearIndependent K ![a, b]) (h' : LinearIndependent K ![a', b']) :
    ∃ T : W ≃ₗ[K] W', T a = a' ∧ T b = b' := by
  let e := basisOfLinearIndependentOfCardEqFinrank h (by simp [hW])
  let e' := basisOfLinearIndependentOfCardEqFinrank h' (by simp [hW'])
  refine ⟨e.equiv e' (Equiv.refl _), ?_, ?_⟩
  · simpa [e, e'] using e.equiv_apply 0 e' (Equiv.refl _)
  · simpa [e, e'] using e.equiv_apply 1 e' (Equiv.refl _)

/-- Step 4, part (d): a bijection of projective lines is a projective map exactly if it keeps the
cross ratios. -/
theorem projective_iff (hW : finrank K W = 2) (hW' : finrank K W' = 2) {f : ℙ K W → ℙ K W'}
    (hf : Function.Bijective f) :
    (∃ T : W ≃ₗ[K] W', f = pmap T) ↔
      ∀ A B C D : ℙ K W, A ≠ B → A ≠ C → B ≠ C → cr (f A) (f B) (f C) (f D) = cr A B C D := by
  have top : finrank K (⊤ : Submodule K W) = 2 := by rw [finrank_top, hW]
  have top' : finrank K (⊤ : Submodule K W') = 2 := by rw [finrank_top, hW']
  constructor
  · rintro ⟨T, rfl⟩ A B C D hAB hAC hBC
    exact cr_pmap T top le_top le_top le_top le_top hAB hAC hBC
  intro h
  obtain ⟨A, B, C, hAB, hAC, hBC⟩ := exists_three (K := K) hW
  have hAB' := hf.1.ne hAB
  obtain ⟨a, b, ha, hb, hc⟩ := exists_frame top le_top le_top le_top hAB hAC hBC
  obtain ⟨a', b', ha', hb', hc'⟩ :=
    exists_frame top' le_top le_top le_top hAB' (hf.1.ne hAC) (hf.1.ne hBC)
  obtain ⟨T, rfl, rfl⟩ := exists_equiv hW hW'
    (LinearIndependent.pair_iff.2 fun s t e => ha.indep hb hAB e)
    (LinearIndependent.pair_iff.2 fun s t e => ha'.indep hb' hAB' e)
  -- `ℙ(T)` agrees with `f` at the three points
  have eA : pmap T A = f A := (ha.pmap T).eq ha'
  have eB : pmap T B = f B := (hb.pmap T).eq hb'
  have eC : pmap T C = f C := (hc.pmap T).eq (by simpa using hc')
  refine ⟨T, funext fun D => ?_⟩
  -- the points `f D` and `ℙ(T) D` have the same cross ratio with the three points
  have h1 : HasCrossRatio (f A) (f B) (f C) (f D) (cr A B C D) := by
    rw [← h A B C D hAB hAC hBC]
    exact cr_spec top' le_top le_top le_top le_top hAB' (hf.1.ne hAC) (hf.1.ne hBC)
  have h2 : HasCrossRatio (f A) (f B) (f C) (pmap T D) (cr A B C D) := by
    rw [← eA, ← eB, ← eC]
    exact (cr_spec top le_top le_top le_top le_top hAB hAC hBC).pmap T
  exact h1.point_unique hAB' h2

end Converse

/-- Certifies `geo.infinity.cross-ratio-kept.proof`: parts (a) (with central projections between
hyperplanes, for points of a line of the first hyperplane), (b), (c) and (d). -/
theorem cross_ratio_kept {K : Type*} [Field K] :
    -- (a)
    (∀ {W W' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
      (T : W ≃ₗ[K] W') (L : Submodule K W), finrank K L = 2 → ∀ A B C D : ℙ K W,
      A.submodule ≤ L → B.submodule ≤ L → C.submodule ≤ L → D.submodule ≤ L →
      A ≠ B → A ≠ C → B ≠ C →
      cr (pmap T A) (pmap T B) (pmap T C) (pmap T D) = cr A B C D) ∧
    (∀ {W : Type*} [AddCommGroup W] [Module K W] (φ ψ : W →ₗ[K] K) (z : ℙ K W),
      ¬ z.submodule ≤ LinearMap.ker φ → ¬ z.submodule ≤ LinearMap.ker ψ →
      ∀ g : ℙ K (LinearMap.ker φ) → ℙ K (LinearMap.ker ψ),
      (∀ p, (incl _ (g p)).submodule ≤ z.submodule ⊔ (incl _ p).submodule) →
      ∀ L : Submodule K (LinearMap.ker φ), finrank K L = 2 → ∀ A B C D : ℙ K (LinearMap.ker φ),
      A.submodule ≤ L → B.submodule ≤ L → C.submodule ≤ L → D.submodule ≤ L →
      A ≠ B → A ≠ C → B ≠ C → cr (g A) (g B) (g C) (g D) = cr A B C D) ∧
    (∀ {V X : Type*} [AddCommGroup V] [Module K V] [AddTorsor V X] (O : X)
      (l : AffineSubspace K X), IsLine l →
      -- (b)
      (∀ I : ℙ K (K × V), IsInfinityOf I l → ∀ B C D : X, B ∈ l → C ∈ l → D ∈ l → B ≠ C →
        ∃ t : K, IsRatio (D -ᵥ B) (C -ᵥ B) t ∧
          cr I (hat O B) (hat O C) (hat O D) = (t : OnePoint K)) ∧
      -- (c)
      (∀ A B C D : X, A ∈ l → B ∈ l → C ∈ l → D ∈ l → A ≠ B → A ≠ C → B ≠ C → D ≠ A →
        ∃ s t : K, IsRatio (D -ᵥ B) (C -ᵥ B) s ∧ IsRatio (C -ᵥ A) (D -ᵥ A) t ∧
          cr (hat O A) (hat O B) (hat O C) (hat O D) = ((s * t : K) : OnePoint K))) ∧
    -- (d)
    (∀ {W W' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'],
      finrank K W = 2 → finrank K W' = 2 → ∀ f : ℙ K W → ℙ K W', Function.Bijective f →
      ((∃ T : W ≃ₗ[K] W', f = pmap T) ↔
        ∀ A B C D : ℙ K W, A ≠ B → A ≠ C → B ≠ C →
          cr (f A) (f B) (f C) (f D) = cr A B C D)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W W' _ _ _ _ T L hL A B C D hA hB hC hD
    exact cr_pmap T hL hA hB hC hD
  · intro W _ _ φ ψ z hφ hψ g hg L hL A B C D hA hB hC hD
    obtain ⟨T, rfl⟩ := central_projection hφ hψ g hg
    exact cr_pmap T hL hA hB hC hD
  · intro V X _ _ _ O l hl
    exact ⟨fun I hI B C D hB hC hD => cr_infinity O hl hI hB hC hD,
      fun A B C D hA hB hC hD => cr_affine O hl hA hB hC hD⟩
  · intro W W' _ _ _ _ hW hW' f hf
    exact projective_iff hW hW' hf

end Arche.Lessons.First.G1Infinity.CrossRatio
