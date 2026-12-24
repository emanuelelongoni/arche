import Arche.Lessons.VectorBundles.Cocycles
import Arche.Lessons.VectorBundles.MatrixPaths
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Bundles over the circle as an interval of vector spaces whose ends are glued by a matrix:
x.top.bundles.circle.solution, step 2, and the second half of step 1. -/

noncomputable section
open Set Topology Matrix unitInterval
namespace Arche.Lessons.VectorBundles.CircleGlue
open Shared Shared.VBundle Cocycles

universe v w
variable {K : Type*} [RCLike K] {k : ℕ}

/-- The map `e(t) = (cos 2πt, sin 2πt)` from `[0,1]` to the circle. -/
def e : C(I, Circle) := ⟨fun t => Circle.exp (2 * Real.pi * t), by fun_prop⟩

lemma e_ends : e 1 = e 0 := by simp [e]

/-- The map `e` identifies only the ends of the interval. -/
lemma e_eq {s t : I} (h : e s = e t) : s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (2 * Real.pi * s) =
    Circle.exp (2 * Real.pi * t) from h)
  have hp := Real.two_pi_pos
  have h1 : (s : ℝ) = t + m := by
    apply mul_left_cancel₀ hp.ne'; rw [hm]; ring
  have s0 := s.2.1; have s1 := s.2.2; have t0 := t.2.1; have t1 := t.2.2
  have m1 : (m : ℝ) ≤ 1 := by linarith
  have m2 : (-1 : ℝ) ≤ m := by linarith
  have m1' : m ≤ 1 := by exact_mod_cast m1
  have m2' : -1 ≤ m := by exact_mod_cast m2
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by omega
  · left; ext; simpa using h1
  · right; right
    norm_num at h1
    exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith), Subtype.ext (show (t : ℝ) = 0 by linarith)⟩
  · right; left
    norm_num at h1
    exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith), Subtype.ext (show (t : ℝ) = 1 by linarith)⟩

lemma e_surj (x : Circle) : ∃ t, e t = x := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
  have hp := Real.two_pi_pos
  refine ⟨⟨Int.fract (θ / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  refine Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
  simp only [Int.fract]
  push_cast
  field_simp
  ring

attribute [irreducible] e

/-- The identification of the fibres at two names of one point. -/
lemma exists_cast (E : VBundle.{0, v} K Circle) {x y : Circle} (h : x = y) :
    ∃ c : E.Fib x ≃ₗ[K] E.Fib y, ∀ u, (⟨y, c u⟩ : E.Total) = ⟨x, u⟩ := by
  subst h; exact ⟨LinearEquiv.refl K _, fun _ => rfl⟩

/-- A map `ψ : [0,1] × K^k → E` that is linear and bijective from `{t} × K^k` to the fibre at `e(t)`,
and a matrix `g` with `ψ(1, v) = ψ(0, g v)`. -/
structure Glue (E : VBundle.{0, v} K Circle) (k : ℕ) where
  L : ∀ t : I, (Fin k → K) ≃ₗ[K] E.Fib (e t)
  cont : Continuous fun q : I × (Fin k → K) => (⟨e q.1, L q.1 q.2⟩ : E.Total)
  g : Matrix (Fin k) (Fin k) K
  det : g.det ≠ 0
  ends : ∀ v, (⟨e 1, L 1 v⟩ : E.Total) = ⟨e 0, L 0 (g *ᵥ v)⟩

/-- Step 1, second half: a trivialisation of `e^*E` gives `ψ` and `g`. -/
theorem glue_of_iso {E : VBundle.{0, v} K Circle} (f : Iso (trivial K I k) (E.pull e)) :
    Nonempty (Glue E k) := by
  obtain ⟨c, hc⟩ := exists_cast E e_ends
  let m : (Fin k → K) ≃ₗ[K] (Fin k → K) := (f.lin 1).trans (c.trans (f.lin 0).symm)
  refine ⟨⟨f.lin, ?_, LinearMap.toMatrix' m.toLinearMap, ?_, fun v => ?_⟩⟩
  · exact (continuous_pull_total E e).comp (f.cont.comp
      (trivial_continuous_iff.2 ⟨continuous_fst, continuous_snd⟩ :
        Continuous fun q : I × (Fin k → K) => (⟨q.1, q.2⟩ : (trivial K I k).Total)))
  · rw [LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' m).ne_zero
  · have : LinearMap.toMatrix' m.toLinearMap *ᵥ v = m v :=
      LinearMap.toMatrix'_mulVec _ _
    rw [this, ← hc]
    exact congrArg (Pt.mk (e 0)) ((f.lin 0).apply_symm_apply _).symm

/-- By top.bundles.cocycles (a) the map `ψ` is an isomorphism from the trivial bundle to `e^*E`. -/
theorem Glue.iso {E : VBundle.{0, v} K Circle} (G : Glue E k) :
    ∃ f : Iso (trivial K I k) (E.pull e), ∀ t v, f.lin t v = G.L t v := by
  have h := trivial_continuous_iff.1 (continuous_id (X := (trivial K I k).Total))
  exact iso_of_bijective (E := trivial K I k) (F := E.pull e)
    ⟨fun t => (G.L t).toLinearMap, pull_continuous_iff.2 ⟨h.1, G.cont.comp (h.1.prodMk h.2)⟩⟩
    fun t => (G.L t).bijective

/-- On the image of an interval on which `e` is injective, a point of the circle has a parameter that
depends continuously on it. -/
lemma exists_param (J : Set I) (hJ : IsClosed J) (inj : InjOn e J) :
    IsClosed (e '' J) ∧ ∃ p : e '' J → I, Continuous p ∧ ∀ x, e (p x) = x := by
  refine ⟨(hJ.isCompact.image e.continuous).isClosed, ?_⟩
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ.isCompact
  let q : J ≃ e '' J := Equiv.Set.imageOfInjOn e J inj
  have hq : Continuous q := (e.continuous.comp continuous_subtypeVal).subtype_mk _
  let h := hq.homeoOfEquivCompactToT2
  exact ⟨fun x => (h.symm x).1, continuous_subtypeVal.comp h.symm.continuous,
    fun x => congrArg Subtype.val (h.apply_symm_apply x)⟩

variable {E : VBundle.{0, v} K Circle} {F : VBundle.{0, w} K Circle}

/-- A map out of `E` is continuous over such an image if it is so in the coordinates of `ψ`. -/
lemma continuousOn_of_glue (G : Glue E k) {Z : Type*} [TopologicalSpace Z] {f : E.Total → Z}
    (hf : Continuous fun q : I × (Fin k → K) => f ⟨e q.1, G.L q.1 q.2⟩)
    (J : Set I) (hJ : IsClosed J) (inj : InjOn e J) :
    ContinuousOn f (Pt.base ⁻¹' (e '' J)) := by
  obtain ⟨-, p, cp, hp⟩ := exists_param J hJ inj
  obtain ⟨φ, hφ⟩ := G.iso
  rw [continuousOn_iff_continuous_domRestrict]
  choose c hc using fun y : Pt.base ⁻¹' (e '' J) => exists_cast E (hp ⟨y.1.base, y.2⟩).symm
  -- the points of `E` over the image, as points of `e^*E`
  let P : Pt.base ⁻¹' (e '' J) → (E.pull e).Total := fun y => ⟨p ⟨y.1.base, y.2⟩, c y y.1.vec⟩
  have cb : Continuous fun y : Pt.base ⁻¹' (e '' J) => p ⟨y.1.base, y.2⟩ :=
    cp.comp ((E.cont_base.comp continuous_subtypeVal).subtype_mk _)
  have cP : Continuous P := pull_continuous_iff.2
    ⟨cb, continuous_subtypeVal.congr fun y => (hc y y.1.vec).symm⟩
  have cv := (trivial_continuous_iff.1 (φ.cont_symm.comp cP)).2
  refine (hf.comp (cb.prodMk cv)).congr fun y => congrArg f ?_
  refine Eq.trans ?_ (hc y y.1.vec)
  exact congrArg (Pt.mk _) ((hφ _ _).symm.trans ((φ.lin _).apply_symm_apply _))

/-- The two halves of the interval. -/
def half (i : Bool) : Set I := if i then {t | (t : ℝ) ≤ 1 / 2} else {t | 1 / 2 ≤ (t : ℝ)}

lemma half_closed (i : Bool) : IsClosed (half i) := by
  cases i
  · exact isClosed_le continuous_const continuous_subtypeVal
  · exact isClosed_le continuous_subtypeVal continuous_const

lemma half_inj (i : Bool) : InjOn e (half i) := by
  intro s hs t ht h
  rcases e_eq h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  all_goals cases i <;> revert hs ht <;> norm_num [half]

/-- A map out of `E` is continuous if it is so in the coordinates of `ψ`: the circle is the union of
two closed halves. -/
lemma continuous_of_glue (G : Glue E k) {Z : Type*} [TopologicalSpace Z] {f : E.Total → Z}
    (hf : Continuous fun q : I × (Fin k → K) => f ⟨e q.1, G.L q.1 q.2⟩) : Continuous f := by
  have h := fun i => continuousOn_of_glue G hf (half i) (half_closed i) (half_inj i)
  have c := fun i => (exists_param (half i) (half_closed i) (half_inj i)).1.preimage E.cont_base
  have u := (h true).union_of_isClosed (h false) (c true) (c false)
  rw [← continuousOn_univ]
  refine u.mono fun y _ => ?_
  obtain ⟨t, ht⟩ := e_surj y.base
  rcases le_total (t : ℝ) (1 / 2) with h | h
  · exact Or.inl ⟨t, h, ht⟩
  · exact Or.inr ⟨t, h, ht⟩

lemma mk_inj {x : Circle} {u v : F.Fib x} (h : (⟨x, u⟩ : F.Total) = ⟨x, v⟩) : u = v := by
  injection h

/-- x.top.bundles.circle.solution, step 2. Bundles with the matrices `g` and `h` are isomorphic if and
only if `h b(1) = b(0) g` for a continuous family `b` of invertible matrices. -/
theorem isom_iff (G : Glue E k) (H : Glue F k) : Isom E F ↔
    ∃ b : I → Matrix (Fin k) (Fin k) K, Continuous b ∧ (∀ t, (b t).det ≠ 0) ∧
      H.g * b 1 = b 0 * G.g := by
  constructor
  · rintro ⟨χ⟩
    obtain ⟨φ, hφ⟩ := G.iso
    obtain ⟨φ', hφ'⟩ := H.iso
    -- `χ(ψ(t, v)) = ψ'(t, b(t) v)`
    let f : Iso (trivial K I k) (trivial K I k) := (φ.trans (χ.pull e)).trans φ'.symm
    let b : I → Matrix (Fin k) (Fin k) K := fun t =>
      matrixOf f.toHom (trivialFrame K I k) (trivialFrame K I k) ⟨t, mem_univ t⟩
    have cb : Continuous b := (continuous_matrixOf _ _ _).comp (continuous_id.subtype_mk _)
    have hb : ∀ t v, χ.lin (e t) (G.L t v) = H.L t (b t *ᵥ v) := fun t v => by
      have := matrixOf_spec f.toHom (trivialFrame K I k) (trivialFrame K I k) ⟨t, mem_univ t⟩ v
      have h2 : (φ'.lin t).symm (χ.lin (e t) (φ.lin t v)) = b t *ᵥ v := this
      refine ((congrArg (χ.lin (e t)) (hφ t v)).symm.trans ?_).trans (hφ' t _)
      rw [← h2]
      exact ((φ'.lin t).apply_symm_apply _).symm
    refine ⟨b, cb, fun t => ?_, ?_⟩
    · have := isUnit_matrixOf f.toHom (trivialFrame K I k) (trivialFrame K I k) ⟨t, mem_univ t⟩
        (f.lin t).bijective
      exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
    · -- `χ(ψ(1, v))` in two ways
      apply Matrix.mulVec_injective
      refine funext fun v => (H.L 0).injective (mk_inj ?_)
      simp only [← Matrix.mulVec_mulVec]
      calc (⟨e 0, H.L 0 (H.g *ᵥ (b 1 *ᵥ v))⟩ : F.Total) = ⟨e 1, H.L 1 (b 1 *ᵥ v)⟩ := (H.ends _).symm
        _ = χ.toHom.map ⟨e 1, G.L 1 v⟩ := congrArg (Pt.mk (e 1)) (hb 1 v).symm
        _ = χ.toHom.map ⟨e 0, G.L 0 (G.g *ᵥ v)⟩ := by rw [G.ends]
        _ = _ := congrArg (Pt.mk (e 0)) (hb 0 _)
  · rintro ⟨b, cb, db, hb⟩
    choose τ hτ using e_surj
    choose c hc using fun x => exists_cast E (hτ x)
    choose c' hc' using fun x => exists_cast F (hτ x)
    let B : ∀ t, (Fin k → K) ≃ₗ[K] (Fin k → K) := fun t =>
      Matrix.toLinearEquiv' (b t) ((Matrix.isUnit_iff_isUnit_det _).2 (db t).isUnit).invertible
    have hB : ∀ t v, B t v = b t *ᵥ v := fun t v => rfl
    let χ : ∀ x, E.Fib x ≃ₗ[K] F.Fib x := fun x =>
      (c x).symm.trans ((G.L (τ x)).symm.trans ((B (τ x)).trans ((H.L (τ x)).trans (c' x))))
    let m : E.Total → F.Total := fun y => ⟨y.base, χ y.base y.vec⟩
    have h0 : ∀ x v, m ⟨e (τ x), G.L (τ x) v⟩ = ⟨e (τ x), H.L (τ x) (b (τ x) *ᵥ v)⟩ := fun x v => by
      rw [← hc, ← hc']
      simp [m, χ, hB]
    -- the map is well defined at the ends
    have h1 : ∀ t v, m ⟨e t, G.L t v⟩ = ⟨e t, H.L t (b t *ᵥ v)⟩ := fun t v => by
      have ht := h0 (e t)
      rcases e_eq (hτ (e t)) with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h] at ht; exact ht v
      · rw [h] at ht; subst h'
        rw [G.ends, ht, H.ends, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hb]
      · rw [h] at ht; subst h'
        have inv : G.g *ᵥ (G.g⁻¹ *ᵥ v) = v := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ G.det.isUnit, Matrix.one_mulVec]
        rw [← inv, ← G.ends, ht, H.ends, Matrix.mulVec_mulVec, hb, ← Matrix.mulVec_mulVec]
    have cm : Continuous m := by
      refine continuous_of_glue G ?_
      simp only [h1]
      exact H.cont.comp (continuous_fst.prodMk
        ((cb.comp continuous_fst).matrix_mulVec continuous_snd))
    exact isom_of_bijective ⟨fun x => (χ x).toLinearMap, cm⟩ fun x => (χ x).bijective

end Arche.Lessons.VectorBundles.CircleGlue
