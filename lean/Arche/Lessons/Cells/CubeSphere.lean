import Arche.Lessons.Cells.Complex
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Homotopy.HomotopyGroup

/-! Homotopy groups by cubes and by spheres (`top.fibrations.groups`, `top.cells.whitehead.proof`): the
cube, the ball and the cylinder over a ball are homeomorphic with their borders, and `I^n/∂I^n` is a sphere.
The sphere of dimension `m` is `S (m+1)`, the border of the ball `D (m+1)`. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.CubeSphere
open Set Metric Topology ContinuousMap
open Arche.Lessons.Cells.Complex
open scoped unitInterval Topology.Homotopy

/-- A compact convex set with inner points in a space of dimension `m` is a ball of dimension `m`. -/
theorem ball_model {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}
    (hF : Module.finrank ℝ F = m) (K : Set F) (hc : Convex ℝ K) (hK : IsCompact K)
    (hi : (interior K).Nonempty) : ∃ θ : K ≃ₜ D m, ∀ x, ‖(θ x).1‖ = 1 ↔ x.1 ∉ interior K := by
  let L : F ≃L[ℝ] E m := ContinuousLinearEquiv.ofFinrankEq (by simp [hF])
  have hint : interior (L '' K) = L '' interior K := (L.toHomeomorph.image_interior K).symm
  have cK : IsCompact (L '' K) := hK.image L.continuous
  obtain ⟨h, h1, h2, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (hc.linear_image L.toLinearEquiv.toLinearMap) (s := L '' K) (by rw [hint]; exact hi.image _)
    cK.isBounded
  rw [cK.isClosed.closure_eq] at h2
  let g : F ≃ₜ E m := L.toHomeomorph.trans h
  have hg : g '' K = closedBall 0 1 := by rw [← h2, ← image_comp]; rfl
  have hg' : g '' interior K = ball 0 1 := by rw [← h1, hint, ← image_comp]; rfl
  refine ⟨(g.image K).trans (Homeomorph.setCongr hg), fun x => ?_⟩
  change ‖g x.1‖ = 1 ↔ _
  have : g x.1 ∈ ball (0 : E m) 1 ↔ x.1 ∈ interior K := by
    rw [← hg', g.injective.mem_set_image]
  have le : ‖g x.1‖ ≤ 1 := by
    have : g x.1 ∈ closedBall (0 : E m) 1 := hg ▸ mem_image_of_mem _ x.2
    simpa using this
  rw [← this, mem_ball_zero_iff, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm le h⟩

/-- The cube is a ball. -/
theorem cube_ball (m : ℕ) : ∃ θ : (I^(Fin m)) ≃ₜ D m, ∀ y, ‖(θ y).1‖ = 1 ↔ y ∈ Cube.boundary (Fin m) := by
  let K : Set (Fin m → ℝ) := univ.pi fun _ => Icc 0 1
  have hi : interior K = univ.pi fun _ => Ioo 0 1 := by
    simp only [K, interior_pi_set finite_univ, interior_Icc]
  obtain ⟨θ, h⟩ := ball_model (m := m) (by simp) K (convex_pi fun _ _ => convex_Icc 0 1)
    (isCompact_univ_pi fun _ => isCompact_Icc) (by
      rw [hi]; exact ⟨fun _ => 1 / 2, fun _ _ => by norm_num⟩)
  let k : (I^(Fin m)) ≃ₜ K :=
    { toFun := fun y => ⟨fun i => (y i).1, fun i _ => (y i).2⟩
      invFun := fun x i => ⟨x.1 i, x.2 i (mem_univ _)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtypeVal).subtype_mk _ }
  refine ⟨k.trans θ, fun y => (h (k y)).trans ?_⟩
  rw [hi]
  change ¬ (∀ i ∈ univ, (y i).1 ∈ Ioo (0:ℝ) 1) ↔ ∃ i, y i = 0 ∨ y i = 1
  push Not
  simp only [mem_univ, true_and]
  refine exists_congr fun i => ?_
  rw [mem_Ioo, not_and_or, not_lt, not_lt]
  constructor
  · rintro (h | h)
    · exact .inl (Subtype.ext (le_antisymm h (y i).2.1))
    · exact .inr (Subtype.ext (le_antisymm (y i).2.2 h))
  · rintro (h | h) <;> simp [h]

/-- The cylinder over a ball is a ball. -/
theorem cylinder_ball (n : ℕ) : ∃ θ : (D n × I) ≃ₜ D (n + 1),
    ∀ p, ‖(θ p).1‖ = 1 ↔ (‖p.1.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1) := by
  let K : Set (E n × ℝ) := closedBall 0 1 ×ˢ Icc 0 1
  have hi : interior K = ball 0 1 ×ˢ Ioo 0 1 := by
    rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
  obtain ⟨θ, h⟩ := ball_model (m := n + 1) (by simp) K
    ((convex_closedBall _ _).prod (convex_Icc 0 1)) ((isCompact_closedBall _ _).prod isCompact_Icc)
    (by rw [hi]; exact ⟨(0, 1 / 2), by simp, by norm_num⟩)
  let k : (D n × I) ≃ₜ K :=
    { toFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      invFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨k.trans θ, fun p => (h (k p)).trans ?_⟩
  rw [hi]
  change ¬ (p.1.1 ∈ ball 0 1 ∧ p.2.1 ∈ Ioo (0:ℝ) 1) ↔ _
  have l1 := D_le p.1
  have l2 := p.2.2.1
  have l3 := p.2.2.2
  rw [mem_ball_zero_iff, mem_Ioo, not_and_or, not_and_or, not_lt, not_lt, not_lt]
  refine or_congr ⟨fun h => le_antisymm l1 h, fun h => h.ge⟩ (or_congr ?_ ?_)
  · exact ⟨fun h => Subtype.ext (le_antisymm h l2), fun h => by simp [h]⟩
  · exact ⟨fun h => Subtype.ext (le_antisymm l3 h), fun h => by simp [h]⟩

/-- The point of the sphere over `x` in the direction of the last coordinate. -/
noncomputable def lift {m : ℕ} (x : E m) (h : ℝ) : E (m + 1) := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) x h)

lemma lift_norm {m : ℕ} (x : E m) (h : ℝ) : ‖lift x h‖ ^ 2 = ‖x‖ ^ 2 + h ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [lift]

lemma lift_continuous {m : ℕ} : Continuous fun p : E m × ℝ => lift p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa using continuous_snd
  · simp only [Fin.snoc_castSucc]; fun_prop

lemma lift_inj {m : ℕ} {x y : E m} {h k : ℝ} (e : lift x h = lift y k) : x = y ∧ h = k := by
  have e' : (Fin.snoc (α := fun _ => ℝ) x h : Fin (m + 1) → ℝ) = Fin.snoc (α := fun _ => ℝ) y k :=
    congrArg (fun v : E (m + 1) => (v : Fin (m + 1) → ℝ)) e
  obtain ⟨a, b⟩ := Fin.snoc_injective2 e'
  exact ⟨PiLp.ext fun i => congrFun a i, b⟩

/-- The first `m` coordinates. -/
noncomputable def low {m : ℕ} (v : E (m + 1)) : E m := WithLp.toLp 2 fun i => v i.castSucc
lemma lift_low {m : ℕ} (v : E (m + 1)) : lift (low v) (v (Fin.last m)) = v := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [lift, low]

/-- `D^m/S^(m-1)` is a sphere: the border goes to a given point `s`. -/
theorem collapse_ball {m : ℕ} (hm : m ≠ 0) (s : S (m + 1)) : ∃ q : C(D m, S (m + 1)),
    Function.Surjective q ∧ (∀ y, ‖y.1‖ = 1 → q y = s) ∧
      ∀ y y', q y = q y' → y = y' ∨ ‖y.1‖ = 1 ∧ ‖y'.1‖ = 1 := by
  -- first with the north pole `N`
  let N : E (m + 1) := lift 0 1
  have hN : ‖N‖ = 1 := by
    have := lift_norm (0 : E m) 1
    rw [norm_zero] at this
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [this]; norm_num)
  let R := (Submodule.span ℝ {N - s.1.1})ᗮ.reflection
  have hR : R N = s.1.1 := Submodule.reflection_sub (hN.trans s.2.symm)
  let g : D m → E (m + 1) := fun y => lift ((2 * √(1 - ‖y.1‖ ^ 2)) • y.1) (2 * ‖y.1‖ ^ 2 - 1)
  have r0 : ∀ y : D m, 0 ≤ 1 - ‖y.1‖ ^ 2 := fun y => by nlinarith [D_le y, norm_nonneg y.1]
  have hg : ∀ y, ‖g y‖ = 1 := fun y => by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [lift_norm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (r0 y)]; ring
  have cg : Continuous g := lift_continuous.comp (f := fun y : D m =>
    ((2 * √(1 - ‖y.1‖ ^ 2)) • y.1, 2 * ‖y.1‖ ^ 2 - 1)) (by fun_prop)
  have hRg : ∀ y, ‖R (g y)‖ = 1 := fun y => (R.norm_map _).trans (hg y)
  refine ⟨⟨fun y => ⟨⟨R (g y), mem_closedBall_zero_iff.mpr (hRg y).le⟩, hRg y⟩, by fun_prop⟩, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨w, hw⟩ : ∃ w, R w = v.1.1 := R.surjective _
    have hw1 : ‖w‖ = 1 := by rw [← R.norm_map, hw]; exact v.2
    suffices h : ∃ y, g y = w by
      obtain ⟨y, hy⟩ := h
      refine ⟨y, Subtype.ext (Subtype.ext ?_)⟩
      change R (g y) = _
      rw [hy, hw]
    set h := w (Fin.last m) with hh
    have hs : ‖low w‖ ^ 2 + h ^ 2 = 1 := by rw [← lift_norm, lift_low, hw1, one_pow]
    have h1 : h ≤ 1 := by nlinarith [sq_nonneg ‖low w‖]
    have h2 : -1 ≤ h := by nlinarith [sq_nonneg ‖low w‖]
    rcases h1.eq_or_lt with h1 | h1
    · -- the pole
      have l0 : low w = 0 := by
        rw [h1] at hs
        have : ‖low w‖ ^ 2 = 0 := by linarith
        simpa using this
      let e : D m := ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hm⟩ 1, by simp⟩
      have he : ‖e.1‖ = 1 := by simp [e]
      refine ⟨e, ?_⟩
      rw [← lift_low w, l0, ← hh, h1]
      simp only [g, he]; norm_num
    · have rp : 0 < (1 - h) / 2 := by linarith
      have key : ‖(2 * √((1 - h) / 2))⁻¹ • low w‖ ^ 2 = (1 + h) / 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, mul_pow, Real.sq_sqrt rp.le,
          show ‖low w‖ ^ 2 = (1 - h) * (1 + h) by linarith]
        have : 1 - h ≠ 0 := by linarith
        field_simp
      refine ⟨⟨(2 * √((1 - h) / 2))⁻¹ • low w, mem_closedBall_zero_iff.mpr ?_⟩, ?_⟩
      · exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [key]; linarith)
      · simp only [g]
        rw [key, show 1 - (1 + h) / 2 = (1 - h) / 2 by ring, smul_smul,
          mul_inv_cancel₀ (by positivity), one_smul, show 2 * ((1 + h) / 2) - 1 = h by ring, hh, lift_low]
  · intro y hy
    refine Subtype.ext (Subtype.ext ?_)
    change R (g y) = _
    rw [← hR]
    simp only [g, hy, N]; norm_num
  · intro y y' h
    have h' : g y = g y' := R.injective (congrArg (fun v : S (m + 1) => v.1.1) h)
    obtain ⟨a, b⟩ := lift_inj h'
    have n : ‖y.1‖ ^ 2 = ‖y'.1‖ ^ 2 := by linarith
    have n' : ‖y.1‖ = ‖y'.1‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp n
    rcases (D_le y).lt_or_eq with hy | hy
    · left
      rw [n] at a
      have : 0 < 1 - ‖y'.1‖ ^ 2 := by rw [← n]; nlinarith [norm_nonneg y.1]
      exact Subtype.ext (smul_right_injective _ (by positivity : 2 * √(1 - ‖y'.1‖ ^ 2) ≠ 0) a)
    · exact .inr ⟨hy, n' ▸ hy⟩

/-- `I^m/∂I^m` is a sphere. -/
theorem collapse {m : ℕ} (hm : m ≠ 0) (s : S (m + 1)) : ∃ q : C(I^(Fin m), S (m + 1)),
    IsQuotientMap q ∧ (∀ y ∈ Cube.boundary (Fin m), q y = s) ∧
      ∀ y y', q y = q y' → y = y' ∨ y ∈ Cube.boundary (Fin m) ∧ y' ∈ Cube.boundary (Fin m) := by
  obtain ⟨θ, h⟩ := cube_ball m
  obtain ⟨q, q1, q2, q3⟩ := collapse_ball hm s
  have sur : Function.Surjective (q ∘ θ) := q1.comp θ.surjective
  have cont : Continuous (q ∘ θ) := by fun_prop
  refine ⟨⟨q ∘ θ, cont⟩, cont.isClosedMap.isQuotientMap cont sur,
    fun y hy => q2 _ ((h y).mpr hy), fun y y' e => ?_⟩
  rw [← h, ← h]
  exact (q3 _ _ e).imp_left fun e => θ.injective e

/-- Maps and homotopies that are constant on `∂I^m` live on the sphere. -/
theorem descend {P X A B : Type*} [TopologicalSpace P] [LocallyCompactSpace P] [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B] {q : C(A, B)} (hq : IsQuotientMap q) (H : C(P × A, X))
    (h : ∀ t y y', q y = q y' → H (t, y) = H (t, y')) : ∃ K : C(P × B, X), ∀ t y, K (t, q y) = H (t, y) := by
  choose r hr using hq.surjective
  have key : ∀ t y, H (t, r (q y)) = H (t, y) := fun t y => h t _ _ (hr _)
  refine ⟨⟨fun p => H (p.1, r p.2), hq.continuous_lift_prod_right ?_⟩, key⟩
  exact H.continuous.congr fun p => (key p.1 p.2).symm

section weak
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map `f_* : π_n(X, x) → π_n(Y, f x)`, `[p] ↦ [f ∘ p]`, of `top.fibrations.groups`. -/
def induced (f : C(X, Y)) (n : ℕ) (x : X) : (π_ n X x) → π_ n Y (f x) :=
  Quotient.map (fun p => ⟨f.comp p.1, fun y hy => congrArg f (p.2 y hy)⟩)
    fun _ _ h => h.comp_continuousMap f

/-- The map between the sets of path components. -/
def onComponents (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map f fun _ _ h => h.map f.continuous

/-- `top.cells.whitehead`: a weak equivalence. -/
structure WeakEquiv (f : C(X, Y)) : Prop where
  components : Function.Bijective (onComponents f)
  groups : ∀ n, 1 ≤ n → ∀ x, Function.Bijective (induced f n x)

/-- `f_*` is a homomorphism, so that a bijection is an isomorphism. -/
lemma induced_mul (f : C(X, Y)) (n : ℕ) (x : X) (a b : π_ (n + 1) X x) :
    induced f (n + 1) x (a * b) = induced f (n + 1) x a * induced f (n + 1) x b := by
  induction a using Quotient.ind with | _ p => ?_
  induction b using Quotient.ind with | _ q => ?_
  have h1 := HomotopyGroup.mul_spec (i := (0 : Fin (n + 1))) (p := p) (q := q)
  have h2 := HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))
    (p := (⟨f.comp p.1, fun y hy => congrArg f (p.2 y hy)⟩ : Ω^ (Fin (n + 1)) Y (f x)))
    (q := ⟨f.comp q.1, fun y hy => congrArg f (q.2 y hy)⟩)
  refine (congrArg _ h1).trans (Eq.trans ?_ h2.symm)
  refine congrArg _ (GenLoop.ext _ _ fun y => ?_)
  change f (GenLoop.transAt 0 q p y) = GenLoop.transAt 0 _ _ y
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

variable {f : C(X, Y)} (hf : WeakEquiv f)
include hf

lemma WeakEquiv.joined {x x' : X} (h : Joined (f x) (f x')) : Joined x x' :=
  Quotient.exact (hf.components.1 (Quotient.sound h : (⟦f x⟧ : ZerothHomotopy Y) = ⟦f x'⟧))

lemma WeakEquiv.near (y : Y) : ∃ x, Joined (f x) y := by
  obtain ⟨a, ha⟩ := hf.components.2 ⟦y⟧
  induction a using Quotient.ind with | _ x => exact ⟨x, Quotient.exact ha⟩

/-- Injectivity on `π_m` for spheres. -/
theorem WeakEquiv.sphere_inj {m : ℕ} (hm : m ≠ 0) (s : S (m + 1)) (u : C(S (m + 1), X))
    (h : (f.comp u).HomotopicRel (.const _ (f (u s))) {s}) :
    u.HomotopicRel (.const _ (u s)) {s} := by
  obtain ⟨q, hq, q1, q2⟩ := collapse hm s
  let p : Ω^ (Fin m) X (u s) := ⟨u.comp q, fun y hy => congrArg u (q1 y hy)⟩
  have e : induced f m (u s) ⟦p⟧ = induced f m (u s) ⟦GenLoop.const⟧ := by
    refine Quotient.sound ?_
    obtain ⟨H⟩ := h
    exact ⟨⟨⟨⟨fun r => H (r.1, q r.2), by fun_prop⟩, fun y => H.map_zero_left _,
      fun y => H.map_one_left _⟩, fun t y hy => H.prop' t (q y) (q1 y hy)⟩⟩
  obtain ⟨G⟩ := Quotient.exact ((hf.groups m (Nat.one_le_iff_ne_zero.mpr hm) _).1 e)
  have G1 : ∀ t, ∀ y ∈ Cube.boundary (Fin m), G (t, y) = u s := fun t y hy =>
    (G.prop' t y hy).trans (congrArg u (q1 y hy))
  obtain ⟨K, hK⟩ := descend hq G.toContinuousMap fun t y y' e => by
    rcases q2 y y' e with rfl | ⟨h1, h2⟩
    · rfl
    · exact (G1 t y h1).trans (G1 t y' h2).symm
  refine ⟨⟨⟨K, fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩⟩
  · obtain ⟨y, rfl⟩ := hq.surjective z
    exact (hK 0 y).trans (G.map_zero_left y)
  · obtain ⟨y, rfl⟩ := hq.surjective z
    exact (hK 1 y).trans (G.map_one_left y)
  · obtain rfl : z = s := hz
    obtain ⟨y, hy⟩ : ∃ y, y ∈ Cube.boundary (Fin m) :=
      ⟨fun _ => 0, ⟨0, Nat.pos_of_ne_zero hm⟩, .inl rfl⟩
    have := (hK t y).trans (G1 t y hy)
    rwa [q1 y hy] at this

/-- Surjectivity on `π_m` for spheres. -/
theorem WeakEquiv.sphere_surj {m : ℕ} (hm : m ≠ 0) (s : S (m + 1)) (x : X) (θ : C(S (m + 1), Y))
    (h : θ s = f x) : ∃ c : C(S (m + 1), X), c s = x ∧ (f.comp c).HomotopicRel θ {s} := by
  obtain ⟨q, hq, q1, q2⟩ := collapse hm s
  obtain ⟨y₀, hy₀⟩ : ∃ y, y ∈ Cube.boundary (Fin m) :=
    ⟨fun _ => 0, ⟨0, Nat.pos_of_ne_zero hm⟩, .inl rfl⟩
  let p : Ω^ (Fin m) Y (f x) := ⟨θ.comp q, fun y hy => (congrArg θ (q1 y hy)).trans h⟩
  obtain ⟨a, ha⟩ := (hf.groups m (Nat.one_le_iff_ne_zero.mpr hm) x).2 ⟦p⟧
  induction a using Quotient.ind with | _ g => ?_
  obtain ⟨G⟩ := Quotient.exact ha
  have G1 : ∀ t, ∀ y ∈ Cube.boundary (Fin m), G (t, y) = f x := fun t y hy =>
    (G.prop' t y hy).trans (congrArg f (g.2 y hy))
  obtain ⟨c, hc⟩ := descend (P := Unit) hq (g.1.comp ⟨Prod.snd, continuous_snd⟩) fun _ y y' e => by
    rcases q2 y y' e with rfl | ⟨h1, h2⟩
    · rfl
    · exact (g.2 y h1).trans (g.2 y' h2).symm
  obtain ⟨K, hK⟩ := descend hq G.toContinuousMap fun t y y' e => by
    rcases q2 y y' e with rfl | ⟨h1, h2⟩
    · rfl
    · exact (G1 t y h1).trans (G1 t y' h2).symm
  have cs : c ((), s) = x := by
    have := (hc () y₀).trans (g.2 y₀ hy₀)
    rwa [q1 y₀ hy₀] at this
  refine ⟨⟨fun z => c ((), z), by fun_prop⟩, cs, ⟨⟨⟨K, fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩⟩⟩
  · obtain ⟨y, rfl⟩ := hq.surjective z
    exact ((hK 0 y).trans (G.map_zero_left y)).trans (congrArg f (hc () y).symm)
  · obtain ⟨y, rfl⟩ := hq.surjective z
    exact (hK 1 y).trans (G.map_one_left y)
  · obtain rfl : z = s := hz
    have := (hK t y₀).trans (G1 t y₀ hy₀)
    rw [q1 y₀ hy₀] at this
    exact this.trans (congrArg f cs.symm)
end weak
end Arche.Lessons.Cells.CubeSphere
