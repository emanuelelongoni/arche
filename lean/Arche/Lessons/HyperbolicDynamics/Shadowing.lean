import Mathlib.Topology.Instances.AddCircle.Defs
import Arche.Lessons.HyperbolicDynamics.Splitting

/-! # The shadowing theorem -/

namespace Arche.Lessons.HyperbolicDynamics.Shadowing

open Filter Topology BoundedContinuousFunction

/-! ## Step 1: the corrections -/

/-- Part (a). The norm of `E` is adapted to `A` with the factor `lam`. -/
theorem shadowing_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : E ≃L[ℝ] E} {lam ε δ : ℝ} (h : Adapted A lam) (hε : 0 ≤ ε) (hlt : lam + ε < 1)
    (φ : E → E) (hφ : ∀ x y, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) (x : ℤ → E)
    (hx : ∀ k, ‖x (k + 1) - (A (x k) + φ (x k))‖ ≤ δ) :
    ∃ y : ℤ → E, ((∀ k, y (k + 1) = A (y k) + φ (y k)) ∧ ∃ C, ∀ k, ‖y k - x k‖ ≤ C) ∧
      (∀ y' : ℤ → E, (∀ k, y' (k + 1) = A (y' k) + φ (y' k)) → (∃ C, ∀ k, ‖y' k - x k‖ ≤ C) →
        y' = y) ∧
      ∀ k, ‖y k - x k‖ ≤ δ / (1 - lam - ε) := by
  let w (k : ℤ) (v : E) : E := φ (x k + v) - φ (x k) + (A (x k) + φ (x k) - x (k + 1))
  have hφc : Continuous φ := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨ε, hε⟩) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]; exact hφ x y
  have hw (k : ℤ) (v v' : E) : ‖w k v - w k v'‖ ≤ ε * ‖v - v'‖ := by
    simpa [w] using hφ (x k + v) (x k + v')
  have h0 (k : ℤ) : ‖w k 0‖ ≤ δ := by
    simp only [w, add_zero, sub_self, zero_add]; rw [norm_sub_rev]; exact hx k
  have hc : Continuous (Function.uncurry w) :=
    continuous_prod_of_discrete_left.2 fun k => by simp only [w]; fun_prop
  -- `y = x + v` is an orbit exactly if `v` solves the equation of the corrections
  have hiff (y : ℤ → E) (hy : ∀ k, y (k + 1) = A (y k) + φ (y k)) (k : ℤ) :
      y (k + 1) - x (k + 1) = A (y k - x k) + w k (y k - x k) := by
    simp only [w, hy k, map_sub, add_sub_cancel]; abel
  let σ : ℤ ≃ₜ ℤ := Homeomorph.addRight 1
  obtain ⟨v, hv⟩ := h.solve σ hε hlt w hc hw h0
  have hy (k : ℤ) : x (k + 1) + v (k + 1) = A (x k + v k) + φ (x k + v k) := by
    have : v (k + 1) = A (v k) + w k (v k) := hv k
    rw [this, map_add]; simp only [w]; abel
  refine ⟨fun k => x k + v k, ⟨hy, ‖v‖, fun k => ?_⟩, fun y' hy' hb => ?_, fun k => ?_⟩
  · simpa using v.norm_coe_le_norm k
  · have := h.unique σ.toEquiv hε hlt w hw (v := fun k => y' k - x k) (v' := v) hb
      ⟨‖v‖, v.norm_coe_le_norm⟩ (hiff y' hy') hv
    funext k
    rw [← congrFun this k]; abel
  · have := h.bound σ.toEquiv (δ := δ) hε hlt v (fun k => w k (v k)) ⟨‖v‖, v.norm_coe_le_norm⟩
      (fun k => ?_) hv k
    · simpa using this
    · have := (norm_add_le (w k (v k) - w k 0) (w k 0)).trans (add_le_add (hw k (v k) 0) (h0 k))
      rwa [sub_add_cancel, sub_zero] at this

/-! ## The torus -/

variable {n : ℕ}

/-- The torus `ℝⁿ/ℤⁿ`, given by its coordinates in `ℝ/ℤ`. -/
abbrev Torus (n : ℕ) : Type := Fin n → UnitAddCircle

/-- The point of the torus represented by `x`. -/
def proj (x : Fin n → ℝ) : Torus n := fun i => (x i : UnitAddCircle)

/-- The map `x ↦ A x` of the torus. -/
def toral (A : Matrix (Fin n) (Fin n) ℤ) (p : Torus n) : Torus n := fun i => ∑ j, A i j • p j

theorem proj_surjective : Function.Surjective (proj (n := n)) := fun p =>
  ⟨fun i => (QuotientAddGroup.mk_surjective (p i)).choose,
    funext fun i => (QuotientAddGroup.mk_surjective (p i)).choose_spec⟩

theorem proj_mulVec (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) :
    proj ((A.map ((↑) : ℤ → ℝ)).mulVec x) = toral A (proj x) := by
  funext i
  simp only [proj, toral, Matrix.mulVec, dotProduct, Matrix.map_apply]
  change QuotientAddGroup.mk' _ _ = ∑ j, A i j • QuotientAddGroup.mk' _ (x j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_zsmul, zsmul_eq_mul]

theorem proj_eq_iff (x y : Fin n → ℝ) :
    proj x = proj y ↔ ∃ m : Fin n → ℤ, x = y + fun i => (m i : ℝ) := by
  constructor
  · intro h
    have (i : Fin n) : ∃ m : ℤ, x i = y i + m := by
      have := QuotientAddGroup.eq_iff_sub_mem.1 (congrFun h i)
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 this
      exact ⟨m, by rw [zsmul_eq_mul, mul_one] at hm; rw [hm]; ring⟩
    choose m hm using this
    exact ⟨m, funext hm⟩
  · rintro ⟨m, rfl⟩
    funext i
    refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨m i, ?_⟩)
    simp

/-- The distance of two points of the torus for the norm `N`: the infimum, and by `dist_attained`
the least value, of `N (x - y)` for points `x`, `y` that represent them. -/
noncomputable def torusDist (N : Seminorm ℝ (Fin n → ℝ)) (p q : Torus n) : ℝ :=
  sInf {d | ∃ x y, proj x = p ∧ proj y = q ∧ d = N (x - y)}

/-- The infimum is attained, also if the representative `y` of the second point is prescribed. -/
theorem dist_attained (N : Seminorm ℝ (Fin n → ℝ)) (hN : ∃ c, ∀ x, ‖x‖ ≤ c * N x)
    (p : Torus n) (y : Fin n → ℝ) : ∃ x, proj x = p ∧ N (x - y) = torusDist N p (proj y) := by
  obtain ⟨c, hc⟩ := hN
  obtain ⟨x₀, rfl⟩ := proj_surjective p
  let ι (m : Fin n → ℤ) : Fin n → ℝ := fun i => (m i : ℝ)
  let S : Set (Fin n → ℤ) := {m | N (x₀ + ι m - y) ≤ N (x₀ - y)}
  have hS : S.Finite := by
    refine (isCompact_closedBall (0 : Fin n → ℤ)
      (|c| * N (x₀ - y) + ‖x₀ - y‖)).finite_of_discrete.subset fun m hm => ?_
    have h1 : ‖ι m‖ ≤ |c| * N (x₀ - y) + ‖x₀ - y‖ := by
      have e : ι m = (x₀ + ι m - y) - (x₀ - y) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      refine (hc _).trans ?_
      have h2 : N (x₀ + ι m - y) ≤ N (x₀ - y) := hm
      exact mul_le_mul (le_abs_self c) h2 (apply_nonneg _ _) (abs_nonneg _)
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h1)).2 fun i => ?_
    refine le_trans ?_ ((norm_le_pi_norm (ι m) i).trans h1)
    simp [ι, Int.norm_eq_abs]
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image S (fun m => N (x₀ + ι m - y)) hS
    ⟨0, by simp [S, ι, show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl]⟩
  have hmin' (m' : Fin n → ℤ) : N (x₀ + ι m - y) ≤ N (x₀ + ι m' - y) := by
    by_cases h : m' ∈ S
    · exact hmin m' h
    · exact le_trans hm (not_le.1 h).le
  refine ⟨x₀ + ι m, (proj_eq_iff _ _).2 ⟨m, rfl⟩, ?_⟩
  have hl : IsLeast {d | ∃ x y', proj x = proj x₀ ∧ proj y' = proj y ∧ d = N (x - y')}
      (N (x₀ + ι m - y)) := by
    refine ⟨⟨x₀ + ι m, y, (proj_eq_iff _ _).2 ⟨m, rfl⟩, rfl, rfl⟩, ?_⟩
    rintro _ ⟨a, b, ha, hb, rfl⟩
    obtain ⟨m₁, rfl⟩ := (proj_eq_iff _ _).1 ha
    obtain ⟨m₂, rfl⟩ := (proj_eq_iff _ _).1 hb
    convert! hmin' (m₁ - m₂) using 2
    funext i
    simp [ι]; ring
  exact hl.csInf_eq.symm

theorem dist_le (N : Seminorm ℝ (Fin n → ℝ)) (x y : Fin n → ℝ) :
    torusDist N (proj x) (proj y) ≤ N (x - y) :=
  csInf_le ⟨0, by rintro _ ⟨a, b, -, -, rfl⟩; exact apply_nonneg _ _⟩ ⟨x, y, rfl, rfl, rfl⟩

/-- A two-sided sequence chosen step by step, forwards and backwards from the index `0`. -/
theorem two_sided {X : Type*} (P : ℤ → X → Prop) (Q : ℤ → X → X → Prop) (h0 : ∃ x, P 0 x)
    (fw : ∀ k x, P k x → ∃ x', P (k + 1) x' ∧ Q k x x')
    (bw : ∀ k x, P (k + 1) x → ∃ x', P k x' ∧ Q k x' x) :
    ∃ s : ℤ → X, ∀ k, P k (s k) ∧ Q k (s k) (s (k + 1)) := by
  obtain ⟨x₀, hx₀⟩ := h0
  choose! f hf using fw
  choose! g hg using bw
  let a : ℕ → X := Nat.rec x₀ fun k x => f k x
  let b : ℕ → X := Nat.rec x₀ fun k x => g (-(k + 1 : ℕ)) x
  have ha (k : ℕ) : P k (a k) := by
    induction k with
    | zero => exact hx₀
    | succ k ih => exact_mod_cast (hf k _ ih).1
  have hb (k : ℕ) : P (-k) (b k) := by
    induction k with
    | zero => rw [Nat.cast_zero, neg_zero]; exact hx₀
    | succ k ih =>
      refine (hg (-(k + 1 : ℕ)) _ ?_).1
      convert ih using 1; push_cast; ring
  refine ⟨fun k => match k with | .ofNat k => a k | .negSucc k => b (k + 1), fun k => ?_⟩
  match k with
  | .ofNat k => exact ⟨ha k, (hf k _ (ha k)).2⟩
  | .negSucc 0 =>
    refine ⟨hb 1, ?_⟩
    change Q (-1) (g (-1) x₀) x₀
    exact (hg (-1) x₀ (by simpa using hx₀)).2
  | .negSucc (k + 1) =>
    refine ⟨hb (k + 2), (hg (-(k + 1 + 1 : ℕ)) (b (k + 1)) ?_).2⟩
    convert hb (k + 1) using 1; push_cast; ring

/-! ## Step 2: the torus -/

/-- `top.hyperbolic-dynamics.shadowing.proof`, both parts. In (a) the space is any complete normed
space whose norm is adapted to `A`, for example `ℝⁿ`. In (b) `A` is an integral matrix with the
determinant `1` or `-1`, `N` is an adapted norm on `ℝⁿ`, and `f` is the bijection `p ↦ A p` of the
torus. -/
theorem shadowing :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (A : E ≃L[ℝ] E)
      (lam ε δ : ℝ), Adapted A lam → 0 ≤ ε → lam + ε < 1 → ∀ (φ : E → E),
      (∀ x y, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) → ∀ x : ℤ → E,
      (∀ k, ‖x (k + 1) - (A (x k) + φ (x k))‖ ≤ δ) →
      ∃ y : ℤ → E, ((∀ k, y (k + 1) = A (y k) + φ (y k)) ∧ ∃ C, ∀ k, ‖y k - x k‖ ≤ C) ∧
        (∀ y' : ℤ → E, (∀ k, y' (k + 1) = A (y' k) + φ (y' k)) → (∃ C, ∀ k, ‖y' k - x k‖ ≤ C) →
          y' = y) ∧
        ∀ k, ‖y k - x k‖ ≤ δ / (1 - lam - ε)) ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (_ : A.det = 1 ∨ A.det = -1)
      (hdet : IsUnit (A.map ((↑) : ℤ → ℝ)).det) (lam δ : ℝ) (N : Seminorm ℝ (Fin n → ℝ)),
      Splitting.AdaptedNorm (Splitting.ofMatrix (A.map ((↑) : ℤ → ℝ)) hdet) lam N →
      ∃ f : Equiv.Perm (Torus n), (∀ x, f (proj x) = proj ((A.map ((↑) : ℤ → ℝ)).mulVec x)) ∧
        ∀ p : ℤ → Torus n, (∀ k, torusDist N (p (k + 1)) (f (p k)) ≤ δ) →
          ∃ q : Torus n, ∀ k : ℤ, torusDist N ((f ^ k) q) (p k) ≤ δ / (1 - lam) := by
  refine ⟨fun E _ _ _ A lam ε δ h hε hlt φ hφ x hx => shadowing_space h hε hlt φ hφ x hx, ?_⟩
  intro n A hA hdet lam δ N hN
  have hu : IsUnit A.det := by rcases hA with h | h <;> simp [h]
  have hcomp (B C : Matrix (Fin n) (Fin n) ℤ) (p : Torus n) :
      toral B (toral C p) = toral (B * C) p := by
    obtain ⟨x, rfl⟩ := proj_surjective p
    rw [← proj_mulVec, ← proj_mulVec, ← proj_mulVec, Matrix.mulVec_mulVec]
    congr 2
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  have hone (p : Torus n) : toral 1 p = p := by
    funext i; simp [toral, Matrix.one_apply]
  let f : Equiv.Perm (Torus n) := ⟨toral A, toral A⁻¹,
    fun p => by rw [hcomp, Matrix.nonsing_inv_mul _ hu, hone],
    fun p => by rw [hcomp, Matrix.mul_nonsing_inv _ hu, hone]⟩
  have hf (x) : f (proj x) = proj ((A.map ((↑) : ℤ → ℝ)).mulVec x) := (proj_mulVec A x).symm
  refine ⟨f, hf, fun p hp => ?_⟩
  obtain ⟨F, i1, i2, i3, e, had, he⟩ := hN.exists_copy
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hNc : ∃ c, ∀ x, ‖x‖ ≤ c * N x := ⟨‖(e.symm : F →L[ℝ] (Fin n → ℝ))‖, fun x => by
    rw [← he]; simpa using (e.symm : F →L[ℝ] (Fin n → ℝ)).le_opNorm (e x)⟩
  set AR := A.map ((↑) : ℤ → ℝ)
  -- representatives with an error of at most `δ` in each step
  obtain ⟨x, hx⟩ := two_sided (fun k x => proj x = p k) (fun k x x' => N (x' - AR.mulVec x) ≤ δ)
    (proj_surjective (p 0))
    (fun k x hx => by
      obtain ⟨x', hx', hd⟩ := dist_attained N hNc (p (k + 1)) (AR.mulVec x)
      refine ⟨x', hx', hd.trans_le ?_⟩
      rw [← hf, hx]; exact hp k)
    (fun k x hx => by
      obtain ⟨z, hz⟩ := proj_surjective (p k)
      obtain ⟨x', hx', hd⟩ := dist_attained N hNc (p (k + 1)) (AR.mulVec z)
      obtain ⟨m, rfl⟩ := (proj_eq_iff _ _).1 (hx'.trans hx.symm)
      have e1 : AR.mulVec ((A⁻¹.map ((↑) : ℤ → ℝ)).mulVec fun i => (m i : ℝ)) =
          fun i => (m i : ℝ) := by
        rw [Matrix.mulVec_mulVec]
        have : AR * A⁻¹.map ((↑) : ℤ → ℝ) = (A * A⁻¹).map ((↑) : ℤ → ℝ) :=
          (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
        rw [this, Matrix.mul_nonsing_inv _ hu]
        simp
      refine ⟨z - (A⁻¹.map ((↑) : ℤ → ℝ)).mulVec fun i => (m i : ℝ), ?_, ?_⟩
      · rw [← hz, proj_eq_iff]
        refine ⟨-(A⁻¹.mulVec m), ?_⟩
        funext i
        simp [Matrix.mulVec, dotProduct, sub_eq_add_neg]
      · rw [Matrix.mulVec_sub, e1]
        refine le_of_eq_of_le ?_ (hd.trans_le ?_)
        · congr 1; abel
        · rw [← hf, hz]; exact hp k)
  -- part (a) with `φ = 0`
  obtain ⟨y, ⟨hy, -⟩, -, hyb⟩ := shadowing_space (ε := 0) (δ := δ) had le_rfl
    (by linarith [hN.lt_one]) (fun _ => 0) (by simp) (fun k => e (x k)) (fun k => by
      have := (hx k).2
      rw [← he, map_sub] at this
      simpa using this)
  have horb (k : ℤ) : (f ^ k) (proj (e.symm (y 0))) = proj (e.symm (y k)) := by
    have hs (k : ℤ) : f (proj (e.symm (y k))) = proj (e.symm (y (k + 1))) := by
      rw [hf, hy k]; simp [AR]
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [add_comm, zpow_add, Equiv.Perm.mul_apply, ih, zpow_one, hs, add_comm]
    | pred k ih =>
      apply f.injective
      rw [hs, sub_add_cancel, ← ih, ← Equiv.Perm.mul_apply, ← zpow_one_add]
      congr 2; ring
  refine ⟨proj (e.symm (y 0)), fun k => ?_⟩
  rw [horb, ← (hx k).1]
  refine (dist_le _ _ _).trans ?_
  rw [← he, map_sub, e.apply_symm_apply]
  simpa using hyb k

end Arche.Lessons.HyperbolicDynamics.Shadowing
