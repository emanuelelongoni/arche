import Arche.Lessons.First.L2Nearest.NoNearest
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.StickAndTable

/-!
Certificates for the drills of `library/drills/dev.lin.nearest.shadow.stick-and-table.yaml`.

`EuclideanSpace ℝ (Fin n)` is `ℝⁿ` with the usual product and distance, and `!₂[a, b, c]` is the point
`(a, b, c)`. The coordinate `x₁` is `x 0`.
-/

open Matrix Module Submodule

section General
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `p` is a nearest point of the subspace `U` to `v`: it lies in `U`, and no point of `U` has a smaller
distance from `v`. -/
def Nearest (U : Submodule ℝ V) (v p : V) : Prop := p ∈ U ∧ ∀ u ∈ U, ‖v - p‖ ≤ ‖v - u‖

/-- A point `p` of `U` is nearest to `v` exactly if `v - p` is perpendicular to every vector of `U`. -/
theorem nearest_iff (U : Submodule ℝ V) (v p : V) :
    Nearest U v p ↔ p ∈ U ∧ ∀ u ∈ U, inner ℝ (v - p) u = 0 := by
  refine and_congr_right fun hp => ?_
  rw [← U.norm_eq_iInf_iff_real_inner_eq_zero hp]
  have bdd : BddBelow (Set.range fun w : (U : Set V) => ‖v - w‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  constructor
  · intro h
    have : Nonempty (U : Set V) := ⟨⟨p, hp⟩⟩
    exact le_antisymm (le_ciInf fun w => h w w.2) (ciInf_le bdd ⟨p, hp⟩)
  · intro h u hu
    rw [h]
    exact ciInf_le bdd ⟨u, hu⟩

/-- There is at most one nearest point. -/
theorem nearest_unique {U : Submodule ℝ V} {v p q : V} (hp : Nearest U v p) (hq : Nearest U v q) :
    q = p := by
  rw [nearest_iff] at hp hq
  have hm := U.sub_mem hq.1 hp.1
  have h : inner ℝ (q - p) (q - p) = 0 := by
    have e : q - p = (v - p) - (v - q) := by abel
    nth_rewrite 1 [e]
    rw [inner_sub_left, hp.2 _ hm, hq.2 _ hm, sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h)

/-- In a plane it is enough to test the two vectors that span it. -/
theorem nearest_pair {a b v p : V} (hp : p ∈ span ℝ {a, b}) (ha : inner ℝ (v - p) a = 0)
    (hb : inner ℝ (v - p) b = 0) (q : V) : Nearest (span ℝ {a, b}) v q ↔ q = p := by
  have h : Nearest (span ℝ {a, b}) v p := by
    refine (nearest_iff _ _ _).2 ⟨hp, fun u hu => ?_⟩
    obtain ⟨s, t, rfl⟩ := mem_span_pair.1 hu
    rw [inner_add_right, inner_smul_right, inner_smul_right, ha, hb]
    simp
  exact ⟨nearest_unique h, fun e => e ▸ h⟩

/-- On the line of `w` it is enough to test `w`. -/
theorem nearest_line {w v p : V} (hp : p ∈ span ℝ {w}) (q : V) (hw : inner ℝ (v - p) w = 0) :
    Nearest (span ℝ {w}) v q ↔ q = p := by
  have := nearest_pair (a := w) (b := w) (by simpa using hp) hw hw q
  simpa using this

/-- The point `⟨v, w⟩ / ⟨w, w⟩ • w` is the nearest one on the line of `w ≠ 0`. -/
theorem line_formula {w : V} (hw : w ≠ 0) (v q : V) :
    Nearest (span ℝ {w}) v q ↔ q = (inner ℝ v w / inner ℝ w w) • w := by
  refine nearest_line (smul_mem _ _ (mem_span_singleton_self w)) q ?_
  have : inner ℝ w w ≠ 0 := inner_self_ne_zero.2 hw
  rw [inner_sub_left, real_inner_smul_left]
  field_simp
  ring

/-- In a plane with two perpendicular spanning vectors the nearest point is the sum of the two parts. -/
theorem plane_formula {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (hab : inner ℝ a b = 0) (v q : V) :
    Nearest (span ℝ {a, b}) v q ↔
      q = (inner ℝ v a / inner ℝ a a) • a + (inner ℝ v b / inner ℝ b b) • b := by
  have ha' : inner ℝ a a ≠ 0 := inner_self_ne_zero.2 ha
  have hb' : inner ℝ b b ≠ 0 := inner_self_ne_zero.2 hb
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm, hab]
  refine nearest_pair (mem_span_pair.2 ⟨_, _, rfl⟩) ?_ ?_ q
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hba]
    field_simp
    ring
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hab]
    field_simp
    ring

/-- A subspace of finite dimension has a nearest point to every vector, whatever the space around it is. -/
theorem exists_nearest (U : Submodule ℝ V) [FiniteDimensional ℝ U] (v : V) : ∃ p, Nearest U v p := by
  obtain ⟨p, hp, h⟩ := (Arche.Lessons.First.L2Nearest.NoNearest.false_nearest.2.2.2.2.2 V U v).1
  exact ⟨p, hp, h⟩

/-- If `p` is the nearest point of `W` to `v`, then `v - p` is the nearest point of `Wᗮ` to `v`. -/
theorem nearest_perp {W : Submodule ℝ V} {v p : V} (h : Nearest W v p) : Nearest Wᗮ v (v - p) := by
  rw [nearest_iff] at h ⊢
  refine ⟨(mem_orthogonal' _ _).2 h.2, fun u hu => ?_⟩
  rw [sub_sub_cancel]
  exact hu p h.1

end General

/-- The usual product of `ℝ³`, in coordinates. -/
theorem inner_three (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The usual product of `ℝ²`, in coordinates. -/
theorem inner_two (x y : EuclideanSpace ℝ (Fin 2)) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-! ### Is it the nearest point? -/

/-- **Which point is nearest?** On the plane `U` of all combinations of `(1, 1, 0)` and `(0, 1, 1)` the
point `(2, 1, -1)` is nearest to `v = (3, 0, 0)`, and no other point is. The points `(1, 1, 0)` and
`(3, 3, 0)` lie in `U`, and `(3, 0, 0)` does not. The differences and products of the explanation are
proved too. -/
theorem which_point_is_nearest :
    (∀ x y : EuclideanSpace ℝ (Fin 3), inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ∧
    let a : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
    let b : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 1]
    let v : EuclideanSpace ℝ (Fin 3) := !₂[3, 0, 0]
    let U := span ℝ {a, b}
    (¬ Nearest U v !₂[1, 1, 0] ∧ ¬ Nearest U v !₂[3, 3, 0] ∧ Nearest U v !₂[2, 1, -1] ∧
      ¬ Nearest U v !₂[3, 0, 0]) ∧
    (∀ q, Nearest U v q ↔ q = !₂[2, 1, -1]) ∧
    (!₂[1, 1, 0] ∈ U ∧ !₂[3, 3, 0] ∈ U ∧ !₂[3, 0, 0] ∉ U) ∧
    (v - !₂[2, 1, -1] = !₂[1, -1, 1] ∧ inner ℝ !₂[1, -1, 1] a = 0 ∧ inner ℝ !₂[1, -1, 1] b = 0 ∧
      !₂[2, 1, -1] = (2 : ℝ) • a - b) ∧
    (v - !₂[1, 1, 0] = !₂[2, -1, 0] ∧ inner ℝ !₂[2, -1, 0] a = 1) ∧
    v - !₂[3, 3, 0] = !₂[0, -3, 0] ∧ inner ℝ !₂[0, -3, 0] a = -3 := by
  refine ⟨inner_three, ?_⟩
  intro a b v U
  have e : !₂[2, 1, -1] = (2 : ℝ) • a - b := by
    ext i; fin_cases i <;> norm_num [a, b]
  have d : v - !₂[2, 1, -1] = !₂[1, -1, 1] := by
    ext i; fin_cases i <;> norm_num [v]
  have ia : inner ℝ !₂[1, -1, 1] a = 0 := by rw [inner_three]; simp [a]
  have ib : inner ℝ !₂[1, -1, 1] b = 0 := by rw [inner_three]; simp [b]
  have key : ∀ q, Nearest U v q ↔ q = !₂[2, 1, -1] :=
    nearest_pair (mem_span_pair.2 ⟨2, -1, by rw [e]; module⟩) (by rw [d, ia]) (by rw [d, ib])
  have ne : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 ≠ 2 → ¬ Nearest U v q := fun q hq h =>
    hq (by rw [(key q).1 h]; simp)
  have out : !₂[3, 0, 0] ∉ U := by
    intro h
    obtain ⟨s, t, h⟩ := mem_span_pair.1 h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
    simp [a, b] at h0 h1 h2
    linarith
  refine ⟨⟨ne _ (by simp), ne _ (by simp), (key _).2 rfl, ne _ (by simp)⟩, key,
    ⟨subset_span (by simp [a]), mem_span_pair.2 ⟨3, 0, ?_⟩, out⟩, ⟨d, ia, ib, e⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [a]
  · ext i; fin_cases i <;> norm_num [v]
  · rw [inner_three]; norm_num [a]
  · ext i; fin_cases i <;> norm_num [v]
  · rw [inner_three]; norm_num [a]

/-- **The missing coordinate.** The point `p = (1, 2, 2)` is the nearest point to `(a, 0, 5)` on the line
of its multiples exactly if `a = -1`, and then the square of the distance is `17`. -/
theorem missing_coordinate :
    let p : EuclideanSpace ℝ (Fin 3) := !₂[1, 2, 2]
    (∀ a : ℝ, Nearest (span ℝ {p}) !₂[a, 0, 5] p ↔ a = -1) ∧
    (∀ a : ℝ, Nearest (span ℝ {p}) !₂[a, 0, 5] p → ‖!₂[a, 0, 5] - p‖ ^ 2 = 17) ∧
    (∀ a : ℝ, !₂[a, 0, 5] - p = !₂[a - 1, -2, 3] ∧ inner ℝ !₂[a - 1, -2, 3] p = a - 1 - 4 + 6) ∧
    !₂[-1, 0, 5] - p = !₂[-2, -2, 3] := by
  intro p
  have d : ∀ a : ℝ, !₂[a, 0, 5] - p = !₂[a - 1, -2, 3] := fun a => by
    ext i; fin_cases i <;> norm_num [p]
  have ip : ∀ a : ℝ, inner ℝ !₂[a - 1, -2, 3] p = a - 1 - 4 + 6 := fun a => by
    rw [inner_three]; simp [p]; ring
  have hp : p ∈ span ℝ {p} := mem_span_singleton_self p
  have key : ∀ a : ℝ, Nearest (span ℝ {p}) !₂[a, 0, 5] p ↔ a = -1 := by
    refine fun a => ⟨fun h => ?_, fun h => (nearest_line hp p ?_).2 rfl⟩
    · have := ((nearest_iff _ _ _).1 h).2 p hp
      rw [d, ip] at this
      linarith
    · rw [d, ip, h]; norm_num
  refine ⟨key, fun a h => ?_, fun a => ⟨d a, ip a⟩, ?_⟩
  · rw [d, (key a).1 h, ← real_inner_self_eq_norm_sq, inner_three]
    norm_num
  · rw [d]; norm_num

/-! ### Calculate the shadow -/

/-- **The shadow on a line.** The point of the line of `(2, 1)` that is nearest to `(5, 0)` is `(4, 2)`,
and no other. In every real inner product space the nearest point on the line of `w ≠ 0` is `v` measured
along `w`, divided by the square of the length of `w`, times `w`. Here the factor is `2`, and the
difference is `(1, -2)`, perpendicular to `(2, 1)`. -/
theorem shadow_on_a_line :
    (∀ q : EuclideanSpace ℝ (Fin 2), Nearest (span ℝ {!₂[2, 1]}) !₂[5, 0] q ↔ q = !₂[4, 2]) ∧
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w v q : V), w ≠ 0 →
      (Nearest (span ℝ {w}) v q ↔ q = (inner ℝ v w / ‖w‖ ^ 2) • w)) ∧
    ((5 * 2 + 0 * 1) / (2 ^ 2 + 1 ^ 2) = (2 : ℝ) ∧
      (2 : ℝ) • (!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) = !₂[4, 2]) ∧
    (!₂[5, 0] - !₂[4, 2] : EuclideanSpace ℝ (Fin 2)) = !₂[1, -2] ∧
    inner ℝ (!₂[1, -2] : EuclideanSpace ℝ (Fin 2)) !₂[2, 1] = 0 := by
  have d : (!₂[5, 0] - !₂[4, 2] : EuclideanSpace ℝ (Fin 2)) = !₂[1, -2] := by
    ext i; fin_cases i <;> norm_num
  have i0 : inner ℝ (!₂[1, -2] : EuclideanSpace ℝ (Fin 2)) !₂[2, 1] = 0 := by
    rw [inner_two]; norm_num
  have m : (2 : ℝ) • (!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) = !₂[4, 2] := by
    ext i; fin_cases i <;> norm_num
  refine ⟨fun q => nearest_line (mem_span_singleton.2 ⟨2, m⟩) q (by rw [d, i0]), ?_, ⟨by norm_num, m⟩,
    d, i0⟩
  intro V _ _ w v q hw
  rw [line_formula hw, real_inner_self_eq_norm_sq]

/-- **The shadow on a plane.** The vectors `(1, 1, 0)` and `(1, -1, 1)` are perpendicular. For every `v` in
`ℝ³` the nearest point of the plane of their combinations is the sum of the two parts, with the factors
`(v₁ + v₂) / 2` and `(v₁ - v₂ + v₃) / 3`. For `v = (4, 2, 1)` the factors are `3` and `1`, and the point is
`v` itself, which lies in the plane. For `v = (5, 1, -1)`, which is not in the plane, the factors and the
nearest point are the same. -/
theorem shadow_on_a_plane :
    let a : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
    let b : EuclideanSpace ℝ (Fin 3) := !₂[1, -1, 1]
    let U := span ℝ {a, b}
    inner ℝ a b = 0 ∧
    (∀ q, Nearest U !₂[4, 2, 1] q ↔ q = !₂[4, 2, 1]) ∧
    (∀ v q, Nearest U v q ↔ q = ((v 0 + v 1) / 2) • a + ((v 0 - v 1 + v 2) / 3) • b) ∧
    ((4 + 2) / 2 = (3 : ℝ) ∧ (4 - 2 + 1) / 3 = (1 : ℝ) ∧ (3 : ℝ) • a + b = !₂[4, 2, 1]) ∧
    !₂[4, 2, 1] ∈ U ∧
    !₂[5, 1, -1] ∉ U ∧ ∀ q, Nearest U !₂[5, 1, -1] q ↔ q = !₂[4, 2, 1] := by
  intro a b U
  have hab : inner ℝ a b = 0 := by rw [inner_three]; simp [a, b]
  have na : a ≠ 0 := fun h => by
    simpa [a] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have nb : b ≠ 0 := fun h => by
    simpa [b] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have m : (3 : ℝ) • a + b = !₂[4, 2, 1] := by
    ext i; fin_cases i <;> norm_num [a, b]
  have gen : ∀ v q, Nearest U v q ↔ q = ((v 0 + v 1) / 2) • a + ((v 0 - v 1 + v 2) / 3) • b := by
    intro v q
    have e1 : inner ℝ v a / inner ℝ a a = (v 0 + v 1) / 2 := by
      rw [inner_three, inner_three]; norm_num [a]
    have e2 : inner ℝ v b / inner ℝ b b = (v 0 - v 1 + v 2) / 3 := by
      rw [inner_three, inner_three]; norm_num [b]; ring
    rw [plane_formula na nb hab, e1, e2]
  have k1 : ∀ q, Nearest U !₂[4, 2, 1] q ↔ q = !₂[4, 2, 1] := fun q => by
    rw [gen, ← m]; norm_num [a, b]
  have k2 : ∀ q, Nearest U !₂[5, 1, -1] q ↔ q = !₂[4, 2, 1] := fun q => by
    rw [gen, ← m]; norm_num [a, b]
  refine ⟨hab, k1, gen, ⟨by norm_num, by norm_num, m⟩, ((k1 _).2 rfl).1, fun h => ?_, k2⟩
  have := (k2 !₂[5, 1, -1]).1 ⟨h, fun u _ => by simp⟩
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) this
  norm_num at this

/-! ### Projection, or shadow? -/

/-- The matrix `P` sends every `v` in the plane to the nearest point of the subspace `U`. -/
def ShadowOn (P : Matrix (Fin 2) (Fin 2) ℝ) (U : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ v, Nearest U v (P.toEuclideanLin v)

/-- The matrix `P` sends every `v` in the plane to the nearest point of some subspace. -/
def Shadow (P : Matrix (Fin 2) (Fin 2) ℝ) : Prop := ∃ U, ShadowOn P U

/-- A real matrix of size two takes shadows exactly if `P² = P` and `Pᵀ = P`. -/
theorem shadow_iff (P : Matrix (Fin 2) (Fin 2) ℝ) : Shadow P ↔ P * P = P ∧ Pᵀ = P := by
  have sym : Pᵀ = P ↔ P.toEuclideanLin.IsSymmetric := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff, IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have idem : P * P = P ↔ ∀ v, P.toEuclideanLin (P.toEuclideanLin v) = P.toEuclideanLin v := by
    constructor
    · intro h v
      simp only [toLpLin_apply, mulVec_mulVec, h]
    · intro h
      apply Matrix.toEuclideanLin.injective
      ext1 v
      rw [← h v]
      simp only [toLpLin_apply, mulVec_mulVec]
  rw [sym, idem]
  constructor
  · rintro ⟨U, h⟩
    refine ⟨fun v => nearest_unique ⟨(h v).1, fun u _ => by simp⟩ (h _), fun v w => ?_⟩
    have h1 := ((nearest_iff _ _ _).1 (h v)).2 _ (h w).1
    have h2 := ((nearest_iff _ _ _).1 (h w)).2 _ (h v).1
    rw [inner_sub_left, sub_eq_zero] at h1 h2
    rw [h1, real_inner_comm, h2, real_inner_comm]
  · rintro ⟨h, s⟩
    refine ⟨LinearMap.range P.toEuclideanLin, fun v => (nearest_iff _ _ _).2 ⟨⟨v, rfl⟩, ?_⟩⟩
    rintro _ ⟨w, rfl⟩
    rw [← s, map_sub, h, sub_self, inner_zero_left]

/-- A matrix that takes shadows takes them on the line of `w`, if it keeps `w` and all its values are
multiples of `w`. -/
theorem shadow_on_line {P : Matrix (Fin 2) (Fin 2) ℝ} (h : Shadow P) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : P.toEuclideanLin w = w) (hl : ∀ v, P.toEuclideanLin v ∈ span ℝ {w}) :
    ShadowOn P (span ℝ {w}) := by
  obtain ⟨U, h⟩ := h
  intro v
  refine (nearest_iff _ _ _).2 ⟨hl v, fun u hu => ((nearest_iff _ _ _).1 (h v)).2 u ?_⟩
  exact (span_singleton_le_iff_mem _ _).2 (hw ▸ (h w).1) hu

/-- **Which matrices take shadows?** The first, the third and the fifth, and not the other two. A real
matrix of size two sends every `v` to the nearest point of some subspace exactly if `P² = P` and `Pᵀ = P`.
The first matrix projects onto the line of `(1, 1)`, the third onto the line of `(2, 1)`, and the identity
onto the whole plane. The second, with the rows `(1, 0)` and `(1, 0)`, satisfies `P² = P` and takes no
shadows. The fourth is symmetric, and its square is the identity. The slanted projection of the page, with
the rows `(1, 1)` and `(0, 0)`, is decided too. -/
theorem which_are_shadows :
    (Shadow ((1 / 2 : ℝ) • !![1, 1; 1, 1]) ∧ ¬ Shadow !![1, 1; 0, 0] ∧
      Shadow ((1 / 5 : ℝ) • !![4, 2; 2, 1]) ∧ ¬ Shadow !![0, 1; 1, 0] ∧ Shadow !![1, 0; 0, 1]) ∧
    (∀ P : Matrix (Fin 2) (Fin 2) ℝ, Shadow P ↔ P * P = P ∧ Pᵀ = P) ∧
    (ShadowOn ((1 / 2 : ℝ) • !![1, 1; 1, 1]) (span ℝ {!₂[1, 1]}) ∧
      ShadowOn ((1 / 5 : ℝ) • !![4, 2; 2, 1]) (span ℝ {!₂[2, 1]}) ∧ ShadowOn !![1, 0; 0, 1] ⊤) ∧
    ((!![1, 1; 0, 0] * !![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 0] ∧
      (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ≠ !![1, 1; 0, 0]) ∧
    ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![0, 1; 1, 0] ∧
      (!![0, 1; 1, 0] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ !![0, 1; 1, 0]) ∧
    (!![1, 0; 1, 0] * !![1, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 1, 0] ∧
      ¬ Shadow !![1, 0; 1, 0] := by
  have s1 : Shadow ((1 / 2 : ℝ) • !![1, 1; 1, 1]) := by
    rw [shadow_iff]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  have s3 : Shadow ((1 / 5 : ℝ) • !![4, 2; 2, 1]) := by
    rw [shadow_iff]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  have s5 : ShadowOn !![1, 0; 0, 1] ⊤ := fun v => by
    rw [← one_fin_two]
    exact ⟨trivial, fun u _ => by simp⟩
  have n2 : (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ≠ !![1, 1; 0, 0] := fun h => by
    simpa using congrFun (congrFun h 0) 1
  have n6 : (!![1, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ≠ !![1, 0; 1, 0] := fun h => by
    simpa using congrFun (congrFun h 0) 1
  have q4 : (!![0, 1; 1, 0] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [one_fin_two]; simp
  have n4 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ !![0, 1; 1, 0] := fun h => by
    simpa using congrFun (congrFun h 0) 0
  refine ⟨⟨s1, fun h => n2 ((shadow_iff _).1 h).2, s3, fun h => n4 ?_, ⟨⊤, s5⟩⟩, shadow_iff,
    ⟨shadow_on_line s1 ?_ fun v => ?_, shadow_on_line s3 ?_ fun v => ?_, s5⟩, ⟨?_, n2⟩,
    ⟨?_, q4, n4⟩, by simp, fun h => n6 ((shadow_iff _).1 h).2⟩
  · rw [← q4]; exact ((shadow_iff _).1 h).1
  · ext i; fin_cases i <;> norm_num [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
  · refine mem_span_singleton.2 ⟨(v 0 + v 1) / 2, ?_⟩
    ext i; fin_cases i <;> simp [toLpLin_apply, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> norm_num [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
  · refine mem_span_singleton.2 ⟨(2 * v 0 + v 1) / 5, ?_⟩
    ext i; fin_cases i <;> simp [toLpLin_apply, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **The trace of a shadow.** Let `V` be a real inner product space of dimension `5`, such as `ℝ⁵`, and let
`P` send each `v` to the nearest point of a subspace `U` of dimension `3`. Then `P` is linear, its trace is
`3`, its determinant is `0`, and the determinant of `I - 2P` is `-1`. There is a basis of three vectors of
`U` and two vectors of `Uᗮ` in which `P` is diagonal with `1, 1, 1, 0, 0` and `I - 2P` is diagonal with
`-1, -1, -1, 1, 1`. In `ℝ⁵` there are such `U` and `P`. -/
theorem trace_of_a_shadow :
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V], finrank ℝ V = 5 →
      ∀ U : Submodule ℝ V, finrank ℝ U = 3 → ∀ f : V → V, (∀ v, Nearest U v (f v)) →
        ∃ P : V →ₗ[ℝ] V, (∀ v, P v = f v) ∧
          LinearMap.trace ℝ V P = 3 ∧ LinearMap.det P = 0 ∧
          LinearMap.det (LinearMap.id - (2 : ℝ) • P) = -1 ∧
          ∃ b : Basis (Fin 3 ⊕ Fin 2) ℝ V, (∀ i, b (Sum.inl i) ∈ U) ∧ (∀ j, b (Sum.inr j) ∈ Uᗮ) ∧
            LinearMap.toMatrix b b P = diagonal (Sum.elim (fun _ => 1) fun _ => 0) ∧
            LinearMap.toMatrix b b (LinearMap.id - (2 : ℝ) • P) =
              diagonal (Sum.elim (fun _ => -1) fun _ => 1)) ∧
    finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 5 ∧
    ∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin 5)), finrank ℝ U = 3 ∧
      ∃ f : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5), ∀ v, Nearest U v (f v) := by
  refine ⟨?_, by simp, ?_⟩
  · intro V _ _ hV U hU f hf
    have : FiniteDimensional ℝ V := finite_of_finrank_pos (by omega)
    have hperp : finrank ℝ Uᗮ = 2 := by
      have := U.finrank_add_finrank_orthogonal
      omega
    have hP : ∀ v, (U.starProjection : V →ₗ[ℝ] V) v = f v := fun v =>
      nearest_unique (hf v) ((nearest_iff _ _ _).2 ⟨U.starProjection_apply_mem v, fun u hu =>
        U.starProjection_inner_eq_zero v u hu⟩)
    let P : V →ₗ[ℝ] V := U.starProjection
    let b : Basis (Fin 3 ⊕ Fin 2) ℝ V :=
      ((finBasisOfFinrankEq ℝ U hU).prod (finBasisOfFinrankEq ℝ Uᗮ hperp)).map
        (prodEquivOfIsCompl U Uᗮ U.isCompl_orthogonal)
    have bl : ∀ i, b (Sum.inl i) ∈ U := fun i => by simp [b]
    have br : ∀ j, b (Sum.inr j) ∈ Uᗮ := fun j => by simp [b]
    have pl : ∀ i, P (b (Sum.inl i)) = b (Sum.inl i) := fun i =>
      starProjection_eq_self_iff.2 (bl i)
    have pr : ∀ j, P (b (Sum.inr j)) = 0 := fun j =>
      (starProjection_apply_eq_zero_iff U).2 (br j)
    have m1 : LinearMap.toMatrix b b P = diagonal (Sum.elim (fun _ => 1) fun _ => 0) := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      rcases j with j | j
      · rw [pl, b.repr_self, Finsupp.single_apply, diagonal_apply]
        rcases i with i | i <;> simp [eq_comm]
      · rw [pr, diagonal_apply]
        rcases i with i | i <;> simp
    have m2 : LinearMap.toMatrix b b (LinearMap.id - (2 : ℝ) • P) =
        diagonal (Sum.elim (fun _ => -1) fun _ => 1) := by
      rw [map_sub, map_smul, m1, LinearMap.toMatrix_id, ← diagonal_one, ← diagonal_smul, diagonal_sub]
      congr 1
      funext i
      rcases i with i | i <;> norm_num
    refine ⟨P, hP, ?_, ?_, ?_, b, bl, br, m1, m2⟩
    · rw [LinearMap.trace_eq_matrix_trace ℝ b, m1]; simp
    · rw [← LinearMap.det_toMatrix b, m1]; simp
    · rw [← LinearMap.det_toMatrix b, m2]; norm_num
  · obtain ⟨U, hU⟩ : ∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin 5)), finrank ℝ U = 3 := by
      obtain ⟨s, hs, li⟩ := exists_finset_linearIndependent_of_le_finrank
        (R := ℝ) (M := EuclideanSpace ℝ (Fin 5)) (n := 3) (by simp)
      exact ⟨span ℝ s, by rw [finrank_span_finset_eq_card li, hs]⟩
    exact ⟨U, hU, fun v => (exists_nearest U v).choose, fun v => (exists_nearest U v).choose_spec⟩

/-! ### Is there a nearest point? -/

/-- **Is there always a nearest point?** In the first, the second, the fourth and the fifth case, for every
real inner product space `V`, every subspace and every `v`; and not in the third. If `U` has finite
dimension there is one, whatever `V` is. If `v` lies in `U`, it is `v` itself. If `U` consists of all vectors
perpendicular to a subspace `W` of finite dimension, and `p` is the nearest point of `W` to `v`, then `v - p`
is the nearest point of `U`. In the third case let `U` be the lists with finitely many entries other than
`0`, and `V` the combinations of these with `(1, 1/2, 1/4, …)`. Both have infinite dimension, and this last
list has no nearest point in `U`. There only `0` is perpendicular to `U`: it is not enough that the vectors
perpendicular to `U` form a space of finite dimension. -/
theorem always_a_nearest_point :
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (U : Submodule ℝ V) (v : V),
      (finrank ℝ U = 3 → ¬ FiniteDimensional ℝ V → ∃ p, Nearest U v p) ∧
      (FiniteDimensional ℝ V → ∃ p, Nearest U v p) ∧
      (v ∈ U → ∃ p, Nearest U v p) ∧
      ((∃ W : Submodule ℝ V, FiniteDimensional ℝ W ∧ ∀ u, u ∈ U ↔ ∀ w ∈ W, inner ℝ u w = 0) →
        ∃ p, Nearest U v p) ∧
      (FiniteDimensional ℝ U → ∃ p, Nearest U v p) ∧
      (v ∈ U → ∀ p, Nearest U v p ↔ p = v) ∧
      ∀ (W : Submodule ℝ V) (p : V), (∀ u, u ∈ U ↔ ∀ w ∈ W, inner ℝ u w = 0) → Nearest W v p →
        Nearest U v (v - p)) ∧
    (¬ ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (U : Submodule ℝ V) (v : V),
      ¬ FiniteDimensional ℝ U → ¬ FiniteDimensional ℝ V → ∃ p, Nearest U v p) ∧
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (U : Submodule ℝ V) (v : V),
      ¬ FiniteDimensional ℝ U ∧ ¬ FiniteDimensional ℝ V ∧ Uᗮ = ⊥ ∧ ¬ ∃ p, Nearest U v p := by
  have ex : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (U : Submodule ℝ V)
      (v : V), ¬ FiniteDimensional ℝ U ∧ ¬ FiniteDimensional ℝ V ∧ Uᗮ = ⊥ ∧ ¬ ∃ p, Nearest U v p := by
    have no := Arche.Lessons.First.L2Nearest.NoNearest.no_nearest
    refine ⟨_, inferInstance, inferInstance, Arche.Lessons.First.L2Nearest.NoNearest.U,
      Arche.Lessons.First.L2Nearest.NoNearest.x, fun h => no (exists_nearest _ _),
      fun h => no (exists_nearest _ _), ?_, no⟩
    exact Arche.Lessons.First.L2Nearest.NoNearest.perp_U
  refine ⟨?_, fun h => ?_, ex⟩
  · intro V _ _ U v
    have perp : ∀ W : Submodule ℝ V, (∀ u, u ∈ U ↔ ∀ w ∈ W, inner ℝ u w = 0) → U = Wᗮ :=
      fun W h => by ext u; rw [h, mem_orthogonal']
    have self : v ∈ U → Nearest U v v := fun h => ⟨h, fun u _ => by simp⟩
    refine ⟨fun h _ => ?_, fun _ => exists_nearest U v, fun h => ⟨v, self h⟩, ?_,
      fun _ => exists_nearest U v, fun h p => ⟨nearest_unique (self h), fun e => e ▸ self h⟩, ?_⟩
    · have : FiniteDimensional ℝ U := finite_of_finrank_pos (by omega)
      exact exists_nearest U v
    · rintro ⟨W, _, h⟩
      obtain ⟨p, hp⟩ := exists_nearest W v
      exact ⟨v - p, perp W h ▸ nearest_perp hp⟩
    · intro W p h hp
      exact perp W h ▸ nearest_perp hp
  · obtain ⟨V, _, _, U, v, hU, hV, -, hn⟩ := ex
    exact hn (h V U v hU hV)

end Arche.Drills.Items.StickAndTable
