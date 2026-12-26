import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

/-! A point that is back after three steps and not after six. -/

namespace Arche.Lessons.Next.N14Return.FalseTwice

/-- The torus `ℝ²/ℤ²`, as the product of two circles `ℝ/ℤ` with the Euclidean distance. -/
abbrev Torus := WithLp 2 (UnitAddCircle × UnitAddCircle)

instance : CompactSpace Torus :=
  (WithLp.homeomorphProd 2 UnitAddCircle UnitAddCircle).symm.compactSpace

/-- The point of the torus that the point `(x, y)` of the plane represents. -/
def pt (x y : ℝ) : Torus := WithLp.toLp 2 ((x:UnitAddCircle), (y:UnitAddCircle))

/-- The distance of two points of the torus is the least distance of points of the plane that
represent them. -/
lemma dist_least (P Q : Torus) : IsLeast {d : ℝ | ∃ x y u v : ℝ, pt x y = P ∧ pt u v = Q ∧
    d = √((x-u)^2+(y-v)^2)} (dist P Q) := by
  have le (x u : ℝ) : ‖((x-u : ℝ):UnitAddCircle)‖ ≤ |x-u| := by
    rw [UnitAddCircle.norm_eq]
    exact (round_le (x-u) 0).trans (by simp)
  constructor
  · obtain ⟨⟨a, b⟩⟩ := P
    obtain ⟨⟨c, d⟩⟩ := Q
    induction a using QuotientAddGroup.induction_on with | H x => ?_
    induction b using QuotientAddGroup.induction_on with | H y => ?_
    induction c using QuotientAddGroup.induction_on with | H u => ?_
    induction d using QuotientAddGroup.induction_on with | H v => ?_
    have per (t : ℝ) (m : ℤ) : ((t-m : ℝ):UnitAddCircle) = t := by
      rw [AddCircle.coe_sub, (AddCircle.coe_eq_zero_iff (1:ℝ) (x := (m:ℝ))).mpr ⟨m, by simp⟩,
        sub_zero]
    refine ⟨x-round (x-u), y-round (y-v), u, v, ?_, rfl, ?_⟩
    · rw [pt, per, per]
    · rw [WithLp.prod_dist_eq_of_L2]
      change √(dist (x:UnitAddCircle) (u:UnitAddCircle)^2 +
        dist (y:UnitAddCircle) (v:UnitAddCircle)^2) = _
      rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub, ← AddCircle.coe_sub,
        UnitAddCircle.norm_eq, UnitAddCircle.norm_eq, sq_abs, sq_abs]
      congr 3 <;> ring
  · rintro _ ⟨x, y, u, v, rfl, rfl, rfl⟩
    rw [WithLp.prod_dist_eq_of_L2]
    change √(dist (x:UnitAddCircle) (u:UnitAddCircle)^2 +
      dist (y:UnitAddCircle) (v:UnitAddCircle)^2) ≤ _
    rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub, ← AddCircle.coe_sub, ← sq_abs (x-u),
      ← sq_abs (y-v)]
    gcongr
    · exact le x u
    · exact le y v

/-- The map `(x, y) ↦ (2x + y, x + y)` with its inverse `(x, y) ↦ (x - y, 2y - x)`. -/
def T : Torus ≃ₜ Torus where
  toFun P := WithLp.toLp 2 (2 • P.fst+P.snd, P.fst+P.snd)
  invFun P := WithLp.toLp 2 (P.fst-P.snd, 2 • P.snd-P.fst)
  left_inv P := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ?_
    · change 2 • P.fst+P.snd-(P.fst+P.snd) = P.fst; abel
    · change 2 • (P.fst+P.snd)-(2 • P.fst+P.snd) = P.snd; abel
  right_inv P := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ?_
    · change 2 • (P.fst-P.snd)+(2 • P.snd-P.fst) = P.fst; abel
    · change P.fst-P.snd+(2 • P.snd-P.fst) = P.snd; abel
  continuous_toFun := by
    refine (WithLp.prod_continuous_toLp 2 _ _).comp ?_
    have h := WithLp.prod_continuous_ofLp 2 UnitAddCircle UnitAddCircle
    exact ((h.fst.nsmul 2).add h.snd).prodMk (h.fst.add h.snd)
  continuous_invFun := by
    refine (WithLp.prod_continuous_toLp 2 _ _).comp ?_
    have h := WithLp.prod_continuous_ofLp 2 UnitAddCircle UnitAddCircle
    exact (h.fst.sub h.snd).prodMk ((h.snd.nsmul 2).sub h.fst)

lemma T_pt (x y : ℝ) : T (pt x y) = pt (2*x+y) (x+y) := by
  change WithLp.toLp 2 (2 • (x:UnitAddCircle)+(y:UnitAddCircle), (x:UnitAddCircle)+(y:UnitAddCircle)) = _
  rw [pt, ← AddCircle.coe_nsmul, ← AddCircle.coe_add, ← AddCircle.coe_add, nsmul_eq_mul]
  norm_num

/-- Three steps multiply by the matrix with the rows `(13, 8)` and `(8, 5)`. -/
lemma T3 (x y : ℝ) : T^[3] (pt x y) = pt (13*x+8*y) (8*x+5*y) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, T_pt]
  congr 1 <;> ring

/-- Six steps multiply by the matrix with the rows `(233, 144)` and `(144, 89)`. -/
lemma T6 (x y : ℝ) : T^[6] (pt x y) = pt (233*x+144*y) (144*x+89*y) := by
  rw [show 6 = 3+3 from rfl, Function.iterate_add_apply, T3, T3]
  congr 1 <;> ring

lemma pt_sub_int (x y : ℝ) (m n : ℤ) : pt (x-m) (y-n) = pt x y := by
  have per (t : ℝ) (m : ℤ) : ((t-m : ℝ):UnitAddCircle) = t := by
    rw [AddCircle.coe_sub, (AddCircle.coe_eq_zero_iff (1:ℝ) (x := (m:ℝ))).mpr ⟨m, by simp⟩, sub_zero]
  rw [pt, per, per]; rfl

/-- If both differences of the coordinates are at most `1/2`, the distance is the one in the plane. -/
lemma dist_pt {x y u v : ℝ} (h : |x-u| ≤ 1/2) (k : |y-v| ≤ 1/2) :
    dist (pt x y) (pt u v) = √((x-u)^2+(y-v)^2) := by
  rw [WithLp.prod_dist_eq_of_L2]
  change √(dist (x:UnitAddCircle) (u:UnitAddCircle)^2 +
    dist (y:UnitAddCircle) (v:UnitAddCircle)^2) = _
  rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub, ← AddCircle.coe_sub,
    (AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).mpr (by simpa using h),
    (AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).mpr (by simpa using k), sq_abs, sq_abs]

/-- The remark. If `T` preserves distances, `T^n` carries the pair `x, T^n(x)` to the pair
`T^n(x), T^{2n}(x)`, and so on, and the distances add up. -/
lemma isometric {X : Type*} [MetricSpace X] {S : X → X} (hS : Isometry S) {x : X} {n : ℕ} {ε : ℝ}
    (h : dist (S^[n] x) x < ε) (k : ℕ) (hk : 1 ≤ k) : dist (S^[k*n] x) x < k*ε := by
  have it (m : ℕ) (y z : X) : dist (S^[m] y) (S^[m] z) = dist y z := by
    induction m generalizing y z with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hS.dist_eq]
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    have e : dist (S^[(k+1)*n] x) (S^[n] x) = dist (S^[k*n] x) x := by
      rw [show (k+1)*n = n+k*n by ring, Function.iterate_add_apply]
      exact it n _ _
    have := dist_triangle (S^[(k+1)*n] x) (S^[n] x) x
    push_cast
    linarith

/-- `ana.recurrence.false-twice.witness`. On the torus, with the distance that is the least distance of
points of the plane that represent two points, the homeomorphism `T(x, y) = (2x + y, x + y)` carries
`p = (0.01, 0)` in three steps to `(0.13, 0.08)` and in six to `(0.33, 0.44)`. The distances from `p` are
`0.144…` and `0.544…`. For `ε = 0.15` and `n = 3` this refutes the claim. For a map that preserves
distances the claim holds, even with every multiple `k n`. -/
theorem falseTwice :
    (∀ P Q : Torus, IsLeast {d : ℝ | ∃ x y u v : ℝ, pt x y = P ∧ pt u v = Q ∧
      d = √((x-u)^2+(y-v)^2)} (dist P Q)) ∧
    (∀ x y : ℝ, T (pt x y) = pt (2*x+y) (x+y) ∧ T.symm (pt x y) = pt (x-y) (2*y-x)) ∧
    (T^[3] (pt 0.01 0) = pt 0.13 0.08 ∧ T^[6] (pt 0.01 0) = pt 0.33 0.44) ∧
    (0.144 < dist (T^[3] (pt 0.01 0)) (pt 0.01 0) ∧ dist (T^[3] (pt 0.01 0)) (pt 0.01 0) < 0.145) ∧
    (0.544 < dist (T^[6] (pt 0.01 0)) (pt 0.01 0) ∧ dist (T^[6] (pt 0.01 0)) (pt 0.01 0) < 0.545) ∧
    (¬ ∀ (X : Type) [MetricSpace X] [CompactSpace X] (S : X ≃ₜ X) (x : X) (n : ℕ) (ε : ℝ), 1 ≤ n →
      0 < ε → dist (S^[n] x) x < ε → dist (S^[2*n] x) x < 2*ε) ∧
    ∀ (X : Type*) [MetricSpace X] (S : X → X) (x : X) (n : ℕ) (ε : ℝ), Isometry S →
      dist (S^[n] x) x < ε → ∀ k ≥ 1, dist (S^[k*n] x) x < k*ε := by
  have e3 : T^[3] (pt 0.01 0) = pt 0.13 0.08 := by rw [T3]; norm_num
  have e6 : T^[6] (pt 0.01 0) = pt 0.33 0.44 := by
    rw [T6, ← pt_sub_int 0.33 0.44 (-2) (-1)]; norm_num
  have d3 : dist (T^[3] (pt 0.01 0)) (pt 0.01 0) = √0.0208 := by
    rw [e3, dist_pt (by norm_num [abs_le]) (by norm_num [abs_le])]; norm_num
  have d6 : dist (T^[6] (pt 0.01 0)) (pt 0.01 0) = √0.296 := by
    rw [e6, dist_pt (by norm_num [abs_le]) (by norm_num [abs_le])]; norm_num
  have b3 : √0.0208 < 0.145 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b6 : 0.544 < √0.296 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨dist_least, fun x y => ⟨T_pt x y, ?_⟩, ⟨e3, e6⟩, ⟨?_, by rwa [d3]⟩, ⟨by rwa [d6], ?_⟩, ?_,
    fun X _ S x n ε hS h k hk => isometric hS h k hk⟩
  · rw [Homeomorph.symm_apply_eq, T_pt]; congr 1 <;> ring
  · rw [d3, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [d6, Real.sqrt_lt' (by norm_num)]; norm_num
  · intro claim
    have := claim Torus T (pt 0.01 0) 3 0.15 (by norm_num) (by norm_num)
      (by rw [d3]; exact b3.trans (by norm_num))
    rw [show 2*3 = 6 from rfl, d6] at this
    norm_num at this b6
    linarith

end Arche.Lessons.Next.N14Return.FalseTwice
