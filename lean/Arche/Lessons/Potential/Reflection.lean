import Arche.Lessons.Potential.Ball

/-!
# The reflection principle

The last coordinate has the index `last hn`, and `s` changes its sign.
-/

open Metric Set Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Potential.Reflection
open Arche.Lessons.Pde Arche.Lessons.Pde.MeanValue Arche.Lessons.Potential.Ball
variable {n : ℕ} {U : Set (E n)} {u : E n → ℝ}

/-- The index of the last coordinate. -/
def last (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩

variable (j : Fin n)

/-- The map `s` that changes the sign of the coordinate with the index `j`. -/
def s (x : E n) : E n := WithLp.toLp 2 fun i => if i = j then -x i else x i

lemma sj (x : E n) : s j x j = -x j := by simp [s]

lemma ss (x : E n) : s j (s j x) = x := by
  ext i
  by_cases h : i = j <;> simp [s, h]

lemma sNorm (x y : E n) : ‖s j x - s j y‖ = ‖x - y‖ := by
  simp only [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · simp only [s, PiLp.sub_apply, h, ite_true, Real.norm_eq_abs, sq_abs]
    ring
  · simp [s, h]

/-- `s` is a linear isometry. -/
def iso : E n ≃ₗᵢ[ℝ] E n where
  toFun := s j
  invFun := s j
  left_inv := ss j
  right_inv := ss j
  map_add' x y := by
    ext i
    by_cases h : i = j <;> simp [s, h, add_comm]
  map_smul' c x := by
    ext i
    by_cases h : i = j <;> simp [s, h]
  norm_map' x := by
    have h0 : s j 0 = 0 := by ext i; simp [s]
    have := sNorm j x 0
    rw [h0, sub_zero, sub_zero] at this
    exact this

lemma sCont : Continuous (s j) := (iso j).continuous

lemma fixed {x : E n} (h : x j = 0) : s j x = x := by
  ext i
  by_cases e : i = j
  · subst e; simp [s, h]
  · simp [s, e]

/-- The continued function. -/
def cont (u : E n → ℝ) (x : E n) : ℝ := if 0 ≤ x j then u x else -u (s j x)

variable {j}

lemma coordCont (j : Fin n) : Continuous fun x : E n => x j := by fun_prop

lemma mapsU (sym : s j '' U = U) {x : E n} (hx : x ∈ U) : s j x ∈ U := sym ▸ mem_image_of_mem _ hx

/-- The continued function is odd. -/
lemma odd (zero : ∀ x ∈ U, x j = 0 → u x = 0) {x : E n} (hx : x ∈ U) :
    cont j u (s j x) = -cont j u x := by
  rcases lt_trichotomy (x j) 0 with h | h | h
  · simp [cont, sj, h.not_ge, h.le]
  · rw [fixed j h, cont, ite_eq_left h.ge, zero x hx h, neg_zero]
  · simp [cont, sj, h.not_ge, h.le, ss]

/-- ana.potential.reflection.proof, Step 1, continuity. -/
lemma contCont (sym : s j '' U = U) (cu : ContinuousOn u {x ∈ U | 0 ≤ x j})
    (zero : ∀ x ∈ U, x j = 0 → u x = 0) : ContinuousOn (cont j u) U := by
  have low : closure {x : E n | ¬ 0 ≤ x j} ⊆ {x | x j ≤ 0} :=
    closure_minimal (fun x hx => (not_le.mp hx).le) (isClosed_le (coordCont j) continuous_const)
  refine ContinuousOn.if (fun x hx => ?_) ?_ ?_
  · have h : 0 = x j := frontier_le_subset_eq continuous_const (coordCont j) hx.2
    rw [fixed j h.symm, zero x hx.1 h.symm, neg_zero]
  · refine cu.mono fun x hx => ⟨hx.1, ?_⟩
    exact closure_minimal Subset.rfl (isClosed_le continuous_const (coordCont j)) hx.2
  · refine (cu.comp (sCont j).continuousOn (s := U ∩ closure {x : E n | ¬ 0 ≤ x j})
      fun x hx => ⟨mapsU sym hx.1, ?_⟩).neg
    have : x j ≤ 0 := low hx.2
    rw [sj]
    linarith

/-- ana.potential.reflection.proof, Step 1, the two open sides. -/
lemma sides (op : IsOpen U) (sym : s j '' U = U) (hu : Harm {x ∈ U | 0 < x j} u) :
    Harm {x ∈ U | 0 < x j} (cont j u) ∧ Harm {x ∈ U | x j < 0} (cont j u) := by
  have o1 : IsOpen {x ∈ U | 0 < x j} :=
    op.inter (isOpen_lt (continuous_const (y := (0 : ℝ))) (coordCont j))
  have o2 : IsOpen {x ∈ U | x j < 0} := op.inter (isOpen_lt (coordCont j) continuous_const)
  refine ⟨harmCongr o1 hu fun x hx => ?_, ?_⟩
  · simp [cont, hx.2.le]
  · have h : Harm {x ∈ U | x j < 0} fun x => u (s j x) :=
      harmMono (harmIsometry o1 hu (iso j)) fun x hx =>
        (⟨mapsU sym hx.1, by rw [sj]; linarith [hx.2]⟩ : s j x ∈ {x ∈ U | 0 < x j})
    exact harmCongr o2 (harmNeg o2 h) fun x hx => by simp [cont, hx.2.not_ge]

/-- ana.potential.reflection.proof, Step 2. Around a point of the plane the continued function is
the solution of Dirichlet's problem in a ball. -/
lemma plane (hn : 2 ≤ n) (op : IsOpen U) (sym : s j '' U = U)
    (cu : ContinuousOn u {x ∈ U | 0 ≤ x j}) (hu : Harm {x ∈ U | 0 < x j} u)
    (zero : ∀ x ∈ U, x j = 0 → u x = 0) {b : E n} (hb : b ∈ U) (b0 : b j = 0) :
    ∃ R > 0, Harm (ball b R) (cont j u) := by
  let : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨R, pR, sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hb)
  have cc := contCont sym cu zero
  obtain ⟨w, cw, hw, bw, _⟩ := dirichlet hn b pR (cc.mono (sphere_subset_closedBall.trans sub))
  have ds (x : E n) : dist (s j x) b = dist x b := by
    conv_lhs => rw [← fixed j b0]
    rw [dist_eq_norm, dist_eq_norm, sNorm]
  -- the solution is odd
  have wodd : ∀ x ∈ closedBall b R, w (s j x) = -w x := by
    have m : MapsTo (s j) (closedBall b R) (closedBall b R) := fun x hx => by
      rw [mem_closedBall, ds]; exact hx
    have h : Harm (ball b R) fun x => -w (s j x) :=
      harmNeg isOpen_ball (harmMono (harmIsometry isOpen_ball hw (iso j)) fun x hx => by
        change dist (s j x) b < R
        rw [ds]; exact hx)
    have eq := ballUnique hn pR (cw.comp (sCont j).continuousOn m).neg cw h hw fun x hx => by
      have hs : s j x ∈ sphere b R := by rw [mem_sphere, ds]; exact hx
      change -w (s j x) = w x
      rw [bw hs, bw hx, odd zero (sub (sphere_subset_closedBall hx)), neg_neg]
    intro x hx
    have : -w (s j x) = w x := eq hx
    linarith
  have wzero (x) (hx : x ∈ closedBall b R) (h : x j = 0) : w x = 0 := by
    have := wodd x hx
    rw [fixed j h] at this
    linarith
  -- comparison on the upper half of the ball
  let P := ball b R ∩ {x | 0 < x j}
  have oP : IsOpen P := isOpen_ball.inter (isOpen_lt continuous_const (coordCont j))
  have clP : closure P ⊆ closedBall b R ∩ {x | 0 ≤ x j} :=
    closure_minimal (fun x hx => ⟨ball_subset_closedBall hx.1, (show 0 < x j from hx.2).le⟩)
      (isClosed_closedBall.inter (isClosed_le continuous_const (coordCont j)))
  have nP : P.Nonempty := by
    refine ⟨b + (R / 2) • e j, ?_, ?_⟩
    · simp [norm_smul, abs_of_pos pR, pR]
    · change 0 < (b + (R / 2) • e j) j
      simp [e, b0, pR]
  have eqP : EqOn (cont j u) w (closure P) := by
    refine (Maximum.uniqueness oP (isBounded_ball.subset inter_subset_left) nP).1 _ _
      (cc.mono fun x hx => sub (clP hx).1) (cw.mono fun x hx => (clP hx).1)
      (harmMono (sides op sym hu).1 fun x hx => ⟨sub (ball_subset_closedBall hx.1), hx.2⟩)
      (harmMono hw inter_subset_left) fun x hx => ?_
    have hc := clP hx.1
    have nx : x ∉ P := by rw [← oP.interior_eq]; exact hx.2
    rcases eq_or_lt_of_le (show 0 ≤ x j from hc.2) with h | h
    · rw [wzero x hc.1 h.symm, cont, ite_eq_left (show 0 ≤ x j from hc.2), zero x (sub hc.1) h.symm]
    · refine (bw ?_).symm
      exact le_antisymm hc.1 (not_lt.mp fun l => nx ⟨l, h⟩)
  refine ⟨R, pR, harmCongr isOpen_ball hw fun x hx => ?_⟩
  have xc := ball_subset_closedBall hx
  rcases lt_trichotomy (x j) 0 with h | h | h
  · have m : s j x ∈ P := ⟨by rw [mem_ball, ds]; exact hx, by
      change 0 < s j x j
      rw [sj]; linarith⟩
    have a := eqP (subset_closure m)
    rw [odd zero (sub xc), wodd x xc] at a
    linarith
  · rw [wzero x xc h, cont, ite_eq_left h.ge, zero x (sub xc) h]
  · exact eqP (subset_closure ⟨hx, h⟩)

/-- ana.potential.reflection.proof. Schwarz's reflection principle: the odd continuation is
harmonic in the whole symmetric open set. -/
theorem reflection (hn : 2 ≤ n) (op : IsOpen U) (sym : s (last hn) '' U = U)
    (cu : ContinuousOn u {x ∈ U | 0 ≤ x (last hn)}) (hu : Harm {x ∈ U | 0 < x (last hn)} u)
    (zero : ∀ x ∈ U, x (last hn) = 0 → u x = 0) :
    Harm U fun x => if 0 ≤ x (last hn) then u x else -u (s (last hn) x) := by
  intro x hx
  change ContDiffAt ℝ 2 (cont (last hn) u) x ∧ ∑ i, D (D (cont (last hn) u) i) i x = 0
  rcases lt_trichotomy (x (last hn)) 0 with h | h | h
  · exact (sides op sym hu).2 x ⟨hx, h⟩
  · obtain ⟨R, pR, hR⟩ := plane hn op sym cu hu zero hx h
    exact hR x (mem_ball_self pR)
  · exact (sides op sym hu).1 x ⟨hx, h⟩

end Arche.Lessons.Potential.Reflection
