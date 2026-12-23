import Arche.Lessons.Potential.Ball

/-!
# Isolated singularities of harmonic functions

`sing n` is the function `E` of the text: `ln (1/|x|)` for `n = 2` and `|x|^(2-n)` for `n ≥ 3`.
-/

open Metric Set Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Potential.Removable
open Arche.Lessons.Pde Arche.Lessons.Pde.MeanValue Arche.Lessons.Potential.Ball
variable {n : ℕ} {U : Set (E n)} {u : E n → ℝ}

/-- `u` has a harmonic extension from `U \ {a}` to `U`. -/
def Extends (U : Set (E n)) (a : E n) (u : E n → ℝ) : Prop :=
  ∃ w : E n → ℝ, Harm U w ∧ EqOn w u (U \ {a})

/-- The value of `sing` depends only on the distance from `0`. -/
lemma singNorm {x y : E n} (h : ‖x‖ = ‖y‖) : sing n x = sing n y := by simp [sing, h]

/-- Step 2, one half. On the punctured ball a difference that is small against the fundamental
singularity and zero on the sphere is at most every positive multiple of `E - E_R`. -/
lemma below (hn : 2 ≤ n) {R : ℝ} {d : E n → ℝ} (pR : 0 < R)
    (cd : ContinuousOn d (closedBall 0 R \ {0})) (hd : Harm (ball 0 R \ {0}) d)
    (zero : ∀ x ∈ sphere (0 : E n) R, d x = 0)
    (small : Tendsto (fun x => d x / sing n x) (𝓝[≠] 0) (𝓝 0)) :
    ∀ x ∈ closedBall (0 : E n) R \ {0}, d x ≤ 0 := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : E n, ‖p‖ = R := by
    refine ⟨R • e ⟨0, by omega⟩, ?_⟩
    simp [norm_smul, abs_of_pos pR]
  let ER := sing n p
  intro x hx
  have nx : x ≠ 0 := hx.2
  -- the estimate for every `ε`
  have est (ε : ℝ) (pe : 0 < ε) : d x ≤ ε * (sing n x - ER) := by
    let f := fun y => d y - ε * (sing n y - ER)
    have quot : Tendsto (fun y => f y / sing n y) (𝓝[≠] 0) (𝓝 (-ε)) := by
      have a : Tendsto (fun y => d y / sing n y - ε + ε * ER * (sing n y)⁻¹) (𝓝[≠] 0)
          (𝓝 (0 - ε + ε * ER * 0)) :=
        (small.sub_const ε).add ((tendsto_inv_atTop_zero.comp (singTop hn)).const_mul _)
      rw [show 0 - ε + ε * ER * 0 = -ε by ring] at a
      refine a.congr' ?_
      filter_upwards [(singTop hn).eventually_gt_atTop 0] with y hy
      simp only [f]
      field_simp
      ring
    have near : ∀ᶠ y in 𝓝[≠] (0 : E n), f y ≤ 0 := by
      filter_upwards [quot.eventually (gt_mem_nhds (neg_lt_zero.mpr pe)),
        (singTop hn).eventually_gt_atTop 0] with y hy py
      by_contra! c
      exact (div_pos c py).not_gt hy
    obtain ⟨δ, pδ, hδ⟩ := Metric.mem_nhdsWithin_iff.mp near
    let r := min (δ / 2) (min (R / 2) ‖x‖)
    have pr : 0 < r := by
      have := norm_pos_iff.mpr nx
      positivity
    have rR : r < R := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self pR)
    have inner (y : E n) (hy : y ≠ 0) (l : ‖y‖ ≤ r) : f y ≤ 0 :=
      hδ ⟨by
        rw [mem_ball, dist_zero_right]
        exact (l.trans (min_le_left _ _)).trans_lt (half_lt_self pδ), hy⟩
    -- the shell
    let A := ball (0 : E n) R \ closedBall 0 r
    have oA : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
    have clA : closure A ⊆ closedBall 0 R ∩ {y | r ≤ ‖y‖} := by
      refine closure_minimal (fun y hy => ⟨ball_subset_closedBall hy.1, ?_⟩)
        (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
      have : ¬ ‖y‖ ≤ r := by simpa using hy.2
      exact (not_le.mp this).le
    have ne0 {y : E n} (h : r ≤ ‖y‖) : y ≠ 0 := norm_pos_iff.mp (pr.trans_le h)
    have cs : ContinuousOn (sing n) {(0 : E n)}ᶜ :=
      fun y hy => (singHarm y hy).1.continuousAt.continuousWithinAt
    have cf : ContinuousOn f (closure A) := by
      have c1 := cd.mono fun y hy => (⟨(clA hy).1, ne0 (clA hy).2⟩ : y ∈ closedBall (0 : E n) R \ {0})
      have c2 := cs.mono fun y hy => (ne0 (clA hy).2 : y ∈ ({(0 : E n)} : Set (E n))ᶜ)
      exact c1.sub (continuousOn_const.mul (c2.sub continuousOn_const))
    have hf : Harm A f := by
      have s1 : A ⊆ ball 0 R \ {0} := fun y hy => ⟨hy.1, ne0 (clA (subset_closure hy)).2⟩
      have s2 : A ⊆ {(0 : E n)}ᶜ := fun y hy => ne0 (clA (subset_closure hy)).2
      exact Maximum.harmSub (harmMono hd s1)
        (harmMul oA (Maximum.harmSub (harmMono singHarm s2) (harmConst ER) oA) ε) oA
    have outer (y : E n) (hy : ‖y‖ = R) : f y = 0 := by
      simp only [f, zero y (by simpa using hy), ER, singNorm (hy.trans hp.symm)]
      ring
    have fx : f x ≤ 0 := by
      by_cases l : ‖x‖ ≤ r
      · exact inner x nx l
      by_cases m : ‖x‖ = R
      · exact (outer x m).le
      have xA : x ∈ A := by
        refine ⟨?_, by simpa using l⟩
        rw [mem_ball, dist_zero_right]
        exact lt_of_le_of_ne (by simpa using hx.1) m
      obtain ⟨z, hz, mz⟩ := (Maximum.elliptic oA (isBounded_ball.subset sdiff_subset) ⟨x, xA⟩
        cf hf).1
      refine (mz (subset_closure xA)).trans ?_
      have hc := clA hz.1
      have nz : z ∉ A := by rw [← oA.interior_eq]; exact hz.2
      by_cases l : ‖z‖ ≤ r
      · exact inner z (ne0 hc.2) l
      · refine (outer z (le_antisymm (by simpa using hc.1) ?_)).le
        by_contra! c
        exact nz ⟨by simpa using c, by simpa using l⟩
    exact sub_nonpos.mp fx
  have lim : Tendsto (fun ε : ℝ => ε * (sing n x - ER)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε * (sing n x - ER)) (𝓝 0) (𝓝 (0 * (sing n x - ER))) :=
      tendsto_id.mul_const _
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ε he => est ε he)

/-- Steps 1 and 2 at the origin. -/
theorem atZero (hn : 2 ≤ n) (op : IsOpen U) (h0 : (0 : E n) ∈ U) (hu : Harm (U \ {0}) u)
    (small : Tendsto (fun x => u x / sing n x) (𝓝[≠] 0) (𝓝 0)) : Extends U 0 u := by
  -- Step 1
  obtain ⟨r, pr, sr⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds h0)
  let R := min r (1 / 2)
  have pR : 0 < R := by positivity
  have sub : closedBall (0 : E n) R ⊆ U := (closedBall_subset_closedBall (min_le_left _ _)).trans sr
  have cu : ContinuousOn u (U \ {0}) := fun x hx => (hu x hx).1.continuousAt.continuousWithinAt
  have sph : sphere (0 : E n) R ⊆ U \ {0} := fun x hx =>
    ⟨sub (sphere_subset_closedBall hx), ne_of_mem_sphere hx pR.ne'⟩
  obtain ⟨w, cw, hw, bw, _⟩ := dirichlet hn 0 pR (cu.mono sph)
  -- Step 2
  have opB : IsOpen (ball (0 : E n) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have cc : closedBall (0 : E n) R \ {0} ⊆ U \ {0} := sdiff_subset_sdiff_left sub
  have hd : Harm (ball 0 R \ {0}) (u - w) := Maximum.harmSub
    (harmMono hu ((sdiff_subset_sdiff_left ball_subset_closedBall).trans cc))
    (harmMono hw sdiff_subset) opB
  have cd : ContinuousOn (u - w) (closedBall 0 R \ {0}) := (cu.mono cc).sub (cw.mono sdiff_subset)
  have wq : Tendsto (fun x => w x / sing n x) (𝓝[≠] 0) (𝓝 0) := by
    have c : Tendsto w (𝓝[≠] 0) (𝓝 (w 0)) :=
      ((hw 0 (mem_ball_self pR)).1.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    simpa [div_eq_mul_inv] using c.mul (tendsto_inv_atTop_zero.comp (singTop hn))
  have dq : Tendsto (fun x => (u - w) x / sing n x) (𝓝[≠] 0) (𝓝 0) := by
    simpa [sub_div] using small.sub wq
  have le1 := below hn pR cd hd (fun x hx => sub_eq_zero.mpr (bw hx).symm) dq
  have le2 := below hn pR cd.neg (harmNeg opB hd)
    (fun x hx => by simp [bw hx]) (by simpa only [Pi.neg_apply, neg_div, neg_zero] using dq.neg)
  have eq (x : E n) (hx : x ∈ closedBall (0 : E n) R \ {0}) : u x = w x := by
    have a := le1 x hx
    have b := le2 x hx
    simp only [Pi.sub_apply, Pi.neg_apply] at a b
    linarith
  classical
  refine ⟨Function.update u 0 (w 0), ?_, fun x hx => Function.update_of_ne hx.2 _ _⟩
  have on1 : Harm (ball 0 R) (Function.update u 0 (w 0)) := by
    refine harmCongr isOpen_ball hw fun x hx => ?_
    by_cases z : x = 0
    · simp [z]
    · rw [Function.update_of_ne z]
      exact eq x ⟨ball_subset_closedBall hx, z⟩
  have on2 : Harm (U \ {0}) (Function.update u 0 (w 0)) :=
    harmCongr (op.sdiff isClosed_singleton) hu fun x hx => Function.update_of_ne hx.2 _ _
  intro x hx
  by_cases z : x = 0
  · exact z ▸ on1 0 (mem_ball_self pR)
  · exact on2 x ⟨hx, z⟩

/-- Translation: `x ↦ x - a` carries punctured neighbourhoods of `a` to those of `0`. -/
lemma shiftNhds (a : E n) : Tendsto (fun x : E n => x - a) (𝓝[≠] a) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : ContinuousAt (fun x : E n => x - a) a := by fun_prop
    simpa [ContinuousAt] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_ne_zero.mpr hx

/-- The general growth condition at any point `a`. -/
theorem growth (hn : 2 ≤ n) (op : IsOpen U) {a : E n} (ha : a ∈ U) (hu : Harm (U \ {a}) u)
    (small : Tendsto (fun x => u x / sing n (x - a)) (𝓝[≠] a) (𝓝 0)) : Extends U a u := by
  let T := fun y : E n => a + (1 : ℝ) • y
  have cT : Continuous T := by unfold T; fun_prop
  have oV : IsOpen (T ⁻¹' U) := op.preimage cT
  have hT := harmAffine (op.sdiff isClosed_singleton) hu a one_ne_zero
  have set : (fun y : E n => a + (1 : ℝ) • y) ⁻¹' (U \ {a}) = T ⁻¹' U \ {0} := by
    ext y; simp [T]
  rw [set] at hT
  have lim : Tendsto T (𝓝[≠] 0) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [T] using (cT.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simpa [T] using hy
  obtain ⟨w, hw, ew⟩ := atZero hn oV (show T 0 ∈ U by simpa [T]) hT
    ((small.comp lim).congr fun y => by simp [T])
  refine ⟨fun x => w (-a + (1 : ℝ) • x), ?_, fun x hx => ?_⟩
  · have := harmAffine oV hw (-a) one_ne_zero
    refine harmMono this fun x hx => ?_
    simpa [T] using hx
  · have m : -a + (1 : ℝ) • x ∈ T ⁻¹' U \ {0} := by
      refine ⟨by simpa [T] using hx.1, ?_⟩
      simpa [neg_add_eq_zero, eq_comm] using hx.2
    simpa using ew m

/-- Step 3. A function that is bounded near `a` satisfies the growth condition. -/
lemma boundedSmall (hn : 2 ≤ n) {a : E n} {W : Set (E n)} (hW : W ∈ 𝓝 a) {M : ℝ}
    (hM : ∀ x ∈ W \ {a}, |u x| ≤ M) :
    Tendsto (fun x => u x / sing n (x - a)) (𝓝[≠] a) (𝓝 0) := by
  have inv : Tendsto (fun x => (sing n (x - a))⁻¹) (𝓝[≠] a) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((singTop hn).comp (shiftNhds a))
  refine isBoundedUnder_le_mul_tendsto_zero (f := u) ⟨M, ?_⟩ inv
  rw [eventually_map]
  filter_upwards [mem_nhdsWithin_of_mem_nhds hW, self_mem_nhdsWithin] with x hx nx
  exact hM x ⟨hx, nx⟩

/-- Step 3. The fundamental singularity is harmonic off `a`, unbounded near `a`, its quotient
with itself is bounded, and it has no harmonic extension. -/
theorem singular (hn : 2 ≤ n) (op : IsOpen U) {a : E n} (ha : a ∈ U) :
    Harm {a}ᶜ (fun x => sing n (x - a)) ∧
    Tendsto (fun x => sing n (x - a)) (𝓝[≠] a) atTop ∧
    (∀ᶠ x in 𝓝[≠] a, |sing n (x - a) / sing n (x - a)| ≤ 1) ∧
    ¬ Extends U a (fun x => sing n (x - a)) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have top : Tendsto (fun x => sing n (x - a)) (𝓝[≠] a) atTop := (singTop hn).comp (shiftNhds a)
  refine ⟨?_, top, Eventually.of_forall fun x => ?_, ?_⟩
  · have := harmAffine isOpen_compl_singleton (singHarm (n := n)) (-a) one_ne_zero
    have s : (fun y : E n => -a + (1 : ℝ) • y) ⁻¹' {0}ᶜ = {a}ᶜ := by
      ext y; simp [eq_comm]
    rw [s] at this
    simpa [neg_add_eq_sub] using this
  · by_cases h : sing n (x - a) = 0 <;> simp [h]
  · rintro ⟨w, hw, ew⟩
    have c : Tendsto w (𝓝[≠] a) (𝓝 (w a)) :=
      (hw a ha).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine not_tendsto_nhds_of_tendsto_atTop top _ (c.congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (op.mem_nhds ha), self_mem_nhdsWithin] with x hx nx
    exact ew ⟨hx, nx⟩

/-- ana.potential.removable.proof. The growth condition removes the singularity; in particular
boundedness near the point does; and the condition cannot be weakened to a bounded quotient. -/
theorem removable (hn : 2 ≤ n) (op : IsOpen U) {a : E n} (ha : a ∈ U) :
    (∀ u, Harm (U \ {a}) u →
      Tendsto (fun x => u x / sing n (x - a)) (𝓝[≠] a) (𝓝 0) → Extends U a u) ∧
    (∀ u, Harm (U \ {a}) u → (∃ W ∈ 𝓝 a, ∃ M : ℝ, ∀ x ∈ W \ {a}, |u x| ≤ M) → Extends U a u) ∧
    (Harm {a}ᶜ (fun x => sing n (x - a)) ∧
      Tendsto (fun x => sing n (x - a)) (𝓝[≠] a) atTop ∧
      (∀ᶠ x in 𝓝[≠] a, |sing n (x - a) / sing n (x - a)| ≤ 1) ∧
      ¬ Extends U a (fun x => sing n (x - a))) :=
  ⟨fun _ hu => growth hn op ha hu,
    fun _ hu ⟨_, hW, _, hM⟩ => growth hn op ha hu (boundedSmall hn hW hM), singular hn op ha⟩

end Arche.Lessons.Potential.Removable
