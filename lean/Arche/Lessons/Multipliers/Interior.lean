import Arche.Lessons.Multipliers.InteriorSmooth

/-!
# Interior regularity for the Laplacian

The certificate of `ana.sobolev.interior-regularity.proof`: step 4, from the bounds for smooth
functions in `InteriorSmooth`.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace Arche.Lessons.Multipliers.Interior
noncomputable section
open Weak InteriorSmooth

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Step 4: smoothing -/

lemma D_Dw {v : Sp n → F} (hv : ContDiff ℝ ∞ v) (w : List (Fin n)) (i : Fin n) :
    D i (Dw w v) = Dw w (D i v) := by
  induction w generalizing v with
  | nil => rfl
  | cons j w ih => rw [Dw, Dw, ih (D_smooth hv j), D_comm hv]

/-- `-Δu = F` on `U` in the sense of distributions. -/
def Solves (U : Set (Sp n)) (u f : Sp n → F) : Prop :=
  ∀ φ : Sp n → ℝ, Test U φ → - ∫ x in U, lap φ x • u x = ∫ x in U, φ x • f x

variable [CompleteSpace F]

omit [CompleteSpace F] in
/-- The derivatives of a smooth function are its weak derivatives. -/
lemma smooth_weak {v : Sp n → F} (hv : ContDiff ℝ ∞ v) (U : Set (Sp n)) (α : Fin n → ℕ) :
    IsWeak U α v (pd α v) := by
  intro φ t
  rw [set_eq (φ := pd α φ) (Dw_test t _).sub, set_eq t.sub, ← word_length, pd, pd]
  generalize word α = w
  induction w generalizing φ with
  | nil => simp [Dw]
  | cons i w ih =>
    rw [Dw, ih _ (t.D i), Dw, List.length_cons, pow_succ, mul_smul]
    congr 1
    have sm := Dw_smooth hv w
    have int {f : Sp n → ℝ} {g : Sp n → F} (hf : Test U f) (hg : ContDiff ℝ ∞ g) :
        Integrable fun x => f x • g x :=
      (hf.smooth.continuous.smul hg.continuous).integrable_of_hasCompactSupport
        (hf.compact.mono fun x hx h => hx (by simp [h]))
    have := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (v := e i) (int (t.D i) sm)
      (int t (D_smooth sm i)) (int t sm) (fun x _ => diff t.smooth x) (fun x _ => diff sm x)
    rw [← D_Dw hv]
    rw [neg_one_smul]
    exact (neg_eq_iff_eq_neg.2 this).symm

/-- The equation holds for the means, inside. -/
lemma mean_lap {U V : Set (Sp n)} (hV : IsOpen V) (s : V ⊆ U) {φ : Sp n → ℝ} {δ : ℝ}
    (h : Test (closedBall 0 δ) φ) {u f : Sp n → F} (hu : L2 V u) (eq : Solves U u f) {x : Sp n}
    (hx : closedBall x δ ⊆ V) :
    lap (mean φ (V.indicator u)) x = - mean φ (V.indicator f) x := by
  have t := shift h hx
  have a := eq _ (t.mono s)
  have tl : tsupport (lap fun y => φ (x - y)) ⊆ V := by
    refine (closure_minimal (fun y hy => ?_) (isClosed_tsupport _)).trans t.sub
    by_contra c
    exact hy (Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport fun a =>
      c (D_support i _ (D_support i _ a)))
  rw [set_eq (tl.trans s), set_eq (t.mono s).sub, ← set_eq tl, ← set_eq t.sub] at a
  rw [mean_ind hV, ← a, neg_neg]
  have b (i) : D i (D i (mean φ (V.indicator u))) x =
      ∫ y in V, D i (D i fun y => φ (x - y)) y • u y := by
    have := congrFun (Dw_mean (h.mono (subset_univ _)) (loc hV hu).2 [i, i]) x
    refine this.trans ?_
    rw [mean_ind hV]
    have r := reflect h.smooth x [i, i]
    simp only [Dw, List.length_cons, List.length_nil, zero_add, one_add_one_eq_two, even_two,
      Even.neg_pow, one_pow, one_smul] at r
    rw [r]; rfl
  simp only [lap, b, Finset.sum_smul]
  exact (integral_finsetSum _ fun i _ => pair ((t.D i).D i) hu).symm

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
lemma Q_sub_le {V : Set (Sp n)} {a b c : Sp n → F} (ha : L2 V a) (hb : L2 V b) (hc : L2 V c) :
    Q V (a - b) ≤ 2 * (Q V (a - c) + Q V (b - c)) := by
  have i1 := (memLp_two_iff_integrable_sq_norm (ha.sub hc).aestronglyMeasurable).1 (ha.sub hc)
  have i2 := (memLp_two_iff_integrable_sq_norm (hb.sub hc).aestronglyMeasurable).1 (hb.sub hc)
  have i0 := (memLp_two_iff_integrable_sq_norm (ha.sub hb).aestronglyMeasurable).1 (ha.sub hb)
  rw [Q, Q, Q, ← integral_add i1 i2, ← integral_const_mul]
  refine integral_mono i0 ((i1.add i2).const_mul 2) fun x => ?_
  have : (a - b) x = (a - c) x - (b - c) x := by simp
  simp only [this]
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ((a - c) x) ((b - c) x)) 2
  nlinarith [sq_nonneg (‖(a - c) x‖ - ‖(b - c) x‖)]

/-- **`ana.sobolev.interior-regularity.proof`.** If `-Δu = F` in the sense of distributions with
`u ∈ L²_loc(U)` and `F ∈ H^k_loc(U)`, then `u ∈ H^{k+2}_loc(U)`, and the norm of `u` in
`H^{k+2}(V)` is bounded by the norms of `F` in `H^k(W)` and of `u` in `L²(W)`. The constant
depends only on `n`, `k`, `V` and `W`. -/
theorem interior_regularity (n k : ℕ) :
    (∀ (U : Set (Sp n)) (u f : Sp n → F), IsOpen U → Hloc 0 U u → Hloc k U f → Solves U u f →
      Hloc (k + 2) U u) ∧
    ∀ V W : Set (Sp n), Inside V W → IsOpen W → ∃ C : ℝ, ∀ (U : Set (Sp n)) (u f : Sp n → F),
      IsOpen U → Inside W U → Hloc 0 U u → Hloc k U f → Solves U u f →
        normH (k + 2) V u ≤ C * (normH k W f + √(Q W u)) := by
  have main : ∀ V W : Set (Sp n), Inside V W → IsOpen W → IsCompact (closure W) → ∃ C : ℝ,
      0 ≤ C ∧ ∀ (U : Set (Sp n)) (u f : Sp n → F),
      IsOpen U → Inside W U → Hloc 0 U u → Hloc k U f → Solves U u f →
        H (k + 2) V u ∧ normH (k + 2) V u ≤ C * (normH k W f + √(Q W u)) := by
    intro V W h hW cW
    obtain ⟨C, C0, hC⟩ := smooth_bound (F := F) k h hW cW
    set B : ℝ := (idx n (k + 2)).card * (C * ((1 + n) ^ k + 1)) with hB
    have B0 : 0 ≤ B := by positivity
    refine ⟨√B, Real.sqrt_nonneg _, fun U u f hU hWU hu hf eq => ?_⟩
    obtain ⟨W₁, h1, h2⟩ := between hWU hU
    obtain ⟨δ, hδ, ball⟩ := h1.compact.exists_cthickening_subset_open h2.isOpen h1.sub
    have inb {x : Sp n} (hx : x ∈ W) : closedBall x δ ⊆ W₁ :=
      (closedBall_subset_cthickening (subset_closure hx) δ).trans ball
    have sW : W ⊆ W₁ := subset_closure.trans h1.sub
    have sV : V ⊆ W := subset_closure.trans h.sub
    have lu : L2 W₁ u := (hu W₁ h2).1
    have lf : L2 W₁ f := (hf W₁ h2).1
    have ex (β : Fin n → ℕ) : ∃ g, ∑ i, β i ≤ k → L2 W₁ g ∧ IsWeak W₁ β f g := by
      by_cases hβ : ∑ i, β i ≤ k
      · obtain ⟨g, hg⟩ := (hf W₁ h2).2 β hβ
        exact ⟨g, fun _ => hg⟩
      · exact ⟨0, fun a => absurd a hβ⟩
    choose G hG using ex
    let ρ := ker n hδ
    have tρ (j) : Test (closedBall 0 δ) (ρ j) := ker_test hδ j
    let v : ℕ → Sp n → F := fun j => mean (ρ j) (W₁.indicator u)
    let g : ℕ → Sp n → F := fun j => mean (ρ j) (W₁.indicator f)
    let γ : (Fin n → ℕ) → ℕ → Sp n → F := fun β j => mean (ρ j) (W₁.indicator (G β))
    have sv (j) : ContDiff ℝ ∞ (v j) :=
      mean_smooth ((tρ j).mono (subset_univ _)) (loc h2.isOpen lu).2
    have sg (j) : ContDiff ℝ ∞ (g j) :=
      mean_smooth ((tρ j).mono (subset_univ _)) (loc h2.isOpen lf).2
    have sγ {β} (hβ : ∑ i, β i ≤ k) (j) : ContDiff ℝ ∞ (γ β j) :=
      mean_smooth ((tρ j).mono (subset_univ _)) (loc h2.isOpen (hG β hβ).1).2
    have e1 (j) : EqOn (lap (v j)) ((-1 : ℝ) • g j) W := fun x hx => by
      simpa using mean_lap h2.isOpen (subset_closure.trans h2.sub) (tρ j) lu eq (inb hx)
    have cnt {w : List (Fin n)} (hw : w.length ≤ k) : ∑ i, w.count i ≤ k := by rwa [count_sum]
    have e2 (j) {w : List (Fin n)} (hw : w.length ≤ k) :
        EqOn (Dw w (lap (v j))) ((-1 : ℝ) • γ (fun i => w.count i) j) W := fun x hx => by
      rw [Dw_congr hW (e1 j) w hx, Dw_smul (sg j), Pi.smul_apply, Pi.smul_apply, Dw_eq w (sg j)]
      congr 1
      exact mean_weak h2.isOpen (tρ j) lf (hG _ (cnt hw)).2 (inb hx)
    have qn (a : Sp n → F) : Q W ((-1 : ℝ) • a) = Q W a := by simp [Q]
    -- the limits on `W`
    have limu : Tendsto (fun j => Q W (v j - u)) atTop (𝓝 0) :=
      mean_lim hδ sW hW h2.isOpen lu
    have limG {β} (hβ : ∑ i, β i ≤ k) : Tendsto (fun j => Q W (γ β j - G β)) atTop (𝓝 0) :=
      mean_lim hδ sW hW h2.isOpen (hG β hβ).1
    have mW : volume.restrict W ≤ volume.restrict W₁ := Measure.restrict_mono_set _ sW
    have luW : L2 W u := lu.mono_measure mW
    have lGW {β} (hβ : ∑ i, β i ≤ k) : L2 W (G β) := (hG β hβ).1.mono_measure mW
    let T : ℕ → ℝ := fun j => (1 + n) ^ k * ∑ β ∈ idx n k, Q W (γ β j - G β) + Q W (v j - u)
    have limT : Tendsto T atTop (𝓝 0) := by
      have := ((tendsto_finsetSum (idx n k) fun β hβ => limG (mem_idx.1 hβ)).const_mul
        ((1 + n : ℝ) ^ k)).add limu
      simpa using this
    -- the means are a Cauchy sequence
    have cauchy (i j) : S (k + 2) (v i - v j) V ≤ C * (2 * (T i + T j)) := by
      refine (hC (v i - v j) ((sv i).sub (sv j))).trans (mul_le_mul_of_nonneg_left ?_ C0)
      have a1 := Q_sub_le (l2 (sv i).continuous cW) (l2 (sv j).continuous cW) luW
      have a2 : S k (lap (v i - v j)) W ≤ (1 + n) ^ k *
          ∑ β ∈ idx n k, 2 * (Q W (γ β i - G β) + Q W (γ β j - G β)) := by
        refine S_le fun w hw => ?_
        have hl : lap (v i - v j) = lap (v i) - lap (v j) := by
          ext x
          simp only [lap, Pi.sub_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [D_sub (sv i) (sv j), D_sub (D_smooth (sv i) a) (D_smooth (sv j) a)]; rfl
        rw [hl, Dw_sub (lap_smooth (sv i)) (lap_smooth (sv j))]
        have : EqOn (Dw w (lap (v i)) - Dw w (lap (v j)))
            ((-1 : ℝ) • (γ (fun a => w.count a) i - γ (fun a => w.count a) j)) W := fun x hx => by
          rw [Pi.sub_apply, e2 i hw hx, e2 j hw hx]; simp; abel
        rw [Q_eqOn hW this, qn]
        refine (Q_sub_le (l2 (sγ (cnt hw) i).continuous cW) (l2 (sγ (cnt hw) j).continuous cW)
          (lGW (cnt hw))).trans ?_
        exact Finset.single_le_sum
          (f := fun β => 2 * (Q W (γ β i - G β) + Q W (γ β j - G β)))
          (fun β _ => by have := Q_nonneg W (γ β i - G β); have := Q_nonneg W (γ β j - G β); positivity)
          (mem_idx.2 (cnt hw))
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at a2
      simp only [T]
      nlinarith
    -- the limits of the derivatives
    have lD (w : List (Fin n)) (j) : L2 V (Dw w (v j)) := l2 (Dw_smooth (sv j) w).continuous h.compact
    have limD (α : Fin n → ℕ) : ∃ a, ∑ i, α i ≤ k + 2 → L2 V a ∧
        Tendsto (fun j => Q V (pd α (v j) - a)) atTop (𝓝 0) := by
      by_cases hα : ∑ i, α i ≤ k + 2; swap
      · exact ⟨0, fun a => absurd a hα⟩
      have := complete (lD (word α)) fun ε hε => by
        have l : Tendsto (fun j => C * (4 * T j)) atTop (𝓝 0) := by
          simpa using (limT.const_mul 4).const_mul C
        obtain ⟨N, hN⟩ := (eventually_atTop.1 (l.eventually_lt_const hε))
        refine ⟨N, fun i hi j hj => ?_⟩
        rw [← Dw_sub (sv i) (sv j)]
        have a := S_ge (k := k + 2) (word α) (by rwa [word_length]) (v i - v j) V
        have := hN i hi
        have := hN j hj
        have := cauchy i j
        nlinarith
      obtain ⟨a, ha⟩ := this
      exact ⟨a, fun _ => ha⟩
    choose A hA using limD
    have luV : L2 V u := luW.mono_measure (Measure.restrict_mono_set _ sV)
    have limuV : Tendsto (fun j => Q V (v j - u)) atTop (𝓝 0) :=
      mean_lim hδ (sV.trans sW) h.isOpen h2.isOpen lu
    have weak {α} (hα : ∑ i, α i ≤ k + 2) : IsWeak V α u (A α) := fun φ t => by
      have a := pair_lim (fun j => l2 (sv j).continuous h.compact) luV limuV (Dw_test t (word α))
      have b := (pair_lim (lD (word α)) (hA α hα).1 (hA α hα).2 t).const_smul
        ((-1 : ℝ) ^ (∑ i, α i))
      refine tendsto_nhds_unique a (b.congr fun j => ?_)
      exact (smooth_weak (sv j) V α φ t).symm
    refine ⟨⟨luV, fun α hα => ⟨A α, (hA α hα).1, weak hα⟩⟩, ?_⟩
    rw [normH_eq h.isOpen fun α hα => ⟨(hA α hα).1, weak hα⟩,
      normH_eq hW fun β hβ => ⟨lGW hβ, (hG β hβ).2.mono sW⟩]
    -- the bound passes to the limit
    have bound (j) : ∑ α ∈ idx n (k + 2), Q V (pd α (v j)) ≤
        B * (∑ β ∈ idx n k, Q W (γ β j) + Q W (v j)) := by
      have a1 : ∑ α ∈ idx n (k + 2), Q V (pd α (v j)) ≤
          ∑ _α ∈ idx n (k + 2), S (k + 2) (v j) V := Finset.sum_le_sum fun α hα =>
        S_ge (k := k + 2) (word α) (by rw [word_length]; exact mem_idx.1 hα) _ _
      rw [Finset.sum_const, nsmul_eq_mul] at a1
      have a2 : S k (lap (v j)) W ≤ (1 + n) ^ k * ∑ β ∈ idx n k, Q W (γ β j) := by
        refine S_le fun w hw => ?_
        rw [Q_eqOn hW (e2 j hw), qn]
        exact Finset.single_le_sum (f := fun β => Q W (γ β j)) (fun β _ => Q_nonneg _ _)
          (mem_idx.2 (cnt hw))
      have a3 : 0 ≤ ∑ β ∈ idx n k, Q W (γ β j) := Finset.sum_nonneg fun β _ => Q_nonneg _ _
      have a4 := Q_nonneg W (v j)
      have a5 : (0 : ℝ) ≤ (1 + n) ^ k := by positivity
      rw [hB, mul_assoc, mul_assoc]
      refine a1.trans (mul_le_mul_of_nonneg_left ((hC _ (sv j)).trans ?_) (by positivity))
      refine mul_le_mul_of_nonneg_left ?_ C0
      nlinarith [mul_nonneg a5 a4]
    have l1 : Tendsto (fun j => ∑ α ∈ idx n (k + 2), Q V (pd α (v j))) atTop
        (𝓝 (∑ α ∈ idx n (k + 2), Q V (A α))) := tendsto_finsetSum _ fun α hα =>
      Q_lim (lD (word α)) (hA α (mem_idx.1 hα)).1 (hA α (mem_idx.1 hα)).2
    have l2' : Tendsto (fun j => B * (∑ β ∈ idx n k, Q W (γ β j) + Q W (v j))) atTop
        (𝓝 (B * (∑ β ∈ idx n k, Q W (G β) + Q W u))) := by
      refine ((tendsto_finsetSum _ fun β hβ => ?_).add
        (Q_lim (fun j => l2 (sv j).continuous cW) luW limu)).const_mul B
      have hβ := mem_idx.1 hβ
      exact Q_lim (fun j => l2 (sγ hβ j).continuous cW) (lGW hβ) (limG hβ)
    have fin := le_of_tendsto_of_tendsto' l1 l2' bound
    have p1 : 0 ≤ ∑ β ∈ idx n k, Q W (G β) := Finset.sum_nonneg fun β _ => Q_nonneg _ _
    calc _ ≤ √(B * (∑ β ∈ idx n k, Q W (G β) + Q W u)) := Real.sqrt_le_sqrt fin
      _ = √B * √(∑ β ∈ idx n k, Q W (G β) + Q W u) := Real.sqrt_mul B0 _
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_add_le_add_sqrt _ _)
        (Real.sqrt_nonneg _)
  constructor
  · intro U u f hU hu hf eq V hV
    obtain ⟨W, h1, h2⟩ := between hV hU
    obtain ⟨C, -, hC⟩ := main V W h1 h2.isOpen h2.compact
    exact (hC U u f hU h2 hu hf eq).1
  · intro V W h hW
    by_cases cW : IsCompact (closure W)
    · obtain ⟨C, -, hC⟩ := main V W h hW cW
      exact ⟨C, fun U u f a b c d e => (hC U u f a b c d e).2⟩
    · exact ⟨0, fun U u f _ b => absurd b.compact cW⟩

end
end Arche.Lessons.Multipliers.Interior
