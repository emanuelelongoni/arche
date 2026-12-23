import Arche.Lessons.ComplexDynamics.FatouJulia
import Arche.Lessons.ComplexDynamics.Mandelbrot

open Filter Topology Set Metric Bornology Function
noncomputable section
namespace Arche.Lessons.ComplexDynamics.Dichotomy
open Mandelbrot (f)

/-- The filled Julia set of `z² + c`: the points with a bounded orbit. -/
def K (c : ℂ) : Set ℂ := {z | IsBounded (range fun n => (f c)^[n] z)}

/-- The polynomial `z² + c`. -/
def quad (c : ℂ) : Polynomial ℂ := .X ^ 2 + .C c

lemma filled (c : ℂ) : K c = FatouJulia.filled (quad c) := by
  have e : (fun w => (quad c).eval w) = f c := by funext w; simp [quad, f]
  ext z
  simp only [K, FatouJulia.filled, FatouJulia.iter, e, mem_ofPred_eq, Mandelbrot.bounded_iff]

/-- The radius of the large disc. -/
def R (c : ℂ) : ℝ := (1 + √(1 + 4 * ‖c‖)) / 2

/-- The large disc. -/
def B (c : ℂ) : Set ℂ := closedBall 0 (R c)

variable {c : ℂ}

lemma R_sq : R c ^ 2 = R c + ‖c‖ := by
  have := Real.sq_sqrt (show 0 ≤ 1 + 4 * ‖c‖ by positivity)
  rw [R]; linarith

lemma one_le_R : 1 ≤ R c := by
  have : 1 ≤ √(1 + 4 * ‖c‖) := Real.one_le_sqrt.mpr (by linarith [norm_nonneg c])
  rw [R]; linarith

lemma mem_B {z : ℂ} : z ∈ B c ↔ ‖z‖ ≤ R c := mem_closedBall_zero_iff

lemma continuous_f : Continuous (f c) := (continuous_pow 2).add continuous_const

/-- Step 1. The distance from the disc is at least doubled. -/
lemma doubles {z : ℂ} (h : R c < ‖z‖) : R c + 2 * (‖z‖ - R c) ≤ ‖f c z‖ := by
  have low := norm_sub_le (f c z) c
  rw [show f c z - c = z ^ 2 from add_sub_cancel_right _ _, norm_pow] at low
  nlinarith [R_sq (c := c), one_le_R (c := c), sq_nonneg (‖z‖ - R c)]

lemma pre_sub {z : ℂ} (h : f c z ∈ B c) : z ∈ B c := by
  rw [mem_B] at *
  by_contra k
  linarith [doubles (not_le.mp k)]

lemma far {z : ℂ} (h : R c < ‖z‖) (n : ℕ) : R c + 2 ^ n * (‖z‖ - R c) ≤ ‖(f c)^[n] z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : 0 < 2 ^ n * (‖z‖ - R c) := mul_pos (by positivity) (sub_pos.mpr h)
    rw [iterate_succ_apply', pow_succ]
    linarith [doubles (c := c) (z := (f c)^[n] z) (by linarith)]

/-- Step 1. `K` is the set of the points whose orbit stays in the disc. -/
lemma mem_K {z : ℂ} : z ∈ K c ↔ ∀ n, (f c)^[n] z ∈ B c := by
  constructor
  · intro h n
    rw [mem_B]
    by_contra k
    have k := not_le.mp k
    obtain ⟨C, hC⟩ := Mandelbrot.bounded_iff.mp h
    refine Mandelbrot.unbounded (u := fun m => (f c)^[m] ((f c)^[n] z))
      (tendsto_atTop_mono (far k) (tendsto_atTop_add_const_left _ _
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (sub_pos.mpr k)))) ?_
    exact Mandelbrot.bounded_iff.mpr ⟨C, fun m => by rw [← iterate_add_apply]; exact hC _⟩
  · exact fun h => Mandelbrot.bounded_iff.mpr ⟨R c, fun n => mem_B.mp (h n)⟩

/-- The preimages of the disc. -/
def A (c : ℂ) (n : ℕ) : Set ℂ := (f c)^[n] ⁻¹' B c

lemma K_eq : K c = ⋂ n, A c n := by
  ext z; rw [mem_K, mem_iInter]; rfl

lemma A_succ (n : ℕ) : A c (n + 1) = f c ⁻¹' A c n := rfl

lemma A_anti : Antitone (A c) := antitone_nat_of_succ_le fun n z h => by
  have h : (f c)^[n + 1] z ∈ B c := h
  rw [iterate_succ_apply'] at h
  exact pre_sub h

lemma A_closed (n : ℕ) : IsClosed (A c n) :=
  isClosed_closedBall.preimage (continuous_f.iterate n)

lemma A_zero : A c 0 = B c := rfl

lemma A_compact (n : ℕ) : IsCompact (A c n) := by
  refine (isCompact_closedBall 0 (R c)).of_isClosed_subset (A_closed n) ?_
  have := A_anti (c := c) (Nat.zero_le n)
  rwa [A_zero] at this

lemma K_compact : IsCompact (K c) := by
  rw [K_eq]
  exact (A_compact 0).of_isClosed_subset (isClosed_iInter A_closed) (iInter_subset _ 0)

/-- `f` is a closed map, since `|f(z)| → ∞` for `|z| → ∞`. -/
lemma closedMap : IsClosedMap (f c) := by
  have t : Tendsto (fun z : ℂ => ‖f c z‖) (cocompact ℂ) atTop := by
    have h : Tendsto (fun z : ℂ => ‖z‖ ^ 2 - ‖c‖) (cocompact ℂ) atTop :=
      tendsto_atTop_add_const_right _ _
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℂ)))
    refine tendsto_atTop_mono (fun z => ?_) h
    have := norm_sub_le (f c z) c
    rw [show f c z - c = z ^ 2 from add_sub_cancel_right _ _, norm_pow] at this
    linarith
  refine (isProperMap_iff_tendsto_cocompact.mpr ⟨continuous_f, ?_⟩).isClosedMap
  exact tendsto_norm_atTop_iff_cobounded.mp t |>.mono_right (cobounded_eq_cocompact (α := ℂ)).le

lemma even (z : ℂ) : f c (-z) = f c z := by simp [f]

lemma twoToOne {z w : ℂ} (h : f c z = f c w) : w = z ∨ w = -z :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel h).symm

lemma onto (w : ℂ) : ∃ z, f c z = w := by
  obtain ⟨z, hz⟩ := IsSquare.exists_sq _ (IsAlgClosed.isSquare (w - c))
  exact ⟨z, by rw [f, ← hz, sub_add_cancel]⟩

/-- Step 2, for the part that contains `0`. -/
lemma halves {E u v : Set ℂ} (cE : IsClosed E) (hE : IsPreconnected E) (hc : c ∈ E)
    (hu : IsClosed u) (hv : IsClosed v) (cover : f c ⁻¹' E ⊆ u ∪ v) (dis : Disjoint u v)
    (zero : (0 : ℂ) ∈ u) : f c ⁻¹' E ⊆ u := by
  have cF : IsClosed (f c ⁻¹' E) := cE.preimage continuous_f
  have sym {z : ℂ} (hz : z ∈ f c ⁻¹' E) : -z ∈ f c ⁻¹' E := by
    rw [mem_preimage, even]; exact hz
  let S₁ := f c ⁻¹' E ∩ u
  let S₂ := f c ⁻¹' E ∩ v
  let T₁ := S₁ ∩ Neg.neg ⁻¹' S₁
  let T₂ := S₂ ∪ Neg.neg ⁻¹' S₂
  have cT₁ : IsClosed T₁ := (cF.inter hu).inter ((cF.inter hu).preimage continuous_neg)
  have cT₂ : IsClosed T₂ := (cF.inter hv).union ((cF.inter hv).preimage continuous_neg)
  have rest {z : ℂ} (h₁ : z ∈ T₁) (h₂ : z ∈ T₂) : False := by
    rcases h₂ with h | h
    · exact disjoint_left.mp dis h₁.1.2 h.2
    · exact disjoint_left.mp dis h₁.2.2 h.2
  have sT₂ {z : ℂ} (h : z ∈ T₂) : -z ∈ T₂ := by
    rcases h with h | h
    · exact .inr (by rw [mem_preimage, neg_neg]; exact h)
    · exact .inl h
  have dT : Disjoint (f c '' T₁) (f c '' T₂) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    rcases twoToOne e with rfl | rfl
    · exact rest hz hw
    · exact rest hz (sT₂ hw)
  have covE : E ⊆ f c '' T₁ ∪ f c '' T₂ := by
    intro w hw
    obtain ⟨z, rfl⟩ := onto (c := c) w
    have hz : z ∈ f c ⁻¹' E := hw
    by_cases h : z ∈ T₂
    · exact .inr ⟨z, h, rfl⟩
    · refine .inl ⟨z, ⟨⟨hz, (cover hz).resolve_right fun k => h (.inl ⟨hz, k⟩)⟩,
        sym hz, (cover (sym hz)).resolve_right fun k => h (.inr ⟨sym hz, k⟩)⟩, rfl⟩
  have f0 : f c 0 = c := by simp [f]
  have z0 : (0 : ℂ) ∈ f c ⁻¹' E := by rw [mem_preimage, f0]; exact hc
  have c1 : c ∈ f c '' T₁ := ⟨0, ⟨⟨z0, zero⟩, by rw [mem_preimage, neg_zero]; exact ⟨z0, zero⟩⟩, f0⟩
  have all : E ⊆ f c '' T₁ := by
    refine ((isPreconnected_iff_subset_of_disjoint_closed.mp hE) _ _ (closedMap _ cT₁)
      (closedMap _ cT₂) covE (by rw [dT.inter_eq, inter_empty])).resolve_right fun k => ?_
    exact disjoint_left.mp dT c1 (k hc)
  intro z hz
  refine (cover hz).resolve_right fun k => ?_
  exact disjoint_left.mp dT (all hz) ⟨z, .inl ⟨hz, k⟩, rfl⟩

/-- Step 2. The preimage of a closed connected set that contains `c` is connected. -/
lemma preimage {E : Set ℂ} (cE : IsClosed E) (hE : IsPreconnected E) (hc : c ∈ E) :
    IsPreconnected (f c ⁻¹' E) := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (cE.preimage continuous_f)]
  intro u v hu hv cover dis
  have z0 : (0 : ℂ) ∈ f c ⁻¹' E := by rw [mem_preimage]; simpa [f] using hc
  rcases cover z0 with h | h
  · exact .inl (halves cE hE hc hu hv cover dis h)
  · exact .inr (halves cE hE hc hv hu (by rwa [union_comm]) dis.symm h)

/-- Step 3. A decreasing sequence of compact connected sets has a connected intersection. -/
lemma nested {C : ℕ → Set ℂ} (anti : Antitone C) (hC : ∀ n, IsCompact (C n))
    (con : ∀ n, IsPreconnected (C n)) : IsPreconnected (⋂ n, C n) := by
  have cl : IsClosed (⋂ n, C n) := isClosed_iInter fun n => (hC n).isClosed
  have cpt : IsCompact (⋂ n, C n) := (hC 0).of_isClosed_subset cl (iInter_subset _ 0)
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed cl]
  intro u v hu hv cover dis
  obtain ⟨O₁, O₂, o₁, o₂, h₁, h₂, dO⟩ := SeparatedNhds.of_isCompact_isCompact (cpt.inter_right hu)
    (cpt.inter_right hv) (dis.mono inter_subset_right inter_subset_right)
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact (V := C) (U := O₁ ∪ O₂)
    anti.directed_ge hC ((o₁.union o₂).mem_nhdsSet.mpr fun x hx =>
      (cover hx).imp (fun h => h₁ ⟨hx, h⟩) fun h => h₂ ⟨hx, h⟩)
  rcases isPreconnected_iff_subset_of_disjoint.mp (con n) O₁ O₂ o₁ o₂ hn
    (by rw [dO.inter_eq, inter_empty]) with h | h
  · exact .inl fun x hx => (cover hx).resolve_right fun k =>
      disjoint_left.mp dO (h (mem_iInter.mp hx n)) (h₂ ⟨hx, k⟩)
  · exact .inr fun x hx => (cover hx).resolve_left fun k =>
      disjoint_left.mp dO (h₁ ⟨hx, k⟩) (h (mem_iInter.mp hx n))

/-- Part (a). -/
lemma connected (h : (0 : ℂ) ∈ K c) : IsConnected (K c) := by
  have hc (n : ℕ) : c ∈ A c n := by
    have := mem_K.mp h (n + 1)
    rwa [iterate_succ_apply, show f c 0 = c by simp [f]] at this
  refine ⟨⟨0, h⟩, ?_⟩
  rw [K_eq]
  refine nested A_anti A_compact fun n => ?_
  induction n with
  | zero => rw [A_zero]; exact (convex_closedBall (0 : ℂ) (R c)).isPreconnected
  | succ n ih => rw [A_succ]; exact preimage (A_closed n) ih (hc n)

/-- Step 4. The numerical estimate. -/
lemma gap (h : (5 + 2 * √5) / 4 < ‖c‖) : 1 / 4 < ‖c‖ - R c := by
  have s : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s0 := Real.sqrt_nonneg 5
  have : √(1 + 4 * ‖c‖) < 2 * ‖c‖ - 3 / 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  rw [R]; linarith

/-- What step 4 gives: two contractions of the disc, which are the inverse branches of `f`. -/
structure Branches (c : ℂ) where
  g : Bool → ℂ → ℂ
  κ : ℝ
  pos : 0 ≤ κ
  lt : κ < 1
  inside : ∀ b, ∀ w ∈ B c, g b w ∈ B c
  right : ∀ b, ∀ w ∈ B c, f c (g b w) = w
  cover : ∀ z, f c z ∈ B c → ∃ b, z = g b (f c z)
  apart : ∀ a b, ∀ w ∈ B c, ∀ w' ∈ B c, g a w = g b w' → a = b
  lip : ∀ b, ∀ w ∈ B c, ∀ w' ∈ B c, ‖g b w - g b w'‖ ≤ κ * ‖w - w'‖

/-- Step 4. A holomorphic square root of `w - c` on the open disc of the radius `|c|`, which
contains the closed disc. The values `1 - w/c` lie in the right half-plane. -/
lemma root (c0 : c ≠ 0) : ∃ g : ℂ → ℂ, ∀ w ∈ ball (0 : ℂ) ‖c‖, g w ^ 2 = w - c ∧
    DifferentiableAt ℂ g w := by
  obtain ⟨d, hd⟩ := IsSquare.exists_sq _ (IsAlgClosed.isSquare (-c))
  refine ⟨fun w => d * Complex.exp (Complex.log (1 - w / c) / 2), fun w hw => ?_⟩
  have small : ‖w / c‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr c0)]; exact mem_ball_zero_iff.mp hw
  have half : 1 - w / c ∈ Complex.slitPlane := by
    left
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm (w / c)]
  constructor
  · rw [mul_pow, ← hd, ← Complex.exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * (Complex.log (1 - w / c) / 2) = Complex.log (1 - w / c) by push_cast; ring,
      Complex.exp_log (Complex.slitPlane_ne_zero half)]
    field_simp
    ring
  · have : DifferentiableAt ℂ (fun w => 1 - w / c) w := by fun_prop
    exact ((this.clog half).div_const 2).cexp.const_mul d

/-- Step 4. The estimate for the root, with the bound for its derivative along segments. -/
lemma contraction (h : (5 + 2 * √5) / 4 < ‖c‖) : ∃ g : ℂ → ℂ, ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
    (∀ w ∈ B c, g w ^ 2 = w - c) ∧
    ∀ w ∈ B c, ∀ w' ∈ B c, ‖g w - g w'‖ ≤ κ * ‖w - w'‖ := by
  have hδ := gap h
  obtain ⟨g, hg⟩ := root (c := c) (norm_pos_iff.mp (by linarith [one_le_R (c := c)]))
  have sub : B c ⊆ ball 0 ‖c‖ := closedBall_subset_ball (by linarith)
  set δ := ‖c‖ - R c with hδ'
  have sδ : 1 / 2 < √δ := Real.lt_sqrt_of_sq_lt (by linarith)
  have low (w : ℂ) (hw : w ∈ B c) : √δ ≤ ‖g w‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [← norm_pow, (hg w (sub hw)).1, norm_sub_rev]
    linarith [norm_sub_norm_le c w, mem_B.mp hw]
  have ds (w : ℂ) (hw : w ∈ B c) : ‖deriv g w‖ ≤ 1 / (2 * √δ) := by
    have d := (hg w (sub hw)).2.hasDerivAt.pow 2
    have near : (fun w => g w ^ 2) =ᶠ[𝓝 w] fun w => w - c :=
      eventually_of_mem (isOpen_ball.mem_nhds (sub hw)) fun x hx => (hg x hx).1
    have e : 2 * g w * deriv g w = 1 := by
      have := d.unique (((hasDerivAt_id w).sub_const c).congr_of_eventuallyEq near)
      simpa using this
    have n : 2 * ‖g w‖ * ‖deriv g w‖ = 1 := by simpa using congrArg norm e
    rw [le_div_iff₀ (by linarith)]
    nlinarith [low w hw, norm_nonneg (deriv g w)]
  refine ⟨g, 1 / (2 * √δ), by positivity, ?_, fun w hw => (hg w (sub hw)).1, fun w hw w' hw' => ?_⟩
  · rw [div_lt_one (by linarith)]; linarith
  · exact (convex_closedBall 0 (R c)).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hg x (sub hx)).2) ds hw' hw

/-- Step 4. -/
lemma branches (h : (5 + 2 * √5) / 4 < ‖c‖) : Nonempty (Branches c) := by
  obtain ⟨g, κ, pos, lt, sq, lip⟩ := contraction h
  have hδ := gap h
  let G : Bool → ℂ → ℂ := fun b w => bif b then -g w else g w
  have Gsq (b : Bool) (w : ℂ) (hw : w ∈ B c) : G b w ^ 2 = w - c := by
    cases b
    · exact sq w hw
    · exact (neg_sq _).trans (sq w hw)
  have right (b : Bool) (w : ℂ) (hw : w ∈ B c) : f c (G b w) = w := by
    rw [f, Gsq b w hw, sub_add_cancel]
  have nz (w : ℂ) (hw : w ∈ B c) : g w ≠ 0 := by
    intro e
    have := sq w hw
    rw [e, zero_pow two_ne_zero] at this
    rw [sub_eq_zero.mp this.symm, mem_B] at hw
    linarith
  refine ⟨⟨G, κ, pos, lt, fun b w hw => pre_sub (by rwa [right b w hw]), right, ?_, ?_, ?_⟩⟩
  · intro z hz
    rcases twoToOne (right false _ hz) with e | e
    · exact ⟨false, e⟩
    · exact ⟨true, e⟩
  · intro a b w hw w' hw' e
    have : w = w' := by rw [← right a w hw, e, right b w' hw']
    subst this
    have : g w ≠ -g w := fun e => nz w hw (self_eq_neg.mp e)
    cases a <;> cases b
    · rfl
    · exact absurd e this
    · exact absurd e.symm this
    · rfl
  · intro b w hw w' hw'
    cases b
    · exact lip w hw w' hw'
    · have e : G true w - G true w' = -(g w - g w') := by simp only [G, Bool.cond_true]; ring
      rw [e, norm_neg]
      exact lip w hw w' hw'

/-- The shift of the sequences. The place `n` of `s : ℕ → Bool` holds `s_{n+1}`. -/
def σ (s : ℕ → Bool) : ℕ → Bool := fun n => s (n + 1)

/-- The composite `g_{s 0} g_{s 1} ⋯ g_{s (n-1)}`. -/
def word (g : Bool → ℂ → ℂ) : ℕ → (ℕ → Bool) → ℂ → ℂ
  | 0, _, w => w
  | n + 1, s, w => g (s 0) (word g n (σ s) w)

lemma word_last (g : Bool → ℂ → ℂ) (n : ℕ) (s : ℕ → Bool) (w : ℂ) :
    word g (n + 1) s w = word g n s (g (s n) w) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [word, ih]; rfl

lemma word_congr (g : Bool → ℂ → ℂ) {n : ℕ} {s t : ℕ → Bool} (h : ∀ k < n, s k = t k) (w : ℂ) :
    word g n s w = word g n t w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [word_last, word_last, h n n.lt_succ_self, ih fun k hk => h k (hk.trans n.lt_succ_self)]

section coding
variable (G : Branches c)

lemma word_inside (n : ℕ) (s : ℕ → Bool) {w : ℂ} (hw : w ∈ B c) : word G.g n s w ∈ B c := by
  induction n generalizing s with
  | zero => exact hw
  | succ n ih => exact G.inside _ _ (ih _)

lemma word_lip (n : ℕ) (s : ℕ → Bool) {w w' : ℂ} (hw : w ∈ B c) (hw' : w' ∈ B c) :
    ‖word G.g n s w - word G.g n s w'‖ ≤ G.κ ^ n * ‖w - w'‖ := by
  induction n generalizing s with
  | zero => simp [word]
  | succ n ih =>
    calc _ ≤ G.κ * ‖word G.g n (σ s) w - word G.g n (σ s) w'‖ :=
          G.lip _ _ (word_inside G n _ hw) _ (word_inside G n _ hw')
      _ ≤ G.κ * (G.κ ^ n * ‖w - w'‖) := mul_le_mul_of_nonneg_left (ih _) G.pos
      _ = _ := by ring

/-- Step 5. The set `B_n(s) = g_{s 0} ⋯ g_{s (n-1)}(B)`. -/
def cell (s : ℕ → Bool) (n : ℕ) : Set ℂ := word G.g n s '' B c

lemma cell_sub (s : ℕ → Bool) (n : ℕ) : cell G s (n + 1) ⊆ cell G s n := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨G.g (s n) w, G.inside _ _ hw, (word_last _ _ _ _).symm⟩

lemma cell_small {s : ℕ → Bool} {n : ℕ} {z z' : ℂ} (h : z ∈ cell G s n) (h' : z' ∈ cell G s n) :
    ‖z - z'‖ ≤ G.κ ^ n * (2 * R c) := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  refine (word_lip G n s hw hw').trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg G.pos n))
  linarith [norm_sub_le w w', mem_B.mp hw, mem_B.mp hw']

lemma g_continuousOn (b : Bool) : ContinuousOn (G.g b) (B c) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨G.κ, G.pos⟩) fun x hx y hy => ?_).continuousOn
  rw [dist_eq_norm, dist_eq_norm]
  exact G.lip b x hx y hy

lemma word_continuousOn (n : ℕ) (s : ℕ → Bool) : ContinuousOn (word G.g n s) (B c) := by
  induction n generalizing s with
  | zero => exact continuousOn_id
  | succ n ih => exact (g_continuousOn G _).comp (ih _) fun w hw => word_inside G n _ hw

lemma cell_compact (s : ℕ → Bool) (n : ℕ) : IsCompact (cell G s n) :=
  (isCompact_closedBall _ _).image_of_continuousOn (word_continuousOn G n s)

lemma zero_mem : (0 : ℂ) ∈ B c := by
  rw [mem_B, norm_zero]; linarith [one_le_R (c := c)]

lemma common (s : ℕ → Bool) : ∃ z, ∀ n, z ∈ cell G s n := by
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (cell G s)
    (cell_sub G s) (fun n => ⟨_, 0, zero_mem, rfl⟩) (cell_compact G s 0)
    fun n => (cell_compact G s n).isClosed
  exact ⟨z, mem_iInter.mp hz⟩

/-- Step 5. The common point of the sets `B_n(s)`. -/
def π (s : ℕ → Bool) : ℂ := (common G s).choose

lemma π_mem (s : ℕ → Bool) (n : ℕ) : π G s ∈ cell G s n := (common G s).choose_spec n

lemma sizes : Tendsto (fun n => G.κ ^ n * (2 * R c)) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one G.pos G.lt).mul_const (2 * R c)

/-- The sets `B_n(s)` have only one common point. -/
lemma only {s : ℕ → Bool} {z : ℂ} (h : ∀ n, z ∈ cell G s n) : z = π G s := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  exact ge_of_tendsto' (sizes G) fun n => cell_small G (h n) (π_mem G s n)

/-- Step 5. The map `f` is the shift in the new description. -/
lemma conj (s : ℕ → Bool) : f c (π G s) = π G (σ s) := by
  refine only G fun n => ?_
  obtain ⟨w, hw, e⟩ := π_mem G s (n + 1)
  rw [← e, word, G.right _ _ (word_inside G n _ hw)]
  exact ⟨w, hw, rfl⟩

lemma conj_iter (s : ℕ → Bool) (n : ℕ) : (f c)^[n] (π G s) = π G fun k => s (k + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, conj]
    congr 1; funext k; simp only [σ]; congr 1; ring

lemma π_B (s : ℕ → Bool) : π G s ∈ B c := by
  obtain ⟨w, hw, e⟩ := π_mem G s 0
  rw [← e]; exact hw

lemma π_K (s : ℕ → Bool) : π G s ∈ K c :=
  mem_K.mpr fun n => by rw [conj_iter]; exact π_B G _

lemma π_continuous : Continuous (π G) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := ((sizes G).eventually_lt_const hε).exists
  have near : ∀ᶠ t in 𝓝 s, ∀ k ∈ Finset.range n, t k = s k := by
    rw [eventually_all_finset]
    exact fun k _ => ((continuous_apply k).tendsto s).eventually
      (p := fun b => b = s k) (by rw [nhds_discrete]; exact rfl)
  filter_upwards [near] with t ht
  rw [Real.dist_0_eq_abs, abs_norm]
  refine (cell_small G (s := s) ?_ (π_mem G s n)).trans_lt hn
  obtain ⟨w, hw, e⟩ := π_mem G t n
  exact ⟨w, hw, by rw [← e, word_congr G.g fun k hk => ht k (Finset.mem_range.mpr hk)]⟩

lemma π_injective : Injective (π G) := by
  intro s t e
  funext n
  have h := congrArg (f c)^[n] e
  rw [conj_iter, conj_iter] at h
  obtain ⟨w, hw, a⟩ := π_mem G (fun k => s (k + n)) 1
  obtain ⟨w', hw', b⟩ := π_mem G (fun k => t (k + n)) 1
  have := G.apart (s (0 + n)) (t (0 + n)) w hw w' hw' (a.trans (h.trans b.symm))
  rwa [zero_add] at this

lemma π_surjective {z : ℂ} (hz : z ∈ K c) : ∃ s, π G s = z := by
  have hz := mem_K.mp hz
  have ex (n : ℕ) : ∃ b, (f c)^[n] z = G.g b ((f c)^[n + 1] z) := by
    rw [iterate_succ_apply']
    exact G.cover _ (by rw [← iterate_succ_apply' (f c)]; exact hz (n + 1))
  choose s hs using ex
  have e (n : ℕ) : z = word G.g n s ((f c)^[n] z) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [word_last, ← hs n]; exact ih
  exact ⟨s, (only G fun n => ⟨_, hz n, (e n).symm⟩).symm⟩

/-- Step 5. The coding is a homeomorphism, since the space of the sequences is compact. -/
def coding : (ℕ → Bool) ≃ₜ K c :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun s => (⟨π G s, π_K G s⟩ : K c))
      ⟨fun s t e => π_injective G (congrArg Subtype.val e), fun z => by
        obtain ⟨s, hs⟩ := π_surjective G z.2
        exact ⟨s, Subtype.ext hs⟩⟩)
    ((π_continuous G).subtype_mk _)

end coding

/-- In the space of the sequences only sets with at most one point are connected. -/
lemma dust {S : Set (ℕ → Bool)} (h : IsPreconnected S) : S.Subsingleton := by
  intro s hs t ht
  funext n
  let O : Set (ℕ → Bool) := (fun u => u n) ⁻¹' {s n}
  have hO : IsClopen O := (isClopen_discrete {s n}).preimage (continuous_apply n)
  have : S ⊆ O := (isPreconnected_iff_subset_of_disjoint.mp h O Oᶜ hO.isOpen hO.compl.isOpen
    (fun u _ => em _) (by rw [inter_compl_self, inter_empty])).resolve_right fun k => k hs rfl
  exact (show t n = s n from this ht).symm

lemma points (H : (ℕ → Bool) ≃ₜ K c) {S : Set ℂ} (hS : S ⊆ K c) (h : IsPreconnected S) :
    S.Subsingleton := by
  have e : S = Subtype.val '' ((↑) ⁻¹' S : Set (K c)) := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hS]
  have h' : IsPreconnected ((↑) ⁻¹' S : Set (K c)) :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.mp (e ▸ h)
  have d := dust (h'.image H.symm H.symm.continuous.continuousOn)
  intro x hx y hy
  have := d ⟨⟨x, hS hx⟩, hx, rfl⟩ ⟨⟨y, hS hy⟩, hy, rfl⟩
  exact congrArg Subtype.val (H.symm.injective this)

/-- A compact set with only trivial connected subsets is its own boundary. -/
lemma boundary (h : ∀ S ⊆ K c, IsPreconnected S → S.Subsingleton) : frontier (K c) = K c := by
  rw [K_compact.isClosed.frontier_eq, sdiff_eq_left, disjoint_right]
  intro z hz _
  obtain ⟨r, hr, sub⟩ := isOpen_iff.mp isOpen_interior z hz
  have s := h _ (sub.trans interior_subset) (convex_ball z r).isPreconnected
  have m : z + (r / 2 : ℝ) ∈ ball z r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have := s m (mem_ball_self hr)
  rw [add_eq_left, Complex.ofReal_eq_zero] at this
  exact (half_pos hr).ne' this

/-- ana.complex-dynamics.dichotomy.proof. Parts (a) and (b). The set `K c` is the filled Julia set
of the polynomial `z² + c`, and the Julia set is its boundary. -/
theorem dichotomy (c : ℂ) :
    K c = FatouJulia.filled (quad c) ∧
    ((0 : ℂ) ∈ K c → IsConnected (K c)) ∧
    ((5 + 2 * √5) / 4 < ‖c‖ →
      (∃ H : (ℕ → Bool) ≃ₜ K c, ∀ s : ℕ → Bool, f c (H s) = H fun n => s (n + 1)) ∧
      K c = FatouJulia.julia (quad c) ∧
      ∀ S ⊆ K c, IsConnected S → S.Subsingleton) := by
  refine ⟨filled c, connected, fun h => ?_⟩
  obtain ⟨G⟩ := branches h
  have p : ∀ S ⊆ K c, IsPreconnected S → S.Subsingleton := fun S => points (coding G)
  refine ⟨⟨coding G, conj G⟩, ?_, fun S hS hc => p S hS hc.isPreconnected⟩
  rw [FatouJulia.julia, ← filled, boundary p]

end Arche.Lessons.ComplexDynamics.Dichotomy
