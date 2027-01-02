import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# One step decides

Certificate for `top.fixed.one-step-decides.proof`: two increasing functions that move every positive
number closer to zero are matched by exactly one increasing bijection with a prescribed first step.
-/

namespace Arche.Lessons.Next.N14Fixed.OneStep

open Set Filter Topology Function

/-- The assumptions on `f` and `a`: continuous, strictly increasing, `f 0 = 0`, and `f x < x` for
`0 < x ≤ a`. That `f` maps `[0, a]` to itself follows (`Down.maps`). -/
structure Down (a : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < a
  cont : ContinuousOn f (Icc 0 a)
  mono : StrictMonoOn f (Icc 0 a)
  zero : f 0 = 0
  lt : ∀ x, 0 < x → x ≤ a → f x < x

/-- `h` is an increasing bijection from `[c, d]` to `[c', d']`. -/
def IncBij (h : ℝ → ℝ) (c d c' d' : ℝ) : Prop :=
  StrictMonoOn h (Icc c d) ∧ BijOn h (Icc c d) (Icc c' d')

variable {a b : ℝ} {f g h₀ : ℝ → ℝ}

theorem IncBij.left {h : ℝ → ℝ} {c d c' d' : ℝ} (H : IncBij h c d c' d') (hc : c ≤ d) : h c = c' := by
  have h1 := H.2.mapsTo (left_mem_Icc.2 hc)
  obtain ⟨y, hy, e⟩ := H.2.surjOn (left_mem_Icc.2 (h1.1.trans h1.2))
  have := H.1.monotoneOn (left_mem_Icc.2 hc) hy hy.1
  exact le_antisymm (this.trans e.le) h1.1

theorem IncBij.right {h : ℝ → ℝ} {c d c' d' : ℝ} (H : IncBij h c d c' d') (hc : c ≤ d) : h d = d' := by
  have h1 := H.2.mapsTo (right_mem_Icc.2 hc)
  obtain ⟨y, hy, e⟩ := H.2.surjOn (right_mem_Icc.2 (h1.1.trans h1.2))
  have := H.1.monotoneOn hy (right_mem_Icc.2 hc) hy.2
  exact le_antisymm h1.2 (e.symm.le.trans this)

namespace Down

theorem mem_top (F : Down a f) : a ∈ Icc 0 a := ⟨F.pos.le, le_rfl⟩

theorem maps (F : Down a f) : MapsTo f (Icc 0 a) (Icc 0 a) := by
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, F.zero]; exact ⟨le_rfl, F.pos.le⟩
  · refine ⟨?_, (F.lt x h hx.2).le.trans hx.2⟩
    rw [← F.zero]
    exact F.mono.monotoneOn ⟨le_rfl, F.pos.le⟩ hx hx.1

theorem fpos (F : Down a f) {x : ℝ} (hx : 0 < x) (hxa : x ≤ a) : 0 < f x := by
  have := F.mono ⟨le_rfl, F.pos.le⟩ ⟨hx.le, hxa⟩ hx
  rwa [F.zero] at this

theorem iter_mem (F : Down a f) (n : ℕ) : MapsTo f^[n] (Icc 0 a) (Icc 0 a) := F.maps.iterate n

theorem iter_mono (F : Down a f) (n : ℕ) : StrictMonoOn f^[n] (Icc 0 a) := by
  induction n with
  | zero => exact strictMonoOn_id
  | succ n ih =>
    rw [iterate_succ']
    exact F.mono.comp ih (F.iter_mem n)

/-- Step 1: all `a_n` are positive (and at most `a`). -/
theorem orbit (F : Down a f) (n : ℕ) : 0 < f^[n] a ∧ f^[n] a ≤ a := by
  refine ⟨?_, (F.iter_mem n F.mem_top).2⟩
  induction n with
  | zero => exact F.pos
  | succ n ih =>
    rw [iterate_succ_apply']
    exact F.fpos ih (F.iter_mem n F.mem_top).2

/-- Step 1: `a_{n+1} < a_n`. -/
theorem orbit_lt (F : Down a f) (n : ℕ) : f^[n + 1] a < f^[n] a := by
  rw [iterate_succ_apply']
  exact F.lt _ (F.orbit n).1 (F.orbit n).2

theorem orbit_anti (F : Down a f) : Antitone fun n => f^[n] a :=
  antitone_nat_of_succ_le fun n => (F.orbit_lt n).le

/-- Step 1: the limit of `a_n` is a fixed point of `f`, so it is `0`. -/
theorem orbit_lim (F : Down a f) : Tendsto (fun n => f^[n] a) atTop (𝓝 0) := by
  have hb : BddBelow (range fun n => f^[n] a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (F.orbit n).1.le⟩
  have hl := tendsto_atTop_ciInf F.orbit_anti hb
  set L := ⨅ n, f^[n] a
  have hL : L ∈ Icc 0 a :=
    isClosed_Icc.mem_of_tendsto hl (Eventually.of_forall fun n => F.iter_mem n F.mem_top)
  have h1 : Tendsto (fun n => f (f^[n] a)) atTop (𝓝 (f L)) :=
    (F.cont L hL).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun n => F.iter_mem n F.mem_top⟩)
  have h2 : Tendsto (fun n => f (f^[n] a)) atTop (𝓝 L) := by
    have := hl.comp (tendsto_add_atTop_nat 1)
    simpa only [comp_def, iterate_succ_apply'] using this
  have hfix : f L = L := tendsto_nhds_unique h1 h2
  rcases hL.1.eq_or_lt with h | h
  · rwa [← h] at hl
  · exact absurd hfix (F.lt L h hL.2).ne

theorem sub (F : Down a f) : Ioc (f a) a ⊆ Icc 0 a := fun _ hz =>
  ⟨(F.fpos F.pos le_rfl).le.trans hz.1.le, hz.2⟩

/-- Step 1: `f^n` maps `(a_1, a_0]` bijectively onto `(a_{n+1}, a_n]`. -/
theorem step_bij (F : Down a f) (n : ℕ) :
    BijOn f^[n] (Ioc (f a) a) (Ioc (f^[n + 1] a) (f^[n] a)) := by
  have hfa := F.maps F.mem_top
  refine ⟨fun z hz => ⟨?_, ?_⟩, (F.iter_mono n).injOn.mono F.sub, ?_⟩
  · rw [iterate_succ_apply]
    exact F.iter_mono n hfa (F.sub hz) hz.1
  · exact (F.iter_mono n).monotoneOn (F.sub hz) F.mem_top hz.2
  · rw [iterate_succ_apply]
    exact intermediate_value_Ioc hfa.2
      ((F.cont.iterate F.maps n).mono (Icc_subset_Icc_left hfa.1))

/-- Step 1: the intervals `(a_{n+1}, a_n]` fill `(0, a]`. -/
theorem fill (F : Down a f) {x : ℝ} (hx : 0 < x) (hxa : x ≤ a) :
    ∃ n, x ∈ Ioc (f^[n + 1] a) (f^[n] a) := by
  classical
  have hex : ∃ n, f^[n] a < x := ((tendsto_order.1 F.orbit_lim).2 x hx).exists
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0] at this
    exact absurd hxa (not_le.2 this)
  refine ⟨n, ?_, not_lt.1 (Nat.find_min hex (by omega))⟩
  have := Nat.find_spec hex
  rwa [hn] at this

/-- The intervals lie in the opposite order of their numbers. -/
theorem order (F : Down a f) {x y : ℝ} {n m : ℕ} (hx : x ≤ f^[n] a) (hy : f^[m + 1] a < y)
    (hmn : m < n) : x < y :=
  (hx.trans (F.orbit_anti (Nat.succ_le_of_lt hmn))).trans_lt hy

/-- Step 1: no two of the intervals meet. -/
theorem disjoint (F : Down a f) {x : ℝ} {n m : ℕ} (hn : x ∈ Ioc (f^[n + 1] a) (f^[n] a))
    (hm : x ∈ Ioc (f^[m + 1] a) (f^[m] a)) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (F.order hm.2 hn.1 h) (lt_irrefl x)
  · exact h
  · exact absurd (F.order hn.2 hm.1 h) (lt_irrefl x)

/-- Step 1, together: each `x` in `(0, a]` is `f^n z` with `z` in the first step. -/
theorem reach (F : Down a f) {x : ℝ} (hx : 0 < x) (hxa : x ≤ a) :
    ∃ n, ∃ z ∈ Ioc (f a) a, f^[n] z = x := by
  obtain ⟨n, hn⟩ := F.fill hx hxa
  obtain ⟨z, hz, e⟩ := (F.step_bij n).surjOn hn
  exact ⟨n, z, hz, e⟩

theorem reach_unique (F : Down a f) {z w : ℝ} {n m : ℕ} (hz : z ∈ Ioc (f a) a)
    (hw : w ∈ Ioc (f a) a) (e : f^[n] z = f^[m] w) : n = m ∧ z = w := by
  have h1 := (F.step_bij n).mapsTo hz
  have h2 := (F.step_bij m).mapsTo hw
  rw [← e] at h2
  obtain rfl := F.disjoint h1 h2
  exact ⟨rfl, (F.step_bij n).injOn hz hw e⟩

end Down

/-- What is asked of `h`. -/
def Solves (a b : ℝ) (f g h₀ h : ℝ → ℝ) : Prop :=
  IncBij h 0 a 0 b ∧ EqOn h h₀ (Icc (f a) a) ∧ ∀ x ∈ Icc 0 a, h (f x) = g (h x)

/-- Step 2: the equation forces `h (f^n z) = g^n (h₀ z)`. -/
theorem forced (F : Down a f) {h : ℝ → ℝ} (H : Solves a b f g h₀ h) (n : ℕ) {z : ℝ}
    (hz : z ∈ Ioc (f a) a) : h (f^[n] z) = g^[n] (h₀ z) := by
  induction n with
  | zero => exact H.2.1 ⟨hz.1.le, hz.2⟩
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', H.2.2 _ (F.iter_mem n (F.sub hz)), ih]

/-- Step 2: there is at most one `h`. -/
theorem unique (F : Down a f) {h h' : ℝ → ℝ} (H : Solves a b f g h₀ h)
    (H' : Solves a b f g h₀ h') : EqOn h' h (Icc 0 a) := by
  intro x hx
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, H.1.left F.pos.le, H'.1.left F.pos.le]
  · obtain ⟨n, z, hz, rfl⟩ := F.reach h0 hx.2
    rw [forced F H n hz, forced F H' n hz]

open Classical in
/-- Step 2: the definition of `h`: `h (f^n z) = g^n (h₀ z)` for `z` in the first step, and `h 0 = 0`. -/
noncomputable def carry (a : ℝ) (f g h₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if hx : ∃ p : ℕ × ℝ, p.2 ∈ Ioc (f a) a ∧ f^[p.1] p.2 = x then
    g^[hx.choose.1] (h₀ hx.choose.2) else 0

theorem carry_apply (F : Down a f) (n : ℕ) {z : ℝ} (hz : z ∈ Ioc (f a) a) :
    carry a f g h₀ (f^[n] z) = g^[n] (h₀ z) := by
  have hx : ∃ p : ℕ × ℝ, p.2 ∈ Ioc (f a) a ∧ f^[p.1] p.2 = f^[n] z := ⟨(n, z), hz, rfl⟩
  rw [carry, dite_eq_left hx]
  obtain ⟨e1, e2⟩ := F.reach_unique hx.choose_spec.1 hz hx.choose_spec.2
  rw [e1, e2]

theorem carry_zero (F : Down a f) : carry a f g h₀ 0 = 0 := by
  rw [carry, dite_eq_right]
  rintro ⟨⟨n, z⟩, hz, e⟩
  have h1 := ((F.step_bij n).mapsTo hz).1
  simp only at e
  rw [e] at h1
  exact absurd h1 (F.orbit (n + 1)).1.not_gt

section Step2
variable (F : Down a f) (G : Down b g) (H₀ : IncBij h₀ (f a) a (g b) b)
include F G H₀

omit G in
theorem h₀_maps {z : ℝ} (hz : z ∈ Ioc (f a) a) : h₀ z ∈ Ioc (g b) b := by
  have hfa := (F.maps F.mem_top).2
  refine ⟨?_, (H₀.2.mapsTo ⟨hz.1.le, hz.2⟩).2⟩
  rw [← H₀.left hfa]
  exact H₀.1 (left_mem_Icc.2 hfa) ⟨hz.1.le, hz.2⟩ hz.1

/-- Step 2: `h` maps `(a_{n+1}, a_n]` into `(b_{n+1}, b_n]`. -/
theorem carry_maps (n : ℕ) {z : ℝ} (hz : z ∈ Ioc (f a) a) :
    carry a f g h₀ (f^[n] z) ∈ Ioc (g^[n + 1] b) (g^[n] b) := by
  rw [carry_apply F n hz]
  exact (G.step_bij n).mapsTo (h₀_maps F H₀ hz)

/-- Step 2: `h` is strictly increasing, as the intervals lie in the same order on both sides. -/
theorem carry_mono : StrictMonoOn (carry a f g h₀) (Icc 0 a) := by
  intro x hx y hy hxy
  obtain ⟨m, w, hw, rfl⟩ := F.reach (hx.1.trans_lt hxy) hy.2
  have hyb := carry_maps F G H₀ m hw
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, carry_zero F]
    exact (G.orbit (m + 1)).1.trans hyb.1
  obtain ⟨n, z, hz, rfl⟩ := F.reach h0 hx.2
  have hxb := carry_maps F G H₀ n hz
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (F.order ((F.step_bij m).mapsTo hw).2 ((F.step_bij n).mapsTo hz).1 h) hxy.not_gt
  · subst h
    rw [carry_apply F n hz, carry_apply F n hw]
    have hzw : z < w := ((F.iter_mono n).lt_iff_lt (F.sub hz) (F.sub hw)).1 hxy
    exact G.iter_mono n (G.sub (h₀_maps F H₀ hz)) (G.sub (h₀_maps F H₀ hw))
      (H₀.1 ⟨hz.1.le, hz.2⟩ ⟨hw.1.le, hw.2⟩ hzw)
  · exact G.order hxb.2 hyb.1 h

/-- Step 2: `h` is an increasing bijection from `[0, a]` to `[0, b]`. -/
theorem carry_bij : IncBij (carry a f g h₀) 0 a 0 b := by
  have hm := carry_mono F G H₀
  refine ⟨hm, ?_, hm.injOn, ?_⟩
  · intro x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, carry_zero F]; exact ⟨le_rfl, G.pos.le⟩
    · obtain ⟨n, z, hz, rfl⟩ := F.reach h0 hx.2
      have := carry_maps F G H₀ n hz
      exact ⟨((G.orbit _).1.trans this.1).le, this.2.trans (G.orbit n).2⟩
  · intro y hy
    rcases hy.1.eq_or_lt with h0 | h0
    · exact ⟨0, ⟨le_rfl, F.pos.le⟩, by rw [← h0, carry_zero F]⟩
    · obtain ⟨n, w, hw, rfl⟩ := G.reach h0 hy.2
      obtain ⟨z, hz, rfl⟩ := H₀.2.surjOn ⟨hw.1.le, hw.2⟩
      have hz' : z ∈ Ioc (f a) a := by
        refine ⟨lt_of_le_of_ne hz.1 ?_, hz.2⟩
        rintro rfl
        exact absurd hw.1 (by rw [H₀.left (F.maps F.mem_top).2]; exact lt_irrefl _)
      exact ⟨f^[n] z, F.iter_mem n (F.sub hz'), carry_apply F n hz'⟩

omit G in
/-- Step 2, the end: `h` agrees with `h₀` on the closed interval `[a_1, a]`. -/
theorem carry_agrees : EqOn (carry a f g h₀) h₀ (Icc (f a) a) := by
  have hfa := F.lt a F.pos le_rfl
  intro z hz
  rcases hz.1.eq_or_lt with h | h
  · have := carry_apply (g := g) (h₀ := h₀) F 1 (right_mem_Ioc.2 hfa)
    simp only [iterate_one] at this
    rw [← h, this, H₀.right hfa.le, H₀.left hfa.le]
  · exact carry_apply F 0 ⟨h, hz.2⟩

omit G H₀ in
/-- Step 3: `h ∘ f = g ∘ h`. -/
theorem carry_comm (g0 : g 0 = 0) : ∀ x ∈ Icc 0 a, carry a f g h₀ (f x) = g (carry a f g h₀ x) := by
  intro x hx
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, F.zero, carry_zero F, g0]
  · obtain ⟨n, z, hz, rfl⟩ := F.reach h0 hx.2
    rw [← iterate_succ_apply' f, carry_apply F _ hz, carry_apply F _ hz, iterate_succ_apply']

end Step2

/-- Step 4: an increasing bijection between two closed intervals has no jump, and neither has its
inverse: it is a homeomorphism. -/
theorem homeo {h : ℝ → ℝ} {c d c' d' : ℝ} (H : IncBij h c d c' d') :
    ∃ e : Icc c d ≃ₜ Icc c' d', ∀ x, (e x : ℝ) = h x := by
  let e : Icc c d ≃ Icc c' d' := H.2.equiv h
  have he : ∀ x, (e x : ℝ) = h x := fun x => rfl
  have hm : StrictMono e := fun x y hxy => by
    rw [← Subtype.coe_lt_coe, he, he]; exact H.1 x.2 y.2 hxy
  have hm' : Monotone e.symm := fun x y hxy => by
    rw [← hm.le_iff_le, e.apply_symm_apply, e.apply_symm_apply]; exact hxy
  exact ⟨⟨e, hm.monotone.continuous_of_surjective e.surjective,
    hm'.continuous_of_surjective e.symm.surjective⟩, he⟩

/-- `top.fixed.one-step-decides.proof`. For an increasing bijection `h₀` from `[f a, a]` to `[g b, b]`
there is exactly one increasing bijection `h` from `[0, a]` to `[0, b]` (unique as a function on
`[0, a]`) that agrees with `h₀` and satisfies `h ∘ f = g ∘ h`; it is a homeomorphism. In particular `f`
and `g` are topologically conjugate (such an `h₀` exists). -/
theorem one_step_decides (F : Down a f) (G : Down b g) :
    (∀ h₀, IncBij h₀ (f a) a (g b) b →
      (∃ h, Solves a b f g h₀ h ∧ ∀ h', Solves a b f g h₀ h' → EqOn h' h (Icc 0 a)) ∧
      ∀ h, Solves a b f g h₀ h → ∃ e : Icc 0 a ≃ₜ Icc 0 b, ∀ x, (e x : ℝ) = h x) ∧
    ∃ e : Icc 0 a ≃ₜ Icc 0 b, ∀ x : Icc 0 a, e ⟨f x, F.maps x.2⟩ = ⟨g (e x), G.maps (e x).2⟩ := by
  have key : ∀ h₀, IncBij h₀ (f a) a (g b) b → Solves a b f g h₀ (carry a f g h₀) := fun h₀ H₀ =>
    ⟨carry_bij F G H₀, carry_agrees F H₀, carry_comm F G.zero⟩
  refine ⟨fun h₀ H₀ => ⟨⟨_, key h₀ H₀, fun h' H' => unique F (key h₀ H₀) H'⟩,
    fun h H => homeo H.1⟩, ?_⟩
  -- the affine map is a possible first step
  have hA : 0 < a - f a := sub_pos.2 (F.lt a F.pos le_rfl)
  have hB : 0 < b - g b := sub_pos.2 (G.lt b G.pos le_rfl)
  let s := (b - g b) / (a - f a)
  have hs : 0 < s := div_pos hB hA
  have hsa : s * (a - f a) = b - g b := div_mul_cancel₀ _ hA.ne'
  have H₀ : IncBij (fun x => g b + s * (x - f a)) (f a) a (g b) b := by
    have hm : StrictMono fun x => g b + s * (x - f a) := fun x y hxy => by
      have := mul_lt_mul_of_pos_left hxy hs
      simp only; linarith
    refine ⟨hm.strictMonoOn _, fun x hx => ?_, hm.injective.injOn, fun y hy => ?_⟩
    · have h1 := mul_nonneg hs.le (sub_nonneg.2 hx.1)
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 (f a)) hs.le
      constructor <;> simp only <;> linarith
    · have e : g b + s * ((f a + (y - g b) / s) - f a) = y := by field_simp; ring
      refine ⟨f a + (y - g b) / s, ⟨?_, ?_⟩, e⟩
      · have := div_nonneg (sub_nonneg.2 hy.1) hs.le
        linarith
      · refine hm.le_iff_le.1 ?_
        simp only [e]
        linarith [hy.2]
  have K := key _ H₀
  obtain ⟨e, he⟩ := homeo K.1
  refine ⟨e, fun x => Subtype.ext ?_⟩
  simp only [he]
  exact K.2.2 x x.2

end Arche.Lessons.Next.N14Fixed.OneStep
