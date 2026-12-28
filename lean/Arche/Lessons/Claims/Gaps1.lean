import Mathlib

/-!
Certificates for the claims of batch Gaps1: the inquiry "Higher or lower" (`line-gaps`).
-/

namespace Arche.Lessons.Claims.Gaps1

open Filter Set Topology

/-! ## Bo's two heaps -/

/-- The fractions to which Bo says "higher". -/
def higher : Set ℚ := {r | r < 0 ∨ r ^ 2 < 2}

lemma sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have h' : ((r : ℝ)) ^ 2 = 2 := by exact_mod_cast h
  apply irrational_sqrt_two
  refine ⟨|r|, ?_⟩
  rw [← h', Real.sqrt_sq_eq_abs, Rat.cast_abs]

lemma notMem_higher {r : ℚ} (h : r ∉ higher) : 0 < r ∧ 2 < r ^ 2 := by
  simp only [higher, mem_ofPred_eq, not_or, not_lt] at h
  have h2 : 2 < r ^ 2 := lt_of_le_of_ne h.2 (Ne.symm (sq_ne_two r))
  refine ⟨lt_of_le_of_ne h.1 ?_, h2⟩
  rintro rfl
  norm_num at h2

lemma step_up {s : ℚ} (h0 : 0 ≤ s) (h : s ^ 2 < 2) :
    s < (2 * s + 2) / (s + 2) ∧ ((2 * s + 2) / (s + 2)) ^ 2 < 2 := by
  have hp : 0 < s + 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_pow, div_lt_iff₀ (by positivity)]; nlinarith

lemma step_down {s : ℚ} (h0 : 0 < s) (h : 2 < s ^ 2) :
    (2 * s + 2) / (s + 2) < s ∧ 0 < (2 * s + 2) / (s + 2) ∧ 2 < ((2 * s + 2) / (s + 2)) ^ 2 := by
  have hp : 0 < s + 2 := by linarith
  refine ⟨?_, by positivity, ?_⟩
  · rw [div_lt_iff₀ hp]; nlinarith
  · rw [div_pow, lt_div_iff₀ (by positivity)]; nlinarith

lemma higher_lt {h u : ℚ} (hh : h ∈ higher) (hu : u ∉ higher) : h < u := by
  obtain ⟨u0, u2⟩ := notMem_higher hu
  rcases hh with hh | hh
  · linarith
  · exact lt_of_pow_lt_pow_left₀ 2 u0.le (hh.trans u2)

/-- `finite-talk` -/
theorem finite_talk :
    (∀ H U : Finset ℚ, (∀ h ∈ H, ∀ u ∈ U, h < u) →
      ∃ c : ℚ, (∀ h ∈ H, h < c) ∧ (∀ u ∈ U, c < u)) ∧
    (∀ h ∈ higher, ∀ u ∉ higher, h < u) ∧
    ¬ ∃ c : ℚ, (∀ h ∈ higher, h ≤ c) ∧ (∀ u ∉ higher, c ≤ u) := by
  refine ⟨?_, fun h hh u hu => higher_lt hh hu, ?_⟩
  · intro H U hHU
    rcases H.eq_empty_or_nonempty with rfl | hH
    · rcases U.eq_empty_or_nonempty with rfl | hU
      · exact ⟨0, by simp, by simp⟩
      · refine ⟨U.min' hU - 1, by simp, fun u hu => ?_⟩
        have := U.min'_le u hu
        linarith
    · rcases U.eq_empty_or_nonempty with rfl | hU
      · refine ⟨H.max' hH + 1, fun h hh => ?_, by simp⟩
        have := H.le_max' h hh
        linarith
      · have hlu := hHU _ (H.max'_mem hH) _ (U.min'_mem hU)
        refine ⟨(H.max' hH + U.min' hU) / 2, fun h hh => ?_, fun u hu => ?_⟩
        · have := H.le_max' h hh
          linarith
        · have := U.min'_le u hu
          linarith
  · rintro ⟨c, h1, h2⟩
    by_cases hc : c ∈ higher
    · have h1c : (1 : ℚ) ≤ c := h1 1 (Or.inr (by norm_num))
      have hsq : c ^ 2 < 2 := hc.resolve_left (by linarith)
      obtain ⟨a, b⟩ := step_up (by linarith) hsq
      have := h1 _ (show (2 * c + 2) / (c + 2) ∈ higher from Or.inr b)
      linarith
    · obtain ⟨c0, c2⟩ := notMem_higher hc
      obtain ⟨a, b, d⟩ := step_down c0 c2
      have : (2 * c + 2) / (c + 2) ∉ higher := by
        rintro (h | h) <;> linarith
      have := h2 _ this
      linarith

/-! ## Quotients of polynomials -/

/-- The value of a quotient of polynomials at `t`. -/
noncomputable def ev (f : RatFunc ℝ) (t : ℝ) : ℝ := RatFunc.eval (RingHom.id ℝ) t f

/-- `f` is smaller than `g` from some moment on. -/
def Lt (f g : RatFunc ℝ) : Prop := ∀ᶠ t in atTop, ev f t < ev g t

lemma eventually_sign (p : Polynomial ℝ) (hp : p ≠ 0) :
    (∀ᶠ t in atTop, 0 < p.eval t) ∨ (∀ᶠ t in atTop, p.eval t < 0) := by
  by_cases hd : 0 < p.degree
  · rcases le_total 0 p.leadingCoeff with h | h
    · left
      exact (p.tendsto_atTop_of_leadingCoeff_nonneg hd h).eventually_gt_atTop 0
    · right
      exact (p.tendsto_atBot_of_leadingCoeff_nonpos hd h).eventually_lt_atBot 0
  · have hc := Polynomial.eq_C_of_degree_le_zero (not_lt.1 hd)
    have h0 : p.coeff 0 ≠ 0 := by
      intro h
      apply hp
      rw [hc, h, map_zero]
    rcases lt_or_gt_of_ne h0 with h | h
    · right
      refine Eventually.of_forall fun t => ?_
      rw [hc, Polynomial.eval_C]; exact h
    · left
      refine Eventually.of_forall fun t => ?_
      rw [hc, Polynomial.eval_C]; exact h

lemma eventually_denom (f : RatFunc ℝ) :
    ∀ᶠ t in atTop, Polynomial.eval₂ (RingHom.id ℝ) t f.denom ≠ 0 := by
  rcases eventually_sign f.denom f.denom_ne_zero with h | h
  · exact h.mono fun t ht => ne_of_gt ht
  · exact h.mono fun t ht => ne_of_lt ht

lemma ev_add (f g : RatFunc ℝ) : ∀ᶠ t in atTop, ev (f + g) t = ev f t + ev g t := by
  filter_upwards [eventually_denom f, eventually_denom g] with t hf hg
  exact RatFunc.eval_add (f := RingHom.id ℝ) (a := t) hf hg

lemma ev_intCast (n : ℤ) (t : ℝ) : ev (n : RatFunc ℝ) t = n := by
  have : (n : RatFunc ℝ) = RatFunc.C (n : ℝ) := (map_intCast _ n).symm
  rw [this, ev, RatFunc.eval_C]; rfl

lemma ev_C (r t : ℝ) : ev (RatFunc.C r) t = r := by
  rw [ev, RatFunc.eval_C]; rfl

lemma ev_X (t : ℝ) : ev RatFunc.X t = t := by
  rw [ev, RatFunc.eval_X]

lemma ev_sign (f : RatFunc ℝ) (hf : f ≠ 0) :
    (∀ᶠ t in atTop, 0 < ev f t) ∨ (∀ᶠ t in atTop, ev f t < 0) := by
  have hn : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have key : ∀ t, ev f t = f.num.eval t / f.denom.eval t := fun t => rfl
  rcases eventually_sign _ hn with h | h <;>
    rcases eventually_sign _ f.denom_ne_zero with h' | h'
  · left; filter_upwards [h, h'] with t a b; rw [key]; exact div_pos a b
  · right; filter_upwards [h, h'] with t a b; rw [key]; exact div_neg_of_pos_of_neg a b
  · right; filter_upwards [h, h'] with t a b; rw [key]; exact div_neg_of_neg_of_pos a b
  · left; filter_upwards [h, h'] with t a b; rw [key]; exact div_pos_of_neg_of_neg a b

lemma Lt_trichotomy (f g : RatFunc ℝ) : Lt f g ∨ f = g ∨ Lt g f := by
  by_cases h : g - f = 0
  · exact Or.inr (Or.inl (sub_eq_zero.1 h).symm)
  have e : ∀ᶠ t in atTop, ev g t = ev (g - f) t + ev f t := by
    have := ev_add (g - f) f
    rwa [sub_add_cancel] at this
  rcases ev_sign _ h with s | s
  · left
    filter_upwards [e, s] with t a b
    linarith
  · right; right
    filter_upwards [e, s] with t a b
    linarith

lemma Lt_trans {f g h : RatFunc ℝ} (a : Lt f g) (b : Lt g h) : Lt f h := by
  filter_upwards [a, b] with t x y
  exact x.trans y

lemma Lt_irrefl (f : RatFunc ℝ) : ¬ Lt f f := by
  intro h
  obtain ⟨t, ht⟩ := Eventually.exists h
  exact lt_irrefl _ ht

/-- The quotients which are smaller than some whole number. -/
def small : Set (RatFunc ℝ) := {f | ∃ n : ℤ, Lt f n}

/-- `growing-world` -/
theorem growing_world :
    (∀ f g : RatFunc ℝ, Lt f g ∨ f = g ∨ Lt g f) ∧
    (∀ r : ℝ, Lt (RatFunc.C r) RatFunc.X) ∧
    small.Nonempty ∧ smallᶜ.Nonempty ∧
    (∀ l ∈ small, ∀ u ∉ small, Lt l u) ∧
    ¬ ∃ c : RatFunc ℝ, (∀ l ∈ small, Lt l c ∨ l = c) ∧ (∀ u ∉ small, Lt c u ∨ c = u) := by
  have shift : ∀ (f : RatFunc ℝ) (k : ℤ), ∀ᶠ t in atTop, ev (f + (k : RatFunc ℝ)) t = ev f t + k := by
    intro f k
    filter_upwards [ev_add f (k : RatFunc ℝ)] with t ht
    rw [ht, ev_intCast]
  have hX : ∀ r : ℝ, Lt (RatFunc.C r) RatFunc.X := by
    intro r
    filter_upwards [eventually_gt_atTop r] with t ht
    rw [ev_C, ev_X]; exact ht
  have self_lt : ∀ f : RatFunc ℝ, Lt f (f + ((1 : ℤ) : RatFunc ℝ)) := by
    intro f
    filter_upwards [shift f 1] with t ht
    rw [ht]; push_cast; linarith
  refine ⟨Lt_trichotomy, hX, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, 1, ?_⟩
    refine Eventually.of_forall fun t => ?_
    have h0 : ev 0 t = 0 := by
      have := ev_intCast 0 t
      simpa using this
    rw [h0, ev_intCast]; norm_num
  · refine ⟨RatFunc.X, fun ⟨n, hn⟩ => ?_⟩
    have h : Lt (n : RatFunc ℝ) RatFunc.X := by
      have := hX (n : ℝ)
      rwa [map_intCast] at this
    exact Lt_irrefl _ (Lt_trans h hn)
  · rintro l ⟨n, hl⟩ u hu
    refine Lt_trans hl ?_
    have h1 : Lt (n : RatFunc ℝ) ((n + 1 : ℤ) : RatFunc ℝ) := by
      refine Eventually.of_forall fun t => ?_
      rw [ev_intCast, ev_intCast]; push_cast; linarith
    rcases Lt_trichotomy u ((n + 1 : ℤ) : RatFunc ℝ) with h | h | h
    · exact absurd ⟨n + 1, h⟩ hu
    · rw [h]; exact h1
    · exact Lt_trans h1 h
  · rintro ⟨c, h1, h2⟩
    by_cases hc : c ∈ small
    · obtain ⟨n, hn⟩ := hc
      have hc1 : c + ((1 : ℤ) : RatFunc ℝ) ∈ small := by
        refine ⟨n + 1, ?_⟩
        filter_upwards [hn, shift c 1] with t a b
        rw [b, ev_intCast]; rw [ev_intCast] at a; push_cast; linarith
      rcases h1 _ hc1 with h | h
      · exact Lt_irrefl _ (Lt_trans h (self_lt c))
      · have := self_lt c
        rw [h] at this
        exact Lt_irrefl _ this
    · have hc1 : c + ((-1 : ℤ) : RatFunc ℝ) ∉ small := by
        rintro ⟨n, hn⟩
        apply hc
        refine ⟨n + 1, ?_⟩
        filter_upwards [hn, shift c (-1)] with t a b
        rw [b, ev_intCast] at a; rw [ev_intCast]; push_cast at a ⊢; linarith
      have lt_self : Lt (c + ((-1 : ℤ) : RatFunc ℝ)) c := by
        filter_upwards [shift c (-1)] with t ht
        rw [ht]; push_cast; linarith
      rcases h2 _ hc1 with h | h
      · exact Lt_irrefl _ (Lt_trans h lt_self)
      · rw [← h] at lt_self
        exact Lt_irrefl _ lt_self

/-! ## Walking along the line -/

lemma walk {a b : ℝ} (hab : a < b) {S : Set ℝ} (hS : S ⊆ Icc a b) (ha : a ∈ S)
    (h2 : ∀ x ∈ S, x < b → ∃ y, x < y ∧ y ≤ b ∧ Icc x y ⊆ S)
    (h3 : ∀ x, a < x → x ≤ b → (∀ t, a ≤ t → t < x → t ∈ S) → x ∈ S) :
    Icc a b ⊆ S := by
  set L : Set ℝ := {t | a ≤ t ∧ t ≤ b ∧ Icc a t ⊆ S} with hL
  have haL : a ∈ L := by
    refine ⟨le_rfl, hab.le, fun x hx => ?_⟩
    obtain rfl : x = a := le_antisymm hx.2 hx.1
    exact ha
  have hbdd : BddAbove L := ⟨b, fun t ht => ht.2.1⟩
  have hac : a ≤ sSup L := le_csSup hbdd haL
  have hcb : sSup L ≤ b := csSup_le ⟨a, haL⟩ fun t ht => ht.2.1
  set c := sSup L with hc
  have below : ∀ x, a ≤ x → x < c → x ∈ S := by
    intro x hax hxc
    obtain ⟨t, ht, hxt⟩ := exists_lt_of_lt_csSup ⟨a, haL⟩ hxc
    exact ht.2.2 ⟨hax, hxt.le⟩
  have hcS : c ∈ S := by
    rcases eq_or_lt_of_le hac with h | h
    · rw [← h]; exact ha
    · exact h3 c h hcb below
  have hcL : c ∈ L := by
    refine ⟨hac, hcb, fun x hx => ?_⟩
    rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h]; exact hcS
    · exact below x hx.1 h
  have hbc : c = b := by
    by_contra hne
    have hlt : c < b := lt_of_le_of_ne hcb hne
    obtain ⟨y, hcy, hyb, hy⟩ := h2 c hcS hlt
    have hyL : y ∈ L := by
      refine ⟨hac.trans hcy.le, hyb, fun x hx => ?_⟩
      rcases le_total x c with h | h
      · exact hcL.2.2 ⟨hx.1, h⟩
      · exact hy ⟨h, hx.2⟩
    have : y ≤ c := le_csSup hbdd hyL
    linarith
  rw [← hbc]; exact hcL.2.2

/-- The fractions from 0 to 2 to which Bo says "higher". -/
def below2 : Set ℚ := {r | 0 ≤ r ∧ r ≤ 2 ∧ r ^ 2 < 2}

/-- `walking` -/
theorem walking :
    (∀ a b : ℝ, a < b → ∀ S : Set ℝ, S ⊆ Icc a b → a ∈ S →
      (∀ x ∈ S, x < b → ∃ y, x < y ∧ y ≤ b ∧ Icc x y ⊆ S) →
      (∀ x, a < x → x ≤ b → (∀ t, a ≤ t → t < x → t ∈ S) → x ∈ S) →
      Icc a b ⊆ S) ∧
    (below2 ⊆ Icc (0 : ℚ) 2 ∧ (0 : ℚ) ∈ below2 ∧
      (∀ x ∈ below2, x < 2 → ∃ y, x < y ∧ y ≤ 2 ∧ Icc x y ⊆ below2) ∧
      (∀ x : ℚ, 0 < x → x ≤ 2 → (∀ t, 0 ≤ t → t < x → t ∈ below2) → x ∈ below2) ∧
      (2 : ℚ) ∉ below2) := by
  refine ⟨fun a b hab S hS ha h2 h3 => walk hab hS ha h2 h3,
    fun r hr => ⟨hr.1, hr.2.1⟩, ⟨le_rfl, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro x ⟨x0, -, x2⟩ -
    obtain ⟨hxy, hy⟩ := step_up x0 x2
    have hp : 0 < x + 2 := by linarith
    have hy2 : (2 * x + 2) / (x + 2) ≤ 2 := by
      rw [div_le_iff₀ hp]; linarith
    refine ⟨_, hxy, hy2, fun t ht => ?_⟩
    have t0 : 0 ≤ t := x0.trans ht.1
    exact ⟨t0, ht.2.trans hy2, lt_of_le_of_lt (pow_le_pow_left₀ t0 ht.2 2) hy⟩
  · intro x x0 x2 h
    refine ⟨x0.le, x2, ?_⟩
    by_contra hc
    have c2 : 2 < x ^ 2 := lt_of_le_of_ne (not_lt.1 hc) (Ne.symm (sq_ne_two x))
    obtain ⟨d1, d2, d3⟩ := step_down x0 c2
    have := (h _ d2.le d1).2.2
    linarith
  · rintro ⟨-, -, h⟩
    norm_num at h

/-! ## One colour -/

lemma isOpen_higher : IsOpen higher :=
  (isOpen_lt continuous_id continuous_const).union
    (isOpen_lt (continuous_id.pow 2) continuous_const)

lemma isClosed_higher : IsClosed higher := by
  rw [← isOpen_compl_iff]
  have : higherᶜ = {r : ℚ | 0 < r} ∩ {r | 2 < r ^ 2} := by
    ext r
    constructor
    · exact fun h => notMem_higher h
    · rintro ⟨h0, h2⟩ (h | h)
      · exact absurd h (not_lt.2 (le_of_lt h0))
      · exact absurd h (not_lt.2 (le_of_lt h2))
  rw [this]
  exact (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_const (continuous_id.pow 2))

lemma zero_mem_higher : (0 : ℚ) ∈ higher := Or.inr (by norm_num)

lemma two_notMem_higher : (2 : ℚ) ∉ higher := by
  rintro (h | h) <;> norm_num at h

/-- Around every fraction there is a stretch on which Bo's answer does not change. -/
lemma stretch (x : ℚ) : ∃ d : ℚ, 0 < d ∧ ∀ t : ℚ, |t - x| < d → (t ∈ higher ↔ x ∈ higher) := by
  have key : ∀ U : Set ℚ, IsOpen U → x ∈ U → ∃ d : ℚ, 0 < d ∧ ∀ t : ℚ, |t - x| < d → t ∈ U := by
    intro U hU hx
    obtain ⟨e, he, h⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨d, d0, de⟩ := exists_rat_btwn he
    refine ⟨d, by exact_mod_cast d0, fun t ht => h ?_⟩
    rw [Metric.mem_ball, Rat.dist_eq]
    refine lt_trans ?_ de
    exact_mod_cast ht
  by_cases hx : x ∈ higher
  · obtain ⟨d, d0, h⟩ := key _ isOpen_higher hx
    exact ⟨d, d0, fun t ht => iff_of_true (h t ht) hx⟩
  · obtain ⟨d, d0, h⟩ := key _ isClosed_higher.isOpen_compl hx
    exact ⟨d, d0, fun t ht => iff_of_false (h t ht) hx⟩

/-- `one-colour` -/
theorem one_colour :
    (∀ (C : Type*) (a b : ℝ) (col : ℝ → C),
      (∀ x ∈ Icc a b, ∃ d > 0, ∀ t ∈ Icc a b, |t - x| < d → col t = col x) →
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, col x = col y) ∧
    (∀ A B : Set ℝ, A.Nonempty → B.Nonempty → A ∪ B = univ →
      (∃ x ∈ A, x ∈ closure B) ∨ (∃ x ∈ B, x ∈ closure A)) ∧
    (∃ (a b : ℚ) (col : ℚ → Bool),
      (∀ x ∈ Icc a b, ∃ d > 0, ∀ t ∈ Icc a b, |t - x| < d → col t = col x) ∧
      ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, col x ≠ col y) ∧
    (∃ A B : Set ℚ, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = univ ∧
      ¬ ((∃ x ∈ A, x ∈ closure B) ∨ (∃ x ∈ B, x ∈ closure A))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C a b col h x hx y hy
    let _ : TopologicalSpace C := ⊥
    have _ : DiscreteTopology C := ⟨rfl⟩
    refine (isPreconnected_Icc (a := a) (b := b)).constant (f := col) ?_ hx hy
    intro z hz
    obtain ⟨d, d0, hd⟩ := h z hz
    have : col =ᶠ[𝓝[Icc a b] z] fun _ => col z := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z d0)] with t ht htb
      exact hd t ht (by rwa [Metric.mem_ball, Real.dist_eq] at htb)
    exact (continuousWithinAt_const (b := col z)).congr_of_eventuallyEq this rfl
  · intro A B hA hB hAB
    by_contra hc
    rw [not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    have cover : ∀ x, x ∈ A ∨ x ∈ B := fun x => by
      have : x ∈ A ∪ B := by rw [hAB]; trivial
      exact this
    have cA : IsClosed A := by
      refine isClosed_of_closure_subset fun x hx => ?_
      rcases cover x with h | h
      · exact h
      · exact absurd ⟨x, h, hx⟩ h2
    have cB : IsClosed B := by
      refine isClosed_of_closure_subset fun x hx => ?_
      rcases cover x with h | h
      · exact absurd ⟨x, h, hx⟩ h1
      · exact h
    have disj : ∀ x, x ∈ A → x ∉ B := fun x hxA hxB => h1 ⟨x, hxA, subset_closure hxB⟩
    have eA : A = Bᶜ := by
      ext x
      exact ⟨fun h => disj x h, fun h => (cover x).resolve_right h⟩
    have clopen : IsClopen A := ⟨cA, eA ▸ cB.isOpen_compl⟩
    rcases isClopen_iff.1 clopen with h | h
    · rw [h] at hA; exact Set.not_nonempty_empty hA
    · obtain ⟨y, hy⟩ := hB
      exact disj y (h ▸ mem_univ y) hy
  · classical
    refine ⟨0, 2, fun r => decide (r ∈ higher), fun x _ => ?_, 0, ⟨le_rfl, by norm_num⟩,
      2, ⟨by norm_num, le_rfl⟩, ?_⟩
    · obtain ⟨d, d0, h⟩ := stretch x
      exact ⟨d, d0, fun t _ ht => decide_eq_decide.2 (h t ht)⟩
    · simp [zero_mem_higher, two_notMem_higher]
  · refine ⟨higher, higherᶜ, ⟨0, zero_mem_higher⟩, ⟨2, two_notMem_higher⟩,
      union_compl_self _, ?_⟩
    rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · rw [isOpen_higher.isClosed_compl.closure_eq] at h
      exact h hx
    · rw [isClosed_higher.closure_eq] at h
      exact hx h

/-! ## Climbing -/

lemma climb {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (h : ∀ x ∈ Icc a b, ∃ d > 0, (∀ t ∈ Icc a b, x - d < t → t < x → f t < f x) ∧
      (∀ t ∈ Icc a b, x < t → t < x + d → f x < f t)) : f a < f b := by
  set S : Set ℝ := {x | x ∈ Icc a b ∧ ∀ t, a < t → t ≤ x → f a < f t} with hS
  have key : Icc a b ⊆ S := by
    refine walk hab (fun x hx => hx.1) ⟨⟨le_rfl, hab.le⟩, fun t h1 h2 => absurd h1 (not_lt.2 h2)⟩ ?_ ?_
    · rintro x ⟨hx, hxS⟩ hxb
      obtain ⟨d, d0, -, hr⟩ := h x hx
      have hfx : f a ≤ f x := by
        rcases eq_or_lt_of_le hx.1 with e | e
        · rw [← e]
        · exact (hxS x e le_rfl).le
      have hxy : x < min b (x + d / 2) := lt_min hxb (by linarith)
      refine ⟨min b (x + d / 2), hxy, min_le_left _ _, fun z hz => ?_⟩
      refine ⟨⟨hx.1.trans hz.1, hz.2.trans (min_le_left _ _)⟩, fun t hat htz => ?_⟩
      rcases le_or_gt t x with htx | htx
      · exact hxS t hat htx
      · have htd : t ≤ x + d / 2 := htz.trans (hz.2.trans (min_le_right _ _))
        have htb : t ≤ b := htz.trans (hz.2.trans (min_le_left _ _))
        exact lt_of_le_of_lt hfx (hr t ⟨hat.le, htb⟩ htx (by linarith))
    · intro x hax hxb hbelow
      have hx : x ∈ Icc a b := ⟨hax.le, hxb⟩
      refine ⟨hx, fun t hat htx => ?_⟩
      rcases eq_or_lt_of_le htx with e | e
      swap
      · exact (hbelow t hat.le e).2 t hat le_rfl
      obtain ⟨d, d0, hl, -⟩ := h x hx
      have h1 : a < max ((a + x) / 2) (x - d / 2) := lt_max_of_lt_left (by linarith)
      have h2 : max ((a + x) / 2) (x - d / 2) < x := max_lt (by linarith) (by linarith)
      have h3 : x - d < max ((a + x) / 2) (x - d / 2) := lt_max_of_lt_right (by linarith)
      have h4 := hl _ ⟨h1.le, h2.le.trans hxb⟩ h3 h2
      have h5 := (hbelow _ h1.le h2).2 _ h1 le_rfl
      rw [e]; exact h5.trans h4
  exact (key ⟨hab.le, le_rfl⟩).2 b hab le_rfl

/-- The function that falls across Bo's gap. -/
noncomputable def fall (x : ℚ) : ℚ := if x ^ 2 < 2 then x else x - 5

/-- `climbing` -/
theorem climbing :
    (∀ a b : ℝ, a < b → ∀ f : ℝ → ℝ,
      (∀ x ∈ Icc a b, ∃ d > 0, (∀ t ∈ Icc a b, x - d < t → t < x → f t < f x) ∧
        (∀ t ∈ Icc a b, x < t → t < x + d → f x < f t)) → f a < f b) ∧
    ((∀ x ∈ Icc (0 : ℚ) 2, ∃ d > 0,
        (∀ t ∈ Icc (0 : ℚ) 2, x - d < t → t < x → fall t < fall x) ∧
        (∀ t ∈ Icc (0 : ℚ) 2, x < t → t < x + d → fall x < fall t)) ∧
      fall 2 < fall 0) := by
  refine ⟨fun a b hab f h => climb hab f h, ?_, by norm_num [fall]⟩
  intro x hx
  obtain ⟨d, d0, h⟩ := stretch x
  have same : ∀ t ∈ Icc (0 : ℚ) 2, |t - x| < d → fall t - fall x = t - x := by
    intro t ht htx
    have m : ∀ r : ℚ, 0 ≤ r → (r ∈ higher ↔ r ^ 2 < 2) := fun r hr =>
      ⟨fun h => h.resolve_left (not_lt.2 hr), Or.inr⟩
    have e : t ^ 2 < 2 ↔ x ^ 2 < 2 := by
      rw [← m t ht.1, ← m x hx.1]; exact h t htx
    unfold fall
    by_cases hx2 : x ^ 2 < 2
    · rw [ite_eq_left hx2, ite_eq_left (e.2 hx2)]
    · rw [ite_eq_right hx2, ite_eq_right (mt e.1 hx2)]; ring
  refine ⟨d, d0, fun t ht h1 h2 => ?_, fun t ht h1 h2 => ?_⟩
  · have := same t ht (by rw [abs_lt]; constructor <;> linarith)
    linarith
  · have := same t ht (by rw [abs_lt]; constructor <;> linarith)
    linarith

/-! ## Rolf's way of playing -/

/-- Rolf's answers to Lena's numbers `a`: he plays `s n` when it is still free. -/
noncomputable def rolf (s a : ℕ → ℝ) : ℕ → ℝ
  | 0 => if a 0 < s 0 ∧ s 0 < 1 then s 0 else (a 0 + 1) / 2
  | n + 1 =>
    if a (n + 1) < s (n + 1) ∧ s (n + 1) < rolf s a n then s (n + 1)
    else (a (n + 1) + rolf s a n) / 2

/-- The number that Rolf has to stay below: his last one, or 1 at the start. -/
def prev (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => b n

lemma rolf_eq (s a : ℕ → ℝ) (n : ℕ) :
    rolf s a n =
      if a n < s n ∧ s n < prev (rolf s a) n then s n else (a n + prev (rolf s a) n) / 2 := by
  cases n <;> rfl

lemma rolf_legal (s a : ℕ → ℝ) (n : ℕ) (h : a n < prev (rolf s a) n) :
    a n < rolf s a n ∧ rolf s a n < prev (rolf s a) n := by
  rw [rolf_eq]
  split_ifs with c
  · exact c
  · constructor <;> linarith

/-- `rolf` -/
theorem rolf_wins (s : ℕ → ℝ) :
    ∃ R : (ℕ → ℝ) → ℕ → ℝ,
      (∀ a a' : ℕ → ℝ, ∀ n, (∀ m ≤ n, a m = a' m) → R a n = R a' n) ∧
      (∀ a : ℕ → ℝ, ∀ n, 0 < a 0 → a 0 < 1 → (∀ m < n, a m < a (m + 1) ∧ a (m + 1) < R a m) →
        a n < R a n ∧ R a n < prev (R a) n) ∧
      (∀ a : ℕ → ℝ, 0 < a 0 → a 0 < 1 → (∀ m, a m < a (m + 1) ∧ a (m + 1) < R a m) →
        (∃ c, IsLUB (range a) c) ∧ ∀ c, IsLUB (range a) c → ∀ k, c ≠ s k) := by
  have legal : ∀ a : ℕ → ℝ, ∀ n, a 0 < 1 → (∀ m < n, a m < a (m + 1) ∧ a (m + 1) < rolf s a m) →
      a n < rolf s a n ∧ rolf s a n < prev (rolf s a) n := by
    intro a n h0 h
    apply rolf_legal
    cases n with
    | zero => exact h0
    | succ m => exact (h m (Nat.lt_succ_self m)).2
  refine ⟨rolf s, ?_, fun a n _ h1 h => legal a n h1 h, ?_⟩
  · intro a a' n
    induction n with
    | zero => intro h; simp only [rolf, h 0 le_rfl]
    | succ n ih =>
      intro h
      simp only [rolf, h (n + 1) le_rfl, ih fun m hm => h m (hm.trans (Nat.le_succ n))]
  · intro a _ h1 h
    have hL : ∀ n, a n < rolf s a n ∧ rolf s a n < prev (rolf s a) n :=
      fun n => legal a n h1 fun m _ => h m
    have amono : StrictMono a := strictMono_nat_of_lt_succ fun n => (h n).1
    have banti : Antitone (rolf s a) := antitone_nat_of_succ_le fun n => (hL (n + 1)).2.le
    have ab : ∀ m n, a m < rolf s a n := by
      intro m n
      rcases le_total m n with c | c
      · exact lt_of_le_of_lt (amono.monotone c) (hL n).1
      · exact lt_of_lt_of_le (hL m).1 (banti c)
    have bdd : BddAbove (range a) := ⟨rolf s a 0, by rintro _ ⟨m, rfl⟩; exact (ab m 0).le⟩
    refine ⟨⟨_, isLUB_csSup (range_nonempty a) bdd⟩, fun c hc k e => ?_⟩
    have hcb : ∀ n, c ≤ rolf s a n := fun n =>
      hc.2 (by rintro _ ⟨m, rfl⟩; exact (ab m n).le)
    have hac : ∀ n, a n < c := fun n =>
      lt_of_lt_of_le (h n).1 (hc.1 ⟨n + 1, rfl⟩)
    have hcb' : ∀ n, c < rolf s a n := fun n =>
      lt_of_le_of_lt (hcb (n + 1)) (hL (n + 1)).2
    have hck : c < prev (rolf s a) k := by
      cases k with
      | zero => exact lt_trans (hcb' 0) (hL 0).2
      | succ m => exact hcb' m
    have : rolf s a k = s k := by
      rw [rolf_eq, ite_eq_left ⟨e ▸ hac k, e ▸ hck⟩]
    have := hcb' k
    linarith

/-! ## A listed ordered field has a gap -/

/-- `listed-system` -/
theorem listed_system (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K] :
    ∃ L U : Set K, L.Nonempty ∧ U.Nonempty ∧ (∀ l ∈ L, ∀ u ∈ U, l ≤ u) ∧
      ¬ ∃ c : K, (∀ l ∈ L, l ≤ c) ∧ (∀ u ∈ U, c ≤ u) := by
  obtain ⟨s, hs⟩ := exists_surjective_nat K
  have step : ∀ (x : K) (p : K × K), p.1 < p.2 → ∃ q : K × K,
      p.1 < q.1 ∧ q.1 < q.2 ∧ q.2 < p.2 ∧ (x < q.1 ∨ q.2 < x) := by
    rintro x ⟨a, b⟩ h
    simp only at h ⊢
    rcases le_or_gt x ((a + b) / 2) with c | c
    · refine ⟨((a + b) / 2 + (b - a) / 8, b - (b - a) / 8), ?_, ?_, ?_, Or.inl ?_⟩ <;>
        simp only <;> linarith
    · refine ⟨(a + (b - a) / 8, min ((a + b) / 2) (a + (b - a) / 4)), ?_, ?_, ?_, Or.inr ?_⟩
      · simp only; linarith
      · simp only; exact lt_min (by linarith) (by linarith)
      · simp only; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · simp only; exact lt_of_le_of_lt (min_le_left _ _) c
  choose f hf using step
  let I : ℕ → {p : K × K // p.1 < p.2} :=
    Nat.rec ⟨(0, 1), zero_lt_one⟩ fun n p => ⟨f (s n) p.1 p.2, (hf (s n) p.1 p.2).2.1⟩
  have hI : ∀ n, (I n).1.1 < (I (n + 1)).1.1 ∧ (I (n + 1)).1.2 < (I n).1.2 ∧
      (s n < (I (n + 1)).1.1 ∨ (I (n + 1)).1.2 < s n) := by
    intro n
    have := hf (s n) (I n).1 (I n).2
    exact ⟨this.1, this.2.2.1, this.2.2.2⟩
  have amono : Monotone fun n => (I n).1.1 := monotone_nat_of_le_succ fun n => (hI n).1.le
  have banti : Antitone fun n => (I n).1.2 := antitone_nat_of_succ_le fun n => (hI n).2.1.le
  have ab : ∀ m n, (I m).1.1 ≤ (I n).1.2 := by
    intro m n
    rcases le_total m n with c | c
    · exact (amono c).trans (I n).2.le
    · exact (I m).2.le.trans (banti c)
  refine ⟨range fun n => (I n).1.1, range fun n => (I n).1.2, range_nonempty _, range_nonempty _,
    ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ab m n
  · rintro ⟨c, h1, h2⟩
    obtain ⟨n, rfl⟩ := hs c
    rcases (hI n).2.2 with h | h
    · exact absurd (h1 _ ⟨n + 1, rfl⟩) (not_le.2 h)
    · exact absurd (h2 _ ⟨n + 1, rfl⟩) (not_le.2 h)

/-! ## Digits three and four -/

/-- The number with the digits `d 0, d 1, ...` after the point. -/
noncomputable def val (d : ℕ → ℕ) : ℝ := ∑' k, (d k : ℝ) / 10 ^ (k + 1)

/-- The numbers all of whose digits are 3 or 4. -/
def T : Set ℝ := {x | ∃ d : ℕ → ℕ, (∀ k, d k = 3 ∨ d k = 4) ∧ x = val d}

lemma geo : HasSum (fun k : ℕ => (1 : ℝ) / 10 ^ (k + 1)) (1 / 9) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 10 : ℝ)
  have e : (fun k : ℕ => (1 : ℝ) / 10 ^ (k + 1)) = fun k => 1 / 10 * (1 / 10) ^ k := by
    funext k
    rw [div_pow, one_pow, pow_succ]; ring
  rw [e]
  convert h using 1
  norm_num

lemma summable_val {d : ℕ → ℕ} (hd : ∀ k, d k = 3 ∨ d k = 4) :
    Summable fun k => (d k : ℝ) / 10 ^ (k + 1) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (geo.summable.mul_left 4)
  have : (d k : ℝ) ≤ 4 := by
    rcases hd k with h | h <;> rw [h] <;> norm_num
  rw [mul_one_div]
  gcongr

lemma val_three : val (fun _ => 3) = 1 / 3 := by
  have := (geo.mul_left 3).tsum_eq
  unfold val
  rw [show (1 / 3 : ℝ) = 3 * (1 / 9) by norm_num, ← this]
  congr 1; funext k; push_cast; ring

/-- Lena's state: her digits, and a place from which on they are all 3. -/
abbrev State := (ℕ → ℕ) × ℕ

def Good (p : State) : Prop := (∀ k, p.1 k = 3 ∨ p.1 k = 4) ∧ ∀ k, p.2 ≤ k → p.1 k = 3

lemma exists_place (p : State) (u : ℝ) (h : val p.1 < u) :
    ∃ k, p.2 ≤ k ∧ (1 : ℝ) / 10 ^ (k + 1) < u - val p.1 := by
  have t : Tendsto (fun k : ℕ => (1 : ℝ) / 10 ^ (k + 1)) atTop (𝓝 0) :=
    geo.summable.tendsto_atTop_zero
  exact ((eventually_ge_atTop p.2).and (t.eventually_lt_const (sub_pos.2 h))).exists

/-- Lena's move when Rolf's last number is `u`. -/
noncomputable def lena (p : State) (u : ℝ) : State :=
  if h : val p.1 < u then
    (Function.update p.1 (exists_place p u h).choose 4, (exists_place p u h).choose + 1)
  else (p.1, p.2 + 1)

lemma lena_good {p : State} (hp : Good p) (u : ℝ) :
    Good (lena p u) ∧ p.2 + 1 ≤ (lena p u).2 ∧ (∀ k, p.1 k ≤ (lena p u).1 k) ∧
      (∀ k, k < p.2 → (lena p u).1 k = p.1 k) := by
  unfold lena
  split_ifs with h
  · set k := (exists_place p u h).choose with hk
    have hk1 : p.2 ≤ k := (exists_place p u h).choose_spec.1
    refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, Nat.succ_le_succ hk1, fun i => ?_, fun i hi => ?_⟩
    · simp only [Function.update_apply]
      split_ifs
      · exact Or.inr rfl
      · exact hp.1 i
    · simp only at hi ⊢
      rw [Function.update_of_ne (by omega)]
      exact hp.2 i (by omega)
    · simp only [Function.update_apply]
      split_ifs with e
      · rcases hp.1 i with h | h <;> omega
      · exact le_rfl
    · simp only
      rw [Function.update_of_ne (by omega)]
  · exact ⟨⟨hp.1, fun k hk => hp.2 k (by simp only at hk; omega)⟩, le_rfl, fun _ => le_rfl,
      fun _ _ => rfl⟩

lemma lena_step {p : State} (hp : Good p) (u : ℝ) (h : val p.1 < u) :
    val p.1 < val (lena p u).1 ∧ val (lena p u).1 < u := by
  have g := (lena_good hp u).1
  unfold lena at g ⊢
  rw [dite_eq_left h] at g ⊢
  set k := (exists_place p u h).choose with hk
  obtain ⟨hk1, hk2⟩ := (exists_place p u h).choose_spec
  rw [← hk] at hk1 hk2
  have diff : val (Function.update p.1 k 4) = val p.1 + 1 / 10 ^ (k + 1) := by
    have s1 := summable_val (d := Function.update p.1 k 4) g.1
    have s2 := summable_val hp.1
    have : val (Function.update p.1 k 4) - val p.1 = 1 / 10 ^ (k + 1) := by
      unfold val
      rw [← s1.tsum_sub s2, tsum_eq_single k]
      · rw [Function.update_self, hp.2 k hk1]; push_cast; ring
      · intro i hi
        rw [Function.update_of_ne hi, sub_self]
    linarith
  have : (0 : ℝ) < 1 / 10 ^ (k + 1) := by positivity
  simp only
  rw [diff]
  constructor <;> linarith

/-- Lena's states, given Rolf's numbers `b`. -/
noncomputable def states (b : ℕ → ℝ) : ℕ → State
  | 0 => (fun _ => 3, 0)
  | n + 1 => lena (states b n) (b n)

lemma states_good (b : ℕ → ℝ) (n : ℕ) : Good (states b n) ∧ n ≤ (states b n).2 := by
  induction n with
  | zero => exact ⟨⟨fun _ => Or.inl rfl, fun _ _ => rfl⟩, le_rfl⟩
  | succ n ih =>
    have h := lena_good ih.1 (b n)
    exact ⟨h.1, le_trans (Nat.succ_le_succ ih.2) h.2.1⟩

/-- `three-four` -/
theorem three_four :
    ∃ A : (ℕ → ℝ) → ℕ → ℝ,
      (∀ b b' : ℕ → ℝ, ∀ n, (∀ m < n, b m = b' m) → A b n = A b' n) ∧
      (∀ b : ℕ → ℝ, 0 < A b 0 ∧ A b 0 < 1) ∧
      (∀ b : ℕ → ℝ, ∀ n, (∀ m ≤ n, A b m < b m ∧ b m < prev b m) →
        A b n < A b (n + 1) ∧ A b (n + 1) < b n) ∧
      (∀ b : ℕ → ℝ, (∀ m, A b m < b m ∧ b m < prev b m) →
        (∃ c, IsLUB (range (A b)) c) ∧ ∀ c, IsLUB (range (A b)) c → c ∈ T) := by
  have move : ∀ b : ℕ → ℝ, ∀ n, val (states b n).1 < b n →
      val (states b n).1 < val (states b (n + 1)).1 ∧ val (states b (n + 1)).1 < b n :=
    fun b n h => lena_step (states_good b n).1 (b n) h
  refine ⟨fun b n => val (states b n).1, ?_, fun b => ?_, fun b n h => move b n (h n le_rfl).1, ?_⟩
  · intro b b' n h
    have : states b n = states b' n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [states]
        rw [h n (Nat.lt_succ_self n), ih fun m hm => h m (hm.trans (Nat.lt_succ_self n))]
    simp only [this]
  · simp only [states, val_three]
    norm_num
  · intro b h
    -- the digits which stay
    set e : ℕ → ℕ := fun k => (states b (k + 1)).1 k with he
    have stepd : ∀ n k, (states b n).1 k ≤ (states b (n + 1)).1 k := fun n k =>
      (lena_good (states_good b n).1 (b n)).2.2.1 k
    have mono : ∀ k, Monotone fun n => (states b n).1 k := fun k =>
      monotone_nat_of_le_succ fun n => stepd n k
    have stable : ∀ n k, k < n → (states b n).1 k = e k := by
      intro n k hk
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | c
        · rw [← ih c]
          exact (lena_good (states_good b n).1 (b n)).2.2.2 k
            (lt_of_lt_of_le c (states_good b n).2)
        · subst c; rfl
    have le_e : ∀ n k, (states b n).1 k ≤ e k := by
      intro n k
      have h1 := mono k (le_max_left n (k + 1))
      have h2 := stable (max n (k + 1)) k (by omega)
      simp only at h1
      omega
    have e34 : ∀ k, e k = 3 ∨ e k = 4 := fun k => (states_good b (k + 1)).1.1 k
    have se := summable_val e34
    have sn := fun n => summable_val (states_good b n).1.1
    have upper : ∀ n, val (states b n).1 ≤ val e := by
      intro n
      refine (sn n).tsum_le_tsum (fun k => ?_) se
      have : ((states b n).1 k : ℝ) ≤ e k := by exact_mod_cast le_e n k
      gcongr
    have lim : Tendsto (fun n => val (states b n).1) atTop (𝓝 (val e)) := by
      unfold val
      refine tendsto_tsum_of_dominated_convergence (geo.summable.mul_left 4) (fun k => ?_) ?_
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop k] with n hn
        rw [stable n k hn]
      · refine Eventually.of_forall fun n k => ?_
        rw [Real.norm_of_nonneg (by positivity), mul_one_div]
        have : ((states b n).1 k : ℝ) ≤ 4 := by
          rcases (states_good b n).1.1 k with h | h <;> rw [h] <;> norm_num
        gcongr
    have lub : IsLUB (range fun n => val (states b n).1) (val e) := by
      refine ⟨by rintro _ ⟨n, rfl⟩; exact upper n, fun c hc => ?_⟩
      exact le_of_tendsto' lim fun n => hc ⟨n, rfl⟩
    exact ⟨⟨_, lub⟩, fun c hc => ⟨e, e34, hc.unique lub⟩⟩

/-! ## Lonely points -/

/-- `lonely` -/
theorem lonely (S : Set ℝ) (h : ∀ s ∈ S, ∃ d > 0, ∀ t ∈ S, |t - s| < d → t = s) :
    S.Countable := by
  choose d d0 hd using h
  have q : ∀ s : S, ∃ r : ℚ, (s : ℝ) < r ∧ (r : ℝ) < s + d s s.2 / 2 := fun s =>
    exists_rat_btwn (by linarith [d0 s s.2])
  choose r r1 r2 using q
  have key : ∀ s t : S, (s : ℝ) < t → r s ≠ r t := by
    intro s t hst e
    have h1 := r1 t
    have h2 := r2 s
    rw [← e] at h1
    have : (t : ℝ) = s := hd s s.2 t t.2 (by rw [abs_lt]; constructor <;> linarith [d0 s s.2])
    linarith
  have inj : Function.Injective r := by
    intro s t e
    rcases lt_trichotomy (s : ℝ) t with c | c | c
    · exact absurd e (key s t c)
    · exact Subtype.ext c
    · exact absurd e.symm (key t s c)
  exact Set.countable_coe_iff.1 inj.countable

/-! ## Endless wishes -/

/-- `wishes` -/
theorem wishes (m : ℕ → ℝ) (m0 : ∀ n, 0 < m n) (m3 : ∀ n, 3 * m n ≤ m (n + 1)) :
    ∃ x : ℝ, ∀ n, ∀ k : ℤ, 1 / 4 ≤ |m n * x - k| := by
  obtain ⟨k, hk'⟩ : ∃ k : ℕ → ℤ, ∀ n,
      k (n + 1) = ⌈m (n + 1) * (((k n : ℝ) + 1 / 4) / m n) - 1 / 4⌉ :=
    ⟨fun n => Nat.rec (motive := fun _ => ℤ) 0
      (fun n (j : ℤ) => ⌈m (n + 1) * (((j : ℝ) + 1 / 4) / m n) - 1 / 4⌉) n, fun _ => rfl⟩
  let l : ℕ → ℝ := fun n => ((k n : ℝ) + 1 / 4) / m n
  let r : ℕ → ℝ := fun n => ((k n : ℝ) + 3 / 4) / m n
  have lr : ∀ n, l n ≤ r n := fun n =>
    div_le_div_of_nonneg_right (by linarith) (m0 n).le
  have nest : ∀ n, l n ≤ l (n + 1) ∧ r (n + 1) ≤ r n := by
    intro n
    have hk : k (n + 1) = ⌈m (n + 1) * l n - 1 / 4⌉ := hk' n
    have h1 := Int.le_ceil (m (n + 1) * l n - 1 / 4)
    have h2 := Int.ceil_lt_add_one (m (n + 1) * l n - 1 / 4)
    rw [← hk] at h1 h2
    have len : r n = l n + (1 / 2) / m n := by
      simp only [l, r]; ring
    have ratio : 3 / 2 ≤ m (n + 1) * ((1 / 2) / m n) := by
      rw [mul_div_assoc', le_div_iff₀ (m0 n)]
      linarith [m3 n]
    constructor
    · change l n ≤ ((k (n + 1) : ℝ) + 1 / 4) / m (n + 1)
      rw [le_div_iff₀ (m0 _)]
      linarith
    · change ((k (n + 1) : ℝ) + 3 / 4) / m (n + 1) ≤ r n
      rw [div_le_iff₀ (m0 _), len]
      nlinarith
  have lmono : Monotone l := monotone_nat_of_le_succ fun n => (nest n).1
  have ranti : Antitone r := antitone_nat_of_succ_le fun n => (nest n).2
  have lr' : ∀ i n, l i ≤ r n := by
    intro i n
    rcases le_total i n with c | c
    · exact (lmono c).trans (lr n)
    · exact (lr i).trans (ranti c)
  have bdd : BddAbove (range l) := ⟨r 0, by rintro _ ⟨i, rfl⟩; exact lr' i 0⟩
  refine ⟨⨆ i, l i, fun n j => ?_⟩
  have h1 : l n ≤ ⨆ i, l i := le_ciSup bdd n
  have h2 : (⨆ i, l i) ≤ r n := ciSup_le fun i => lr' i n
  set x := ⨆ i, l i
  have a : (k n : ℝ) + 1 / 4 ≤ m n * x := by
    have := (div_le_iff₀ (m0 n)).1 h1
    linarith
  have b : m n * x ≤ (k n : ℝ) + 3 / 4 := by
    have := (le_div_iff₀ (m0 n)).1 h2
    linarith
  rw [le_abs]
  rcases le_or_gt j (k n) with c | c
  · left
    have : (j : ℝ) ≤ k n := by exact_mod_cast c
    linarith
  · right
    have : (k n : ℝ) + 1 ≤ j := by exact_mod_cast c
    linarith

end Arche.Lessons.Claims.Gaps1
