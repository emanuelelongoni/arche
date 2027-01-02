import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals1.Rests
open Set Filter Topology
noncomputable section

/-- Index zero represents the first fraction, whose rest lasts half a minute. -/
def weight (n : ℕ) : ℝ := 1 / 2 / 2 ^ n

lemma weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

variable (r : ℕ → ℝ)

def step (x : ℝ) (n : ℕ) := if r n < x then weight n else 0
def T (x : ℝ) := x + ∑' n, step r x n
def places (t : ℝ) := {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ T r x ≤ t}
def s (t : ℝ) := sSup (places r t)

private lemma bound (x : ℝ) (n : ℕ) : ‖step r x n‖ ≤ weight n := by
  unfold step
  split <;> simp [abs_of_pos (weight_pos n), (weight_pos n).le]

private lemma summ (x : ℝ) : Summable (step r x) :=
  .of_norm_bounded (summable_geometric_two' 1) (bound r x)

private lemma expand {x y : ℝ} (h : x ≤ y) : y - x ≤ T r y - T r x := by
  have he : ∀ n, step r x n ≤ step r y n := by
    intro n
    unfold step
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact (h₂ (h₁.trans_le h)).elim
    · exact (weight_pos n).le
    · exact le_rfl
  have := (summ r x).tsum_le_tsum he (summ r y)
  unfold T
  linarith

private lemma strict : StrictMono (T r) := by
  intro x y h
  linarith [expand r h.le]

/-- Dominated convergence for the geometric series of waiting times. -/
private lemma limit {l : Filter ℝ} {a : ℝ} (hl : l ≤ 𝓝 a) (g : ℕ → ℝ)
    (hg : ∀ n, ∀ᶠ x in l, step r x n = g n) :
    Tendsto (T r) l (𝓝 (a + ∑' n, g n)) := by
  have ht : Tendsto (fun x => ∑' n, step r x n) l (𝓝 (∑' n, g n)) :=
    tendsto_tsum_of_dominated_convergence (f := step r) (g := g)
      (summable_geometric_two' 1)
      (fun n => tendsto_const_nhds.congr' ((hg n).mono fun _ e => e.symm))
      (Eventually.of_forall (bound r))
  exact (show Tendsto (fun x => x) l (𝓝 a) from hl).add ht

private lemma away {l : Filter ℝ} {a : ℝ} (hl : l ≤ 𝓝 a) (n : ℕ) (hn : r n ≠ a) :
    ∀ᶠ x in l, step r x n = step r a n := by
  rcases lt_or_gt_of_ne hn with h | h
  · filter_upwards [hl (Ioi_mem_nhds h)] with x hx
    simp [step, h, show r n < x from hx]
  · filter_upwards [hl (Iio_mem_nhds h)] with x hx
    simp [step, h.not_gt, (show x < r n from hx).not_gt]

private lemma left (a : ℝ) : Tendsto (T r) (𝓝[<] a) (𝓝 (T r a)) := by
  apply limit r nhdsWithin_le_nhds (step r a)
  intro n
  by_cases hn : r n = a
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp [step, hn, (show x < a from hx).not_gt]
  · exact away r nhdsWithin_le_nhds n hn

private lemma right (hinj : Function.Injective r) (n : ℕ) :
    Tendsto (T r) (𝓝[>] (r n)) (𝓝 (T r (r n) + weight n)) := by
  let d (k : ℕ) := if k = n then weight n else 0
  have hd : Summable d := summable_of_ne_finset_zero (s := {n}) (by simp [d])
  have hs : ∑' k, d k = weight n := by simp [d]
  have he : T r (r n) + weight n = r n + ∑' k, (step r (r n) k + d k) := by
    rw [(summ r _).tsum_add hd, hs, T, add_assoc]
  rw [he]
  apply limit r nhdsWithin_le_nhds
  intro k
  by_cases hk : k = n
  · subst k
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [step, d, show r n < x from hx]
  · simpa [d, hk] using away r (nhdsWithin_le_nhds (s := Ioi (r n))) k (hinj.ne hk)

private lemma jump (hinj : Function.Injective r) (n : ℕ) {y : ℝ} (hy : r n < y) :
    weight n < T r y - T r (r n) := by
  have h := le_of_tendsto ((right r hinj n).sub
    (show Tendsto (fun x => x) (𝓝[>] (r n)) (𝓝 (r n)) from nhdsWithin_le_nhds))
    (b := T r y - y) (by
      filter_upwards [Ioc_mem_nhdsGT hy] with x hx
      linarith [expand r hx.2])
  linarith

variable (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
include hr

private lemma start : T r 0 = 0 := by
  simp [T, step, fun n => (hr n).1.not_gt]

private lemma finish : T r 1 = 2 := by
  simp only [T, step, fun n => (hr n).2, ↓reduceIte, weight, tsum_geometric_two']
  norm_num

private lemma nonempty {t : ℝ} (ht : 0 ≤ t) : (places r t).Nonempty :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, (start r hr).le.trans ht⟩

omit hr in
private lemma bounded (t : ℝ) : BddAbove (places r t) := ⟨1, fun _ h => h.1.2⟩

private lemma mem {t : ℝ} (ht : 0 ≤ t) : s r t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_csSup (bounded r t) (show (0 : ℝ) ∈ places r t from
    ⟨⟨le_rfl, zero_le_one⟩, (start r hr).le.trans ht⟩),
    csSup_le (nonempty r hr ht) fun _ hx => hx.1.2⟩

private lemma mono {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) : s r t ≤ s r u :=
  csSup_le_csSup (bounded r u) (nonempty r hr ht) fun _ hx => ⟨hx.1, hx.2.trans h⟩

private lemma speed {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) :
    0 ≤ s r u - s r t ∧ s r u - s r t ≤ u - t := by
  refine ⟨sub_nonneg.mpr (mono r hr ht h), sub_le_iff_le_add.mpr ?_⟩
  apply csSup_le (nonempty r hr (ht.trans h))
  intro y hy
  by_cases h0 : 0 ≤ y - (u - t)
  · have hm : y - (u - t) ∈ places r t := by
      refine ⟨⟨h0, by linarith [hy.1.2]⟩, ?_⟩
      linarith [expand r (show y - (u - t) ≤ y by linarith), hy.2]
    have hb : y - (u - t) ≤ s r t := le_csSup (bounded r t) hm
    linarith
  · linarith [(mem r hr ht).1]

private lemma undo {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : s r (T r x) = x := by
  have ht := (start r hr).ge.trans ((strict r).monotone hx.1)
  exact le_antisymm (csSup_le (nonempty r hr ht) fun _ hy =>
    (strict r).le_iff_le.mp hy.2) (le_csSup (bounded r _) ⟨hx, le_rfl⟩)

private lemma cont_s : ContinuousOn (s r) (Icc 0 2) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro u hu h
  rw [Real.dist_eq] at h ⊢
  rcases le_total t u with htu | hut
  · have hs := speed r hr ht.1 htu
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((le_abs_self _).trans_lt h)
  · have hs := speed r hr hu.1 hut
    rw [abs_sub_comm, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((le_abs_self _).trans_lt (by rwa [abs_sub_comm]))

/-- The level interval is exact, with both endpoints included. -/
private lemma level (hinj : Function.Injective r) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    s r t = r n ↔ t ∈ Icc (T r (r n)) (T r (r n) + weight n) := by
  have hn := hr n
  constructor
  · intro hs
    constructor
    · apply le_of_tendsto (left r (r n))
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxs : x < s r t := (show x < r n from hx).trans_eq hs.symm
      obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup (nonempty r hr ht) hxs
      exact ((strict r) hxy).le.trans hy.2
    · apply ge_of_tendsto (right r hinj n)
      filter_upwards [Ioc_mem_nhdsGT hn.2] with x hx
      by_contra! h
      have hxt : x ∈ places r t := ⟨⟨hn.1.le.trans hx.1.le, hx.2⟩, h.le⟩
      have hxs : x ≤ s r t := le_csSup (bounded r t) hxt
      exact hx.1.not_ge (hxs.trans hs.le)
  · intro h
    refine le_antisymm (csSup_le (nonempty r hr ht) ?_) (le_csSup (bounded r t)
      ⟨⟨hn.1.le, hn.2.le⟩, h.1⟩)
    intro y hy
    by_contra! hny
    linarith [jump r hinj n hny, hy.2, h.2]

private lemma endpoint (hinj : Function.Injective r) (n : ℕ) :
    0 ≤ T r (r n) ∧ T r (r n) + weight n ≤ 2 := by
  constructor
  · exact (start r hr).ge.trans ((strict r).monotone (hr n).1.le)
  · linarith [jump r hinj n (hr n).2, finish r hr]

private lemma interval (hinj : Function.Injective r)
    (all : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → ∃ n, r n = q)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ ∀ t ∈ Icc c d, s r t = s r c := by
  rcases (mono r hr ha hab.le).eq_or_lt with he | h
  · refine ⟨a, b, le_rfl, hab, le_rfl, fun t ht => ?_⟩
    exact le_antisymm ((mono r hr (ha.trans ht.1) ht.2).trans he.ge) (mono r hr ha ht.1)
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
  obtain ⟨n, hn⟩ := all q ⟨(mem r hr ha).1.trans_lt hq₁,
    hq₂.trans_le (mem r hr (ha.trans hab.le)).2⟩
  rw [← hn] at hq₁ hq₂
  let c := T r (r n)
  let d := c + weight n
  have hc : 0 ≤ c := (endpoint r hr hinj n).1
  have hcd : c < d := lt_add_of_pos_right _ (weight_pos n)
  have hc' : s r c = r n := undo r hr ⟨(hr n).1.le, (hr n).2.le⟩
  have hd' : s r d = r n := (level r hr hinj n (hc.trans hcd.le)).mpr ⟨hcd.le, le_rfl⟩
  refine ⟨c, d, ?_, hcd, ?_, fun t ht =>
    ((level r hr hinj n (hc.trans ht.1)).mpr ht).trans hc'.symm⟩
  · by_contra! hca
    exact hq₁.not_ge (hc'.ge.trans (mono r hr hc hca.le))
  · by_contra! hbd
    exact hq₂.not_ge ((mono r hr (ha.trans hab.le) hbd.le).trans hd'.le)

/-- All rational rests, with zero-based indexing and no hypotheses on the order
    of the enumeration. The sum is of the lengths of the exact level intervals. -/
theorem m5 (hinj : Function.Injective r)
    (_rat : ∀ n, ∃ q : ℚ, r n = q)
    (all : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → ∃ n, r n = q) :
    StrictMono (T r) ∧ T r 0 = 0 ∧ T r 1 = 2 ∧
    (∀ n y, r n < y → weight n < T r y - T r (r n)) ∧
    (∀ x : ℝ, (∀ n, r n ≠ x) → ContinuousAt (T r) x) ∧
    (∀ t u : ℝ, 0 ≤ t → t ≤ u → u ≤ 2 → 0 ≤ s r u - s r t ∧ s r u - s r t ≤ u - t) ∧
    ContinuousOn (s r) (Icc 0 2) ∧ (∀ x ∈ Icc (0 : ℝ) 1, s r (T r x) = x) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 2 →
      ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ ∀ t ∈ Icc c d, s r t = s r c) ∧
    (∀ n, 0 ≤ T r (r n) ∧ T r (r n) + weight n ≤ 2 ∧
      {t ∈ Icc (0 : ℝ) 2 | s r t = r n} = Icc (T r (r n)) (T r (r n) + weight n)) ∧
    HasSum (fun n => (T r (r n) + weight n) - T r (r n)) 1 := by
  refine ⟨strict r, start r hr, finish r hr, fun n _ h => jump r hinj n h, ?_,
    fun _ _ ht h _ => speed r hr ht h, cont_s r hr, fun _ hx => undo r hr hx,
    fun a b ha hab _ => interval r hr hinj all a b ha hab, ?_, ?_⟩
  · intro x hx
    exact limit r le_rfl (step r x) (fun n => away r le_rfl n (hx n))
  · intro n
    obtain ⟨hl, hu⟩ := endpoint r hr hinj n
    refine ⟨hl, hu, ?_⟩
    ext t
    constructor
    · exact fun h => (level r hr hinj n h.1.1).mp h.2
    · intro h
      have ht := hl.trans h.1
      exact ⟨⟨ht, h.2.trans hu⟩, (level r hr hinj n ht).mpr h⟩
  · simpa only [add_sub_cancel_left, weight] using hasSum_geometric_two' 1

end
end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals1.Rests
