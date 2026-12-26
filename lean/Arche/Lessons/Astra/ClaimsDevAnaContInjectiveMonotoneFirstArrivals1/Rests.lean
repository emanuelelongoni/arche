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

