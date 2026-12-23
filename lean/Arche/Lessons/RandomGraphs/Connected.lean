import Mathlib
import Arche.Lessons.RandomGraphs.Isolated
import Arche.Lessons.RandomGraphs.SmallParts
import Arche.Lessons.RandomGraphs.Threshold

/-! When does everything hang together? The theorem of Erdős and Rényi. -/

noncomputable section
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace Arche.Lessons.RandomGraphs.Connected
open Arche.Lessons.RandomGraphs.Shared Arche.Lessons.RandomGraphs.Components
open Arche.Lessons.RandomGraphs.Logs

/-- The property to be connected. -/
def Conn : Property := fun _ G => G.Connected

lemma conn_increasing : Increasing Conn := fun _ _ _ le h => h.mono le

lemma conn_nontrivial : Shared.Nontrivial Conn := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact ⟨⟨⊤, connected_top⟩, ⊥, fun h => (h.exists_isTree_le).elim fun T ⟨le, hT⟩ => by
    obtain ⟨v, a⟩ := hT.connected.preconnected.exists_adj_of_nontrivial (⟨0, by omega⟩ : Fin n)
    exact le a⟩

/-- Step 2: the probability of being connected differs from the probability that no vertex is
isolated by a number that tends to zero. -/
lemma critical_limit (c : ℝ) :
    Tendsto (fun n => prob (critical c n) (Conn n)) atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
  have iso := Isolated.isolated c 0
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at iso
  have low := iso.sub (SmallParts.smallParts c)
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low iso ?_ ?_
  · filter_upwards [critical_pos c, critical_half c, eventually_ge_atTop 1] with n h0 h1 hn
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [sub_le_iff_le_add]
    refine (prob_mono h0.le (by linarith) fun G hG => ?_).trans
      (prob_or_le h0.le (by linarith) (Conn n) _)
    by_contra! h
    refine h.2 (split h.1 fun v => ?_)
    have := (card_eq_zero.mp hG).symm ▸ (notMem_empty v)
    simpa using this
  · filter_upwards [critical_pos c, critical_half c, eventually_ge_atTop 2] with n h0 h1 hn
    refine prob_mono h0.le (by linarith) fun G hG => card_eq_zero.mpr ?_
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    refine filter_eq_empty_iff.mpr fun v _ h => ?_
    obtain ⟨w, a⟩ := hG.preconnected.exists_adj_of_nontrivial v
    exact h w a

/-- Comparison with every fixed `c`: large probabilities. -/
lemma above {p : ℕ → ℝ} (h1 : ∀ᶠ n in atTop, p n ≤ 1)
    (h : ∀ c, ∀ᶠ n in atTop, critical c n ≤ p n) :
    Tendsto (fun n => prob (p n) (Conn n)) atTop (𝓝 1) := by
  have lim : Tendsto (fun c : ℝ => Real.exp (-Real.exp (-c))) atTop (𝓝 1) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.neg).rexp
    simpa using this
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨c, hc⟩ := (lim.eventually_const_lt ha).exists
    filter_upwards [(critical_limit c).eventually_const_lt hc, h c, critical_pos c, h1]
      with n g l h0 h1
    exact g.trans_le ((Threshold.threshold Conn conn_increasing).1 n _ _ h0.le l h1)
  · filter_upwards [h 0, critical_pos 0, h1] with n l h0 h1
    exact (prob_le_one (h0.le.trans l) h1 _).trans_lt ha

/-- Comparison with every fixed `c`: small probabilities. -/
lemma below {p : ℕ → ℝ} (h0 : ∀ᶠ n in atTop, 0 ≤ p n)
    (h : ∀ c, ∀ᶠ n in atTop, p n ≤ critical c n) :
    Tendsto (fun n => prob (p n) (Conn n)) atTop (𝓝 0) := by
  have lim : Tendsto (fun c : ℝ => Real.exp (-Real.exp (-c))) atBot (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [h 0, critical_half 0, h0] with n l h1 h0
    exact ha.trans_le (prob_nonneg h0 (by linarith) _)
  · obtain ⟨c, hc⟩ := (lim.eventually_lt_const ha).exists
    filter_upwards [(critical_limit c).eventually_lt_const hc, h c, critical_half c, h0]
      with n g l h1 h0
    exact ((Threshold.threshold Conn conn_increasing).1 n _ _ h0 l (by linarith)).trans_lt g

lemma critical_le {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, critical c n ≤ (1 + b) * Real.log n / n := by
  filter_upwards [log_atTop.eventually_ge_atTop (c / b)] with n h
  rw [div_le_iff₀ hb] at h
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

lemma le_critical {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, (1 - b) * Real.log n / n ≤ critical c n := by
  filter_upwards [log_atTop.eventually_ge_atTop (-c / b)] with n h
  rw [div_le_iff₀ hb] at h
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

/-- prob.graphs.connected.proof: the limit for `p = (ln n + c) / n`, the threshold `ln n / n`, and
the two sides `(1 ± ε) ln n / n` for each `ε > 0` (with `ε ≤ 1` for the lower side, where
`(1 - ε) ln n / n` has to be a probability). -/
theorem connected :
    (∀ c : ℝ, Tendsto (fun n : ℕ => prob ((Real.log n + c) / n) fun G : SimpleGraph (Fin n) =>
      G.Connected) atTop (𝓝 (Real.exp (-Real.exp (-c))))) ∧
    (Increasing (fun _ G => G.Connected) ∧ Shared.Nontrivial (fun _ G => G.Connected) ∧
      IsThreshold (fun _ G => G.Connected) fun n => Real.log n / n) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => prob ((1 + ε) * Real.log n / n) fun G : SimpleGraph (Fin n) =>
        G.Connected) atTop (𝓝 1) ∧
      (ε ≤ 1 → Tendsto (fun n : ℕ => prob ((1 - ε) * Real.log n / n)
        fun G : SimpleGraph (Fin n) => G.Connected) atTop (𝓝 0)) := by
  refine ⟨critical_limit, ⟨conn_increasing, conn_nontrivial, fun p hp => ⟨fun h => ?_, fun h => ?_⟩⟩,
    fun ε hε => ⟨?_, fun h1 => ?_⟩⟩
  · refine below (.of_forall fun n => (hp n).1) fun c => ?_
    filter_upwards [h.eventually_lt_const (show (0:ℝ) < 1 / 2 by norm_num),
      le_critical (show (0:ℝ) < 1 / 2 by norm_num) c, log_atTop.eventually_gt_atTop 0,
      eventually_ge_atTop 1] with n h1 h2 h3 h4
    have : 0 < Real.log n / n := div_pos h3 (by exact_mod_cast h4)
    rw [div_lt_iff₀ this] at h1
    refine h1.le.trans (le_trans (le_of_eq ?_) h2)
    ring
  · refine above (.of_forall fun n => (hp n).2) fun c => ?_
    filter_upwards [h.eventually_ge_atTop 2, critical_le one_pos c,
      log_atTop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n h1 h2 h3 h4
    have : 0 < Real.log n / n := div_pos h3 (by exact_mod_cast h4)
    rw [le_div_iff₀ this] at h1
    refine h2.trans (le_trans (le_of_eq ?_) h1)
    ring
  · refine above ?_ (critical_le hε)
    have := (log_pow_div 1).const_mul (1 + ε)
    rw [mul_zero] at this
    filter_upwards [this.eventually_lt_const one_pos] with n h
    rw [pow_one, ← mul_div_assoc] at h
    exact h.le
  · refine below (.of_forall fun n => ?_) (le_critical hε)
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_natCast_nonneg n)) (Nat.cast_nonneg n)

end Arche.Lessons.RandomGraphs.Connected
