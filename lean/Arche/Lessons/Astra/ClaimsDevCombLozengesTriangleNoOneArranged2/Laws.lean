import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Band
import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Boxes

/-! Local probabilities for the regular hexagon, also on the boundary of a frozen patch. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Laws

open Filter Labels Concentration Slice Band Projection Spectral Real
open scoped Classical Topology
noncomputable section

variable {I : Type} {L : Filter I} [L.NeBot] {size : I → ℕ} {p : I → Tag} {P : Point}

/-- Occupied sites give the low spectral mass. Upright lozenges are its complement. -/
theorem bulk (hs : Tendsto size L atTop)
    (hp : Tendsto (fun i => position (size i) (p i)) L (𝓝 P))
    (hv : ∀ᶠ i in L, valid (size i) (p i)) (hh : 0 < H P) :
    Tendsto (fun i => chance (size i) (p i)) L
      (𝓝 (1 - arccos ((D P - 3)/(2*H P)) / π)) := by
  have hn := hs.eventually (eventually_gt_atTop 0)
  have he := Spectral.limit (v := fun i => vec (size i) (p i).1)
    ((hn.and hv).mono fun _ h => (data h.1 (Slice.on_line h.2).1.le).1)
    (away hs hp hv hh) (adjacent hs hp hv hh) hh
    ⟨8,hn.mono fun _ h => bounded h⟩ (level_limit.comp hs)
  apply (he.const_sub 1).congr'
  filter_upwards [hn,hv] with i hi hvi
  exact (probability hi hvi).symm

/-- This covers faces on the edge of the hexagon, even when a neighbour is absent. -/
theorem boundary (hs : Tendsto size L atTop)
    (hp : Tendsto (fun i => position (size i) (p i)) L (𝓝 P))
    (hv : ∀ᶠ i in L, valid (size i) (p i)) (hh : H P = 0) (hd : D P ≠ 3) :
    Tendsto (fun i => chance (size i) (p i)) L
      (𝓝 (1 - if D P < 3 then 1 else 0)) := by
  have hn := hs.eventually (eventually_gt_atTop 0)
  have he (j : ℤ) := link_limit hs hp j
  simp only [hh,neg_zero] at he
  have hm := Edge.limit (a := fun i => evals (size i) (p i).1)
    (v := fun i => vec (size i) (p i).1)
    (x := fun i => (p i).2 - lo (size i) (p i).1)
    ((hn.and hv).mono fun _ h => (data h.1 (Slice.on_line h.2).1.le).1)
    (hv.mono fun _ h => (Slice.on_line h).2)
    (diag_limit hs hp 0) (he 0) (he (-1))
    (by
      filter_upwards [hn,hv] with i hi hvi k
      obtain ⟨ht,hx⟩ := Slice.on_line hvi
      simpa only [add_zero,sub_eq_add_neg] using row hi ht.le hx k)
    (level_limit.comp hs) hd
  apply (hm.const_sub 1).congr'
  filter_upwards [hn,hv] with i hi hvi
  exact (probability hi hvi).symm

/-- The diagonal lies on one side of the cutoff by more than twice the
off-diagonal magnitude. This strict condition also works at the vertices. -/
def separated (P : Point) (r : ℝ) : Prop :=
  (r = 1 ∧ 3 + 2 * H P < D P) ∨ (r = 0 ∧ D P + 2 * H P < 3)

theorem extreme (hs : Tendsto size L atTop)
    (hp : Tendsto (fun i => position (size i) (p i)) L (𝓝 P))
    (hv : ∀ᶠ i in L, valid (size i) (p i)) {r : ℝ} (hr : separated P r) :
    Tendsto (fun i => chance (size i) (p i)) L (𝓝 r) := by
  have hh : 0 ≤ H P := sqrt_nonneg _
  rcases hh.eq_or_lt with hz | h
  · have ne : D P ≠ 3 := by rcases hr with a|a <;> linarith [a.2]
    have hb := boundary hs hp hv hz.symm ne
    rcases hr with ⟨rfl,a⟩|⟨rfl,a⟩
    · simpa only [ite_eq_right (by linarith : ¬ D P < 3),sub_zero] using hb
    · simpa only [ite_eq_left (by linarith : D P < 3),sub_self] using hb
  · have hb := bulk hs hp hv h
    rcases hr with ⟨rfl,a⟩|⟨rfl,a⟩
    · have h₁ : 1 ≤ (D P - 3)/(2*H P) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      simpa only [arccos_of_one_le h₁,zero_div,sub_zero] using hb
    · have h₂ : (D P - 3)/(2*H P) ≤ -1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      simpa only [arccos_of_le_neg_one h₂,div_self pi_ne_zero,sub_self] using hb

omit [L.NeBot] in
theorem local_of_seq {r : ℝ} (h : ∀ (size : ℕ → ℕ) (p : ℕ → Tag),
    Tendsto size atTop atTop → Tendsto (fun i => position (size i) (p i)) atTop (𝓝 P) →
    (∀ i, valid (size i) (p i)) → Tendsto (fun i => chance (size i) (p i)) atTop (𝓝 r)) :
    localChance P r := by
  intro ε hε
  by_contra hf
  have bad (i : ℕ) : ∃ n ≥ i, ∃ p, valid n p ∧ dist (position n p) P < 1 / ((i:ℝ)+1) ∧
      ε ≤ |chance n p - r| := by
    by_contra! h'
    exact hf ⟨_,by positivity,eventually_atTop.mpr ⟨i,h'⟩⟩
  choose q hq p hv hp he using bad
  have hs : Tendsto q atTop atTop := tendsto_atTop_mono hq tendsto_id
  have hpos : Tendsto (fun i => position (q i) (p i)) atTop (𝓝 P) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun i => (hp i).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp (h q p hs hpos hv) ε hε).exists
  rw [Real.dist_eq] at hi
  exact hi.not_ge (he i)

omit [L.NeBot] in
theorem patch {r : ℝ} (hr : separated P r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ p : Tag, valid n p → dist (position n p) P < δ →
        |chance n p - r| < ε := by
  have nb : {Q | separated Q r} ∈ 𝓝 P := by
    have hc : Continuous D := by unfold D β η; fun_prop
    have hh : Continuous H := by unfold H β η; fun_prop
    rcases hr with ⟨e,hl⟩|⟨e,hl⟩
    · exact Filter.mem_of_superset ((isOpen_lt (f := fun Q => 3 + 2*H Q) (by fun_prop) hc).mem_nhds hl)
        (fun _ h => Or.inl ⟨e,h⟩)
    · exact Filter.mem_of_superset ((isOpen_lt (f := fun Q => D Q + 2*H Q) (by fun_prop)
        (continuous_const (y := 3))).mem_nhds hl) (fun _ h => Or.inr ⟨e,h⟩)
  obtain ⟨δ,hδ,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nb
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  by_contra hf
  rw [not_eventually,frequently_atTop] at hf
  push Not at hf
  choose q hq p hv hp he using hf
  have hs : Tendsto q atTop atTop := tendsto_atTop_mono hq tendsto_id
  obtain ⟨Q,hQ,φ,hφ,hp'⟩ := (isCompact_closedBall P δ).tendsto_subseq
    (x := fun i => position (q i) (p i)) (fun i => Metric.mem_closedBall.mpr (hp i).le)
  have hc := extreme (size := q ∘ φ) (p := p ∘ φ) (hs.comp hφ.tendsto_atTop)
    hp' (.of_forall fun i => hv (φ i)) (sub hQ)
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hc ε hε).exists
  rw [Real.dist_eq] at hi
  exact hi.not_ge (he (φ i))

theorem typical_of_uniform {W : Windows} (hw : admissible W) {r : ℝ}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p ∈ W n, |chance n p - r| < ε)
    (h : r = 0 ∨ r = 1 ∨ deep W) : typical Hex W upright r := by
  apply concentrate Hex W upright r _ _ hu
  · rcases h with a|a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · refine Or.inr (Or.inr ⟨a,?_⟩)
      filter_upwards [eventually_gt_atTop 0,hw] with n hn hW
      exact Tags.fluctuation hn hW.2
  · filter_upwards [eventually_gt_atTop 0,hw] with n hn hW
    obtain ⟨fin,ne⟩ := Uniform.sample n hn
    exact ⟨fin,ne,hW.1⟩
  · exact .of_forall fun _ _ _ _ => by unfold upright; split <;> norm_num

theorem frozen_patch {r : ℝ} (hr : separated P r) : frozen P r := by
  obtain ⟨δ,hδ,hu⟩ := patch hr
  refine ⟨δ,hδ,fun W hw hin => typical_of_uniform hw ?_ ?_⟩
  · intro ε hε
    filter_upwards [hw,hin,hu ε hε] with n h hn he p hp
    exact he p (h.2 p hp) (hn p hp)
  · exact hr.elim (fun h => Or.inr (Or.inl h.1)) (fun h => Or.inl h.1)

theorem at_separated {r : ℝ} (hr : separated P r) : localChance P r :=
  local_of_seq fun _ _ hs hp hv => extreme hs hp (.of_forall hv) hr

theorem mixed_patch {r : ℝ} (hc : localChance P r) {W : Windows}
    (hw : admissible W) (hf : focuses W P) (hd : deep W) : typical Hex W upright r := by
  apply typical_of_uniform hw _ (Or.inr (Or.inr hd))
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := hc ε hε
  filter_upwards [hw,hf δ hδ,he] with n h hn ha p hp
  exact ha p (h.2 p hp) (hn p hp)

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Laws
