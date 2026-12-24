import Mathlib
import Arche.Lessons.Elliptic.GoodCorner

/-!
Elliptic functions as in `ana.elliptic.function`, and part (b) of `ana.elliptic.liouville`: the sum
of the residues in `P_a` is `0`. The integrals along opposite sides cancel.
-/

open Filter Set Topology Complex
noncomputable section
namespace Arche.Lessons.Elliptic.ResidueSum
open ParallelogramResidue GoodCorner LocalResidue

variable {L : PeriodPair} {f g : ℂ → ℂ} {a z w : ℂ}

/-- An elliptic function for the lattice: holomorphic except for poles, with the periods of the
lattice. A Lean function has a value at a pole too; nothing is assumed about it. That the poles have
no limit point is a part of `MeromorphicAt`. -/
structure IsElliptic (L : PeriodPair) (f : ℂ → ℂ) : Prop where
  holo : ∀ z, AnalyticAt ℂ f z ∨ (MeromorphicAt f z ∧ meromorphicOrderAt f z < 0)
  periodic : ∀ z, AnalyticAt ℂ f z → ∀ w ∈ L.lattice, f (z+w) = f z

/-- An auxiliary notion for `f'/(f-c)` and similar functions: meromorphic, and periodic outside a
set without limit points. -/
structure Germ (L : PeriodPair) (g : ℂ → ℂ) : Prop where
  mer : Meromorphic g
  per : ∀ w ∈ L.lattice, ∀ z, ∀ᶠ y in 𝓝[≠] z, g (y+w) = g y

lemma IsElliptic.mer (h : IsElliptic L f) : Meromorphic f :=
  fun z => (h.holo z).elim (·.meromorphicAt) (·.1)

lemma IsElliptic.germ (h : IsElliptic L f) : Germ L f :=
  ⟨h.mer, fun w hw z => (h.mer z).eventually_analyticAt.mono fun y hy => h.periodic y hy w hw⟩

lemma shift_tendsto (w z : ℂ) : Tendsto (fun y => y + w) (𝓝[≠] z) (𝓝[≠] (z+w)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : ContinuousAt (fun y => y + w) z := by fun_prop
    exact this.continuousWithinAt.tendsto
  · filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ z)
    exact fun k => hy (add_right_cancel k)

/-- The points at which `g` is not holomorphic. -/
def exc (g : ℂ → ℂ) : Set ℂ := {z | ¬ AnalyticAt ℂ g z}

lemma exc_sparse (h : Meromorphic g) : Sparse (exc g) :=
  fun z => (h z).eventually_analyticAt.mono fun _ hw k => k hw

lemma Germ.value (h : Germ L g) (hw : w ∈ L.lattice) (h1 : AnalyticAt ℂ g z)
    (h2 : AnalyticAt ℂ g (z+w)) : g (z+w) = g z := by
  have t1 : Tendsto g (𝓝[≠] z) (𝓝 (g z)) := h1.continuousAt.continuousWithinAt.tendsto
  have t2 : Tendsto g (𝓝[≠] (z+w)) (𝓝 (g (z+w))) := h2.continuousAt.continuousWithinAt.tendsto
  exact tendsto_nhds_unique ((t2.comp (shift_tendsto w z)).congr' (h.per w hw z)) t1

lemma Germ.order (h : Germ L g) (hw : w ∈ L.lattice) (z : ℂ) :
    meromorphicOrderAt g (z+w) = meromorphicOrderAt g z := by
  rw [← meromorphicOrderAt_congr (h.per w hw z)]
  have := meromorphicOrderAt_comp_of_deriv_ne_zero (f := g) (g := fun y => y + w) (x := z)
    (by fun_prop) (by simp)
  exact this.symm

lemma Germ.residue (h : Germ L g) (hw : w ∈ L.lattice) (z : ℂ) : res g (z+w) = res g z :=
  res_shift w (h.per w hw z) (h.mer z)

lemma Germ.swap (h : Germ L g) : Germ (swap L) g := ⟨h.mer, by rw [swap_lattice]; exact h.per⟩

/-- Opposite sides are run through in opposite directions, and `g` has the same values there. -/
lemma cancel (h : Germ L g) (b : ∀ z ∈ border a L.ω₁ L.ω₂, z ∉ exc g) :
    boundary g a L.ω₁ L.ω₂ = 0 := by
  have an (z : ℂ) (hz : z ∈ border a L.ω₁ L.ω₂) : AnalyticAt ℂ g z := not_not.mp (b z hz)
  have e1 : side g (a + L.ω₂) L.ω₁ = side g a L.ω₁ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨h1, -, h3, -⟩ := sides (a := a) (u := L.ω₁) (v := L.ω₂) ht
    rw [add_right_comm] at h3
    simp only [add_right_comm a L.ω₂, h.value L.ω₂_mem_lattice (an _ h1) (an _ h3)]
  have e2 : side g (a + L.ω₁) L.ω₂ = side g a L.ω₂ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨-, h2, -, h4⟩ := sides (a := a) (u := L.ω₁) (v := L.ω₂) ht
    rw [add_right_comm] at h2
    simp only [add_right_comm a L.ω₁, h.value L.ω₁_mem_lattice (an _ h4) (an _ h2)]
  rw [boundary, e1, e2]
  ring

/-- Step 2 for a meromorphic function without exceptional points on the border of `P_a`: the
integral is `2πi` times the sum of the residues in `P_a`. -/
lemma integral_cell (o : 0 < (L.ω₂/L.ω₁).im) (h : Meromorphic g)
    (b : ∀ z ∈ border a L.ω₁ L.ω₂, z ∉ exc g) :
    boundary g a L.ω₁ L.ω₂ = 2*Real.pi*I * ∑ᶠ z ∈ cell L a, res g z := by
  have sp := exc_sparse h
  obtain ⟨U, oU, cU, sub, inside⟩ := around sp b
  have fin : (exc g ∩ openPar a L.ω₁ L.ω₂).Finite :=
    (sp.finite (closed_compact a L.ω₁ L.ω₂)).subset fun z hz =>
      ⟨hz.1, let ⟨s, hs, t, ht, e⟩ := hz.2
        ⟨s, Ioo_subset_Icc_self hs, t, Ioo_subset_Icc_self ht, e⟩⟩
  rw [residues o oU cU sub fin.toFinset (fun z hz => ((fin.mem_toFinset).mp hz).2)
    (fun z hz hn => ?_) (fun z _ => h z)]
  · congr 1
    symm
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext z
    simp only [mem_inter_iff, fin.coe_toFinset, Function.mem_support]
    refine and_congr_left fun r => ?_
    have hE : z ∈ exc g := fun k => r (res_analytic k)
    refine ⟨fun hz => ⟨hE, closed_cases (cell_closed hz) fun k => b z k hE⟩, fun hz => ?_⟩
    obtain ⟨s, hs, t, ht, e⟩ := hz.2
    exact ⟨s, Ioo_subset_Ico_self hs, t, Ioo_subset_Ico_self ht, e⟩
  · by_contra k
    have hE : z ∈ exc g := fun an => k an.differentiableAt
    exact hn (fin.mem_toFinset.mpr ⟨hE, inside z hz hE⟩)

/-- The residues in every `P_a` add up to `0`. -/
lemma Germ.sum_zero (h : Germ L g) (a : ℂ) : ∑ᶠ z ∈ cell L a, res g z = 0 := by
  have oriented (L : PeriodPair) (h : Germ L g) (o : 0 < (L.ω₂/L.ω₁).im) :
      ∑ᶠ z ∈ cell L a, res g z = 0 := by
    obtain ⟨a', b⟩ := corner (exc_sparse h.mer).countable L
    rw [sum_exchange (fun z w hw => h.residue hw z) a a']
    have := integral_cell o h.mer b
    rw [cancel h b] at this
    exact (mul_eq_zero.mp this.symm).resolve_left Complex.two_pi_I_ne_zero
  rcases orient L with o | o
  · exact oriented L h o
  · rw [← swap_cell]
    exact oriented _ h.swap o

/-! ### Poles and the order -/

/-- The poles in `P_a`. -/
def poles (L : PeriodPair) (f : ℂ → ℂ) (a : ℂ) : Set ℂ :=
  {z | z ∈ cell L a ∧ meromorphicOrderAt f z < 0}

lemma cell_finite {E : Set ℂ} (h : Sparse E) (L : PeriodPair) (a : ℂ) : (E ∩ cell L a).Finite :=
  (h.finite (closed_compact a L.ω₁ L.ω₂)).subset fun _ hz => ⟨hz.1, cell_closed hz.2⟩

lemma poles_finite (h : Meromorphic f) (a : ℂ) : (poles L f a).Finite :=
  (cell_finite (exc_sparse h) L a).subset fun _ hz =>
    ⟨fun k => absurd k.meromorphicOrderAt_nonneg (not_le.mpr hz.2), hz.1⟩

/-- The order of the pole of `f` at `z`; it is `0` if there is no pole. -/
def poleOrder (f : ℂ → ℂ) (z : ℂ) : ℕ := (-(meromorphicOrderAt f z).untop₀).toNat

lemma poleOrder_pos : 0 < poleOrder f z ↔ meromorphicOrderAt f z < 0 := by
  unfold poleOrder
  cases h : meromorphicOrderAt f z with
  | top => simp
  | coe n =>
    rw [WithTop.untop₀_coe]
    have : ((n : WithTop ℤ) < 0) ↔ n < 0 := by exact_mod_cast Iff.rfl
    rw [this]
    omega

/-- The order of `f`: the number of its poles in `P_a`, where a pole of order `m` counts `m`
times. -/
def order (L : PeriodPair) (f : ℂ → ℂ) (a : ℂ) : ℕ := ∑ᶠ z ∈ poles L f a, poleOrder f z

lemma order_cell (f : ℂ → ℂ) (a : ℂ) : order L f a = ∑ᶠ z ∈ cell L a, poleOrder f z := by
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext z
  simp only [poles, mem_inter_iff, mem_ofPred_eq, Function.mem_support, and_assoc]
  refine and_congr_right fun _ => ⟨fun k => k.2, fun k => ⟨?_, k⟩⟩
  exact poleOrder_pos.mp (Nat.pos_of_ne_zero k)

/-- The order does not depend on `a`. -/
lemma order_corner (h : IsElliptic L f) (a a' : ℂ) : order L f a = order L f a' := by
  rw [order_cell, order_cell]
  exact sum_exchange (fun z w hw => by rw [poleOrder, poleOrder, h.germ.order hw]) a a'

/-- `ana.elliptic.liouville` (b): the residues at the poles in `P_a`, which are finitely many, add
up to `0`. -/
theorem sum (h : IsElliptic L f) (a : ℂ) :
    (poles L f a).Finite ∧ ∑ᶠ z ∈ poles L f a, res f z = 0 := by
  refine ⟨poles_finite h.mer a, ?_⟩
  rw [← h.germ.sum_zero a]
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext z
  simp only [poles, mem_inter_iff, mem_ofPred_eq, Function.mem_support, and_assoc]
  refine and_congr_right fun _ => ⟨fun k => k.2, fun k => ⟨?_, k⟩⟩
  by_contra n
  exact k (res_nonneg (h.mer z) (not_lt.mp n))

/-- `ana.elliptic.liouville` (b): there is no elliptic function of order `1`, because a single
simple pole has a residue different from `0`. -/
theorem not_one (h : IsElliptic L f) (a : ℂ) : order L f a ≠ 1 := by
  intro one
  obtain ⟨fin, zero⟩ := sum h a
  rw [order, finsum_mem_eq_finite_toFinset_sum _ fin] at one
  have pos (z : ℂ) (hz : z ∈ fin.toFinset) : 1 ≤ poleOrder f z :=
    poleOrder_pos.mpr (fin.mem_toFinset.mp hz).2
  have card : fin.toFinset.card ≤ 1 := by
    rw [← one, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum pos
  have ne : fin.toFinset.Nonempty := by
    by_contra k
    rw [Finset.not_nonempty_iff_eq_empty.mp k, Finset.sum_empty] at one
    exact zero_ne_one one
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (le_antisymm card ne.card_pos)
  rw [hb, Finset.sum_singleton] at one
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, hb, Finset.sum_singleton] at zero
  refine res_simplePole (h.mer b) ?_ zero
  unfold poleOrder at one
  cases k : meromorphicOrderAt f b with
  | top => simp [k] at one
  | coe n =>
    rw [k, WithTop.untop₀_coe] at one
    have : n = -1 := by omega
    rw [this]
    rfl

end Arche.Lessons.Elliptic.ResidueSum
