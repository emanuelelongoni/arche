import Mathlib
import Arche.Lessons.RandomGraphs.Copies

/-! When does a given small graph appear? The threshold is `n ^ (-1 / m(H))`. -/

noncomputable section
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace Arche.Lessons.RandomGraphs.Subgraphs
open Arche.Lessons.RandomGraphs.Shared Arche.Lessons.RandomGraphs.Moments
open Arche.Lessons.RandomGraphs.Copies

variable {V W : Type} [Fintype V] [Fintype W] {H : SimpleGraph W}

/-! ### Step 1: below the threshold -/

/-- A copy of `H` contains one of the densest part `J`, and the expected number of these is at most
`(n p ^ m(H)) ^ v(J)`. -/
lemma few [Nonempty W] : ∃ v : ℕ, 1 ≤ v ∧ ∀ (V : Type) [Fintype V] (p : ℝ), 0 ≤ p → p ≤ 1 →
    prob p (fun G : SimpleGraph V => H ⊑ G) ≤ ((Fintype.card V : ℝ) * p ^ density H) ^ v := by
  obtain ⟨J, hJ, e⟩ := exists_densest (H := H)
  refine ⟨J.verts.ncard, (Set.ncard_pos).mpr hJ, fun V _ p h0 h1 => ?_⟩
  have a : prob p (fun G : SimpleGraph V => H ⊑ G) ≤
      mean p fun G : SimpleGraph V => (maps J.coe G : ℝ) :=
    (prob_mono h0 h1 fun G hG => (isContained_iff G).mp (J.coe_isContained.trans hG)).trans
      (prob_pos_le h0 h1 _)
  refine a.trans ?_
  rw [mean_maps, card_coe, ← Nat.card_eq_fintype_card (α := J.verts), Nat.card_coe_set_eq, mul_pow,
    ← Real.rpow_natCast p, e, Real.rpow_mul h0, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow _ _)
    (pow_nonneg (Real.rpow_nonneg h0 _) _)

/-! ### Step 2: above the threshold -/

/-- For each possible part `J` of the common edges, `n ^ v(J) p ^ e(J) ≥ n p ^ m(H)`. -/
lemma part {n p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (hn : 0 ≤ n) (ht : 1 ≤ n * p ^ density H)
    {F : Finset (Sym2 W)} (hF : F ⊆ H.edgeFinset) (ne : F.Nonempty) :
    n * p ^ density H ≤ n ^ #(span F) * p ^ #F := by
  calc n * p ^ density H ≤ (n * p ^ density H) ^ #(span F) :=
        le_self_pow₀ ht (card_pos.mpr (span_nonempty ne)).ne'
    _ = n ^ #(span F) * p ^ (density H * #(span F)) := by
        rw [mul_pow, Real.rpow_mul h0.le, Real.rpow_natCast]
    _ ≤ n ^ #(span F) * p ^ #F := by
        rw [← Real.rpow_natCast p #F]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge h0 h1 (card_le_density hF ne)) (pow_nonneg hn _)

/-- The variance of `X_H`, summed over the possible parts `J`. -/
lemma variance {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1)
    (ht : 1 ≤ (Fintype.card V : ℝ) * p ^ density H) :
    mean p (fun G : SimpleGraph V => (maps H G : ℝ) ^ 2) -
        mean p (fun G : SimpleGraph V => (maps H G : ℝ)) ^ 2 ≤
      2 ^ #H.edgeFinset * ((Fintype.card W : ℝ) ^ Fintype.card W *
        ((Fintype.card V : ℝ) ^ Fintype.card W * p ^ #H.edgeFinset) ^ 2 /
          (Fintype.card V * p ^ density H)) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set w := Fintype.card W with hw
  set e := #H.edgeFinset with he
  set t := n * p ^ density H with htt
  have t0 : 0 < t := by linarith
  have n0 : 0 < n := by
    by_contra! g
    have : t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg g (Real.rpow_nonneg h0.le _)
    linarith
  refine (variance_le (S := needs H (V := V)) needs_diag h0.le).trans ?_
  let parts := H.edgeFinset.powerset.filter Finset.Nonempty
  -- sort the pairs of maps by their common edges
  have sorted : (∑ φ : W ↪ V, ∑ ψ : W ↪ V, if (needs H φ ∩ needs H ψ).Nonempty
      then p ^ #(needs H φ ∪ needs H ψ) else 0) = ∑ F ∈ parts,
        ∑ z ∈ univ.filter (fun z : (W ↪ V) × (W ↪ V) => common (H := H) z.1 z.2 = F),
          p ^ (2 * e - #F) := by
    have val : ∀ z : (W ↪ V) × (W ↪ V), p ^ #(needs H z.1 ∪ needs H z.2) =
        p ^ (2 * e - #(common (H := H) z.1 z.2)) := by
      intro z
      congr 1
      have a := card_union_add_card_inter (needs H z.1) (needs H z.2)
      rw [card_common, needs, needs, card_map, card_map] at a
      rw [needs, needs]
      omega
    rw [← Fintype.sum_prod_type' (f := fun φ ψ : W ↪ V => if (needs H φ ∩ needs H ψ).Nonempty
      then p ^ #(needs H φ ∪ needs H ψ) else 0), ← sum_filter]
    rw [← sum_fiberwise_of_maps_to (g := fun z : (W ↪ V) × (W ↪ V) => common (H := H) z.1 z.2)
      (t := parts)]
    · refine sum_congr rfl fun F hF => ?_
      rw [filter_filter]
      refine sum_congr ?_ fun z hz => ?_
      · ext z
        simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        intro h
        rw [← card_pos, card_common, h, card_pos]
        exact (mem_filter.mp hF).2
      · rw [val, (mem_filter.mp hz).2]
    · intro z hz
      refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩
      rw [← card_pos, ← card_common, card_pos]
      exact (mem_filter.mp hz).2
  rw [sorted]
  -- the pairs with the common part `J`
  have one : ∀ F ∈ parts,
      (∑ z ∈ univ.filter (fun z : (W ↪ V) × (W ↪ V) => common (H := H) z.1 z.2 = F),
        p ^ (2 * e - #F)) ≤ (w : ℝ) ^ w * (n ^ w * p ^ e) ^ 2 / t := by
    intro F hF
    obtain ⟨sub, ne⟩ := mem_filter.mp hF
    have sub := mem_powerset.mp sub
    rw [sum_const, nsmul_eq_mul]
    have c : ((#(univ.filter fun z : (W ↪ V) × (W ↪ V) => common (H := H) z.1 z.2 = F) : ℕ) : ℝ) ≤
        (w : ℝ) ^ w * (n ^ w * n ^ (w - #(span F))) := by
      rw [hn, hw]
      exact_mod_cast card_pairs (V := V) (H := H) F
    have q := part (H := H) h0 h1 n0.le ht sub ne
    have i1 : n ^ (w - #(span F)) * n ^ #(span F) = n ^ w := by
      rw [← pow_add, Nat.sub_add_cancel (card_le_univ _)]
    have i2 : p ^ (2 * e - #F) * p ^ #F = p ^ (2 * e) := by
      rw [← pow_add, Nat.sub_add_cancel]
      have := card_le_card sub
      omega
    rw [le_div_iff₀ t0]
    calc _ ≤ (w : ℝ) ^ w * (n ^ w * n ^ (w - #(span F))) * p ^ (2 * e - #F) *
          (n ^ #(span F) * p ^ #F) := by gcongr
      _ = (w : ℝ) ^ w * (n ^ w * (n ^ (w - #(span F)) * n ^ #(span F))) *
          (p ^ (2 * e - #F) * p ^ #F) := by ring
      _ = _ := by rw [i1, i2]; ring
  refine (sum_le_sum one).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : #parts ≤ 2 ^ e := (card_filter_le _ _).trans_eq (card_powerset _)
  exact_mod_cast this

/-- The probability that no copy appears is at most a constant divided by `n p ^ m(H)`. -/
lemma many {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (hw : 2 * Fintype.card W ≤ Fintype.card V)
    (ht : 1 ≤ (Fintype.card V : ℝ) * p ^ density H) :
    1 - prob p (fun G : SimpleGraph V => H ⊑ G) ≤
      2 ^ #H.edgeFinset * ((Fintype.card W : ℝ) ^ Fintype.card W * 4 ^ Fintype.card W) /
        (Fintype.card V * p ^ density H) := by
  have var := variance (V := V) h0 h1 ht
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set w := Fintype.card W with hw'
  set e := #H.edgeFinset with he
  set t := n * p ^ density H with htt
  have t0 : 0 < t := by linarith
  have n0 : 0 < n := by
    by_contra! g
    have : t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg g (Real.rpow_nonneg h0.le _)
    linarith
  -- the expectation is at least `c n ^ v(H) p ^ e(H)` with `c = 2 ^ (-v(H))`
  have low : (n / 2) ^ w * p ^ e ≤ mean p fun G : SimpleGraph V => (maps H G : ℝ) := by
    rw [mean_maps]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have a : ((Fintype.card V + 1 - w : ℕ) : ℝ) ^ w ≤ (Fintype.card V).descFactorial w := by
      exact_mod_cast Nat.pow_sub_le_descFactorial _ _
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) a
    rw [div_le_iff₀ two_pos, hn]
    exact_mod_cast (by omega : Fintype.card V ≤ (Fintype.card V + 1 - w) * 2)
  have low0 : 0 < (n / 2) ^ w * p ^ e := by positivity
  have pos := low0.trans_le low
  have z := prob_zero_le (V := V) h0.le h1 (maps H) pos
  have eq : (fun G : SimpleGraph V => maps H G = 0) = fun G => ¬ H ⊑ G := by
    funext G
    rw [isContained_iff, Nat.one_le_iff_ne_zero, not_not]
  rw [eq, prob_not] at z
  refine z.trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine var.trans ?_
  have sq := pow_le_pow_left₀ low0.le low 2
  calc _ = 2 ^ e * ((w : ℝ) ^ w * 4 ^ w) / t * ((n / 2) ^ w * p ^ e) ^ 2 := by
        have : (4:ℝ) ^ w = (2 ^ w) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [this, div_pow]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left sq (by positivity)

/-! ### The limits -/

lemma ratio {n : ℕ} (hn : 1 ≤ n) {p m : ℝ} (h0 : 0 ≤ p) (hm : 0 < m) :
    (p / (n : ℝ) ^ (-(1 / m))) ^ m = n * p ^ m := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.div_rpow h0 (Real.rpow_nonneg n0.le _), ← Real.rpow_mul n0.le,
    show -(1 / m) * m = -1 by field_simp, Real.rpow_neg_one, div_inv_eq_mul, mul_comm]

/-- The threshold for a copy of `H`. -/
lemma isThreshold (h : H ≠ ⊥) :
    IsThreshold (fun _ G => H ⊑ G) fun n => (n : ℝ) ^ (-(1 / density H)) := by
  have m0 := density_pos h
  have : Nonempty W := by
    by_contra g
    rw [not_nonempty_iff] at g
    exact h (Subsingleton.elim _ _)
  intro p hp
  constructor
  · intro lim
    obtain ⟨v, hv, bound⟩ := few (H := H)
    have a := (lim.rpow_const (.inr m0.le) (p := density H)).pow v
    rw [Real.zero_rpow m0.ne', zero_pow (by omega)] at a
    refine squeeze_zero' (.of_forall fun n => prob_nonneg (hp n).1 (hp n).2 _) ?_ a
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [ratio hn (hp n).1 m0]
    simpa using bound (Fin n) (p n) (hp n).1 (hp n).2
  · intro lim
    have a : Tendsto (fun n => (p n / (n : ℝ) ^ (-(1 / density H))) ^ density H) atTop atTop :=
      (tendsto_rpow_atTop m0).comp lim
    have b : Tendsto (fun n => 1 - prob (p n) fun G : SimpleGraph (Fin n) => H ⊑ G) atTop
        (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun n => sub_nonneg.mpr (prob_le_one (hp n).1 (hp n).2 _)) ?_
        (a.const_div_atTop (2 ^ #H.edgeFinset *
          ((Fintype.card W : ℝ) ^ Fintype.card W * 4 ^ Fintype.card W)))
      filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * Fintype.card W),
        a.eventually_ge_atTop 1] with n hn hw ht
      rw [ratio hn (hp n).1 m0] at ht ⊢
      have p0 : 0 < p n := by
        refine (hp n).1.lt_of_ne fun g => ?_
        rw [← g, Real.zero_rpow m0.ne'] at ht
        norm_num at ht
      simpa using many (V := Fin n) (H := H) p0 (hp n).2 (by simpa using hw) (by simpa using ht)
    simpa using b.const_sub 1

/-- prob.graphs.subgraphs.proof: `n ^ (-1 / m(H))` is a threshold for the increasing property to
contain a copy of `H`; for three and for four vertices that are all joined it is `1 / n` and
`n ^ (-2 / 3)`. -/
theorem subgraphs :
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W), 1 ≤ H.edgeSet.ncard →
      Increasing (fun _ G => H ⊑ G) ∧
      IsThreshold (fun _ G => H ⊑ G) fun n => (n : ℝ) ^ (-(1 / density H))) ∧
    IsThreshold (fun _ G => (⊤ : SimpleGraph (Fin 3)) ⊑ G) (fun n => 1 / (n : ℝ)) ∧
    IsThreshold (fun _ G => (⊤ : SimpleGraph (Fin 4)) ⊑ G) fun n => (n : ℝ) ^ (-(2 / 3) : ℝ) := by
  have ne : ∀ r : ℕ, 2 ≤ r → (⊤ : SimpleGraph (Fin r)) ≠ ⊥ := fun r hr => by
    have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
    exact top_ne_bot
  refine ⟨fun W _ H he => ⟨fun _ G K le h => h.mono_right le, isThreshold ?_⟩, ?_, ?_⟩
  · rintro rfl
    simp at he
  · have := isThreshold (ne 3 (by norm_num))
    rw [density_top (by norm_num)] at this
    convert this using 2
    rw [show (-(1 / ((((3 : ℕ) : ℝ) - 1) / 2)) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  · have := isThreshold (ne 4 (by norm_num))
    rw [density_top (by norm_num)] at this
    convert this using 3
    norm_num

end Arche.Lessons.RandomGraphs.Subgraphs
