import Arche.Lessons.Probabilistic.JansonBounds
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Cast

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Arche.Lessons.Probabilistic.Janson
open Shared JansonBounds

variable {n : ℕ}

/-- The pairs of vertices. -/
abbrev Pairs (n : ℕ) := {e : Finset (Fin n) // e.card = 2}

/-- The triangles. -/
abbrev Tri (n : ℕ) := {T : Finset (Fin n) // T.card = 3}

/-- The three edges of a triangle. -/
def edges (T : Tri n) : Finset (Pairs n) := univ.filter fun e => e.1 ⊆ T.1

/-- The graph whose edges are the pairs in `R`. -/
def graph (R : Finset (Pairs n)) : SimpleGraph (Fin n) where
  Adj a b := ∃ h : ({a, b} : Finset (Fin n)).card = 2, (⟨{a, b}, h⟩ : Pairs n) ∈ R
  symm := ⟨fun a b ⟨h, hR⟩ => ⟨by rw [pair_comm]; exact h, by simpa only [pair_comm] using hR⟩⟩
  loopless := ⟨fun a ⟨h, _⟩ => by simp at h⟩

lemma triangle_free (R : Finset (Pairs n)) :
    (graph R).CliqueFree 3 ↔ ∀ T : Tri n, ¬ edges T ⊆ R := by
  have key (T : Tri n) : (graph R).IsNClique 3 T.1 ↔ edges T ⊆ R := by
    rw [SimpleGraph.isNClique_iff]
    constructor
    · rintro ⟨h, _⟩ e he
      obtain ⟨a, b, hab, e'⟩ := card_eq_two.mp e.2
      have hs : e.1 ⊆ T.1 := (mem_filter.mp he).2
      rw [e'] at hs
      obtain ⟨_, hR⟩ := h (hs (by simp)) (hs (by simp)) hab
      convert hR
    · intro h
      refine ⟨fun a ha b hb hab => ⟨card_pair hab, h (mem_filter.mpr ⟨mem_univ _, ?_⟩)⟩, T.2⟩
      exact insert_subset ha (singleton_subset_iff.mpr hb)
  constructor
  · exact fun h T hT => h T.1 ((key T).mpr hT)
  · exact fun h t ht => h ⟨t, ht.card_eq⟩ ((key ⟨t, ht.card_eq⟩).mp ht)

lemma cardPairs (U : Finset (Fin n)) :
    ((univ : Finset (Pairs n)).filter fun e => e.1 ⊆ U).card = U.card.choose 2 := by
  rw [← card_powersetCard, ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext e
  simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
    Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right, mem_powersetCard]

lemma cardEdges (T : Tri n) : (edges T).card = 3 := by
  rw [edges, cardPairs, T.2]; rfl

/-- Two different triangles that overlap have two common vertices. -/
lemma common (T T' : Tri n) (h : T ≠ T') (ho : ¬ Disjoint (edges T) (edges T')) :
    (T.1 ∩ T'.1).card = 2 := by
  obtain ⟨e, h1, h2⟩ := not_disjoint_iff.mp ho
  have lower : 2 ≤ (T.1 ∩ T'.1).card := by
    rw [← e.2]
    exact card_le_card (subset_inter (mem_filter.mp h1).2 (mem_filter.mp h2).2)
  have upper : (T.1 ∩ T'.1).card < 3 := by
    by_contra hc
    have a : T.1 ∩ T'.1 = T.1 := eq_of_subset_of_card_le inter_subset_left (by rw [T.2]; omega)
    have b : T.1 ∩ T'.1 = T'.1 := eq_of_subset_of_card_le inter_subset_right (by rw [T'.2]; omega)
    exact h (Subtype.ext (a.symm.trans b))
  omega

/-- They have five edges together. -/
lemma five (T T' : Tri n) (h : T ≠ T') (ho : ¬ Disjoint (edges T) (edges T')) :
    (edges T ∪ edges T').card = 5 := by
  have i : (edges T ∩ edges T').card = 1 := by
    have : edges T ∩ edges T' = univ.filter fun e : Pairs n => e.1 ⊆ T.1 ∩ T'.1 := by
      ext e; simp [edges, subset_inter_iff]
    rw [this, cardPairs, common T T' h ho]; rfl
  have := card_union_add_card_inter (edges T) (edges T')
  rw [cardEdges, cardEdges, i] at this
  omega

/-- A triangle overlaps `3 (n - 3)` others: choose the common edge and the new vertex. -/
lemma overlapping (T : Tri n) :
    ((univ : Finset (Tri n)).filter fun T' => T ≠ T' ∧ ¬ Disjoint (edges T) (edges T')).card =
      3 * (n - 3) := by
  have target : (powersetCard 2 T.1 ×ˢ T.1ᶜ).card = 3 * (n - 3) := by
    rw [card_product, card_powersetCard, card_compl, T.2, Fintype.card_fin]; rfl
  rw [← target]
  have inter {e : Finset (Fin n)} {x : Fin n} (he : e ⊆ T.1) (hx : x ∉ T.1) :
      T.1 ∩ insert x e = e := by
    rw [inter_insert_of_notMem hx, inter_eq_right.mpr he]
  symm
  refine card_bij (fun z hz => ⟨insert z.2 z.1, ?_⟩) ?_ ?_ ?_
  · obtain ⟨h1, h2⟩ := mem_product.mp hz
    obtain ⟨h3, h4⟩ := mem_powersetCard.mp h1
    rw [card_insert_of_notMem fun h => mem_compl.mp h2 (h3 h), h4]
  · rintro ⟨e, x⟩ hz
    obtain ⟨h1, h2⟩ := mem_product.mp hz
    obtain ⟨h3, h4⟩ := mem_powersetCard.mp h1
    refine mem_filter.mpr ⟨mem_univ _, fun h => ?_, not_disjoint_iff.mpr ⟨⟨e, h4⟩, ?_, ?_⟩⟩
    · exact mem_compl.mp h2 (by rw [h]; exact mem_insert_self _ _)
    · exact mem_filter.mpr ⟨mem_univ _, h3⟩
    · exact mem_filter.mpr ⟨mem_univ _, subset_insert _ _⟩
  · rintro ⟨e, x⟩ hz ⟨e', x'⟩ hz' h
    obtain ⟨h1, h2⟩ := mem_product.mp hz
    obtain ⟨h1', h2'⟩ := mem_product.mp hz'
    have h : insert x e = insert x' e' := congrArg Subtype.val h
    have i1 : T.1 ∩ insert x e = e := inter (mem_powersetCard.mp h1).1 (mem_compl.mp h2)
    have i2 : T.1 ∩ insert x' e' = e' := inter (mem_powersetCard.mp h1').1 (mem_compl.mp h2')
    have a : e = e' := i1.symm.trans ((congrArg (T.1 ∩ ·) h).trans i2)
    have b : x = x' := by
      have : x ∈ insert x' e' := h ▸ mem_insert_self _ _
      rcases mem_insert.mp this with h | h
      · exact h
      · exact absurd ((mem_powersetCard.mp h1').1 h) (mem_compl.mp h2)
    rw [a, b]
  · intro T' hT'
    obtain ⟨h, ho⟩ := (mem_filter.mp hT').2
    have c := common T T' h ho
    have : (T'.1 \ T.1).card = 1 := by
      have := card_sdiff_add_card_inter T'.1 T.1
      rw [inter_comm, c, T'.2] at this
      omega
    obtain ⟨x, hx⟩ := card_eq_one.mp this
    refine ⟨(T.1 ∩ T'.1, x), mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨inter_subset_left, c⟩, mem_compl.mpr ?_⟩, Subtype.ext ?_⟩
    · exact (mem_sdiff.mp (hx ▸ mem_singleton_self x : x ∈ T'.1 \ T.1)).2
    · change insert x (T.1 ∩ T'.1) = T'.1
      rw [insert_eq, ← hx, inter_comm, sdiff_union_inter]

/-- The probability that the graph on `n` vertices, whose pairs are joined independently with the
probability `q`, has no triangle. -/
def noTriangle (n : ℕ) (q : ℝ) : ℝ :=
  prob (fun _ : Pairs n => q) fun R => (graph R).CliqueFree 3

lemma cardTri (n : ℕ) : Fintype.card (Tri n) = n.choose 3 := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

/-- Both bounds for the triangles, with `μ` and `Δ` computed. -/
lemma triangleBounds (n : ℕ) (q : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    (1 - q ^ 3) ^ n.choose 3 ≤ noTriangle n q ∧
      noTriangle n q ≤ Real.exp (-(n.choose 3 * q ^ 3) +
        n.choose 3 * (3 * (n - 3 : ℕ)) * q ^ 5 / 2) := by
  obtain ⟨lo, hi⟩ := bounds (edges (n := n)) (p := fun _ => q) (fun _ => q0) (fun _ => q1)
  have event : (fun R : Finset (Pairs n) => ∀ T, ¬ edges T ⊆ R) =
      fun R => (graph R).CliqueFree 3 := by
    funext R; exact propext (triangle_free R).symm
  rw [event] at lo hi
  have one (T : Tri n) : prob (fun _ => q) (B edges T) = q ^ 3 := by
    rw [show prob (fun _ : Pairs n => q) (B edges T) = ∏ _v ∈ edges T, q from contains _ _,
      prod_const, cardEdges]
  have two : ∑ z ∈ (univ : Finset (Tri n × Tri n)).filter
      (fun z => z.1 ≠ z.2 ∧ ¬ Disjoint (edges z.1) (edges z.2)),
        prob (fun _ => q) (fun R => edges z.1 ⊆ R ∧ edges z.2 ⊆ R) =
      n.choose 3 * (3 * (n - 3 : ℕ)) * q ^ 5 := by
    have each : ∀ z ∈ (univ : Finset (Tri n × Tri n)).filter
        (fun z => z.1 ≠ z.2 ∧ ¬ Disjoint (edges z.1) (edges z.2)),
        prob (fun _ => q) (fun R => edges z.1 ⊆ R ∧ edges z.2 ⊆ R) = q ^ 5 := by
      intro z hz
      obtain ⟨h, ho⟩ := (mem_filter.mp hz).2
      have := contains (fun _ : Pairs n => q) (edges z.1 ∪ edges z.2)
      rw [prod_const, five _ _ h ho] at this
      simpa only [union_subset_iff] using this
    rw [sum_congr rfl each, sum_const, nsmul_eq_mul]
    congr 1
    rw [card_filter, Fintype.sum_prod_type]
    simp_rw [← card_filter, overlapping]
    rw [sum_const, card_univ, cardTri]
    push_cast [smul_eq_mul]; ring
  have hi : prob (fun _ : Pairs n => q) (fun R => (graph R).CliqueFree 3) ≤
      Real.exp (-∑ i : Tri n, prob (fun _ : Pairs n => q) (B edges i) +
        n.choose 3 * (3 * (n - 3 : ℕ)) * q ^ 5 / 2) := by
    rw [← two]; convert hi
  simp only [one, prod_const, sum_const, card_univ, cardTri, nsmul_eq_mul] at lo hi
  exact ⟨lo, hi⟩

lemma choose_limit (c : ℝ) :
    Tendsto (fun n : ℕ => (n.choose 3 : ℝ) * (c / n) ^ 3) atTop (𝓝 (c ^ 3 / 6)) := by
  have inv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have lim : Tendsto (fun n : ℕ => c ^ 3 / 6 * ((1 - 1 * (1 / (n : ℝ))) * (1 - 2 * (1 / (n : ℝ)))))
      atTop (𝓝 (c ^ 3 / 6 * ((1 - 1 * 0) * (1 - 2 * 0)))) :=
    ((tendsto_const_nhds.sub (inv.const_mul 1)).mul
      (tendsto_const_nhds.sub (inv.const_mul 2))).const_mul _
  rw [show c ^ 3 / 6 * ((1 - 1 * 0) * (1 - 2 * 0)) = c ^ 3 / 6 by ring] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have ch : (n.choose 3 : ℝ) = n * (n - 1) * (n - 2) / 6 := by
    have h : (n.choose 3 * 6 : ℕ) = n * (n - 1) * (n - 2) := by
      have := Nat.descFactorial_eq_factorial_mul_choose n 3
      simp only [Nat.descFactorial, Nat.factorial, Nat.sub_zero, Nat.mul_one] at this
      norm_num at this
      linarith
    have h' : ((n.choose 3 * 6 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by rw [h]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at h'
    linarith
  rw [ch]; field_simp

/-- Step 4. The probability that there is no triangle tends to `exp (-c³ / 6)`. -/
lemma step4 (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => noTriangle n (c / n)) atTop (𝓝 (Real.exp (-(c ^ 3 / 6)))) := by
  have inv : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat c
  have mu := choose_limit c
  have cube : Tendsto (fun n : ℕ => (c / (n : ℝ)) ^ 3) atTop (𝓝 0) := by simpa using inv.pow 3
  -- `Δ` tends to `0`
  have delta : Tendsto (fun n : ℕ => (n.choose 3 : ℝ) * (3 * (n - 3 : ℕ)) * (c / n) ^ 5) atTop (𝓝 0) := by
    have up : Tendsto (fun n : ℕ => ((n.choose 3 : ℝ) * (c / n) ^ 3) * (3 * c * (c / n))) atTop
        (𝓝 (c ^ 3 / 6 * (3 * c * 0))) := mu.mul (inv.const_mul _)
    rw [mul_zero, mul_zero] at up
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ up
    filter_upwards [eventually_ge_atTop 1] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : ((n - 3 : ℕ) : ℝ) * (c / n) ≤ c := by
      have h : ((n - 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 3
      calc _ ≤ (n : ℝ) * (c / n) := by gcongr
        _ = c := by field_simp
    calc (n.choose 3 : ℝ) * (3 * (n - 3 : ℕ)) * (c / n) ^ 5
        = (n.choose 3 : ℝ) * (c / n) ^ 3 * (3 * (((n - 3 : ℕ) : ℝ) * (c / n)) * (c / n)) := by ring
      _ ≤ (n.choose 3 : ℝ) * (c / n) ^ 3 * (3 * c * (c / n)) := by gcongr
  have upper : Tendsto (fun n : ℕ => Real.exp (-((n.choose 3 : ℝ) * (c / n) ^ 3) +
      (n.choose 3 : ℝ) * (3 * (n - 3 : ℕ)) * (c / n) ^ 5 / 2)) atTop
      (𝓝 (Real.exp (-(c ^ 3 / 6)))) := by
    have := (mu.neg.add (delta.div_const 2)).rexp
    simpa using this
  have lower : Tendsto (fun n : ℕ => Real.exp (-(((n.choose 3 : ℝ) * (c / n) ^ 3) /
      (1 - (c / n) ^ 3)))) atTop (𝓝 (Real.exp (-(c ^ 3 / 6)))) := by
    have := (mu.div (tendsto_const_nhds.sub cube) (by norm_num : (1 : ℝ) - 0 ≠ 0)).neg.rexp
    simpa using this
  have small : ∀ᶠ n : ℕ in atTop, c / (n : ℝ) < 1 := inv.eventually_lt_const one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  · filter_upwards [small] with n hn
    have q0 : 0 ≤ c / (n : ℝ) := by positivity
    refine le_trans ?_ (triangleBounds n _ q0 hn.le).1
    have y0 : 0 < 1 - (c / (n : ℝ)) ^ 3 := sub_pos.mpr (pow_lt_one₀ q0 hn (by norm_num))
    have log := Real.one_sub_inv_le_log_of_pos y0
    rw [← Real.exp_log (pow_pos y0 _), Real.exp_le_exp, Real.log_pow]
    have := mul_le_mul_of_nonneg_left log (Nat.cast_nonneg (n.choose 3) : (0 : ℝ) ≤ _)
    refine le_trans (le_of_eq ?_) this
    generalize (c / (n : ℝ)) ^ 3 = y at y0
    have := y0.ne'
    field_simp
    ring
  · filter_upwards [small] with n hn
    exact (triangleBounds n _ (by positivity) hn.le).2

/-- comb.probabilistic.janson.proof. The two bounds, and the limit for triangles. -/
theorem janson :
    (∀ (Ω κ : Type) [Fintype Ω] [Fintype κ] (p : Ω → ℝ) (S : κ → Finset Ω),
      (∀ v, 0 ≤ p v) → (∀ v, p v ≤ 1) →
      ∏ i, (1 - prob p (fun R => S i ⊆ R)) ≤ prob p (fun R => ∀ i, ¬ S i ⊆ R) ∧
      prob p (fun R => ∀ i, ¬ S i ⊆ R) ≤
        Real.exp (-∑ i, prob p (fun R => S i ⊆ R) + (∑ z ∈ (univ : Finset (κ × κ)).filter
          (fun z => z.1 ≠ z.2 ∧ ¬ Disjoint (S z.1) (S z.2)),
            prob p (fun R => S z.1 ⊆ R ∧ S z.2 ⊆ R)) / 2)) ∧
    ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => prob (fun _ : Pairs n => c / n)
      fun R => (graph R).CliqueFree 3) atTop (𝓝 (Real.exp (-(c ^ 3 / 6)))) :=
  ⟨fun _ _ _ _ _ S h0 h1 => bounds S h0 h1, step4⟩

end Arche.Lessons.Probabilistic.Janson
