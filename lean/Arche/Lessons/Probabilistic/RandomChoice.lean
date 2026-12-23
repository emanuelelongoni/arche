import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.RandomChoice

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The common neighbours of the vertices in `S`. -/
def common (S : Finset V) : Finset V := univ.filter fun w => ∀ v ∈ S, G.Adj v w

/-- The common neighbours of the random vertices `v 1, …, v t`. -/
def W {t : ℕ} (v : Fin t → V) : Finset V := univ.filter fun w => ∀ i, G.Adj (v i) w

/-- The mean of a function of the independent uniform vertices `v 1, …, v t`. -/
def mean {t : ℕ} (f : (Fin t → V) → ℝ) : ℝ := (∑ v, f v) / (Fintype.card V : ℝ) ^ t

/-- The mean degree. -/
def meanDegree : ℝ := 2 * (G.edgeFinset.card : ℝ) / Fintype.card V

/-- All `t` random vertices lie in `N` with the probability `(|N| / n) ^ t`. -/
lemma allIn (N : Finset V) (t : ℕ) :
    mean (fun v : Fin t → V => if ∀ i, v i ∈ N then 1 else 0) =
      ((N.card : ℝ) / Fintype.card V) ^ t := by
  have : (univ.filter fun v : Fin t → V => ∀ i, v i ∈ N) = Fintype.piFinset fun _ => N := by
    ext v; simp [Fintype.mem_piFinset]
  rw [mean, sum_boole, this, Fintype.card_piFinset, div_pow]
  simp

lemma mean_sum {t : ℕ} {κ : Type*} (s : Finset κ) (f : κ → (Fin t → V) → ℝ) :
    mean (fun v => ∑ k ∈ s, f k v) = ∑ k ∈ s, mean (f k) := by
  unfold mean; rw [sum_comm, sum_div]

/-- Step 1. The mean of `|W|`, and its lower bound by convexity. -/
lemma step1 (t : ℕ) (ht : 1 ≤ t) :
    mean (fun v : Fin t → V => ((W G v).card : ℝ)) =
        ∑ w, ((G.degree w : ℝ) / Fintype.card V) ^ t ∧
      meanDegree G ^ t / (Fintype.card V : ℝ) ^ (t - 1) ≤
        mean (fun v : Fin t → V => ((W G v).card : ℝ)) := by
  have e : mean (fun v : Fin t → V => ((W G v).card : ℝ)) =
      ∑ w, ((G.degree w : ℝ) / Fintype.card V) ^ t := by
    have : (fun v : Fin t → V => ((W G v).card : ℝ)) =
        fun v => ∑ w, if ∀ i, v i ∈ G.neighborFinset w then 1 else 0 := by
      funext v
      rw [sum_boole, W]
      congr 2
      ext w; simp [G.adj_comm]
    rw [this, mean_sum]
    exact sum_congr rfl fun w _ => by rw [allIn, G.card_neighborFinset_eq_degree]
  refine ⟨e, ?_⟩
  rcases isEmpty_or_nonempty V with _ | _
  · rw [e]; simp [meanDegree, show t ≠ 0 by omega]
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have degrees : ∑ w, (G.degree w : ℝ) = Fintype.card V * meanDegree G := by
    have := G.sum_degrees_eq_twice_card_edges
    rw [meanDegree, mul_div_cancel₀ _ n0.ne']
    exact_mod_cast this
  have convex := pow_sum_div_card_le_sum_pow (s := (univ : Finset V))
    (f := fun w => (G.degree w : ℝ)) (fun w _ => Nat.cast_nonneg _) s
  rw [degrees, card_univ] at convex
  rw [e, Nat.add_sub_cancel]
  simp_rw [div_pow]
  rw [← sum_div, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) convex
  field_simp
  ring

/-- Step 2, part (a). One vertex is removed from each bad group. -/
lemma partA (a : ℝ) (r t m : ℕ) (hn : 1 ≤ Fintype.card V) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (h : a ≤ meanDegree G ^ t / (Fintype.card V : ℝ) ^ (t - 1) -
      (Fintype.card V).choose r * ((m : ℝ) / Fintype.card V) ^ t) :
    ∃ U : Finset V, a ≤ U.card ∧ ∀ S ⊆ U, S.card = r → m ≤ (common G S).card := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  let bad : Finset (Finset V) := (powersetCard r univ).filter fun S => (common G S).card < m
  let inW (v : Fin t → V) : Finset (Finset V) := bad.filter fun S => S ⊆ W G v
  have few : mean (fun v : Fin t → V => ((inW v).card : ℝ)) ≤
      (Fintype.card V).choose r * ((m : ℝ) / Fintype.card V) ^ t := by
    have : (fun v : Fin t → V => ((inW v).card : ℝ)) =
        fun v => ∑ S ∈ bad, if ∀ i, v i ∈ common G S then 1 else 0 := by
      funext v
      rw [sum_boole]
      congr 2
      refine filter_congr fun S _ => ?_
      simp only [W, common, subset_iff, mem_filter, mem_univ, true_and]
      exact ⟨fun h i x hx => (h hx i).symm, fun h x hx i => (h i x hx).symm⟩
    rw [this, mean_sum]
    refine (sum_le_card_nsmul bad _ (((m : ℝ) / Fintype.card V) ^ t) fun S hS => ?_).trans ?_
    · rw [allIn]
      have : ((common G S).card : ℝ) ≤ m := by exact_mod_cast (mem_filter.mp hS).2.le
      gcongr
    · rw [nsmul_eq_mul]
      have : (bad.card : ℝ) ≤ (Fintype.card V).choose r := by
        have := card_filter_le (powersetCard r (univ : Finset V)) fun S => (common G S).card < m
        rw [card_powersetCard, card_univ] at this
        exact_mod_cast this
      gcongr
  obtain ⟨v, hv⟩ : ∃ v : Fin t → V, a ≤ ((W G v).card : ℝ) - (inW v).card := by
    by_contra hc
    push Not at hc
    have low := h.trans (sub_le_sub (step1 G t ht).2 few)
    have : mean (fun v : Fin t → V => ((W G v).card : ℝ)) -
        mean (fun v : Fin t → V => ((inW v).card : ℝ)) < a := by
      unfold mean
      rw [← sub_div, ← sum_sub_distrib, div_lt_iff₀ (by positivity)]
      refine (sum_lt_sum_of_nonempty univ_nonempty fun v _ => hc v).trans_eq ?_
      simp [mul_comm]
    linarith
  -- a vertex of each bad group
  let pick (S : Finset V) : V := if h : S.Nonempty then h.choose else Classical.arbitrary V
  have pick_mem (S : Finset V) (h : S.card = r) : pick S ∈ S := by
    have h : S.Nonempty := card_pos.mp (by omega)
    simp only [pick, h, dite_true]; exact h.choose_spec
  refine ⟨W G v \ (inW v).image pick, hv.trans ?_, fun S hS hr' => ?_⟩
  · have h1 := le_card_sdiff ((inW v).image pick) (W G v)
    have h2 : ((inW v).image pick).card ≤ (inW v).card := card_image_le
    have : (W G v).card ≤ (W G v \ (inW v).image pick).card + (inW v).card := by omega
    rw [sub_le_iff_le_add]; exact_mod_cast this
  · by_contra hc
    have hb : S ∈ inW v := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, hr'⟩, not_le.mp hc⟩, hS.trans sdiff_subset⟩
    exact (mem_sdiff.mp (hS (pick_mem S hr'))).2 (mem_image_of_mem _ hb)

/-- Step 3, the embedding: the vertices of `B` are treated one after another. -/
lemma embed {A B : Type*} [Fintype A] [Fintype B] (N : B → Finset A) (r : ℕ)
    (hN : ∀ b, (N b).card ≤ r) (hA : r ≤ Fintype.card A) (U : Finset V)
    (hU : Fintype.card A ≤ U.card)
    (h : ∀ S ⊆ U, S.card = r → Fintype.card A + Fintype.card B ≤ (common G S).card) :
    ∃ f : A ⊕ B → V, Function.Injective f ∧
      ∀ b, ∀ a ∈ N b, G.Adj (f (Sum.inl a)) (f (Sum.inr b)) := by
  obtain ⟨g⟩ : Nonempty (A ↪ U) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hU)
  let α (a : A) : V := (g a).1
  have αinj : Function.Injective α := fun a a' e => g.injective (Subtype.ext e)
  have all (T : Finset B) : ∃ β : B → V, Set.InjOn β T ∧ (∀ b ∈ T, ∀ a, β b ≠ α a) ∧
      ∀ b ∈ T, ∀ a ∈ N b, G.Adj (α a) (β b) := by
    induction T using Finset.induction_on with
    | empty =>
      rcases isEmpty_or_nonempty B with hB | ⟨⟨b⟩⟩
      · exact ⟨fun b => (hB.false b).elim, by simp, by simp, by simp⟩
      · have : Nonempty V ∨ IsEmpty V := (isEmpty_or_nonempty V).symm
        rcases this with ⟨⟨x⟩⟩ | hV
        · exact ⟨fun _ => x, by simp, by simp, by simp⟩
        · exfalso
          obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (hA.trans hU)
          have := h S hS hc
          have z : (common G S).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]; exact fun x => (hV.false x).elim
          have : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨b⟩
          omega
    | @insert b T hb ih =>
      obtain ⟨β, h1, h2, h3⟩ := ih
      obtain ⟨S, hNS, hSU, hS⟩ := exists_subsuperset_card_eq (s := (N b).image α) (t := U)
        (by intro x hx; obtain ⟨a, _, rfl⟩ := mem_image.mp hx; exact (g a).2)
        (card_image_le.trans (hN b)) (hA.trans hU)
      -- one of the common neighbours is not used yet
      have used : (univ.image α ∪ T.image β).card < (common G S).card := by
        have : T.card < Fintype.card B := by
          rw [← card_univ]; exact card_lt_card (ssubset_univ_iff.mpr fun e => hb (e ▸ mem_univ b))
        calc _ ≤ (univ.image α).card + (T.image β).card := card_union_le _ _
          _ ≤ Fintype.card A + T.card := add_le_add card_image_le card_image_le
          _ < _ := lt_of_lt_of_le (by omega) (h S hSU hS)
      obtain ⟨x, hx, hn⟩ := exists_mem_notMem_of_card_lt_card used
      simp only [mem_union, mem_image, mem_univ, true_and, not_or, not_exists, not_and] at hn
      have same b' (hb' : b' ∈ T) : Function.update β b x b' = β b' :=
        Function.update_of_ne (by rintro rfl; exact hb hb') _ _
      refine ⟨Function.update β b x, ?_, ?_, ?_⟩
      · rw [coe_insert, Set.injOn_insert (by exact_mod_cast hb)]
        refine ⟨fun b' hb' c hc e => h1 hb' hc (by rwa [same b' hb', same c hc] at e), ?_⟩
        rintro ⟨b', hb', e⟩
        rw [same b' hb', Function.update_self] at e
        exact hn.2 b' hb' e
      · intro b' hb' a
        rcases mem_insert.mp hb' with rfl | hb'
        · rw [Function.update_self]; exact fun e => hn.1 a e.symm
        · rw [same b' hb']; exact h2 b' hb' a
      · intro b' hb' a ha
        rcases mem_insert.mp hb' with rfl | hb'
        · rw [Function.update_self]
          exact (mem_filter.mp hx).2 _ (hNS (mem_image_of_mem _ ha))
        · rw [same b' hb']; exact h3 b' hb' a ha
  obtain ⟨β, h1, h2, h3⟩ := all univ
  refine ⟨Sum.elim α β, ?_, fun b a ha => h3 b (mem_univ _) a ha⟩
  refine αinj.sumElim (fun b c e => h1 (mem_coe.mpr (mem_univ b)) (mem_coe.mpr (mem_univ c)) e) ?_
  exact fun a b e => h2 b (mem_univ _) a e.symm

/-- Step 3, part (b), with the constant `(|A| + m ^ r) ^ (1 / r)` for `m = |A| + |B|`. -/
lemma partB {A B : Type*} [Fintype A] [Fintype B] (N : B → Finset A) (r : ℕ)
    (hr : 1 ≤ r) (hN : ∀ b, (N b).card ≤ r) (hA : r ≤ Fintype.card A)
    (hn : 1 ≤ Fintype.card V)
    (h : ((Fintype.card A : ℝ) + ((Fintype.card A + Fintype.card B : ℕ) : ℝ) ^ r) ^ (1 / (r : ℝ)) *
      (Fintype.card V : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ meanDegree G) :
    ∃ f : A ⊕ B → V, Function.Injective f ∧
      ∀ b, ∀ a ∈ N b, G.Adj (f (Sum.inl a)) (f (Sum.inr b)) := by
  set m := Fintype.card A + Fintype.card B with hm
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have r0 : (r : ℝ) ≠ 0 := by positivity
  set K : ℝ := (Fintype.card A : ℝ) + (m : ℝ) ^ r with hK
  have K0 : 0 ≤ K := by positivity
  have first : K ≤ meanDegree G ^ r / (Fintype.card V : ℝ) ^ (r - 1) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h r)
    rw [mul_pow, ← Real.rpow_natCast (K ^ _), ← Real.rpow_mul K0, one_div_mul_cancel r0,
      Real.rpow_one, ← Real.rpow_natCast ((Fintype.card V : ℝ) ^ (1 - 1 / (r : ℝ))),
      ← Real.rpow_mul n0.le, ← Real.rpow_natCast _ (r - 1)]
    congr 2
    rw [Nat.cast_sub hr]; field_simp; simp
  have second : ((Fintype.card V).choose r : ℝ) * ((m : ℝ) / Fintype.card V) ^ r ≤ (m : ℝ) ^ r := by
    have : ((Fintype.card V).choose r : ℝ) ≤ (Fintype.card V : ℝ) ^ r := by
      exact_mod_cast Nat.choose_le_pow _ _
    calc _ ≤ (Fintype.card V : ℝ) ^ r * ((m : ℝ) / Fintype.card V) ^ r := by gcongr
      _ = _ := by rw [← mul_pow, mul_div_cancel₀ _ n0.ne']
  obtain ⟨U, hU, h⟩ := partA G (Fintype.card A) r r m hn hr hr (by linarith)
  exact embed G N r hN hA U (by exact_mod_cast hU) h

/-- comb.probabilistic.random-choice.proof. Part (a), and part (b) for a bipartite graph given by
the neighbours `N b` of the vertices `b` of the second side. -/
theorem randomChoice :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a : ℝ) (r t m : ℕ), 1 ≤ Fintype.card V →
      0 ≤ a → 1 ≤ r → 1 ≤ t → 1 ≤ m →
      a ≤ meanDegree G ^ t / (Fintype.card V : ℝ) ^ (t - 1) -
        (Fintype.card V).choose r * ((m : ℝ) / Fintype.card V) ^ t →
      ∃ U : Finset V, a ≤ U.card ∧ ∀ S ⊆ U, S.card = r → m ≤ (common G S).card) ∧
    ∀ (A B : Type) [Fintype A] [Fintype B] (N : B → Finset A) (r : ℕ), 1 ≤ r →
      (∀ b, (N b).card ≤ r) → r ≤ Fintype.card A →
      ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 1 ≤ Fintype.card V →
        c * (Fintype.card V : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ meanDegree G →
        ∃ f : A ⊕ B → V, Function.Injective f ∧
          ∀ b, ∀ a ∈ N b, G.Adj (f (Sum.inl a)) (f (Sum.inr b)) := by
  refine ⟨fun V _ G a r t m hn _ hr ht _ h => partA G a r t m hn hr ht h, ?_⟩
  intro A B _ _ N r hr hN hA
  have : 0 < Fintype.card A := by omega
  exact ⟨((Fintype.card A : ℝ) + ((Fintype.card A + Fintype.card B : ℕ) : ℝ) ^ r) ^ (1 / (r : ℝ)),
    by positivity, fun V _ G hn h => partB G N r hr hN hA hn h⟩

end Arche.Lessons.Probabilistic.RandomChoice
