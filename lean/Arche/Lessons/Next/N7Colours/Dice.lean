import Mathlib
import Arche.Lessons.Graphs.Girth
import Arche.Lessons.Graphs.Bipartite

/-! Many colours without short cycles, by counting the results of dice with `N` sides: one die for
each pair of points. A result is a function from the pairs to `Fin N`. -/

namespace Arche.Lessons.Next.N7Colours.Dice
open Finset SimpleGraph Filter Topology
open Graphs.Girth (Seq Cycles ringEdges ringSize pairs)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {N : ℕ}

/-- A pair of different points. -/
abbrev Pair (V : Type) := {e : Sym2 V // ¬e.IsDiag}

/-- A result of the dice: one of `N` sides for each pair. -/
abbrev Throw (V : Type) (N : ℕ) := Pair V → Fin N

/-- The share of the results with a property. All results are equally likely. -/
def prob (V : Type) [Fintype V] (N : ℕ) (E : Throw V N → Prop) : ℝ :=
  #(univ.filter E) / Fintype.card (Throw V N)

/-- The pair is an edge if its die shows the first side. -/
def graph (w : Throw V N) : SimpleGraph V where
  Adj x y := ∃ e : Pair V, e.1 = s(x, y) ∧ (w e).val = 0
  symm := ⟨fun x y ⟨e, h, h'⟩ => ⟨e, h.trans Sym2.eq_swap, h'⟩⟩
  loopless := ⟨fun x ⟨e, h, _⟩ => e.2 (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)⟩

/-- The results for which the dice of the pairs in `s` show sides in `A`. -/
lemma cylinder (s : Finset (Pair V)) (A : Finset (Fin N)) :
    #(univ.filter fun w : Throw V N => ∀ e ∈ s, w e ∈ A) * N ^ #s =
      #A ^ #s * Fintype.card (Throw V N) := by
  have e : (univ.filter fun w : Throw V N => ∀ e ∈ s, w e ∈ A) =
      Fintype.piFinset fun e => if e ∈ s then A else univ := by
    ext w
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun e => ?_
    by_cases h : e ∈ s <;> simp [h]
  have split : #(univ.filter fun e : Pair V => e ∉ s) + #s = Fintype.card (Pair V) := by
    have := card_compl_add_card s
    rwa [compl_eq_univ_sdiff, sdiff_eq_filter] at this
  have prod : ∏ e : Pair V, #(if e ∈ s then A else univ) =
      #A ^ #s * N ^ #(univ.filter fun e : Pair V => e ∉ s) := by
    have h : ∀ e : Pair V, #(if e ∈ s then A else univ) = if e ∈ s then #A else N := by
      intro e
      by_cases h : e ∈ s <;> simp [h]
    simp_rw [h]
    rw [prod_ite]
    simp
  rw [e, Fintype.card_piFinset, prod, mul_assoc, ← pow_add, split, Fintype.card_fun,
    Fintype.card_fin]

/-! ### Step 1: short cycles -/

/-- The cycles of length at most `l`, as sequences of different points. -/
def short (l : ℕ) (w : Throw V N) : Finset (Cycles V l) :=
  univ.filter fun c => ∀ i, (graph w).Adj (c.2 i) (c.2 (i + 1))

omit [Fintype V] in
lemma ring_pairs {j : ℕ} (f : Seq V j) : #((ringEdges f).subtype fun e => ¬e.IsDiag) = j + 3 := by
  rw [card_subtype, filter_true_of_mem, ringSize]
  intro e he
  obtain ⟨i, -, rfl⟩ := mem_image.1 he
  intro h
  have h := f.injective (Sym2.mk_isDiag_iff.1 h)
  have one : (1 : ZMod (j + 3)) = 0 := by linear_combination -h
  have : Fact (1 < j + 3) := ⟨by omega⟩
  exact one_ne_zero one

/-- A sequence of `j + 3` different points is a cycle with probability at most
`(1 / N) ^ (j + 3)`. -/
lemma one_cycle {j : ℕ} (f : Seq V j) (hN : 1 ≤ N) :
    #(univ.filter fun w : Throw V N => ∀ i, (graph w).Adj (f i) (f (i + 1))) * N ^ (j + 3) ≤
      Fintype.card (Throw V N) := by
  have h := cylinder (N := N) ((ringEdges f).subtype fun e => ¬e.IsDiag) {⟨0, hN⟩}
  rw [ring_pairs, card_singleton, one_pow, one_mul] at h
  rw [← h]
  refine Nat.mul_le_mul_right _ (card_le_card fun w hw => mem_filter.2 ⟨mem_univ _, ?_⟩)
  intro e he
  obtain ⟨i, -, hi⟩ := mem_image.1 (mem_subtype.1 he)
  obtain ⟨e', h, h'⟩ := (mem_filter.1 hw).2 i
  rw [mem_singleton, show e = e' from Subtype.ext (hi.symm.trans h.symm)]
  exact Fin.ext h'

/-- The expected number of short cycles is at most `l * t ^ l`, whatever `N` is. -/
lemma mean_cycles {t : ℕ} (ht : 1 ≤ t) (hN : 1 ≤ N) (hV : Fintype.card V = t * N) (l : ℕ) :
    ∑ w : Throw V N, #(short l w) ≤ l * t ^ l * Fintype.card (Throw V N) := by
  set T := Fintype.card (Throw V N)
  have swap : ∑ w : Throw V N, #(short l w) = ∑ c : Cycles V l,
      #(univ.filter fun w : Throw V N => ∀ i, (graph w).Adj (c.2 i) (c.2 (i + 1))) := by
    simp_rw [short, card_filter]
    exact sum_comm
  rw [swap, Fintype.sum_sigma]
  have term : ∀ j : Fin (l - 2), ∑ f : Seq V j.val,
      #(univ.filter fun w : Throw V N => ∀ i, (graph w).Adj (f i) (f (i + 1))) ≤ t ^ l * T := by
    intro j
    have count : Fintype.card (Seq V j.val) ≤ (t * N) ^ (j.val + 3) := by
      have le := Fintype.card_le_of_injective (fun f : Seq V j.val => (f : ZMod (j.val+3) → V))
        DFunLike.coe_injective
      simpa [Fintype.card_fun, ZMod.card, hV] using le
    have all : (∑ f : Seq V j.val, #(univ.filter fun w : Throw V N =>
        ∀ i, (graph w).Adj (f i) (f (i + 1)))) * N ^ (j.val + 3) ≤
          t ^ (j.val + 3) * T * N ^ (j.val + 3) := by
      rw [sum_mul]
      calc _ ≤ ∑ _ : Seq V j.val, T := sum_le_sum fun f _ => one_cycle f hN
        _ = Fintype.card (Seq V j.val) * T := by simp
        _ ≤ (t * N) ^ (j.val + 3) * T := Nat.mul_le_mul_right _ count
        _ = _ := by rw [mul_pow]; ring
    refine (Nat.le_of_mul_le_mul_right all (by positivity)).trans (Nat.mul_le_mul_right _ ?_)
    exact Nat.pow_le_pow_right ht (by omega)
  calc _ ≤ ∑ _ : Fin (l - 2), t ^ l * T := sum_le_sum fun j _ => term j
    _ = (l - 2) * (t ^ l * T) := by simp
    _ ≤ l * (t ^ l * T) := Nat.mul_le_mul_right _ (Nat.sub_le l 2)
    _ = _ := by ring

lemma throws_pos (hN : 1 ≤ N) : (0 : ℝ) < Fintype.card (Throw V N) := by
  have : Nonempty (Throw V N) := ⟨fun _ => ⟨0, hN⟩⟩
  exact_mod_cast Fintype.card_pos

/-- By Markov's inequality: at least `n / 2` short cycles have probability at most
`2 l t ^ l / n`. -/
lemma many_cycles {t : ℕ} (ht : 1 ≤ t) (hN : 1 ≤ N) (hV : Fintype.card V = t * N) (l : ℕ) :
    prob V N (fun w => (t * N : ℝ) / 2 ≤ #(short l w)) ≤ 2 * (l * t ^ l) / (t * N) := by
  have n : (0 : ℝ) < t * N := by exact_mod_cast Nat.mul_pos ht hN
  rw [prob, div_le_div_iff₀ (throws_pos hN) n]
  have mean : (∑ w : Throw V N, (#(short l w) : ℝ)) ≤ l * t ^ l * Fintype.card (Throw V N) := by
    exact_mod_cast mean_cycles ht hN hV l
  have markov : #(univ.filter fun w : Throw V N => (t * N : ℝ) / 2 ≤ #(short l w)) *
      ((t * N : ℝ) / 2) ≤ ∑ w : Throw V N, (#(short l w) : ℝ) := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun w hw => (mem_filter.1 hw).2).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  linarith

/-! ### Step 2: sets without an edge -/

/-- No edge between the points of `s`. -/
def Free (w : Throw V N) (s : Finset V) : Prop := ∀ x ∈ s, ∀ y ∈ s, ¬(graph w).Adj x y

/-- A given set of `a` points has no edge with probability at most `(1 - 1 / N) ^ (a (a - 1) / 2)`. -/
lemma one_set (hN : 1 ≤ N) (s : Finset V) :
    prob V N (fun w => Free w s) ≤ (1 - 1 / (N : ℝ)) ^ (#s).choose 2 := by
  have size : #((pairs s).subtype fun e => ¬e.IsDiag) = (#s).choose 2 := by
    rw [card_subtype, filter_true_of_mem, pairs, Sym2.card_image_offDiag]
    intro e he
    obtain ⟨⟨x, y⟩, h, rfl⟩ := mem_image.1 he
    exact fun d => (mem_offDiag.1 h).2.2 (Sym2.mk_isDiag_iff.1 d)
  have h := cylinder (N := N) ((pairs s).subtype fun e => ¬e.IsDiag) (univ.erase ⟨0, hN⟩)
  rw [size, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
  have sub : #(univ.filter fun w : Throw V N => Free w s) ≤
      #(univ.filter fun w : Throw V N => ∀ e ∈ (pairs s).subtype fun e : Sym2 V => ¬e.IsDiag,
        w e ∈ univ.erase (⟨0, hN⟩ : Fin N)) := by
    refine card_le_card fun w hw => mem_filter.2 ⟨mem_univ _, fun e he => ?_⟩
    obtain ⟨⟨x, y⟩, hx, hxy⟩ := mem_image.1 (mem_subtype.1 he)
    obtain ⟨ix, iy, -⟩ := mem_offDiag.1 hx
    refine mem_erase.2 ⟨fun zero => ?_, mem_univ _⟩
    exact (mem_filter.1 hw).2 x ix y iy ⟨e, hxy.symm, by rw [zero]⟩
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  have h' : (#(univ.filter fun w : Throw V N => ∀ e ∈ (pairs s).subtype fun e : Sym2 V => ¬e.IsDiag,
      w e ∈ univ.erase (⟨0, hN⟩ : Fin N)) : ℝ) * (N : ℝ) ^ (#s).choose 2 =
        ((N : ℝ) - 1) ^ (#s).choose 2 * Fintype.card (Throw V N) := by
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast [Nat.cast_sub hN] at this
    exact_mod_cast this
  rw [prob, div_le_iff₀ (throws_pos hN), one_sub_div pos.ne', div_pow, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), ← h']
  gcongr

/-- With `t = 8 k ^ 2` and `a = 4 k N`: some `a` points have no edge between them with probability at
most `e ^ (2 k) * (2 / e) ^ n`. -/
lemma some_set {k : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (hV : Fintype.card V = 8 * k ^ 2 * N) :
    prob V N (fun w => ∃ s : Finset V, #s = 4 * k * N ∧ Free w s) ≤
      Real.exp (2 * k) * (2 / Real.exp 1) ^ (8 * k ^ 2 * N) := by
  set a := 4 * k * N with ha
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  have union : prob V N (fun w => ∃ s : Finset V, #s = a ∧ Free w s) ≤
      ∑ s ∈ univ.powersetCard a, prob V N (fun w => Free w s) := by
    simp only [prob, ← sum_div]
    gcongr
    have : (univ.filter fun w : Throw V N => ∃ s : Finset V, #s = a ∧ Free w s) ⊆
        (univ.powersetCard a).biUnion fun s => univ.filter fun w : Throw V N => Free w s := by
      intro w hw
      obtain ⟨s, hs, free⟩ := (mem_filter.1 hw).2
      exact mem_biUnion.2 ⟨s, mem_powersetCard.2 ⟨subset_univ _, hs⟩,
        mem_filter.2 ⟨mem_univ _, free⟩⟩
    have h := Nat.cast_le (α := ℝ).2 ((card_le_card this).trans card_biUnion_le)
    rw [Nat.cast_sum] at h
    convert h
  -- the exponent: `a (a - 1) / (2 N) = n - 2 k`
  have one : 1 ≤ a := by rw [ha]; exact Nat.mul_pos (by omega) hN
  have exponent : (a.choose 2 : ℝ) / N = (8 * k ^ 2 * N : ℕ) - 2 * k := by
    rw [Nat.cast_choose_two, ha]
    push_cast
    field_simp
    ring
  have small : (1 - 1 / (N : ℝ)) ^ a.choose 2 ≤ Real.exp (2 * k - (8 * k ^ 2 * N : ℕ)) := by
    have base : 0 ≤ 1 - 1 / (N : ℝ) := by
      rw [sub_nonneg, div_le_one pos]
      exact_mod_cast hN
    calc _ ≤ Real.exp (-(1 / (N : ℝ))) ^ a.choose 2 := by
          gcongr
          linarith [Real.add_one_le_exp (-(1 / (N : ℝ)))]
      _ = Real.exp (-((a.choose 2 : ℝ) / N)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ = _ := by rw [exponent]; congr 1; ring
  calc _ ≤ ∑ s ∈ univ.powersetCard a, prob V N (fun w => Free w s) := union
    _ ≤ ∑ _ ∈ (univ : Finset V).powersetCard a, Real.exp (2 * k - (8 * k ^ 2 * N : ℕ)) :=
        sum_le_sum fun s hs => (one_set hN s).trans ((mem_powersetCard.1 hs).2 ▸ small)
    _ = ((8 * k ^ 2 * N).choose a : ℝ) * Real.exp (2 * k - (8 * k ^ 2 * N : ℕ)) := by
        rw [sum_const, card_powersetCard, card_univ, hV, nsmul_eq_mul]
    _ ≤ 2 ^ (8 * k ^ 2 * N) * Real.exp (2 * k - (8 * k ^ 2 * N : ℕ)) := by
        gcongr
        exact_mod_cast Nat.choose_le_two_pow _ _
    _ = _ := by
        rw [Real.exp_sub, div_pow, ← Real.exp_natCast_mul, mul_one]
        ring

/-! ### Both probabilities tend to `0` -/

lemma cycles_vanish {t : ℕ} (ht : 1 ≤ t) (l : ℕ) :
    Tendsto (fun N => prob (Fin (t * N)) N fun w => (t * N : ℝ) / 2 ≤ #(short l w))
      atTop (𝓝 0) := by
  have lim : Tendsto (fun N : ℕ => 2 * (l * t ^ l) / (t * N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by exact_mod_cast ht))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (.of_forall fun N => by unfold prob; positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact many_cycles ht hN (Fintype.card_fin _) l

lemma sets_vanish {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun N => prob (Fin (8 * k ^ 2 * N)) N fun w =>
      ∃ s : Finset (Fin (8 * k ^ 2 * N)), #s = 4 * k * N ∧ Free w s) atTop (𝓝 0) := by
  have e : 2 / Real.exp 1 < 1 := by
    rw [div_lt_one (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  have mul : Tendsto (fun N : ℕ => 8 * k ^ 2 * N) atTop atTop :=
    tendsto_id.const_mul_atTop' (by positivity)
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) e).comp mul).const_mul
    (Real.exp (2 * k))
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (.of_forall fun N => by unfold prob; positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact some_set hk hN (Fintype.card_fin _)

/-! ### Step 3: remove a point from each short cycle -/

/-- If both probabilities are less than `1 / 2`, some result avoids both events. -/
lemma good_throw (hN : 1 ≤ N) {E F : Throw V N → Prop} (hE : prob V N E < 1 / 2)
    (hF : prob V N F < 1 / 2) : ∃ w, ¬E w ∧ ¬F w := by
  by_contra! h
  have T := throws_pos (V := V) hN
  have cover : (Fintype.card (Throw V N) : ℝ) ≤ #(univ.filter E) + #(univ.filter F) := by
    have : (univ : Finset (Throw V N)) ⊆ univ.filter E ∪ univ.filter F := by
      intro w _
      by_cases hw : E w
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hw⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h w hw⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  rw [prob, div_lt_iff₀ T] at hE hF
  linarith

/-- One point of each short cycle. -/
def removed (l : ℕ) (w : Throw V N) : Finset V := (short l w).image fun c => c.2 0

/-- What remains. -/
abbrev rest (l : ℕ) (w : Throw V N) : SimpleGraph {x | x ∉ removed l w} :=
  (graph w).induce {x | x ∉ removed l w}

/-- The points of a cycle, as a sequence of different points in which neighbours are joined. -/
lemma sequence_of_cycle {W : Type} {G : SimpleGraph W} {x : W} (p : G.Walk x x) (hp : p.IsCycle)
    {j : ℕ} (hj : p.length = j + 3) : ∃ f : Seq W j, ∀ i, G.Adj (f i) (f (i + 1)) := by
  refine ⟨⟨fun i => p.getVert i.val, ?_⟩, ?_⟩
  · intro a b h
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    exact ZMod.val_injective _ (hp.getVert_injOn' (show a.val < p.length by omega)
      (show b.val < p.length by omega) h)
  · intro i
    have hi := ZMod.val_lt i
    have step := p.adj_getVert_succ (i := i.val) (by omega)
    have : Fact (1 < j + 3) := ⟨by omega⟩
    have next : p.getVert (i + 1).val = p.getVert (i.val + 1) := by
      rw [ZMod.val_add, ZMod.val_one]
      rcases Nat.lt_or_ge (i.val + 1) (j + 3) with h | h
      · rw [Nat.mod_eq_of_lt h]
      · rw [show i.val + 1 = j + 3 by omega, Nat.mod_self, ← hj, p.getVert_length, p.getVert_zero]
    change G.Adj (p.getVert i.val) (p.getVert (i + 1).val)
    rw [next]
    exact step

/-- There is no short cycle any more. -/
lemma no_short (l : ℕ) (w : Throw V N) (x) (p : (rest l w).Walk x x) (hp : p.IsCycle) :
    l < p.length := by
  by_contra! h
  have three := hp.three_le_length
  obtain ⟨f, hf⟩ := sequence_of_cycle p hp (j := p.length - 3) (by omega)
  let c : Cycles V l := ⟨⟨p.length - 3, by omega⟩, f.trans (Function.Embedding.subtype _)⟩
  have hc : c ∈ short l w := mem_filter.2 ⟨mem_univ _, fun i => hf i⟩
  exact (f 0).2 (mem_image.2 ⟨c, hc, rfl⟩)

/-- If the rest had a colouring with `k` colours, more than `a` of its points would have one colour,
and there would be no edge between them. -/
lemma no_colouring {k a l : ℕ} (w : Throw V N) (hV : Fintype.card V = 2 * (k * a))
    (few : 2 * #(short l w) < Fintype.card V) (free : ¬∃ s : Finset V, #s = a ∧ Free w s) :
    ¬(rest l w).Colorable k := by
  rintro ⟨c⟩
  have gone : #(removed l w) ≤ #(short l w) := card_image_le
  have remain : k * a < Fintype.card {x | x ∉ removed l w} := by
    have h := Fintype.card_compl_set (removed l w : Set V)
    have e : Fintype.card {x | x ∉ removed l w} =
        Fintype.card ((removed l w : Set V)ᶜ : Set V) := Fintype.card_congr (Equiv.refl _)
    have r : Fintype.card (removed l w : Set V) = #(removed l w) := by simp
    omega
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (by simpa using remain)
  obtain ⟨s, sub, size⟩ := exists_subset_card_eq hi.le
  refine free ⟨s.map (Function.Embedding.subtype _), by rw [card_map, size], ?_⟩
  intro x hx y hy adj
  obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
  obtain ⟨v, hv, rfl⟩ := mem_map.1 hy
  exact c.valid (show (rest l w).Adj u v from adj)
    ((mem_filter.1 (sub hu)).2.trans (mem_filter.1 (sub hv)).2.symm)

/-- `comb.graphs.girth.proof-with-dice`. For all `k, l ≥ 3` there is a finite graph in which every
cycle is longer than `l` and whose chromatic number is greater than `k`. -/
theorem girth (k l : ℕ) (hk : 3 ≤ k) (_hl : 3 ≤ l) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      (∀ (x : W) (p : G.Walk x x), p.IsCycle → l < p.length) ∧ k < G.chromaticNumber := by
  have ht : 1 ≤ 8 * k ^ 2 := Nat.mul_pos (by omega) (by positivity)
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨N, hN, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    (((cycles_vanish ht l).eventually_lt_const half).and
      ((sets_vanish (k := k) (by omega)).eventually_lt_const half))).exists
  obtain ⟨w, few, free⟩ := good_throw hN h₁ h₂
  refine ⟨_, inferInstance, rest l w, no_short l w, ?_⟩
  have few : 2 * #(short l w) < Fintype.card (Fin (8 * k ^ 2 * N)) := by
    rw [Fintype.card_fin]
    rw [not_le, lt_div_iff₀ (by norm_num)] at few
    have : (#(short l w) * 2 : ℕ) < ((8 * k ^ 2 * N : ℕ) : ℝ) := by push_cast at few ⊢; exact few
    have := Nat.cast_lt.1 this
    omega
  have none := no_colouring (k := k) w (by rw [Fintype.card_fin]; ring) few free
  exact lt_of_not_ge fun h => none (chromaticNumber_le_iff_colorable.1 h)

/-! ### A forest wherever one looks -/

/-- For all `m` and `k` there is a finite graph that cannot be coloured with `k` colours, although
each part with at most `m` vertices has no cycle and can be coloured with two colours. -/
lemma forest (m k : ℕ) : ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
    (∀ s : Finset W, #s ≤ m → (G.induce (s : Set W)).IsAcyclic ∧
      (G.induce (s : Set W)).Colorable 2) ∧ ¬G.Colorable k := by
  obtain ⟨W, hW, G, long, many⟩ := girth (max k 3) (max m 3) (le_max_right _ _) (le_max_right _ _)
  refine ⟨W, hW, G, fun s hs => ?_, fun h => ?_⟩
  · have none : (G.induce (s : Set W)).IsAcyclic := by
      intro x p hp
      have h₁ := long _ _ (hp.map (f := (Embedding.induce (s : Set W)).toHom)
        (Embedding.induce (G := G) (s : Set W)).injective)
      have h₂ := hp.length_le_natCard
      rw [Walk.length_map] at h₁
      have h₃ : Nat.card (s : Set W) = #s := by simp
      have := le_max_left m 3
      omega
    refine ⟨none, ?_⟩
    obtain ⟨c, hc⟩ := (Graphs.Bipartite.coloring (G := G.induce (s : Set W))).2
      fun x p hp => (none p hp).elim
    simpa using (Coloring.mk c fun {x y} h => hc x y h).colorable
  · exact absurd (chromaticNumber_le_iff_colorable.2 (h.mono (le_max_left k 3))) (not_le.2 many)

/-- The refuted claim: if every part with at most `100` vertices can be coloured with two colours,
the whole finite graph can be coloured with three. -/
def Claim : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
    (∀ s : Finset W, #s ≤ 100 → (G.induce (s : Set W)).Colorable 2) → G.Colorable 3

/-- `comb.colours.false-local.witness`. The claim is false. The numbers `100` and `3` can be replaced
by any numbers `m` and `k`. If these are at least `2`, then, however one chooses colourings with two
colours for the parts with at most `m` vertices, two of them differ at a common vertex. -/
theorem wherever_one_looks : ¬Claim ∧
    ∀ m k : ℕ, ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      (∀ s : Finset W, #s ≤ m → (G.induce (s : Set W)).IsAcyclic ∧
        (G.induce (s : Set W)).Colorable 2) ∧ ¬G.Colorable k ∧
      (2 ≤ m → 2 ≤ k → ∀ c : ∀ s : Finset W, #s ≤ m → (G.induce (s : Set W)).Coloring (Fin 2),
        ∃ (s t : Finset W) (hs : #s ≤ m) (ht : #t ≤ m) (x : W) (xs : x ∈ s) (xt : x ∈ t),
          c s hs ⟨x, xs⟩ ≠ c t ht ⟨x, xt⟩) := by
  constructor
  · intro claim
    obtain ⟨W, _, G, parts, none⟩ := forest 100 3
    exact none (claim W G fun s hs => (parts s hs).2)
  · intro m k
    obtain ⟨W, hW, G, parts, none⟩ := forest m k
    refine ⟨W, hW, G, parts, none, fun hm hk c => ?_⟩
    by_contra! agree
    have one : ∀ x : W, #{x} ≤ m := fun x => by rw [card_singleton]; omega
    refine none (Colorable.mono hk ⟨Coloring.mk
      (fun x => c {x} (one x) ⟨x, mem_singleton_self x⟩) ?_⟩)
    intro x y adj e
    have two : #{x, y} ≤ m := card_le_two.trans hm
    have hx : x ∈ ({x, y} : Finset W) := by simp
    have hy : y ∈ ({x, y} : Finset W) := by simp
    rw [agree _ _ (one x) two x _ hx, agree _ _ (one y) two y _ hy] at e
    exact (c {x, y} two).valid (show (G.induce _).Adj ⟨x, hx⟩ ⟨y, hy⟩ from adj) e

end
end Arche.Lessons.Next.N7Colours.Dice
