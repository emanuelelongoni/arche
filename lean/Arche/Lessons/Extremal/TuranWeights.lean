import Arche.Lessons.Extremal.SharedA
open SimpleGraph Finset
namespace Arche.Lessons.Extremal.TuranWeights
open SharedA
open scoped Classical

/-- Whole numbers that differ by at most `1`. -/
def Balanced {r : ℕ} (b : Fin r → ℕ) : Prop := ∀ i j, b i ≤ b j + 1

/-- The size of a group. -/
noncomputable def size {W : Type*} [Fintype W] {r : ℕ} (c : W → Fin r) (i : Fin r) : ℕ :=
  #{w | c w = i}

/-- Two vertices are joined exactly if they are in different groups. -/
def groups {W : Type*} {r : ℕ} (c : W → Fin r) : SimpleGraph W where
  Adj v w := c v ≠ c w
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Step 1. Whole weights on a clique for which the form is at least the number of edges. -/
lemma wholeWeights {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ p : V → ℕ, ∑ x, p x = Fintype.card V ∧ #G.edgeFinset ≤ edgeSum G p ∧
      ∀ x y, x ≠ y → p x ≠ 0 → p y ≠ 0 → G.Adj x y := by
  obtain ⟨p, _, sum, le, cl⟩ := collect G (fun _ : V => (1 : ℕ)) fun _ => zero_le
  have one : edgeSum G (fun _ : V => (1 : ℕ)) = #G.edgeFinset := by
    rw [edgeSum, card_eq_sum_ones]
    refine sum_congr rfl fun e _ => ?_
    induction e with | _ a b
    simp
  exact ⟨p, by simpa using sum, one ▸ le, cl⟩

/-- There are at most `r` positive weights. With empty groups they become `r` sizes. -/
lemma addEmpty {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} (free : G.CliqueFree (r + 1))
    (p : V → ℕ) (cl : ∀ x y, x ≠ y → p x ≠ 0 → p y ≠ 0 → G.Adj x y) :
    ∃ q : Fin r → ℕ, ∑ i, q i = ∑ x, p x ∧ ∑ i, q i ^ 2 = ∑ x, p x ^ 2 := by
  let K : Finset V := {x | p x ≠ 0}
  have kr : Fintype.card K ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    by_contra! h
    refine IsNClique.not_cliqueFree (n := #K) (s := K) ⟨fun x hx y hy ne => ?_, rfl⟩ (free.mono h)
    exact cl x y ne (by simpa [K] using hx) (by simpa [K] using hy)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le kr
  let q : Fin r → ℕ := Function.extend g (fun x : K => p x) 0
  have onK (f : ℕ → ℕ) (f0 : f 0 = 0) : ∑ i, f (q i) = ∑ x, f (p x) := by
    have a : ∑ x : K, f (p x) = ∑ i, f (q i) := by
      refine sum_of_injOn g (fun _ _ _ _ h => g.injective h) (by simp) ?_ ?_
      · intro i _ hi
        have : q i = 0 := Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hi ⟨x, by simp, hx⟩
        rw [this, f0]
      · intro x _
        rw [show q (g x) = p x from g.injective.extend_apply _ _ x]
    rw [← a, sum_coe_sort K (fun x => f (p x))]
    refine sum_subset (subset_univ K) fun x _ hx => ?_
    have : p x = 0 := by simpa [K] using hx
    rw [this, f0]
  exact ⟨q, onK id rfl, onK (· ^ 2) rfl⟩

/-- Step 2, one move. If `q j + 2 ≤ q i`, move one vertex from the group `i` to the group `j`. -/
lemma moveOne {r : ℕ} (q : Fin r → ℕ) (i j : Fin r) (h : q j + 2 ≤ q i) :
    ∃ b : Fin r → ℕ, ∑ k, b k = ∑ k, q k ∧ ∑ k, b k ^ 2 < ∑ k, q k ^ 2 := by
  have ne : i ≠ j := by rintro rfl; omega
  let b := Function.update (Function.update q i (q i - 1)) j (q j + 1)
  have bi : b i = q i - 1 := by simp [b, ne]
  have bj : b j = q j + 1 := by simp [b]
  have bo (k) (hi : k ≠ i) (hj : k ≠ j) : b k = q k := by simp [b, hi, hj]
  have mem : j ∈ univ.erase i := by simp [ne.symm]
  have two (f : ℕ → ℕ) (u : Fin r → ℕ) :
      ∑ k, f (u k) = f (u i) + (f (u j) + ∑ k ∈ (univ.erase i).erase j, f (u k)) := by
    rw [add_sum_erase _ (fun k => f (u k)) mem, add_sum_erase _ (fun k => f (u k)) (mem_univ i)]
  have rest (f : ℕ → ℕ) : ∑ k ∈ (univ.erase i).erase j, f (b k) =
      ∑ k ∈ (univ.erase i).erase j, f (q k) :=
    sum_congr rfl fun k hk => by rw [bo k (by simp_all) (by simp_all)]
  refine ⟨b, ?_, ?_⟩
  · have a := two id b
    have a' := two id q
    have c := rest id
    simp only [id, bi, bj] at a a' c
    omega
  · rw [two (· ^ 2) b, two (· ^ 2) q, rest (· ^ 2)]
    simp only [bi, bj]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd, show q j + 2 + d - 1 = q j + 1 + d by omega]
    nlinarith

/-- After finitely many moves the sizes differ by at most `1`. -/
lemma level {r : ℕ} (q : Fin r → ℕ) :
    ∃ b : Fin r → ℕ, Balanced b ∧ ∑ k, b k = ∑ k, q k ∧ ∑ k, b k ^ 2 ≤ ∑ k, q k ^ 2 := by
  induction h : ∑ k, q k ^ 2 using Nat.strong_induction_on generalizing q with
  | _ m ih =>
    by_cases e : Balanced q
    · exact ⟨q, e, rfl, h.le⟩
    simp only [Balanced, not_forall, not_le] at e
    obtain ⟨i, j, hij⟩ := e
    obtain ⟨b, bs, bq⟩ := moveOne q i j hij
    obtain ⟨a, ae, as, aq⟩ := ih _ (h ▸ bq) b rfl
    exact ⟨a, ae, as.trans bs, aq.trans (h ▸ bq).le⟩

/-- Sizes that differ by at most `1` are `n / r` and `n / r + 1`, so the sum of their squares
depends only on `n` and `r`. -/
lemma levelSquares {r : ℕ} (b : Fin r → ℕ) (e : Balanced b) (n : ℕ) (sum : ∑ k, b k = n) :
    ∑ k, b k ^ 2 + r * (n / r * (n / r + 1)) = (2 * (n / r) + 1) * n := by
  have two (i) : b i = n / r ∨ b i = n / r + 1 := by
    have r0 : 0 < r := i.pos
    have lo : n / r ≤ b i := by
      by_contra! h
      have : ∑ k, b k < ∑ _k : Fin r, n / r := sum_lt_sum
        (fun k _ => by have := e k i; omega) ⟨i, mem_univ i, h⟩
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
      have := Nat.mul_div_le n r
      omega
    have hi : b i ≤ n / r + 1 := by
      by_contra! h
      have : ∑ _k : Fin r, (n / r + 1) ≤ ∑ k, b k := sum_le_sum
        fun k _ => by have := e i k; omega
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
      have := Nat.lt_mul_div_succ n r0
      omega
    omega
  have term (i) : b i ^ 2 + n / r * (n / r + 1) = (2 * (n / r) + 1) * b i := by
    rcases two i with h | h <;> rw [h] <;> ring
  have := sum_congr (s₁ := (univ : Finset (Fin r))) rfl fun i _ => term i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, sum] at this
  exact this

/-- The edges between the groups, and the sum of the squares of the sizes. -/
lemma groupEdges {W : Type*} [Fintype W] {r : ℕ} (c : W → Fin r) :
    2 * #(groups c).edgeFinset + ∑ i, size c i ^ 2 = Fintype.card W ^ 2 := by
  have deg (w : W) : (groups c).degree w + size c (c w) = Fintype.card W := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, size, ← card_univ,
      ← card_filter_add_card_filter_not (s := univ) (fun v => (groups c).Adj w v)]
    congr 2
    ext v
    simp [groups, eq_comm]
  have sq : ∑ w, size c (c w) = ∑ i, size c i ^ 2 := by
    rw [← sum_fiberwise (s := univ) (g := c)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun w hw => congrArg (size c) (mem_filter.mp hw).2, sum_const, smul_eq_mul,
      sq]
    rfl
  rw [← sum_degrees_eq_twice_card_edges, ← sq, ← sum_add_distrib, sum_congr rfl fun w _ => deg w,
    sum_const, card_univ, smul_eq_mul, Nat.pow_two]

lemma sizes {W : Type*} [Fintype W] {r : ℕ} (c : W → Fin r) :
    ∑ i, size c i = Fintype.card W := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := c) (t := univ) (by simp)]
  rfl

/-- A division of `n` vertices into `r` groups whose sizes differ by at most `1` exists. -/
theorem exists_even (n r : ℕ) (hr : 1 ≤ r) : ∃ c : Fin n → Fin r, Balanced (size c) := by
  obtain ⟨b, e, sum, _⟩ := level (fun i : Fin r => if i = ⟨0, hr⟩ then n else 0)
  rw [sum_ite_eq' univ, ite_eq_left (mem_univ _)] at sum
  let g : Fin n ≃ (Σ i : Fin r, Fin (b i)) := Fintype.equivOfCardEq (by simp [sum])
  refine ⟨fun v => (g v).1, ?_⟩
  have : size (fun v => (g v).1) = b := by
    funext i
    rw [size, ← Fintype.card_fin (b i), ← card_univ]
    refine card_bij' (fun v hv => Fin.cast (congrArg b (mem_filter.mp hv).2) (g v).2)
      (fun x _ => g.symm ⟨i, x⟩) (by simp) (by simp) ?_ fun x _ => ?_
    swap
    · have back (y : Σ i : Fin r, Fin (b i)) (hy : y = ⟨i, x⟩) (h : b y.1 = b i) :
          Fin.cast h y.2 = x := by subst hy; rfl
      exact back _ (g.apply_symm_apply _) _
    intro v hv
    have h := (mem_filter.mp hv).2
    rw [Equiv.symm_apply_eq]
    subst h
    rfl
  rwa [this]

/-- The number of edges is the same for all such divisions, so `t_r(n)` is well defined. -/
theorem sameEdges {V W : Type*} [Fintype V] [Fintype W] {r : ℕ} (c : W → Fin r) (d : V → Fin r)
    (card : Fintype.card W = Fintype.card V) (hc : Balanced (size c)) (hd : Balanced (size d)) :
    #(groups c).edgeFinset = #(groups d).edgeFinset := by
  have h1 := levelSquares _ hc _ (sizes c)
  have h2 := levelSquares _ hd _ (sizes d)
  have h3 := groupEdges c
  have h4 := groupEdges d
  rw [card] at h1 h3
  omega

/-- The bound. The number `t_r(n)` is the number of edges of the
graph of any division of `n` vertices into `r` groups whose sizes differ by at most `1`. -/
theorem turan {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (r : ℕ)
    (free : G.CliqueFree (r + 1)) (c : W → Fin r) (card : Fintype.card W = Fintype.card V)
    (e : Balanced (size c)) : #G.edgeFinset ≤ #(groups c).edgeFinset := by
  obtain ⟨p, sum, le, cl⟩ := wholeWeights G
  obtain ⟨q, qs, qq⟩ := addEmpty free p cl
  obtain ⟨b, be, bs, bq⟩ := level q
  have form := onClique G p cl
  have h1 := levelSquares b be _ (bs.trans (qs.trans sum))
  have h2 := levelSquares _ e _ ((sizes c).trans card)
  have h3 := groupEdges c
  rw [card] at h3
  rw [sum] at form
  omega

universe u v
/-- comb.graphs.turan.proof-by-moving-weights. There is one number `T`, namely `t_r(n)`, that is the
number of edges for every division of `n` vertices into `r` groups whose sizes differ by at most
`1`. Such divisions exist, and `T` bounds the number of edges of every graph with `n` vertices
without `r + 1` vertices any two of which are neighbours. -/
theorem movingWeights (n r : ℕ) (hr : 1 ≤ r) :
    ∃ T : ℕ, (∃ c : Fin n → Fin r, Balanced (size c)) ∧
      (∀ (W : Type u) [Fintype W] (c : W → Fin r), Fintype.card W = n → Balanced (size c) →
        #(groups c).edgeFinset = T) ∧
      ∀ (V : Type v) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
        G.CliqueFree (r + 1) → #G.edgeFinset ≤ T := by
  obtain ⟨c, hc⟩ := exists_even n r hr
  refine ⟨#(groups c).edgeFinset, ⟨c, hc⟩, fun W _ d card hd => ?_, fun V _ G card free => ?_⟩
  · exact sameEdges d c (by rw [card, Fintype.card_fin]) hd hc
  · exact turan G r free c (by rw [card, Fintype.card_fin]) hc
end Arche.Lessons.Extremal.TuranWeights
