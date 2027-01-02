import Arche.Lessons.Next.N7Degrees.Exchange

/-! The theorem of Erdős and Gallai, and a list with an even sum that belongs to no graph. -/

open SimpleGraph Finset
open scoped Classical

namespace Arche.Lessons.Next.N7Degrees.Gallai

open Exchange (add del add_adj del_adj deg_add deg_del)

variable {n : ℕ}

/-! ### Step 1: the conditions are needed -/

/-- The neighbours of `i` among the first `k` vertices. -/
noncomputable def early (G : SimpleGraph (Fin n)) (k : ℕ) (i : Fin n) : ℕ :=
  #{j | G.Adj i j ∧ j.val < k}

/-- The ends of edges at the first `k` vertices: those of edges between two of these vertices, and
one for each edge to a later vertex, counted there. -/
lemma sum_first (G : SimpleGraph (Fin n)) (k : ℕ) :
    ∑ i with i.val < k, G.degree i =
      ∑ i with i.val < k, early G k i + ∑ i with k ≤ i.val, early G k i := by
  have h (i) : G.degree i = early G k i + ∑ j with k ≤ j.val, if G.Adj i j then 1 else 0 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, early, ← filter_filter,
      ← card_filter_add_card_filter_not (s := univ.filter (G.Adj i)) (fun j => j.val < k)]
    congr 1
    rw [← card_filter, filter_filter, filter_filter]
    congr 1
    ext j; simp [and_comm]
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [early, ← card_filter, filter_filter]
  congr 1
  ext i; simp [G.adj_comm, and_comm]

lemma early_le_degree (G : SimpleGraph (Fin n)) (k : ℕ) (i : Fin n) : early G k i ≤ G.degree i := by
  rw [← card_neighborFinset_eq_degree]
  exact card_le_card fun j => by simp; tauto

lemma early_le (G : SimpleGraph (Fin n)) (k : ℕ) (i : Fin n) : early G k i ≤ k := by
  calc early G k i ≤ #(univ.filter fun j : Fin n => j.val < k) :=
        card_le_card fun j => by simp
    _ ≤ k := by rw [Fin.card_filter_val_lt]; omega

lemma early_le_pred (G : SimpleGraph (Fin n)) (k : ℕ) (i : Fin n) (hi : i.val < k) :
    early G k i ≤ k - 1 := by
  calc early G k i ≤ #((univ.filter fun j : Fin n => j.val < k).erase i) :=
        card_le_card fun j => by
          simp only [mem_filter, mem_univ, true_and, mem_erase]
          exact fun h => ⟨h.1.ne', h.2⟩
    _ ≤ k - 1 := by
      rw [card_erase_of_mem (by simpa using hi), Fin.card_filter_val_lt]; omega

lemma even_sum (G : SimpleGraph (Fin n)) : Even (∑ i, G.degree i) := by
  rw [G.sum_degrees_eq_twice_card_edges]; exact even_two_mul _

/-- The conditions of Erdős and Gallai. -/
def Conditions (d : Fin n → ℕ) : Prop :=
  Even (∑ i, d i) ∧ ∀ k, 1 ≤ k → k ≤ n →
    ∑ i with i.val < k, d i ≤ k * (k - 1) + ∑ i with k ≤ i.val, min (d i) k

lemma needed (G : SimpleGraph (Fin n)) : Conditions fun i => G.degree i := by
  refine ⟨even_sum G, fun k _ hk => ?_⟩
  rw [sum_first]
  refine add_le_add ?_ (sum_le_sum fun i _ => le_min (early_le_degree G k i) (early_le G k i))
  calc _ ≤ ∑ i : Fin n with i.val < k, (k - 1) :=
        sum_le_sum fun i hi => early_le_pred G k i (by simpa using hi)
    _ = k * (k - 1) := by rw [sum_const, Fin.card_filter_val_lt, min_eq_right hk, smul_eq_mul]

/-! ### Step 2: the state of the work -/

/-- The places before `r` are full, no place has too much, and the vertices after the place `r`
are not joined to each other. The places are numbered from `0`. -/
structure State (d : Fin n → ℕ) (r : ℕ) (G : SimpleGraph (Fin n)) : Prop where
  full : ∀ i, i.val < r → G.degree i = d i
  le : ∀ i, G.degree i ≤ d i
  apart : ∀ i j : Fin n, r < i.val → r < j.val → ¬ G.Adj i j

lemma State.start (d : Fin n → ℕ) : State d 0 (⊥ : SimpleGraph (Fin n)) :=
  ⟨fun i h => by omega, fun i => by
    have key (G : SimpleGraph (Fin n)) (hG : G = ⊥) : G.degree i = 0 := by
      by_contra k
      obtain ⟨j, hj⟩ := (G.degree_pos_iff_exists_adj i).1 (by omega)
      subst hG; exact hj
    rw [key ⊥ rfl]; exact Nat.zero_le _, fun i j _ _ h => h⟩

lemma State.next {d : Fin n → ℕ} {r : Fin n} {G : SimpleGraph (Fin n)} (h : State d r G)
    (hr : G.degree r = d r) : State d (r + 1) G :=
  ⟨fun i hi => by
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with e | e
    · rw [Fin.ext e]; exact hr
    · exact h.full i e, h.le, fun i j hi hj => h.apart i j (by omega) (by omega)⟩

/-! ### Step 3: one more edge at the place `r` -/

/-- If `d(v_i) > d(v_r)`, then `v_i` has a neighbour that is different from `v_r` and not a
neighbour of `v_r`. -/
lemma other (G : SimpleGraph (Fin n)) {i r : Fin n} (h : G.degree r < G.degree i) :
    ∃ u, u ≠ r ∧ G.Adj i u ∧ ¬ G.Adj r u := by
  by_contra! k
  have hs : (G.neighborFinset i).erase r ⊆ (G.neighborFinset r).erase i := by
    intro u; simp only [mem_erase, mem_neighborFinset]
    exact fun h => ⟨h.2.ne', k u h.1 h.2⟩
  have hc := card_le_card hs
  by_cases a : G.Adj i r
  · have := (G.degree_pos_iff_exists_adj r).2 ⟨i, a.symm⟩
    rw [card_erase_of_mem (by simpa using a), card_erase_of_mem (by simpa using a.symm)] at hc
    simp only [card_neighborFinset_eq_degree] at hc
    omega
  · rw [erase_eq_of_notMem (by simpa using a),
      erase_eq_of_notMem (by simpa using fun h : G.Adj r i => a h.symm)] at hc
    simp only [card_neighborFinset_eq_degree] at hc
    omega

/-- What a change must do. -/
def Better (d : Fin n → ℕ) (r : Fin n) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ H, State d r H ∧ G.degree r < H.degree r

section Cases
variable {d : Fin n → ℕ} {r : Fin n} {G : SimpleGraph (Fin n)}

/-- First case: some later `v_k` with `d(v_k) < d_k` is not a neighbour of `v_r`. -/
lemma case1 (h : State d r G) (hr : G.degree r < d r) {k : Fin n} (hk : r < k)
    (hd : G.degree k < d k) (ha : ¬ G.Adj r k) : Better d r G := by
  have D := deg_add G hk.ne ha
  refine ⟨add G r k, ⟨fun i hi => ?_, fun i => ?_, fun i j hi hj => ?_⟩, ?_⟩
  · have := h.full i hi
    have h1 : i ≠ r := by rintro rfl; omega
    have h2 : i ≠ k := by rintro rfl; exact absurd hi (not_lt.2 (le_of_lt hk))
    rw [D]; simp [h1, h2, this]
  · have := h.le i
    rw [D]; have := hk.ne
    by_cases h1 : i = r
    · subst h1; simp [this]; omega
    · by_cases h2 : i = k
      · subst h2; simp [h1]; omega
      · simp [h1, h2]; omega
  · have := h.apart i j hi hj
    rw [add_adj]; grind
  · rw [D]; simp only [hk.ne, ite_true, ite_false]; omega

/-- Second case, first part: `uv_i` is replaced by `uv_r` and `v_iv_r`. -/
lemma case2a (h : State d r G) (hr : G.degree r + 2 ≤ d r) {i u : Fin n} (hi : i < r)
    (ha : ¬ G.Adj r i) (hur : u ≠ r) (hiu : G.Adj i u) (hru : ¬ G.Adj r u) : Better d r G := by
  have hui := hiu.ne'
  have hir := hi.ne
  have D (x) : (add (add (del G u i) u r) i r).degree x =
      G.degree x + if x = r then 2 else 0 := by
    have k1 := deg_del G hiu.symm x
    have k2 := deg_add (del G u i) hur (by rw [del_adj]; exact fun k => hru k.1.symm) x
    have k3 := deg_add (add (del G u i) u r) hir
      (by rw [add_adj, del_adj]; have := G.adj_comm i r; grind) x
    grind
  refine ⟨add (add (del G u i) u r) i r,
    ⟨fun x hx => ?_, fun x => ?_, fun x y hx hy => ?_⟩, ?_⟩
  rotate_left 3
  · rw [D]; simp
  · have : x ≠ r := by rintro rfl; omega
    rw [D, h.full x hx]; simp [this]
  · have := h.le x; rw [D]; split_ifs with e
    · subst e; exact hr
    · omega
  · have := h.apart x y hx hy
    have : x ≠ r := by rintro rfl; omega
    have : y ≠ r := by rintro rfl; omega
    simp only [add_adj, del_adj]; grind

/-- Second case, second part: `v_rv_k` and `uv_i` are replaced by `uv_r` and `v_iv_r`. -/
lemma case2b (h : State d r G) (hr : G.degree r < d r) {i u k : Fin n} (hi : i < r)
    (ha : ¬ G.Adj r i) (hur : u ≠ r) (hiu : G.Adj i u) (hru : ¬ G.Adj r u) (hk : r < k)
    (hrk : G.Adj r k) : Better d r G := by
  have hui := hiu.ne'
  have hir := hi.ne
  have huk : u ≠ k := by rintro rfl; exact hru hrk
  have hik : i ≠ k := (hi.trans hk).ne
  have D (x) : (add (add (del (del G r k) u i) u r) i r).degree x + (if x = k then 1 else 0) =
      G.degree x + if x = r then 1 else 0 := by
    have k0 := deg_del G hrk x
    have k1 := deg_del (del G r k) (s := u) (t := i)
      (by rw [del_adj]; have := hiu.symm; grind) x
    have k2 := deg_add (del (del G r k) u i) hur
      (by simp only [del_adj]; exact fun k => hru k.1.1.symm) x
    have k3 := deg_add (add (del (del G r k) u i) u r) hir
      (by simp only [add_adj, del_adj]; have := G.adj_comm i r; grind) x
    grind
  refine ⟨add (add (del (del G r k) u i) u r) i r,
    ⟨fun x hx => ?_, fun x => ?_, fun x y hx hy => ?_⟩, ?_⟩
  rotate_left 3
  · have := D r; simp only [hk.ne, ite_true, ite_false] at this; omega
  · have h1 : x ≠ r := by rintro rfl; omega
    have h2 : x ≠ k := by rintro rfl; exact absurd hx (not_lt.2 (le_of_lt hk))
    have := D x; have := h.full x hx; simp only [h1, h2, ite_false] at *; omega
  · have := h.le x; have := D x
    by_cases e : x = r
    · subst e; simp only [ite_true] at this; omega
    · simp only [e, ite_false] at this; omega
  · have := h.apart x y hx hy
    have : x ≠ r := by rintro rfl; omega
    have : y ≠ r := by rintro rfl; omega
    simp only [add_adj, del_adj]; grind

/-- Third case: `v_k` is a neighbour of `v_r` and not of `v_i`, and `uv_i` is replaced by `uv_r`
and `v_iv_k`. -/
lemma case3 (h : State d r G) (hr : G.degree r < d r) {i u k : Fin n} (hi : i < r)
    (hur : u ≠ r) (hiu : G.Adj i u) (hru : ¬ G.Adj r u) (hk : r < k)
    (hrk : G.Adj r k) (hik' : ¬ G.Adj i k) (hd : G.degree k < d k) : Better d r G := by
  have hui := hiu.ne'
  have hir := hi.ne
  have huk : u ≠ k := by rintro rfl; exact hru hrk
  have hik : i ≠ k := (hi.trans hk).ne
  have D (x) : (add (add (del G u i) u r) i k).degree x =
      G.degree x + (if x = r then 1 else 0) + if x = k then 1 else 0 := by
    have k1 := deg_del G hiu.symm x
    have k2 := deg_add (del G u i) hur (by rw [del_adj]; exact fun k => hru k.1.symm) x
    have k3 := deg_add (add (del G u i) u r) hik
      (by simp only [add_adj, del_adj]; grind) x
    grind
  refine ⟨add (add (del G u i) u r) i k,
    ⟨fun x hx => ?_, fun x => ?_, fun x y hx hy => ?_⟩, ?_⟩
  rotate_left 3
  · rw [D]; simp only [ite_true]; omega
  · have h1 : x ≠ r := by rintro rfl; omega
    have h2 : x ≠ k := by rintro rfl; exact absurd hx (not_lt.2 (le_of_lt hk))
    rw [D, h.full x hx]; simp only [h1, h2, ite_false]; omega
  · have := h.le x; rw [D]
    by_cases e : x = r
    · subst e; simp only [hk.ne, ite_true, ite_false]; omega
    · by_cases e' : x = k
      · subst e'; simp only [e, ite_true, ite_false]; omega
      · simp only [e, e', ite_false]; omega
  · have := h.apart x y hx hy
    have : x ≠ r := by rintro rfl; omega
    have : y ≠ r := by rintro rfl; omega
    have : x ≠ i := by rintro rfl; exact absurd hx (not_lt.2 (le_of_lt hi))
    have : y ≠ i := by rintro rfl; exact absurd hy (not_lt.2 (le_of_lt hi))
    simp only [add_adj, del_adj]; grind

/-- Fourth case: `uv_i` and `wv_j` are replaced by `v_iv_j` and `uv_r`. Here `u = w` is allowed. -/
lemma case4 (h : State d r G) (hr : G.degree r < d r) {i j u w : Fin n} (hi : i < r) (hj : j < r)
    (hij : i ≠ j) (hij' : ¬ G.Adj i j) (hur : r < u) (hiu : G.Adj i u) (hru : ¬ G.Adj r u)
    (hwr : r < w) (hjw : G.Adj j w) : Better d r G := by
  have hui := hiu.ne'
  have hwj := hjw.ne'
  have hiw : i ≠ w := (hi.trans hwr).ne
  have huj : u ≠ j := (hj.trans hur).ne'
  have D (x) : (add (add (del (del G u i) w j) i j) u r).degree x + (if x = w then 1 else 0) =
      G.degree x + if x = r then 1 else 0 := by
    have k0 := deg_del G hiu.symm x
    have k1 := deg_del (del G u i) (s := w) (t := j)
      (by rw [del_adj]; have := hjw.symm; grind) x
    have k2 := deg_add (del (del G u i) w j) hij
      (by simp only [del_adj]; exact fun k => hij' k.1.1) x
    have k3 := deg_add (add (del (del G u i) w j) i j) hur.ne'
      (by simp only [add_adj, del_adj]; have := G.adj_comm u r; grind) x
    grind
  refine ⟨add (add (del (del G u i) w j) i j) u r,
    ⟨fun x hx => ?_, fun x => ?_, fun x y hx hy => ?_⟩, ?_⟩
  rotate_left 3
  · have := D r; simp only [hwr.ne, ite_true, ite_false] at this; omega
  · have h1 : x ≠ r := by rintro rfl; omega
    have h2 : x ≠ w := by rintro rfl; exact absurd hx (not_lt.2 (le_of_lt hwr))
    have := D x; have := h.full x hx; simp only [h1, h2, ite_false] at *; omega
  · have := h.le x; have := D x
    by_cases e : x = r
    · subst e; simp only [ite_true] at this; omega
    · simp only [e, ite_false] at this; omega
  · have := h.apart x y hx hy
    have : x ≠ r := by rintro rfl; omega
    have : y ≠ r := by rintro rfl; omega
    have : x ≠ i := by rintro rfl; exact absurd hx (not_lt.2 (le_of_lt hi))
    have : y ≠ i := by rintro rfl; exact absurd hy (not_lt.2 (le_of_lt hi))
    simp only [add_adj, del_adj]; grind

/-- If `d(v_r) = d_r - 1`, then a later place is not full, since the sum of all differences
`d_j - d(v_j)` is even. -/
lemma later (h : State d r G) (hs : Even (∑ i, d i)) (hr : G.degree r + 1 = d r) :
    ∃ k, r < k ∧ G.degree k < d k := by
  by_contra! hk
  have e (i) : d i = G.degree i + if i = r then 1 else 0 := by
    rcases lt_trichotomy i r with k | k | k
    · rw [h.full i k]; simp [k.ne]
    · subst k; simp [hr]
    · simp [k.ne', le_antisymm (h.le i) (hk i k)]
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib] at hs
  have := even_sum G
  simp at hs
  grind

/-- The four cases of the third step. If none of them applies, the earlier vertices and `v_r` are
joined to each other, and `d(v_k) ≥ min(r, d_k)` for the later ones. -/
lemma cases (hd : Antitone d) (hs : Even (∑ i, d i)) (h : State d r G)
    (hr : G.degree r < d r) : Better d r G ∨
      ((∀ i j, i ≤ r → j ≤ r → i ≠ j → G.Adj i j) ∧
        ∀ k, r < k → min (r.val + 1) (d k) ≤ G.degree k) := by
  have sp (i) (hi : i < r) : ∃ u, u ≠ r ∧ G.Adj i u ∧ ¬ G.Adj r u :=
    other G (by rw [h.full i hi]; exact hr.trans_le (hd hi.le))
  by_cases c1 : ∃ k, r < k ∧ G.degree k < d k ∧ ¬ G.Adj r k
  · obtain ⟨k, h1, h2, h3⟩ := c1; exact .inl (case1 h hr h1 h2 h3)
  push Not at c1
  by_cases c2 : ∃ i, i < r ∧ ¬ G.Adj r i
  · obtain ⟨i, hi, ha⟩ := c2
    obtain ⟨u, hur, hiu, hru⟩ := sp i hi
    by_cases h2 : G.degree r + 2 ≤ d r
    · exact .inl (case2a h h2 hi ha hur hiu hru)
    · obtain ⟨k, hk, hk'⟩ := later h hs (by omega)
      exact .inl (case2b h hr hi ha hur hiu hru hk (c1 k hk hk'))
  push Not at c2
  by_cases c3 : ∃ k, r < k ∧ G.degree k < min (r.val + 1) (d k)
  · obtain ⟨k, hk, hk'⟩ := c3
    have hrk := c1 k hk (hk'.trans_le (min_le_right _ _))
    -- `v_k` has fewer neighbours than there are vertices up to `v_r`.
    obtain ⟨i, hi, hik⟩ : ∃ i, i ≤ r ∧ ¬ G.Adj i k := by
      by_contra! hall
      have : Iic r ⊆ G.neighborFinset k := fun i hi => by
        simpa using (hall i (mem_Iic.1 hi)).symm
      have := card_le_card this
      rw [Fin.card_Iic, card_neighborFinset_eq_degree] at this
      omega
    have hi : i < r := lt_of_le_of_ne hi (by rintro rfl; exact hik hrk)
    obtain ⟨u, hur, hiu, hru⟩ := sp i hi
    exact .inl (case3 h hr hi hur hiu hru hk hrk hik (hk'.trans_le (min_le_right _ _)))
  push Not at c3
  by_cases c4 : ∃ i j, i < r ∧ j < r ∧ i ≠ j ∧ ¬ G.Adj i j
  · obtain ⟨i, j, hi, hj, hij, ha⟩ := c4
    obtain ⟨u, hur, hiu, hru⟩ := sp i hi
    obtain ⟨w, hwr, hjw, hrw⟩ := sp j hj
    -- Both come after `v_r`.
    have after (x) (hx : x ≠ r) (hx' : ¬ G.Adj r x) : r < x := by
      by_contra k; exact hx' (c2 x (lt_of_le_of_ne (not_lt.1 k) hx))
    exact .inl (case4 h hr hi hj hij ha (after u hur hru) hiu hru (after w hwr hrw) hjw)
  push Not at c4
  refine .inr ⟨fun i j hi hj hij => ?_, c3⟩
  rcases hi.eq_or_lt with rfl | hi
  · exact c2 j (lt_of_le_of_ne hj hij.symm)
  · rcases hj.eq_or_lt with rfl | hj
    · exact (c2 i hi).symm
    · exact c4 i j hi hj hij

/-- Step 4: if none of the four cases applies, the place `r` is full. -/
lemma stuck (hc : Conditions d) (h : State d r G)
    (h1 : ∀ i j, i ≤ r → j ≤ r → i ≠ j → G.Adj i j)
    (h2 : ∀ k, r < k → min (r.val + 1) (d k) ≤ G.degree k) : G.degree r = d r := by
  have a1 (i : Fin n) (hi : i.val < r.val + 1) : early G (r + 1) i = r := by
    have : (univ.filter fun j : Fin n => G.Adj i j ∧ j.val < r.val + 1) = (Iic r).erase i := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_erase, mem_Iic, Fin.le_def]
      exact ⟨fun k => ⟨k.1.ne', by omega⟩, fun k => ⟨h1 i j (Fin.le_def.2 (by omega))
        (Fin.le_def.2 k.2) k.1.symm, by omega⟩⟩
    rw [early, this, card_erase_of_mem (mem_Iic.2 (Fin.le_def.2 (by omega))), Fin.card_Iic]
    rfl
  have a2 (i : Fin n) (hi : r.val + 1 ≤ i.val) : early G (r + 1) i = min (d i) (r + 1) := by
    have e : early G (r + 1) i = G.degree i := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, early]
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
      intro k
      by_contra hj
      exact h.apart i j (by omega) (by omega) k
    refine le_antisymm (le_min (e ▸ h.le i) (early_le G _ i)) ?_
    rw [e, min_comm]; exact h2 i (by rw [Fin.lt_def]; omega)
  have s := sum_first G (r + 1)
  rw [sum_congr rfl fun i hi => a1 i (by simpa using hi), sum_const, Fin.card_filter_val_lt,
    min_eq_right (by omega), smul_eq_mul,
    sum_congr rfl fun i hi => a2 i (by simpa using hi)] at s
  have c := hc.2 (r + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel, ← s] at c
  -- Equality holds everywhere.
  exact (sum_eq_sum_iff_of_le fun i _ => h.le i).1
    (le_antisymm (sum_le_sum fun i _ => h.le i) c) r (by simp)

end Cases

/-- The place `r` is made full by finitely many changes. -/
lemma fill {d : Fin n → ℕ} (hd : Antitone d) (hc : Conditions d) (r : Fin n) (m : ℕ) :
    ∀ G, State d r G → d r - G.degree r = m → ∃ H, State d r H ∧ H.degree r = d r := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G h hm
    rcases (h.le r).eq_or_lt with e | e
    · exact ⟨G, h, e⟩
    · rcases cases hd hc.1 h e with ⟨H, hH, hlt⟩ | ⟨h1, h2⟩
      · exact ih _ (by omega) H hH rfl
      · exact ⟨G, h, stuck hc h h1 h2⟩

/-- Step 5: the places are filled one after another. -/
lemma enough {d : Fin n → ℕ} (hd : Antitone d) (hc : Conditions d) :
    ∃ G : SimpleGraph (Fin n), ∀ i, G.degree i = d i := by
  have key : ∀ r ≤ n, ∃ G, State d r G := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨⊥, .start d⟩
    | succ r ih =>
      intro hr
      obtain ⟨G, hG⟩ := ih (by omega)
      obtain ⟨H, hH, e⟩ := fill hd hc ⟨r, hr⟩ _ G hG rfl
      exact ⟨H, hH.next e⟩
  obtain ⟨G, hG⟩ := key n le_rfl
  exact ⟨G, fun i => hG.full i i.2⟩

/-- comb.degrees.erdos-gallai.proof. The place `i` of `Fin n` stands for the number `d_{i+1}`, so
the first `k` places are those with `i < k`. -/
theorem erdosGallai (n : ℕ) (_ : 1 ≤ n) (d : Fin n → ℕ) (hd : Antitone d) :
    (∃ G : SimpleGraph (Fin n), ∀ i, G.degree i = d i) ↔
      Even (∑ i, d i) ∧ ∀ k, 1 ≤ k → k ≤ n →
        ∑ i with i.val < k, d i ≤ k * (k - 1) + ∑ i with k ≤ i.val, min (d i) k := by
  constructor
  · rintro ⟨G, hG⟩
    have := needed G
    simpa only [Conditions, hG] using this
  · exact enough hd

/-! ### comb.degrees.false-even-sum -/

/-- Four vertices of degree `4` and two of degree `1`. -/
def list : Fin 6 → ℕ := ![4, 4, 4, 4, 1, 1]

/-- The sum of the degrees in `S = {0, 1, 2, 3}` is `16`, and it is at most `12 + 2`. -/
lemma no_graph (G : SimpleGraph (Fin 6)) : ¬ ∀ i, G.degree i = list i := by
  intro h
  have s := sum_first G 4
  have s16 : ∑ i : Fin 6 with i.val < 4, G.degree i = 16 := by
    simp only [h]; decide
  -- Each edge inside `S` is counted twice, and there are at most `6`.
  have inside : ∑ i : Fin 6 with i.val < 4, early G 4 i ≤ 2 * 6 :=
    (sum_le_sum fun i hi => early_le_pred G 4 i (by simpa using hi)).trans (by decide)
  -- At most `2` edges leave `S`.
  have leaving : ∑ i : Fin 6 with 4 ≤ i.val, early G 4 i ≤ 2 := by
    refine (sum_le_sum fun i _ => (early_le_degree G 4 i).trans (h i).le).trans ?_
    decide
  omega

/-- comb.degrees.false-even-sum.witness. The claim is false, and the list `4, 4, 4, 4, 1, 1`
refutes it: its sum is `18`, and neither `0` nor `5` occurs. -/
theorem falseEvenSum :
    (¬ ∀ n : ℕ, 1 ≤ n → ∀ d : Fin n → ℕ, (∀ i, d i ≤ n - 1) → Even (∑ i, d i) →
      ¬ ((∃ i, d i = 0) ∧ ∃ i, d i = n - 1) →
      ∃ G : SimpleGraph (Fin n), ∀ i, G.degree i = d i) ∧
    (∑ i, list i = 18 ∧ (∀ i, list i ≠ 5) ∧ (∀ i, list i ≠ 0) ∧
      ¬ ∃ G : SimpleGraph (Fin 6), ∀ i, G.degree i = list i) := by
  have none : ¬ ∃ G : SimpleGraph (Fin 6), ∀ i, G.degree i = list i :=
    fun ⟨G, hG⟩ => no_graph G hG
  have s18 : ∑ i, list i = 18 := by decide
  have h0 : ∀ i, list i ≠ 0 := by decide
  refine ⟨fun h => none (h 6 (by norm_num) list (by decide) (by rw [s18]; decide) ?_),
    s18, by decide, h0, none⟩
  rintro ⟨⟨i, hi⟩, -⟩
  exact h0 i hi

end Arche.Lessons.Next.N7Degrees.Gallai
