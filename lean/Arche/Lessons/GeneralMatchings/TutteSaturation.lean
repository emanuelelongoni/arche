import Arche.Lessons.GeneralMatchings.Exchange

/-! Tutte's theorem by saturation: edges are added as long as no perfect matching arises. -/

namespace Arche.Lessons.GeneralMatchings.TutteSaturation
open SimpleGraph Shared Exchange

variable {V : Type*} {G G' M N H : SimpleGraph V} {K U : Set V} {x y z w : V}

/-- Tutte's condition, with components as sets of vertices. -/
def Condition (G : SimpleGraph V) : Prop := ∀ S : Set V, (oddPieces G Sᶜ).ncard ≤ S.ncard

/-! ### Step 1 -/

/-- Each odd component has an edge of `M` to a vertex of `S`, and it is the component of the
partner of this vertex. So there are at most `|S|` odd components. -/
lemma necessary [Finite V] (hM : IsPerfect G M) : Condition G := by
  intro S
  choose p hp using hM.2
  refine (Set.ncard_le_ncard (t := (fun s => piece G Sᶜ (p s)) '' S) ?_).trans
    (Set.ncard_image_le (Set.toFinite S))
  rintro K ⟨hK, ho⟩
  obtain ⟨x, hx, s, hs, hxs⟩ := exists_out hM.1 ho fun x _ => hM.2 x
  have hsS : s ∈ S := by_contra fun h => hs (hK.closed ⟨hM.1.le hxs, hK.subset hx, h⟩ hx)
  refine ⟨s, hsS, ?_⟩
  have : p s = x := hM.1.unique (hp s) hxs.symm
  dsimp only
  rw [this]
  exact (isPiece_piece (hK.subset hx)).eq_of_mem hK mem_piece hx

/-! ### Step 2 -/

/-- If edges are added, components are united. An odd one contains an odd one of the old graph, so
the number of odd components does not become larger. -/
lemma odd_mono [Finite V] (h : G ≤ G') (W : Set V) :
    (oddPieces G' W).ncard ≤ (oddPieces G W).ncard := by
  have h1 : ∀ K ∈ oddPieces G' W, ∃ L ∈ oddPieces G W, L ⊆ K := by
    rintro K ⟨hK, ho⟩
    have hc : Closed (on G W) K := fun x y hxy hx => hK.closed ⟨h hxy.1, hxy.2⟩ hx
    have h2 := odd_parity G K
    rw [Nat.odd_iff.1 ho] at h2
    obtain ⟨L, hL⟩ := Set.nonempty_of_ncard_ne_zero (s := oddPieces G K) (by omega)
    have h3 := hL.1
    rw [← Set.inter_eq_self_of_subset_right hK.subset, isPiece_inter hc] at h3
    exact ⟨L, ⟨h3.1, hL.2⟩, h3.2⟩
  choose! f hf hfK using h1
  refine Set.ncard_le_ncard_of_injOn f hf fun K hK L hL e => ?_
  obtain ⟨x, hx⟩ := (hf K hK).1.nonempty
  exact hK.1.eq_of_mem hL.1 (hfK K hK hx) (hfK L hL (e ▸ hx))

/-- A graph to which no further edge can be added without a perfect matching. -/
lemma exists_saturated [Finite V] (hG : Condition G) (hno : ¬ ∃ M, IsPerfect G M) :
    ∃ G' : SimpleGraph V, Condition G' ∧ (¬ ∃ M, IsPerfect G' M) ∧
      ∀ x y, x ≠ y → ¬ G'.Adj x y → ∃ M, IsPerfect (G' ⊔ edge x y) M := by
  obtain ⟨G', h⟩ := (Set.toFinite {G' : SimpleGraph V | Condition G' ∧ ¬ ∃ M, IsPerfect G' M}).exists_maximal
    ⟨G, hG, hno⟩
  refine ⟨G', h.prop.1, h.prop.2, fun x y hne hxy => ?_⟩
  by_contra hno'
  have hc : Condition (G' ⊔ edge x y) := fun S => (odd_mono le_sup_left _).trans (h.prop.1 S)
  have := h.le_of_ge ⟨hc, hno'⟩ le_sup_left
  exact hxy (this ((sup_edge_adj hne).2 (.inr (.inl ⟨rfl, rfl⟩))))

/-! ### Step 3 -/

/-- Go along a cycle from `y`, beginning with the edge `yw`. -/
lemma go_along {n : ℕ} {v : ZMod n → V} (h : IsCycleOn H K n v) (hc : Closed H K) {y w : V}
    (hy : y ∈ K) (hyw : H.Adj y w) : ∃ u : ℕ → V, u 0 = y ∧ u 1 = w ∧
      (∀ x ∈ K, ∃ i < n, u i = x) ∧ (∀ i < n, ∀ j < n, u i = u j → i = j) ∧
      (∀ i, u i ≠ u (i + 2)) ∧ (∀ i, H.Adj (u i) (u (i + 1))) ∧
      ∀ i, ∀ x, H.Adj (u (i + 1)) x → x = u i ∨ x = u (i + 2) := by
  have : NeZero n := ⟨by have := h.three; omega⟩
  obtain ⟨r, rfl⟩ := (h.range y).1 hy
  obtain ⟨s, rfl⟩ := (h.range w).1 (hc hyw hy)
  -- The direction is `e = 1` or `e = -1`.
  obtain ⟨e, he, rfl⟩ : ∃ e : ZMod n, (e = 1 ∨ e = -1) ∧ s = r + e := by
    rcases (h.adj r s).1 hyw with h1 | h1
    exacts [⟨1, .inl rfl, h1⟩, ⟨-1, .inr rfl, by rw [h1]; ring⟩]
  have e2 : e * e = 1 := by rcases he with rfl | rfl <;> ring
  have cancel : ∀ a b : ZMod n, r + a * e = r + b * e → a = b := fun a b hab => by
    linear_combination e * hab + (b - a) * e2
  have adj : ∀ a b : ZMod n, H.Adj (v (r + a * e)) (v (r + b * e)) ↔ b = a + 1 ∨ a = b + 1 := by
    intro a b
    rw [h.adj]
    rcases he with rfl | rfl
    · refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩ <;> linear_combination h
    · rw [or_comm]
      refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩ <;> linear_combination h
  have surj : ∀ s : ZMod n, ∃ i < n, r + ((i : ℕ) : ZMod n) * e = s := fun s =>
    ⟨((s - r) * e).val, ZMod.val_lt _, by
      rw [ZMod.natCast_zmod_val]; linear_combination (s - r) * e2⟩
  refine ⟨fun i => v (r + i * e), by simp, by simp, fun x hx => ?_, fun i hi j hj hij => ?_,
    fun i hi => ?_, fun i => (adj _ _).2 (.inl (by push_cast; ring)), fun i x hx => ?_⟩
  · obtain ⟨s, rfl⟩ := (h.range x).1 hx
    obtain ⟨i, hi, e⟩ := surj s
    exact ⟨i, hi, by simp only [e]⟩
  · have := congrArg ZMod.val (cancel _ _ (h.inj hij))
    rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
  · have h1 := cancel _ _ (h.inj hi)
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast at h1 ⊢; linear_combination -h1
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)
    have := h.three; omega
  · obtain ⟨s, rfl⟩ := (h.range x).1 (hc hx ((h.range _).2 ⟨_, rfl⟩))
    obtain ⟨j, -, rfl⟩ := surj s
    rcases (adj _ _).1 hx with h1 | h1
    · exact .inr (by dsimp only; rw [h1]; push_cast; ring_nf)
    · refine .inl ?_
      have : (j : ZMod n) = i := by push_cast at h1; linear_combination -h1
      dsimp only; rw [this]

lemma without (hM : IsMatching (G ⊔ edge x y) M) (hxy : ¬ M.Adj x y) : IsMatching G M := by
  refine ⟨fun a b h => ?_, hM.unique⟩
  have := hM.le h
  rw [sup_adj, edge_adj] at this
  rcases this with h' | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
  exacts [h', (hxy h).elim, (hxy h.symm).elim]

/-- The case `xz ∉ C`: the matching `M₂ △ C` contains neither of the two new edges. -/
lemma case_out (hp1 : IsPerfect (G ⊔ edge x z) M) (hp2 : IsPerfect (G ⊔ edge y w) N)
    (hc : Closed (symmDiff M N) K) (hxz : (symmDiff M N).Adj x z) (hyw : (symmDiff M N).Adj y w)
    (hx : x ∉ K) (hy : y ∈ K) : IsPerfect G (swap N M K) := by
  have hc' : Closed (symmDiff N M) K := by rwa [symmDiff_comm]
  have hm := swap_matching (G := ⊤) ⟨le_top, hp2.1.unique⟩ ⟨le_top, hp1.1.unique⟩ hc'
  refine ⟨⟨fun a b hab => ?_, hm.unique⟩, fun a => ?_⟩
  · rcases (swap_adj hc').1 hab with ⟨ha, h⟩ | ⟨ha, h⟩
    · have := hp1.1.le h
      rw [sup_adj, edge_adj] at this
      rcases this with h' | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      exacts [h', (hx ha).elim, (hx (hc hxz.symm ha)).elim]
    · have := hp2.1.le h
      rw [sup_adj, edge_adj] at this
      rcases this with h' | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      exacts [h', (ha hy).elim, (ha (hc hyw hy)).elim]
  · rw [swap_covers hc']
    by_cases ha : a ∈ K
    exacts [.inl ⟨ha, hp1.2 a⟩, .inr ⟨ha, hp2.2 a⟩]

/-- The edges of `M₁` in the path `P`, the edge `ya`, and the edges of `M₂` outside `P`. -/
def patch (M N : SimpleGraph V) (P : Set V) (y a : V) (hya : y ≠ a) : SimpleGraph V where
  Adj p q := (p ∈ P ∧ q ∈ P ∧ (p ≠ y ∧ p ≠ a) ∧ (q ≠ y ∧ q ≠ a) ∧ M.Adj p q) ∨
    ((p = y ∧ q = a) ∨ (p = a ∧ q = y)) ∨ (p ∉ P ∧ q ∉ P ∧ N.Adj p q)
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2, h3, h4, h5⟩ | h | ⟨h1, h2, h3⟩
    exacts [.inl ⟨h2, h1, h4, h3, h5.symm⟩, .inr (.inl (h.symm.imp And.symm And.symm)),
      .inr (.inr ⟨h2, h1, h3.symm⟩)]⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨-, -, -, -, h5⟩ | (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨-, -, h3⟩
    exacts [h5.ne rfl, hya h, hya h.symm, h3.ne rfl]⟩

/-- The case `xz ∈ C`. -/
lemma case_in {n : ℕ} {v : ZMod n → V} (hp1 : IsPerfect (G ⊔ edge x z) M)
    (hp2 : IsPerfect (G ⊔ edge y w) N) (hv : IsCycleOn (symmDiff M N) K n v)
    (hc : Closed (symmDiff M N) K) (hxy : G.Adj x y) (hyz : G.Adj y z)
    (h1 : M.Adj x z) (h2 : ¬ N.Adj x z) (h3 : N.Adj y w) (h4 : ¬ M.Adj y w)
    (hx : x ∈ K) (hy : y ∈ K) : ∃ F, IsPerfect G F := by
  classical
  have hM : IsMatching ⊤ M := ⟨le_top, hp1.1.unique⟩
  have hN : IsMatching ⊤ N := ⟨le_top, hp2.1.unique⟩
  obtain ⟨u, u0, u1, surj, inj, two, step, nb⟩ :=
    go_along hv hc hy (diff_adj.2 (.inr ⟨h3, h4⟩))
  -- The edges alternate, beginning with one of `M₂`.
  have alt : ∀ i, (N.Adj (u i) (u (i + 1)) ↔ Even i) ∧ (M.Adj (u i) (u (i + 1)) ↔ ¬ Even i) := by
    intro i
    induction i with
    | zero => simp [u0, u1, h3, h4]
    | succ i ih =>
      have e := alternate hM hN (step i) (step (i + 1)) (two i)
      rw [Nat.even_add_one, ← ih.1, e.2, ← e.1, ih.2, ← ih.1, e.2]
      have := ne_of_diff (step (i + 1))
      tauto
  -- Let `a = u m` be the first of the vertices `x`, `z`.
  have hex : ∃ m, u m = x ∨ u m = z := (surj x hx).imp fun i h => .inl h.2
  obtain ⟨m, hm, hfirst⟩ : ∃ m, (u m = x ∨ u m = z) ∧ ∀ i < m, ¬ (u i = x ∨ u i = z) :=
    ⟨_, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hmn : m < n := by
    obtain ⟨i, hi, e⟩ := surj x hx
    exact (not_lt.1 fun h => hfirst i h (.inl e)).trans_lt hi
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    subst e
    rw [u0] at hm
    exact hm.elim hxy.ne' hyz.ne
  -- The next edge is `xz`, an edge of `M₁`. So `m` is odd, and the last edge of `P` is in `M₂`.
  have hodd : ¬ Even m := by
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    have key : ∀ b, (b = x ∨ b = z) → M.Adj (u (l + 1)) b → ¬ N.Adj (u (l + 1)) b →
        ¬ Even (l + 1) := by
      intro b hb e1 e2
      rcases nb l b (diff_adj.2 (.inl ⟨e1, e2⟩)) with rfl | rfl
      · exact (hfirst l (by omega) hb).elim
      · exact (alt (l + 1)).2.1 e1
    rcases hm with e | e <;> rw [e] at key
    exacts [key z (.inr rfl) h1 h2, key x (.inl rfl) h1.symm fun h => h2 h.symm]
  rw [Nat.even_iff] at hodd
  let P : Set V := {p | ∃ i ≤ m, u i = p}
  have hne : y ≠ u m := fun e => by have := inj 0 (by omega) m hmn (u0.trans e); omega
  -- `M₂` joins the vertices of `P` to each other.
  have pairs : ∀ p ∈ P, ∀ q, N.Adj p q → q ∈ P := by
    rintro _ ⟨i, hi, rfl⟩ q hq
    rcases Nat.even_or_odd i with he | ho
    · refine ⟨i + 1, ?_, hN.unique ((alt i).1.2 he) hq⟩
      rw [Nat.even_iff] at he; omega
    · rw [Nat.odd_iff] at ho
      have := (alt (i - 1)).1.2 (by rw [Nat.even_iff]; omega)
      rw [show i - 1 + 1 = i by omega] at this
      exact ⟨i - 1, by omega, hN.unique this.symm hq⟩
  have hyP : y ∈ P := ⟨0, by omega, u0⟩
  have haP : u m ∈ P := ⟨m, le_rfl, rfl⟩
  refine ⟨patch M N P y (u m) hne, ⟨fun p q h => ?_, fun p q r hq hr => ?_⟩, fun p => ?_⟩
  · -- All these edges belong to `G`.
    rcases h with ⟨-, -, hp, hq, h⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hp, hq, h⟩
    · have := hp1.1.le h
      rw [sup_adj, edge_adj] at this
      rcases this with h' | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      · exact h'
      · exact (hm.elim (fun e => hp.2 e.symm) fun e => hq.2 e.symm).elim
      · exact (hm.elim (fun e => hq.2 e.symm) fun e => hp.2 e.symm).elim
    · rcases hm with e | e <;> rw [e]
      exacts [hxy.symm, hyz]
    · rcases hm with e | e <;> rw [e]
      exacts [hxy, hyz.symm]
    · have := hp2.1.le h
      rw [sup_adj, edge_adj] at this
      rcases this with h' | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      exacts [h', (hp hyP).elim, (hq hyP).elim]
  · rcases hq with ⟨a1, -, a2, -, a3⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨a1, -, a2⟩ <;>
    rcases hr with ⟨b1, -, b2, -, b3⟩ | (⟨b1, rfl⟩ | ⟨b1, rfl⟩) | ⟨b1, -, b2⟩
    all_goals first
      | exact hM.unique a3 b3 | exact hN.unique a2 b2 | rfl
      | exact (b1 a1).elim | exact (a1 b1).elim
      | exact (a2.1 b1).elim | exact (a2.2 b1).elim
      | exact (b2.1 rfl).elim | exact (b2.2 rfl).elim
      | exact (hne b1).elim | exact (hne b1.symm).elim
      | exact (b1 hyP).elim | exact (b1 haP).elim
      | exact (a1 (b1 ▸ hyP)).elim | exact (a1 (b1 ▸ haP)).elim
  · by_cases hp : p ∈ P
    · obtain ⟨i, hi, rfl⟩ := hp
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact ⟨u m, .inr (.inl (.inl ⟨u0, rfl⟩))⟩
      rcases hi.eq_or_lt with rfl | hi
      · exact ⟨y, .inr (.inl (.inr ⟨rfl, rfl⟩))⟩
      -- The edges of `M₁` in `P` cover the vertices between `y` and `a`.
      have inside : ∀ j, 0 < j → j < m → u j ≠ y ∧ u j ≠ u m := fun j j0 jm =>
        ⟨fun e => by have := inj j (by omega) 0 (by omega) (e.trans u0.symm); omega,
          fun e => by have := inj j (by omega) m hmn e; omega⟩
      rcases Nat.even_or_odd i with he | ho
      · rw [Nat.even_iff] at he
        have := (alt (i - 1)).2.2 (by rw [Nat.even_iff]; omega)
        rw [show i - 1 + 1 = i by omega] at this
        exact ⟨u (i - 1), .inl ⟨⟨i, hi.le, rfl⟩, ⟨i - 1, by omega, rfl⟩, inside i h0 hi,
          inside (i - 1) (by omega) (by omega), this.symm⟩⟩
      · have := (alt i).2.2 (Nat.not_even_iff_odd.2 ho)
        rw [Nat.odd_iff] at ho
        exact ⟨u (i + 1), .inl ⟨⟨i, hi.le, rfl⟩, ⟨i + 1, by omega, rfl⟩, inside i h0 hi,
          inside (i + 1) (by omega) (by omega), this⟩⟩
    · obtain ⟨q, hq⟩ := hp2.2 p
      exact ⟨q, .inr (.inr ⟨hp, fun h => hp (pairs q h p hq.symm), hq⟩)⟩

/-- In every component of `G' - U` any two vertices are neighbours. -/
lemma complete [Finite V] (hno : ¬ ∃ M, IsPerfect G M)
    (hsat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ M, IsPerfect (G ⊔ edge x y) M)
    (hU : U = {y | ∀ w, w ≠ y → G.Adj y w}) {a b : V} (hab : a ≠ b)
    (hr : (on G Uᶜ).Reachable a b) : G.Adj a b := by
  by_contra hadj
  -- The first three vertices of a shortest path.
  obtain ⟨x, y, z, hxy, hyz, hxz, hnxz, hyU⟩ :
      ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ x ≠ z ∧ ¬ G.Adj x z ∧ y ∉ U := by
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    cases p with
    | nil => exact (hab rfl).elim
    | @cons _ y _ h1 q =>
      cases q with
      | nil => exact (hadj h1.1).elim
      | @cons _ z _ h2 r =>
        rw [Walk.length_cons, Walk.length_cons] at hp
        refine ⟨a, y, z, h1.1, h2.1, ?_, fun h => ?_, h1.2.2⟩
        · rintro rfl
          have := dist_le r; omega
        · have := dist_le (Walk.cons (show (on G Uᶜ).Adj a z from ⟨h, h1.2.1, h2.2.2⟩) r)
          rw [Walk.length_cons] at this; omega
  obtain ⟨w, hwy, hyw⟩ : ∃ w, w ≠ y ∧ ¬ G.Adj y w := by
    rw [hU] at hyU
    simpa using hyU
  obtain ⟨M, hM⟩ := hsat x z hxz hnxz
  obtain ⟨N, hN⟩ := hsat y w hwy.symm hyw
  -- Each of the two new edges is in only one of the matchings.
  have m1 : M.Adj x z := by_contra fun h => hno ⟨M, without hM.1 h, hM.2⟩
  have n1 : N.Adj y w := by_contra fun h => hno ⟨N, without hN.1 h, hN.2⟩
  have n2 : ¬ N.Adj x z := fun h => by
    have := hN.1.le h
    rw [sup_adj, edge_adj] at this
    rcases this with h' | ⟨⟨h', -⟩ | ⟨-, h'⟩, -⟩
    exacts [hnxz h', hxy.ne h', hyz.ne h'.symm]
  have m2 : ¬ M.Adj y w := fun h => by
    have := hM.1.le h
    rw [sup_adj, edge_adj] at this
    rcases this with h' | ⟨⟨h', -⟩ | ⟨h', -⟩, -⟩
    exacts [hyw h', hxy.ne h'.symm, hyz.ne h']
  have dxz := diff_adj.2 (.inl ⟨m1, n2⟩)
  have dyw := diff_adj.2 (.inr ⟨n1, m2⟩)
  let K := (symmDiff M N).connectedComponentMk y
  have hc : Closed (symmDiff M N) K.supp := fun x y h hx =>
    (ConnectedComponent.sound h.reachable.symm).trans hx
  have hyK : y ∈ K.supp := rfl
  by_cases hx : x ∈ K.supp
  · -- All vertices are covered by both, so the component of `y` is a cycle.
    have hMt : IsMatching ⊤ M := ⟨le_top, hM.1.unique⟩
    have hNt : IsMatching ⊤ N := ⟨le_top, hN.1.unique⟩
    rcases (exchange hMt hNt K).1 with ⟨k, v, h, -⟩ | ⟨n, v, h, -, -⟩
    · obtain ⟨i, hi, e⟩ := (h.range y).1 hyK
      obtain ⟨j, hj, e'⟩ := (h.range w).1 (hc dyw hyK)
      have hk : 1 ≤ k := by
        by_contra hk
        exact hwy (by rw [← e, ← e']; congr 1; omega)
      have h1 := path_covers hMt hNt h hc hk
      exact ne_of_diff ((h.adj 0 (by omega) 1 hk).2 (.inl rfl))
        ⟨fun _ => h1.2.1.1 (hN.2 _), fun _ => h1.1.1 (hM.2 _)⟩
    · exact hno (case_in hM hN h hc hxy hyz m1 n2 n1 m2 hx hyK)
  · exact hno ⟨_, case_out hM hN hc dxz dyw hx hyK⟩

/-! ### Step 4 -/

/-- A saturated graph that satisfies the condition has a perfect matching. -/
lemma perfect_of_complete [Finite V] (hG : Condition G)
    (hU : U = {y | ∀ w, w ≠ y → G.Adj y w})
    (hK : ∀ a b, a ≠ b → (on G Uᶜ).Reachable a b → G.Adj a b) : ∃ M, IsPerfect G M := by
  classical
  have := Fintype.ofFinite V
  -- Join the vertices of each component of `G - U` in pairs, as many as possible.
  obtain ⟨M, hM, -⟩ := exists_maximum (on G Uᶜ)
  -- At most one vertex is left over in a component, and only in an odd one.
  have one : ∀ L, IsPiece G Uᶜ L → ∀ a ∈ L, ∀ b ∈ L, ¬ Covers M a → ¬ Covers M b → a = b := by
    intro L hL a ha b hb hMa hMb
    by_contra hne
    exact hMb (not_missed_adj hM ⟨hK a b hne (hL.reachable ha hb), hL.subset ha, hL.subset hb⟩ hMa)
  have hodd : ∀ a ∈ missed M Uᶜ, piece G Uᶜ a ∈ oddPieces G Uᶜ := by
    intro a ha
    have hL := isPiece_piece (G := G) ha.1
    refine ⟨hL, ?_⟩
    have h1 := missed_add (hM.1.ofOn.restrict (piece G Uᶜ a))
    rw [missed_local hM.1 hL.subset hL.closed, show missed M Uᶜ ∩ piece G Uᶜ a = {a} from
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨ha, mem_piece⟩, fun b hb =>
        one _ hL b hb.2 a mem_piece hb.1.2 ha.2⟩, Set.ncard_singleton] at h1
    rw [Nat.odd_iff]; omega
  have hle : (missed M Uᶜ).ncard ≤ U.ncard := by
    have h := hG U
    refine (Set.ncard_le_ncard_of_injOn _ hodd fun a ha b hb e => ?_).trans h
    refine one _ (isPiece_piece ha.1) a mem_piece b ?_ ha.2 hb.2
    rw [e]; exact mem_piece
  -- Join these vertices to different vertices of `U`.
  obtain ⟨f⟩ : Nonempty (missed M Uᶜ ↪ U) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq]
  let M₁ : SimpleGraph V :=
    { Adj := fun p q => M.Adj p q ∨ (∃ h : p ∈ missed M Uᶜ, (f ⟨p, h⟩ : V) = q) ∨
        ∃ h : q ∈ missed M Uᶜ, (f ⟨q, h⟩ : V) = p
      symm := ⟨fun p q h => by
        rcases h with h | h | h
        exacts [.inl h.symm, .inr (.inr h), .inr (.inl h)]⟩
      loopless := ⟨fun p h => by
        rcases h with h | ⟨h, e⟩ | ⟨h, e⟩
        exacts [h.ne rfl, h.1 (e ▸ (f ⟨p, h⟩).2), h.1 (e ▸ (f ⟨p, h⟩).2)]⟩ }
  have joined : ∀ p (h : p ∈ missed M Uᶜ), G.Adj (f ⟨p, h⟩) p := by
    intro p h
    have h1 := (f ⟨p, h⟩).2
    have h2 : (f ⟨p, h⟩ : V) ∈ {y | ∀ w, w ≠ y → G.Adj y w} := hU ▸ h1
    exact h2 p fun e => h.1 (e ▸ h1)
  have noU : ∀ {p q}, M.Adj p q → p ∉ U := fun h => (hM.1.le h).2.1
  have h1 : IsMatching G M₁ := by
    refine ⟨fun p q h => ?_, fun p q r hq hr => ?_⟩
    · rcases h with h | ⟨h, rfl⟩ | ⟨h, rfl⟩
      exacts [(hM.1.le h).1, (joined p h).symm, joined q h]
    · rcases hq with hq | ⟨hq, rfl⟩ | ⟨hq, e⟩ <;> rcases hr with hr | ⟨hr, rfl⟩ | ⟨hr, e'⟩
      · exact hM.1.unique hq hr
      · exact (hr.2 ⟨_, hq⟩).elim
      · exact (noU hq (e' ▸ (f ⟨r, hr⟩).2)).elim
      · exact (hq.2 ⟨_, hr⟩).elim
      · rfl
      · exact (hq.1 (e' ▸ (f ⟨r, hr⟩).2)).elim
      · exact (noU hr (e ▸ (f ⟨q, hq⟩).2)).elim
      · exact (hr.1 (e ▸ (f ⟨q, hq⟩).2)).elim
      · exact congrArg Subtype.val (f.injective (Subtype.ext (e.trans e'.symm)))
  have c1 : ∀ p ∉ U, Covers M₁ p := by
    intro p hp
    by_cases h : Covers M p
    · exact h.imp fun q h => .inl h
    · exact ⟨_, .inr (.inl ⟨⟨hp, h⟩, rfl⟩)⟩
  -- Join the vertices of `U` that are left over in pairs, as many as possible.
  obtain ⟨F, ⟨hF, hFU⟩, hmax⟩ := Set.exists_max_image
    {F : SimpleGraph V | IsMatching G F ∧ ∀ p ∉ U, Covers F p} size (Set.toFinite _) ⟨M₁, h1, c1⟩
  refine ⟨F, hF, ?_⟩
  -- At most one of them remains, and their number is even.
  have h2 : (missed F Set.univ).ncard ≤ 1 := by
    rw [Set.ncard_le_one (Set.toFinite _)]
    intro a ha b hb
    by_contra hne
    have haU : a ∈ U := by_contra fun h => ha.2 (hFU a h)
    have hab : G.Adj a b := (hU ▸ haU : a ∈ {y | ∀ w, w ≠ y → G.Adj y w}) b (Ne.symm hne)
    obtain ⟨h3, h4⟩ := add_edge hF hab ha.2 hb.2
    have h5 := hmax _ ⟨h3, fun p hp => (h4 p).2 (.inl (hFU p hp))⟩
    rw [size_add_edge hF hab ha.2 hb.2] at h5
    omega
  have h3 := missed_add (U := Set.univ) (M := F) (by rwa [on_univ])
  have h4 := odd_parity G Set.univ
  have h5 := hG ∅
  rw [Set.compl_empty, Set.ncard_empty] at h5
  have h6 : (missed F Set.univ).ncard = 0 := by omega
  rw [Set.ncard_eq_zero (Set.toFinite _)] at h6
  exact fun p => by_contra fun h => Set.notMem_empty p (h6 ▸ (⟨trivial, h⟩ : p ∈ missed F Set.univ))

/-- **Tutte's theorem**, `comb.matchings.tutte`, by the proof
`comb.matchings.tutte.proof-by-saturation`. -/
theorem tutte [Finite V] :
    (∃ M, IsPerfect G M) ↔ ∀ S : Set V, oddComp (G.induce Sᶜ) ≤ S.ncard := by
  simp only [oddComp_induce]
  refine ⟨fun ⟨M, hM⟩ => necessary hM, fun hG => ?_⟩
  by_contra hno
  obtain ⟨G', h1, h2, h3⟩ := exists_saturated hG hno
  exact h2 (perfect_of_complete h1 rfl fun a b hab hr => complete h2 h3 rfl hab hr)

end Arche.Lessons.GeneralMatchings.TutteSaturation
