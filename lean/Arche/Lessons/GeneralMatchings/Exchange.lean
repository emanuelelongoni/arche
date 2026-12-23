import Arche.Lessons.GeneralMatchings.Shared
import Mathlib.Data.ZMod.Basic

/-!
Two matchings laid over each other. A path is a sequence `v 0, …, v k` of different vertices, and
a cycle with `n ≥ 3` vertices is a sequence indexed by the integers modulo `n`.
-/

namespace Arche.Lessons.GeneralMatchings.Exchange
open SimpleGraph Shared

variable {V : Type*} {G M N H : SimpleGraph V} {K : Set V} {k n : ℕ}

/-- `K` consists of the different vertices `v 0, …, v k`, and the edges of `H` in `K` join
consecutive ones. For `k = 0` it is a single vertex. -/
structure IsPathOn (H : SimpleGraph V) (K : Set V) (k : ℕ) (v : ℕ → V) : Prop where
  inj : ∀ i ≤ k, ∀ j ≤ k, v i = v j → i = j
  range : ∀ x, x ∈ K ↔ ∃ i ≤ k, v i = x
  adj : ∀ i ≤ k, ∀ j ≤ k, (H.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)

/-- `K` consists of the `n ≥ 3` different vertices `v i`, and the edges of `H` in `K` join
cyclically consecutive ones. -/
structure IsCycleOn (H : SimpleGraph V) (K : Set V) (n : ℕ) (v : ZMod n → V) : Prop where
  three : 3 ≤ n
  inj : Function.Injective v
  range : ∀ x, x ∈ K ↔ ∃ i, v i = x
  adj : ∀ i j, (H.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)

/-! ### Step 1 -/

/-- At each vertex there are at most two edges. -/
def DegTwo (H : SimpleGraph V) : Prop :=
  ∀ ⦃x a b c⦄, H.Adj x a → H.Adj x b → H.Adj x c → a = b ∨ a = c ∨ b = c

lemma degTwo (hM : IsMatching G M) (hN : IsMatching G N) : DegTwo (symmDiff M N) := by
  intro x a b c ha hb hc
  rw [diff_adj] at ha hb hc
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  all_goals first
    | exact .inl (hM.unique ha.1 hb.1) | exact .inl (hN.unique ha.1 hb.1)
    | exact .inr (.inl (hM.unique ha.1 hc.1)) | exact .inr (.inl (hN.unique ha.1 hc.1))
    | exact .inr (.inr (hM.unique hb.1 hc.1)) | exact .inr (.inr (hN.unique hb.1 hc.1))

/-- A path of length `k` in `K`. -/
structure InPath (H : SimpleGraph V) (K : Set V) (k : ℕ) (v : ℕ → V) : Prop where
  mem : ∀ i ≤ k, v i ∈ K
  inj : ∀ i ≤ k, ∀ j ≤ k, v i = v j → i = j
  step : ∀ i < k, H.Adj (v i) (v (i + 1))

lemma InPath.reverse {v : ℕ → V} (h : InPath H K k v) : InPath H K k fun i => v (k - i) := by
  refine ⟨fun i _ => h.mem _ (by omega), fun i hi j hj e => ?_, fun i hi => ?_⟩
  · have := h.inj _ (by omega) _ (by omega) e; omega
  · have := h.step (k - (i + 1)) (by omega)
    rw [show k - (i + 1) + 1 = k - i by omega] at this
    exact this.symm

lemma exists_longest [Finite V] (hK : K.Nonempty) :
    ∃ k v, InPath H K k v ∧ ∀ m w, InPath H K m w → m ≤ k := by
  classical
  obtain ⟨x, hx⟩ := hK
  have h0 : InPath H K 0 fun _ => x := ⟨fun _ _ => hx, by omega, by omega⟩
  have bound : ∀ m, (∃ w, InPath H K m w) → m ≤ K.ncard := by
    rintro m ⟨w, hw⟩
    have := Set.ncard_le_ncard_of_injOn (s := Set.Iic m) (t := K) w hw.mem
      (fun i hi j hj => hw.inj i hi j hj)
    rw [Set.ncard_eq_toFinset_card'] at this
    simp at this; omega
  obtain ⟨v, hv⟩ := Nat.findGreatest_spec (P := fun m => ∃ w, InPath H K m w)
    (Nat.zero_le K.ncard) ⟨_, h0⟩
  exact ⟨_, v, hv, fun m w hw => Nat.le_findGreatest (bound m ⟨w, hw⟩) ⟨w, hw⟩⟩

/-- The path cannot be made longer, so the neighbours of its last vertex are on it. -/
lemma last_neighbour (hc : Closed H K) {v : ℕ → V} (h : InPath H K k v)
    (hmax : ∀ m w, InPath H K m w → m ≤ k) {y : V} (hy : H.Adj (v k) y) : ∃ i ≤ k, v i = y := by
  by_contra! hno
  have : InPath H K (k + 1) fun i => if i ≤ k then v i else y := by
    refine ⟨fun i hi => ?_, fun i hi j hj e => ?_, fun i hi => ?_⟩
    · split_ifs with h'
      exacts [h.mem i h', hc hy (h.mem k le_rfl)]
    · split_ifs at e with h1 h2 h2
      exacts [h.inj i h1 j h2 e, (hno i h1 e).elim, (hno j h2 e.symm).elim, by omega]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · simpa [h'.le, Nat.succ_le_of_lt h'] using h.step i h'
      · simpa using hy
  have := hmax _ _ this
  omega

lemma val_succ (k : ℕ) (hk : 1 ≤ k) (i : ZMod (k + 1)) :
    (i.val < k ∧ (i + 1).val = i.val + 1) ∨ (i.val = k ∧ (i + 1).val = 0) := by
  have h1 := ZMod.val_lt i
  have h2 : (i + 1).val = (i.val + 1) % (k + 1) := by
    rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  rcases Nat.lt_or_ge i.val k with h | h
  · exact .inl ⟨h, by rw [h2, Nat.mod_eq_of_lt (by omega)]⟩
  · have : i.val = k := by omega
    exact .inr ⟨this, by rw [h2, this, Nat.mod_self]⟩

/-- A component with at most two edges at each vertex is a path or a cycle. -/
lemma path_or_cycle [Finite V] (hd : DegTwo H) (hK : K.Nonempty) (hc : Closed H K)
    (hr : ∀ x ∈ K, ∀ y ∈ K, H.Reachable x y) :
    (∃ k v, IsPathOn H K k v) ∨ ∃ n v, IsCycleOn H K n v := by
  -- Let `v 0, …, v k` be a longest path in `K`.
  obtain ⟨k, v, h, hmax⟩ := exists_longest (H := H) hK
  have last := fun y => last_neighbour (y := y) hc h hmax
  have first : ∀ y, H.Adj (v 0) y → ∃ i ≤ k, v i = y := by
    intro y hy
    obtain ⟨i, hi, e⟩ := last_neighbour (y := y) hc h.reverse hmax (by simpa using hy)
    exact ⟨k - i, by omega, e⟩
  -- A vertex between the ends has no other neighbours than the two on the path.
  have inner : ∀ i, 0 < i → i < k → ∀ y, H.Adj (v i) y → y = v (i - 1) ∨ y = v (i + 1) := by
    intro i h0 hi y hy
    have h1 := h.step (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h1
    rcases hd h1.symm (h.step i hi) hy with e | e | e
    · have := h.inj _ (by omega) _ (by omega) e; omega
    · exact .inl e.symm
    · exact .inr e.symm
  -- So no edge leaves the path, and `K` has no other vertices.
  have range : ∀ x, x ∈ K ↔ ∃ i ≤ k, v i = x := by
    refine fun x => ⟨fun hx => ?_, fun ⟨i, hi, e⟩ => e ▸ h.mem i hi⟩
    refine reachable_closed (K := {x | ∃ i ≤ k, v i = x}) ?_ ⟨0, by omega, rfl⟩
      (hr _ (h.mem 0 (by omega)) x hx)
    rintro _ y hy ⟨i, hi, rfl⟩
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact first y hy
    · rcases hi.lt_or_eq with h1 | rfl
      · rcases inner i h0 h1 y hy with rfl | rfl
        exacts [⟨i - 1, by omega, rfl⟩, ⟨i + 1, by omega, rfl⟩]
      · exact last y hy
  -- Edges between vertices that are not consecutive join `v 0` and `v k`.
  have adj1 : ∀ i j, i < j → j ≤ k → H.Adj (v i) (v j) → j = i + 1 ∨ (i = 0 ∧ j = k) := by
    intro i j hij hj ha
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rcases hj.lt_or_eq with h1 | rfl
      · rcases inner j hij h1 _ ha.symm with e | e
        · have := h.inj _ (by omega) _ (by omega) e; omega
        · have := h.inj _ (by omega) _ (by omega) e; omega
      · exact .inr ⟨rfl, rfl⟩
    · rcases inner i h0 (by omega) _ ha with e | e
      · have := h.inj _ (by omega) _ (by omega) e; omega
      · exact .inl (h.inj _ (by omega) _ (by omega) e)
  by_cases hcyc : 2 ≤ k ∧ H.Adj (v 0) (v k)
  · obtain ⟨hk, h0k⟩ := hcyc
    refine .inr ⟨k + 1, fun i => v i.val, by omega, fun i j e => ?_, fun x => ?_, fun i j => ?_⟩
    · have := ZMod.val_lt i; have := ZMod.val_lt j
      exact ZMod.val_injective _ (h.inj _ (by omega) _ (by omega) e)
    · rw [range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(i : ZMod (k + 1)), by rw [ZMod.val_natCast_of_lt (by omega)]⟩
      · rintro ⟨i, rfl⟩
        have := ZMod.val_lt i
        exact ⟨i.val, by omega, rfl⟩
    · have hi := ZMod.val_lt i; have hj := ZMod.val_lt j
      have e : ∀ a b : ZMod (k + 1), a = b ↔ a.val = b.val :=
        fun a b => ⟨congrArg _, fun h => ZMod.val_injective _ h⟩
      rw [e j, e i (j + 1)]
      constructor
      · intro ha
        rcases lt_trichotomy i.val j.val with hij | hij | hij
        · have := adj1 _ _ hij (by omega) ha
          rcases val_succ k (by omega) i with h1 | h1 <;>
          rcases val_succ k (by omega) j with h2 | h2 <;> omega
        · exact (ha.ne (by rw [hij])).elim
        · have := adj1 _ _ hij (by omega) ha.symm
          rcases val_succ k (by omega) i with h1 | h1 <;>
          rcases val_succ k (by omega) j with h2 | h2 <;> omega
      · rintro (h1 | h1)
        · rw [h1]
          rcases val_succ k (by omega) i with h2 | h2 <;> rw [h2.2]
          exacts [h.step _ h2.1, by rw [h2.1]; exact h0k.symm]
        · rw [h1]
          rcases val_succ k (by omega) j with h2 | h2 <;> rw [h2.2]
          exacts [(h.step _ h2.1).symm, by rw [h2.1]; exact h0k]
  · refine .inl ⟨k, v, h.inj, range, fun i hi j hj => ⟨fun ha => ?_, ?_⟩⟩
    · rcases lt_trichotomy i j with hij | rfl | hij
      · rcases adj1 _ _ hij hj ha with e | ⟨rfl, rfl⟩
        · exact .inl e
        · have : ¬ 2 ≤ j := fun h2 => hcyc ⟨h2, ha⟩
          omega
      · exact (ha.ne rfl).elim
      · rcases adj1 _ _ hij hi ha.symm with e | ⟨rfl, rfl⟩
        · exact .inr e
        · have : ¬ 2 ≤ i := fun h2 => hcyc ⟨h2, ha.symm⟩
          omega
    · rintro (rfl | rfl)
      exacts [h.step i (by omega), (h.step j (by omega)).symm]

/-- Two edges that follow each other do not belong to the same matching. -/
lemma alternate (hM : IsMatching G M) (hN : IsMatching G N) {a b c : V}
    (h1 : (symmDiff M N).Adj a b) (h2 : (symmDiff M N).Adj b c) (hne : a ≠ c) :
    (M.Adj a b ↔ N.Adj b c) ∧ (N.Adj a b ↔ M.Adj b c) := by
  rw [diff_adj] at h1 h2
  have h3 := fun h : M.Adj a b => fun h' : M.Adj b c => hne (hM.unique h.symm h')
  have h4 := fun h : N.Adj a b => fun h' : N.Adj b c => hne (hN.unique h.symm h')
  tauto

/-- If the edges alternate along a cycle, its length is even. -/
lemma even_cycle {v : ZMod n → V} (h : IsCycleOn (symmDiff M N) K n v)
    (ha : ∀ i, M.Adj (v i) (v (i + 1)) ↔ N.Adj (v (i + 1)) (v (i + 2))) : Even n := by
  have hs : ∀ i, M.Adj (v (i + 1)) (v (i + 1 + 1)) ↔ ¬ M.Adj (v i) (v (i + 1)) := by
    intro i
    have h1 := diff_adj.1 ((h.adj (i + 1) (i + 1 + 1)).2 (.inl rfl))
    have h2 := ha i
    rw [show i + 2 = i + 1 + 1 by ring] at h2
    tauto
  have key : ∀ m : ℕ, M.Adj (v m) (v (m + 1)) ↔ (M.Adj (v 0) (v 1) ↔ Even m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => push_cast; rw [hs, ih, Nat.even_add_one]; tauto
  have := key n
  simp only [CharP.cast_eq_zero, zero_add] at this
  tauto

/-- **Laying one matching over another**: the statement `comb.matchings.exchange`, by the proof
`comb.matchings.exchange.proof`. The component `K` is a path or an even cycle along which the
edges of `M` and `N` alternate, and `M △ C` is a matching that covers the vertices of `N` in `K` and
those of `M` outside `K`. -/
theorem exchange [Finite V] (hM : IsMatching G M) (hN : IsMatching G N)
    (K : (symmDiff M N).ConnectedComponent) :
    ((∃ k v, IsPathOn (symmDiff M N) K.supp k v ∧
        ∀ i, i + 2 ≤ k → (M.Adj (v i) (v (i + 1)) ↔ N.Adj (v (i + 1)) (v (i + 2)))) ∨
      ∃ n v, IsCycleOn (symmDiff M N) K.supp n v ∧ Even n ∧
        ∀ i, (M.Adj (v i) (v (i + 1)) ↔ N.Adj (v (i + 1)) (v (i + 2)))) ∧
    IsMatching G (symmDiff M (on (symmDiff M N) K.supp)) ∧
    (∀ x ∈ K.supp, Covers (symmDiff M (on (symmDiff M N) K.supp)) x ↔ Covers N x) ∧
    ∀ x ∉ K.supp, Covers (symmDiff M (on (symmDiff M N) K.supp)) x ↔ Covers M x := by
  have hc : Closed (symmDiff M N) K.supp := fun x y h hx =>
    (ConnectedComponent.sound h.reachable.symm).trans hx
  refine ⟨?_, ?_⟩
  · rcases path_or_cycle (degTwo hM hN) K.nonempty_supp hc
      (fun x hx y hy => ConnectedComponent.exact (hx.trans hy.symm)) with ⟨k, v, h⟩ | ⟨n, v, h⟩
    · refine .inl ⟨k, v, h, fun i hi => (alternate hM hN ((h.adj _ ?_ _ ?_).2 (.inl rfl))
        ((h.adj _ ?_ _ ?_).2 (.inl rfl)) fun e => ?_).1⟩ <;> try omega
      have := h.inj _ (by omega) _ (by omega) e; omega
    · have ha : ∀ i, (M.Adj (v i) (v (i + 1)) ↔ N.Adj (v (i + 1)) (v (i + 2))) := by
        refine fun i => (alternate hM hN ((h.adj _ _).2 (.inl rfl))
          ((h.adj _ _).2 (.inl (by ring))) fun e => ?_).1
        have h2 : ((2 : ℕ) : ZMod n) = 0 := by simpa using (h.inj e).symm
        have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)
        have := h.three; omega
      exact .inr ⟨n, v, h, even_cycle h ha, ha⟩
  -- Step 2. The edges of `M △ C` at a vertex of `K` are those of `N`, and elsewhere those of `M`.
  · exact ⟨swap_matching hM hN hc, fun x hx => (swap_covers hc).trans (by tauto),
      fun x hx => (swap_covers hc).trans (by tauto)⟩

/-! ### Consequences for later use -/

lemma covers_iff_of_isolated {x : V} (h : ∀ y, ¬ (symmDiff M N).Adj x y) :
    Covers M x ↔ Covers N x := by
  refine exists_congr fun y => ?_
  have := h y
  rw [diff_adj] at this
  tauto

lemma covers_both (hM : IsMatching G M) (hN : IsMatching G N) {a b c : V}
    (h1 : (symmDiff M N).Adj a b) (h2 : (symmDiff M N).Adj b c) (hne : a ≠ c) :
    Covers M b ∧ Covers N b := by
  have h3 := alternate hM hN h1 h2 hne
  rw [diff_adj] at h1
  rcases h1 with h1 | h1
  exacts [⟨⟨a, h1.1.symm⟩, c, h3.1.1 h1.1⟩, ⟨⟨c, h3.2.1 h1.1⟩, a, h1.1.symm⟩]

/-- A vertex with one edge in `M △ N` is covered by the matching of this edge only. -/
lemma covers_end (hM : IsMatching G M) (hN : IsMatching G N) {a b : V}
    (h : (symmDiff M N).Adj a b) (h1 : ∀ c, (symmDiff M N).Adj a c → c = b) :
    (Covers M a ↔ M.Adj a b) ∧ (Covers N a ↔ N.Adj a b) := by
  constructor
  · refine ⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨b, h⟩⟩
    by_cases hn : N.Adj a c
    · rcases diff_adj.1 h with h | h
      exacts [h.1, (h.2 (hN.unique hn h.1 ▸ hc)).elim]
    · exact h1 c (diff_adj.2 (.inl ⟨hc, hn⟩)) ▸ hc
  · refine ⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨b, h⟩⟩
    by_cases hn : M.Adj a c
    · rcases diff_adj.1 h with h | h
      exacts [(h.2 (hM.unique hn h.1 ▸ hc)).elim, h.1]
    · exact h1 c (diff_adj.2 (.inr ⟨hc, hn⟩)) ▸ hc

/-- The ends of a path of positive length, and the vertices between them. -/
lemma path_covers (hM : IsMatching G M) (hN : IsMatching G N) {v : ℕ → V}
    (h : IsPathOn (symmDiff M N) K k v) (hc : Closed (symmDiff M N) K) (hk : 1 ≤ k) :
    (Covers M (v 0) ↔ M.Adj (v 0) (v 1)) ∧ (Covers N (v 0) ↔ N.Adj (v 0) (v 1)) ∧
    (Covers M (v k) ↔ M.Adj (v (k - 1)) (v k)) ∧ (Covers N (v k) ↔ N.Adj (v (k - 1)) (v k)) ∧
    ∀ i, 0 < i → i < k → Covers M (v i) ∧ Covers N (v i) := by
  have ends : ∀ i ≤ k, ∀ j ≤ k, (symmDiff M N).Adj (v i) (v j) →
      (∀ l ≤ k, (l = i + 1 ∨ i = l + 1) → l = j) →
      ∀ c, (symmDiff M N).Adj (v i) c → c = v j := by
    intro i hi j hj _ hl c hcc
    obtain ⟨l, hl', rfl⟩ := (h.range c).1 (hc hcc ((h.range _).2 ⟨i, hi, rfl⟩))
    rw [hl l hl' ((h.adj i hi l hl').1 hcc)]
  have a0 : (symmDiff M N).Adj (v 0) (v 1) := (h.adj 0 (by omega) 1 hk).2 (.inl rfl)
  have ak : (symmDiff M N).Adj (v k) (v (k - 1)) :=
    (h.adj k le_rfl (k - 1) (by omega)).2 (.inr (by omega))
  have e0 := covers_end hM hN a0 (ends 0 (by omega) 1 hk a0 (by omega))
  have ek := covers_end hM hN ak (ends k le_rfl (k - 1) (by omega) ak (by omega))
  refine ⟨e0.1, e0.2, ek.1.trans (M.adj_comm _ _), ek.2.trans (N.adj_comm _ _), fun i h0 hi => ?_⟩
  refine covers_both hM hN ((h.adj (i - 1) (by omega) i hi.le).2 (.inl (by omega)))
    ((h.adj i hi.le (i + 1) (by omega)).2 (.inl rfl)) fun e => ?_
  have := h.inj _ (by omega) _ (by omega) e; omega

/-- On a cycle both matchings cover all vertices. -/
lemma cycle_covers (hM : IsMatching G M) (hN : IsMatching G N) {v : ZMod n → V}
    (h : IsCycleOn (symmDiff M N) K n v) {x : V} (hx : x ∈ K) : Covers M x ∧ Covers N x := by
  obtain ⟨i, rfl⟩ := (h.range x).1 hx
  refine covers_both hM hN (a := v (i - 1)) (c := v (i + 1)) ((h.adj _ _).2 (.inl (by ring)))
    ((h.adj _ _).2 (.inl rfl)) fun e => ?_
  have e := h.inj e
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -e
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  have := h.three; omega

/-- If exactly one of the matchings covers `x`, then the component of `x` in `M △ N` is a path of
positive length from `x` to a vertex `y`, and both matchings cover the other vertices of it. -/
lemma other_end [Finite V] (hM : IsMatching G M) (hN : IsMatching G N) {x : V}
    (hx : ¬ (Covers M x ↔ Covers N x)) (K : (symmDiff M N).ConnectedComponent) (hK : x ∈ K.supp) :
    ∃ y ∈ K.supp, y ≠ x ∧ ¬ (Covers M y ↔ Covers N y) ∧
      ∀ z ∈ K.supp, z ≠ x → z ≠ y → Covers M z ∧ Covers N z := by
  have hc : Closed (symmDiff M N) K.supp := fun x y h hx =>
    (ConnectedComponent.sound h.reachable.symm).trans hx
  rcases (exchange hM hN K).1 with ⟨k, v, h, -⟩ | ⟨n, v, h, -, -⟩
  · obtain ⟨i, hi, rfl⟩ := (h.range x).1 hK
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine (hx (covers_iff_of_isolated fun y hy => ?_)).elim
      obtain ⟨j, hj, rfl⟩ := (h.range y).1 (hc hy hK)
      have := (h.adj i hi j hj).1 hy
      omega
    · obtain ⟨h1, h2, h3, h4, h5⟩ := path_covers hM hN h hc hk
      have a0 := ne_of_diff ((h.adj 0 (by omega) 1 hk).2 (.inl rfl))
      have ak := ne_of_diff ((h.adj (k - 1) (by omega) k le_rfl).2 (.inl (by omega)))
      have x0 : ¬ (Covers M (v 0) ↔ Covers N (v 0)) := by rwa [h1, h2]
      have xk : ¬ (Covers M (v k) ↔ Covers N (v k)) := by rwa [h3, h4]
      have hi' : i = 0 ∨ i = k := by
        by_contra! h'
        have := h5 i (by omega) (by omega)
        exact hx ⟨fun _ => this.2, fun _ => this.1⟩
      have ne : v 0 ≠ v k := fun e => by have := h.inj _ (by omega) _ le_rfl e; omega
      have rest : ∀ z ∈ K.supp, z ≠ v 0 → z ≠ v k → Covers M z ∧ Covers N z := by
        intro z hz z0 zk
        obtain ⟨j, hj, rfl⟩ := (h.range z).1 hz
        refine h5 j (Nat.pos_of_ne_zero fun e => z0 (e ▸ rfl)) (hj.lt_of_ne fun e => zk (e ▸ rfl))
      rcases hi' with rfl | rfl
      · exact ⟨v k, (h.range _).2 ⟨k, le_rfl, rfl⟩, ne.symm, xk, rest⟩
      · exact ⟨v 0, (h.range _).2 ⟨0, by omega, rfl⟩, ne, x0, fun z hz a b => rest z hz b a⟩
  · have := cycle_covers hM hN h hK
    exact (hx ⟨fun _ => this.2, fun _ => this.1⟩).elim

end Arche.Lessons.GeneralMatchings.Exchange
