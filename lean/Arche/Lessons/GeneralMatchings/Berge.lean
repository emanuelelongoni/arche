import Arche.Lessons.GeneralMatchings.Exchange

/-! Berge's theorem: a matching is as large as possible exactly if it has no augmenting path. -/

namespace Arche.Lessons.GeneralMatchings.Berge
open SimpleGraph Shared Exchange

variable {V : Type*} {G M N : SimpleGraph V} {k : ℕ} {v : ℕ → V}

/-- The path `v 0, …, v k` with `k ≥ 1` in `G` begins and ends in vertices that `M` misses, and of
its edges exactly `v 1 v 2`, `v 3 v 4`, … belong to `M`. -/
structure IsAugmenting (G M : SimpleGraph V) (k : ℕ) (v : ℕ → V) : Prop where
  pos : 1 ≤ k
  inj : ∀ i ≤ k, ∀ j ≤ k, v i = v j → i = j
  step : ∀ i < k, G.Adj (v i) (v (i + 1))
  first : ¬ Covers M (v 0)
  last : ¬ Covers M (v k)
  second : ∀ i < k, (M.Adj (v i) (v (i + 1)) ↔ Odd i)

/-! ### Step 1 -/

/-- The set `C` of the edges of the path. -/
def pathEdges (k : ℕ) (v : ℕ → V) (hinj : ∀ i ≤ k, ∀ j ≤ k, v i = v j → i = j) :
    SimpleGraph V where
  Adj x y := ∃ i < k, (x = v i ∧ y = v (i + 1)) ∨ (x = v (i + 1) ∧ y = v i)
  symm := ⟨fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
    · have := hinj _ (by omega) _ (by omega) (h1.symm.trans h2); omega⟩

variable (h : IsAugmenting G M k v)
include h

/-- The last edge is not in `M`, so `k` is odd. -/
lemma odd_length : Odd k := by
  have h1 := h.second (k - 1) (by have := h.pos; omega)
  rw [show k - 1 + 1 = k by have := h.pos; omega] at h1
  have h2 : ¬ Odd (k - 1) := fun ho => h.last ⟨_, (h1.2 ho).symm⟩
  have := h.pos
  rw [Nat.not_odd_iff] at h2
  rw [Nat.odd_iff]; omega

lemma path_adj {i : ℕ} (hi : i ≤ k) (y : V) : (pathEdges k v h.inj).Adj (v i) y ↔
    (i < k ∧ y = v (i + 1)) ∨ (0 < i ∧ y = v (i - 1)) := by
  constructor
  · rintro ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · obtain rfl := h.inj _ hi _ (by omega) h1
      exact .inl ⟨hj, h2⟩
    · obtain rfl := h.inj _ hi _ (by omega) h1
      exact .inr ⟨by omega, by simpa using h2⟩
  · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · exact ⟨i, h1, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨i - 1, by omega, .inr ⟨by rw [Nat.sub_add_cancel h1], rfl⟩⟩

/-- The vertices between the ends have their partners in `M` on the path. -/
lemma partner_adj (hM : IsMatching G M) {i : ℕ} (hi : i ≤ k) (y : V) : M.Adj (v i) y ↔
    (Odd i ∧ i < k ∧ y = v (i + 1)) ∨ (¬ Odd i ∧ 0 < i ∧ y = v (i - 1)) := by
  constructor
  · intro ha
    by_cases ho : Odd i
    · have hk : i < k := hi.lt_of_ne fun e => h.last ⟨y, e ▸ ha⟩
      exact .inl ⟨ho, hk, hM.unique ha ((h.second i hk).2 ho)⟩
    · have h0 : 0 < i := Nat.pos_of_ne_zero fun e => h.first ⟨y, e ▸ ha⟩
      have h1 := h.second (i - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at h1
      exact .inr ⟨ho, h0, hM.unique ha (h1.2 (by rw [Nat.odd_iff] at ho ⊢; omega)).symm⟩
  · rintro (⟨ho, hk, rfl⟩ | ⟨ho, h0, rfl⟩)
    · exact (h.second i hk).2 ho
    · have h1 := h.second (i - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at h1
      exact (h1.2 (by rw [Nat.odd_iff] at ho ⊢; omega)).symm

/-- In `M △ C` each vertex of the path is an end of exactly one edge. -/
lemma enlarged_adj (hM : IsMatching G M) {i : ℕ} (hi : i ≤ k) (y : V) :
    (symmDiff M (pathEdges k v h.inj)).Adj (v i) y ↔ y = v (if Odd i then i - 1 else i + 1) := by
  have hk := Nat.odd_iff.1 (odd_length h)
  rw [diff_adj, path_adj h hi, partner_adj h hM hi]
  have hne : i < k → 0 < i → v (i - 1) ≠ v (i + 1) := fun h1 h2 e => by
    have := h.inj _ (by omega) _ (by omega) e; omega
  split_ifs with ho
  · have h0 : 0 < i := by rw [Nat.odd_iff] at ho; omega
    constructor
    · rintro (h1 | h1) <;> tauto
    · rintro rfl
      exact .inr ⟨.inr ⟨h0, rfl⟩, by
        rintro (h1 | h1)
        exacts [hne h1.2.1 h0 h1.2.2, h1.1 ho]⟩
  · have h1 : i < k := by rw [Nat.odd_iff] at ho; omega
    constructor
    · rintro (h1 | h1) <;> tauto
    · rintro rfl
      exact .inr ⟨.inl ⟨h1, rfl⟩, by
        rintro (h2 | h2)
        exacts [ho h2.1, hne h1 h2.2.1 h2.2.2.symm]⟩

omit h in
/-- The other vertices keep their edges. -/
lemma enlarged_off (hinj : ∀ i ≤ k, ∀ j ≤ k, v i = v j → i = j) {x : V} (hx : ∀ i ≤ k, v i ≠ x)
    (y : V) : (symmDiff M (pathEdges k v hinj)).Adj x y ↔ M.Adj x y := by
  have : ¬ (pathEdges k v hinj).Adj x y := by
    rintro ⟨i, hi, ⟨h1, -⟩ | ⟨h1, -⟩⟩
    exacts [hx _ (by omega) h1.symm, hx _ (by omega) h1.symm]
  rw [diff_adj]; tauto

/-- If there is an augmenting path, then `M △ C` is a matching with one edge more. -/
theorem enlarge [Finite V] (hM : IsMatching G M) :
    IsMatching G (symmDiff M (pathEdges k v h.inj)) ∧
      size (symmDiff M (pathEdges k v h.inj)) = size M + 1 := by
  have hm : IsMatching G (symmDiff M (pathEdges k v h.inj)) := by
    refine ⟨fun x y hxy => ?_, fun x y z hy hz => ?_⟩
    · rcases diff_adj.1 hxy with h1 | ⟨⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, -⟩
      exacts [hM.le h1.1, h.step i hi, (h.step i hi).symm]
    · by_cases hx : ∃ i ≤ k, v i = x
      · obtain ⟨i, hi, rfl⟩ := hx
        rw [enlarged_adj h hM hi] at hy hz
        exact hy.trans hz.symm
      · push Not at hx
        rw [enlarged_off h.inj hx] at hy hz
        exact hM.unique hy hz
  refine ⟨hm, ?_⟩
  have h1 := two_size hm
  have h2 := two_size hM
  have hk := h.pos
  have hne : v 0 ≠ v k := fun e => by have := h.inj _ (by omega) _ le_rfl e; omega
  have e : {x | Covers (symmDiff M (pathEdges k v h.inj)) x} = {x | Covers M x} ∪ {v 0, v k} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hx : ∃ i ≤ k, v i = x
    · obtain ⟨i, hi, rfl⟩ := hx
      refine iff_of_true ⟨_, (enlarged_adj h hM hi _).2 rfl⟩ ?_
      by_cases h0 : i = 0
      · exact .inr (.inl (h0 ▸ rfl))
      by_cases h1 : i = k
      · exact .inr (.inr (h1 ▸ rfl))
      refine .inl ?_
      by_cases ho : Odd i
      · exact ⟨_, (partner_adj h hM hi _).2 (.inl ⟨ho, by omega, rfl⟩)⟩
      · exact ⟨_, (partner_adj h hM hi _).2 (.inr ⟨ho, by omega, rfl⟩)⟩
    · push Not at hx
      have h0 : x ≠ v 0 := (hx 0 (by omega)).symm
      have h1 : x ≠ v k := (hx k le_rfl).symm
      simp only [h0, h1, or_false]
      exact exists_congr (enlarged_off h.inj hx)
  rw [e, Set.ncard_union_eq, h2, Set.ncard_pair hne] at h1
  · omega
  · rw [Set.disjoint_right]
    rintro x (rfl | rfl)
    exacts [h.first, h.last]

omit h
/-! ### Step 2 -/

/-- A set of vertices is counted by the components. -/
lemma sum_components [Finite V] (H : SimpleGraph V) [Fintype H.ConnectedComponent] (X : Set V) :
    ∑ K : H.ConnectedComponent, {x ∈ K.supp | x ∈ X}.ncard = X.ncard := by
  classical
  have := Fintype.ofFinite V
  rw [Set.ncard_eq_toFinset_card' X, Finset.card_eq_sum_card_fiberwise
    (f := H.connectedComponentMk) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Set.ncard_eq_toFinset_card']
  congr 1; ext x
  simp [ConnectedComponent.mem_supp_iff, and_comm]

/-- A larger matching gives an augmenting path. -/
theorem find [Finite V] (hM : IsMatching G M) (hN : IsMatching G N) (hlt : size M < size N) :
    ∃ k v, IsAugmenting G M k v := by
  classical
  have := Fintype.ofFinite (symmDiff M N).ConnectedComponent
  -- Some component has more ends of edges of `N` than of `M`.
  obtain ⟨K, hK⟩ : ∃ K : (symmDiff M N).ConnectedComponent,
      {x ∈ K.supp | Covers M x}.ncard < {x ∈ K.supp | Covers N x}.ncard := by
    by_contra! hno
    have h1 := Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) => hno K
    have h2 := sum_components (symmDiff M N) {x | Covers M x}
    have h3 := sum_components (symmDiff M N) {x | Covers N x}
    simp only [Set.mem_ofPred_eq] at h2 h3
    rw [h2, h3, two_size hM, two_size hN] at h1
    omega
  have hc : Closed (symmDiff M N) K.supp := fun x y h hx =>
    (ConnectedComponent.sound h.reachable.symm).trans hx
  rcases (exchange hM hN K).1 with ⟨k, v, h, ha⟩ | ⟨n, v, h, -, -⟩
  swap
  · -- In a cycle the numbers are equal.
    refine (hK.ne (congrArg _ (Set.ext fun x => and_congr_right fun hx => ?_))).elim
    have := cycle_covers hM hN h hx
    exact ⟨fun _ => this.2, fun _ => this.1⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine (hK.ne (congrArg _ (Set.ext fun x => and_congr_right fun hx => ?_))).elim
    refine covers_iff_of_isolated fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := (h.range x).1 hx
    obtain ⟨j, hj, rfl⟩ := (h.range y).1 (hc hy hx)
    have := (h.adj i hi j hj).1 hy
    omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := path_covers hM hN h hc hk
  have edge := fun i (hi : i < k) => (h.adj i hi.le (i + 1) hi).2 (.inl rfl)
  have m0 : v 0 ∈ K.supp := (h.range _).2 ⟨0, by omega, rfl⟩
  have mk : v k ∈ K.supp := (h.range _).2 ⟨k, le_rfl, rfl⟩
  -- If the path has an end `a` that `N` does not cover, then `N` has no advantage in it.
  have count : ∀ a ∈ K.supp, ∀ b ∈ K.supp, ¬ Covers N a → (∀ x ∈ K.supp, x ≠ b → Covers M x) →
      False := by
    intro a ha b hb hNa hMb
    have e1 : {x ∈ K.supp | Covers N x} ⊆ K.supp \ {a} :=
      fun x hx => ⟨hx.1, fun e => hNa (Set.mem_singleton_iff.1 e ▸ hx.2)⟩
    have e2 : K.supp \ {b} ⊆ {x ∈ K.supp | Covers M x} := fun x hx => ⟨hx.1, hMb x hx.1 hx.2⟩
    have e1 := Set.ncard_le_ncard e1
    have e2 := Set.ncard_le_ncard e2
    rw [Set.ncard_sdiff_singleton_of_mem ha] at e1
    rw [Set.ncard_sdiff_singleton_of_mem hb] at e2
    omega
  -- So `M` misses both ends.
  have f0 : ¬ Covers M (v 0) := by
    intro hc0
    have a0 := ne_of_diff (edge 0 hk)
    refine count _ m0 _ mk (fun hn => a0 ⟨fun _ => h2.1 hn, fun _ => h1.1 hc0⟩) fun x hx hne => ?_
    obtain ⟨i, hi, rfl⟩ := (h.range x).1 hx
    rcases Nat.eq_zero_or_pos i with rfl | h0
    exacts [hc0, (h5 i h0 (hi.lt_of_ne fun e => hne (e ▸ rfl))).1]
  have fk : ¬ Covers M (v k) := by
    intro hck
    have ak := edge (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at ak
    refine count _ mk _ m0 (fun hn => ne_of_diff ak ⟨fun _ => h4.1 hn, fun _ => h3.1 hck⟩)
      fun x hx hne => ?_
    obtain ⟨i, hi, rfl⟩ := (h.range x).1 hx
    rcases hi.lt_or_eq with h0 | rfl
    exacts [(h5 i (Nat.pos_of_ne_zero fun e => hne (e ▸ rfl)) h0).1, hck]
  -- The path begins with an edge of `N`, and the edges alternate.
  refine ⟨k, v, hk, h.inj, fun i hi => ?_, f0, fk, fun i => ?_⟩
  · rcases diff_adj.1 (edge i hi) with e | e
    exacts [hM.le e.1, hN.le e.1]
  · induction i with
    | zero => exact fun _ => iff_of_false (fun e => f0 ⟨_, e⟩) (by simp)
    | succ i ih =>
      intro hi
      have e1 := ne_of_diff (edge (i + 1) hi)
      have e2 := ha i hi
      have e3 := ih (by omega)
      rw [Nat.odd_add_one, ← e3, e2]
      tauto

/-- **Berge's theorem**, `comb.matchings.berge`, by the proof `comb.matchings.berge.proof`. -/
theorem berge [Finite V] (hM : IsMatching G M) :
    IsMaximum G M ↔ ¬ ∃ k v, IsAugmenting G M k v := by
  constructor
  · rintro hmax ⟨k, v, h⟩
    obtain ⟨h1, h2⟩ := enlarge h hM
    have := hmax.2 _ h1
    omega
  · intro hno
    refine ⟨hM, fun N hN => not_lt.1 fun hlt => hno (find hM hN hlt)⟩

end Arche.Lessons.GeneralMatchings.Berge
