import Arche.Lessons.Tilings.Heights

/-!
# A ring of eight squares

The `3 × 3` board without its middle square is connected and has exactly two tilings,
but no flip is possible in either.
-/

namespace Arche.Lessons.Tilings.FalseFlips

open Shared Relation

/-- `R` is connected: any two cells are joined by a chain of neighbouring cells of `R`. -/
def Connected (R : Finset Cell) : Prop :=
  ∀ c ∈ R, ∀ d ∈ R, ReflTransGen (fun a b => Adj a b ∧ a ∈ R ∧ b ∈ R) c d

/-- The `3 × 3` board. -/
def board : Finset Cell := Finset.Icc 0 2 ×ˢ Finset.Icc 0 2

/-- The ring: the board without its middle square. -/
def ring : Finset Cell := board.erase (1, 1)

/-- The eight cells of the ring, in the order in which one goes around. -/
def r : Fin 8 → Cell := ![(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (1, 2), (0, 2), (0, 1)]

theorem r_mem : ∀ i, r i ∈ ring := by decide
theorem r_surj : ∀ c ∈ ring, ∃ i, r i = c := by decide

/-- Each cell of the ring has exactly two neighbours in it, the one before and the one after. -/
theorem neighbours : ∀ i j, Adj (r i) (r j) ↔ (j = i + 1 ∨ j = i - 1) := by decide

/-- The first tiling. -/
def T₁ : Finset (Finset Cell) := {{r 0, r 1}, {r 2, r 3}, {r 4, r 5}, {r 6, r 7}}

/-- The second tiling. -/
def T₂ : Finset (Finset Cell) := {{r 1, r 2}, {r 3, r 4}, {r 5, r 6}, {r 7, r 0}}

theorem ring_connected : Connected ring := by
  -- one can go around from each cell to `r 0`, and back
  have fwd : ∀ n : ℕ, ∀ i : Fin 8, ReflTransGen
      (fun a b => Adj a b ∧ a ∈ ring ∧ b ∈ ring) (r i) (r (i + Fin.ofNat 8 n)) := by
    intro n
    induction n with
    | zero => intro i; rw [show i + Fin.ofNat 8 0 = i by simp]
    | succ n ih =>
      intro i
      refine (ih i).tail ⟨(neighbours _ _).2 (Or.inl ?_), r_mem _, r_mem _⟩
      ext; simp [Fin.val_add]; omega
  intro c hc d hd
  obtain ⟨i, rfl⟩ := r_surj c hc
  obtain ⟨j, rfl⟩ := r_surj d hd
  have := fwd (j - i).val i
  rwa [show i + Fin.ofNat 8 (j - i).val = j from (by decide : ∀ i j : Fin 8, i + Fin.ofNat 8 (j - i).val = j) i j] at this

theorem isTiling_of_card {R : Finset Cell} {T : Finset (Finset Cell)}
    (h1 : ∀ d ∈ T, IsDomino d) (h2 : ∀ d ∈ T, d ⊆ R)
    (h3 : ∀ c ∈ R, (T.filter (c ∈ ·)).card = 1) : IsTiling R T := by
  refine ⟨h1, h2, fun c hc => ?_⟩
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 (h3 c hc)
  have key : ∀ e, e ∈ T ∧ c ∈ e ↔ e = d := fun e => by
    rw [← Finset.mem_singleton (a := d), ← hd, Finset.mem_filter]
  exact ⟨d, (key d).2 rfl, fun e he => (key e).1 he⟩

theorem isTiling_T₁ : IsTiling ring T₁ := by
  refine isTiling_of_card ?_ (by decide) (by decide)
  simp only [T₁, Finset.mem_insert, Finset.mem_singleton]
  rintro d (rfl | rfl | rfl | rfl) <;> exact ⟨_, _, (neighbours _ _).2 (by decide), rfl⟩

theorem isTiling_T₂ : IsTiling ring T₂ := by
  refine isTiling_of_card ?_ (by decide) (by decide)
  simp only [T₂, Finset.mem_insert, Finset.mem_singleton]
  rintro d (rfl | rfl | rfl | rfl) <;> exact ⟨_, _, (neighbours _ _).2 (by decide), rfl⟩

/-- The partner of a cell is the one before or the one after. -/
theorem partner_cases {T : Finset (Finset Cell)} (h : IsTiling ring T) (i : Fin 8) :
    ({r i, r (i + 1)} : Finset Cell) ∈ T ∨ ({r (i - 1), r i} : Finset Cell) ∈ T := by
  obtain ⟨d, hd⟩ := h.partner (r_mem i)
  obtain ⟨j, rfl⟩ := r_surj d (h.right_mem hd)
  rcases (neighbours i j).1 (h.adj hd) with rfl | rfl
  · exact Or.inl hd
  · exact Or.inr (by rwa [Finset.pair_comm])

/-- If a cell is paired with the next one, the same holds two places further. -/
theorem propagate {T : Finset (Finset Cell)} (h : IsTiling ring T) (i : Fin 8)
    (hi : ({r i, r (i + 1)} : Finset Cell) ∈ T) :
    ({r (i + 2), r (i + 2 + 1)} : Finset Cell) ∈ T := by
  refine (partner_cases h (i + 2)).resolve_right fun h' => ?_
  rw [show i + 2 - 1 = i + 1 from (by decide : ∀ i : Fin 8, i + 2 - 1 = i + 1) i] at h'
  have := h.partner_unique (by rwa [Finset.pair_comm]) h'
  exact (by decide : ∀ i : Fin 8, r i ≠ r (i + 2)) i this

/-- The partner of one square determines the tiling. -/
theorem two_tilings {T : Finset (Finset Cell)} (h : IsTiling ring T) : T = T₁ ∨ T = T₂ := by
  rcases partner_cases h 0 with h0 | h7
  · left
    have h2 := propagate h 0 h0
    have h4 := propagate h 2 h2
    have h6 := propagate h 4 h4
    refine (isTiling_T₁.eq_of_subset h ?_).symm
    simp only [T₁, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h0, h2, h4, h6⟩
  · right
    have h1 := propagate h 7 h7
    have h3 := propagate h 1 h1
    have h5 := propagate h 3 h3
    refine (isTiling_T₂.eq_of_subset h ?_).symm
    simp only [T₂, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h1, h3, h5, h7⟩

/-- Each `2 × 2` block of the board contains the middle square, so none lies in the ring. -/
theorem no_block : ∀ a ∈ ring, (a.1 + 1, a.2) ∈ ring → (a.1, a.2 + 1) ∈ ring →
    (a.1 + 1, a.2 + 1) ∉ ring := by decide

theorem no_flip {T T' : Finset (Finset Cell)} (h : IsTiling ring T) : ¬ Flip T T' := by
  rintro ⟨a, ⟨hs, -⟩ | ⟨hs, -⟩⟩
  · have h1 := hs (show {a, (a.1 + 1, a.2)} ∈ lying a by simp [lying])
    have h2 := hs (show {(a.1, a.2 + 1), (a.1 + 1, a.2 + 1)} ∈ lying a by simp [lying])
    exact no_block a (h.left_mem h1) (h.right_mem h1) (h.left_mem h2) (h.right_mem h2)
  · have h1 := hs (show {a, (a.1, a.2 + 1)} ∈ upright a by simp [upright])
    have h2 := hs (show {(a.1 + 1, a.2), (a.1 + 1, a.2 + 1)} ∈ upright a by simp [upright])
    exact no_block a (h.left_mem h1) (h.left_mem h2) (h.right_mem h1) (h.right_mem h2)

theorem T₁_ne_T₂ : T₁ ≠ T₂ := by decide

/-- `comb.tilings.false-flips.witness`: the ring is connected, it has exactly two tilings,
no flip is possible in a tiling of it, and the two tilings are not connected by flips. -/
theorem witness :
    Connected ring ∧ {T | IsTiling ring T} = {T₁, T₂} ∧ {T | IsTiling ring T}.ncard = 2 ∧
      (∀ T T', IsTiling ring T → ¬ Flip T T') ∧ ¬ ReflTransGen Flip T₁ T₂ := by
  have hset : {T | IsTiling ring T} = {T₁, T₂} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨two_tilings, by rintro (rfl | rfl); exacts [isTiling_T₁, isTiling_T₂]⟩
  refine ⟨ring_connected, hset, ?_, fun T T' h => no_flip h, fun h => ?_⟩
  · rw [hset, Set.ncard_pair T₁_ne_T₂]
  · rcases ReflTransGen.cases_head h with h | ⟨T, hT, -⟩
    · exact T₁_ne_T₂ h
    · exact no_flip isTiling_T₁ hT

/-- `comb.tilings.false-flips` is false: flips do not connect all tilings of every connected
region. -/
theorem refuted : ¬ ∀ R : Finset Cell, Connected R → ∀ T T', IsTiling R T → IsTiling R T' →
    ReflTransGen Flip T T' :=
  fun h => witness.2.2.2.2 (h ring ring_connected T₁ T₂ isTiling_T₁ isTiling_T₂)

/-- The growth of the height once around the hole is `4` for each tiling of the ring, since no
side of the middle square is covered. -/
theorem growth {T : Finset (Finset Cell)} (h : IsTiling ring T) :
    Heights.total (Heights.slope T) (1, 1) [.E, .N, .W, .S] = 4 := by
  have hn : ∀ c : Cell, ({(1, 1), c} : Finset Cell) ∉ T := fun c hc =>
    absurd (h.left_mem hc) (by decide)
  simp [Heights.total, Heights.slope, Heights.step, Heights.left, Heights.right, Heights.Covered,
    Black, hn]

end Arche.Lessons.Tilings.FalseFlips
