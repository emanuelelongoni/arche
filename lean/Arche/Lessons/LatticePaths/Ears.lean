import Arche.Lessons.LatticePaths.Shared
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace Arche.Lessons.LatticePaths.Ears
open Finset Shared
open scoped Classical

/-- Every triangle, with the vertices `i < j < k`, has at least one side in common with the
polygon. The set `M` contains the diagonals and the sides. -/
def Outer (m : ℕ) (M : Finset (ℕ × ℕ)) : Prop :=
  ∀ i j k, (i, j) ∈ M → (j, k) ∈ M → (i, k) ∈ M →
    (i, j) ∈ sides m ∨ (j, k) ∈ sides m ∨ (i, k) ∈ sides m

variable {p q r m : ℕ} {M A B : Finset (ℕ × ℕ)}

/-! ### Step 1: two ears -/

/-- The number of the sides of the form `(i,i+1)` of a triangle. -/
def short (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  (if t.1.2 = t.1.1+1 then 1 else 0) + (if t.2.2 = t.2.1+1 then 1 else 0)

/-- The number of the sides that a triangle has in common with the polygon. -/
def common (m : ℕ) (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  short t + if t.1.1 = 0 ∧ t.2.2 = m-1 then 1 else 0

/-- Each side of the form `(i,i+1)` belongs to one triangle. -/
lemma sum_short (n : ℕ) : ∀ p q M, q = p+n+1 → Full p q M →
    ∑ t ∈ triangles M, short t = if n = 0 then 0 else n+1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro p q M rfl h
    rcases n with _ | n
    · have := mem_fulls.mpr h
      rw [add_zero, fulls_segment, mem_singleton] at this
      rw [this, triangles_segment, sum_empty]; rfl
    · obtain ⟨r, h₁, h₂, l, l'⟩ := h.exists_apex (by omega)
      obtain ⟨a, b, e⟩ := h.split h₁ h₂ l l'
      obtain ⟨no, disj, t⟩ := triangles_glue h₁ h₂ a b
      rw [e] at t
      rw [t, sum_insert no, sum_union disj,
        ih (r-p-1) (by omega) p r _ (by omega) a,
        ih (p+(n+1)+1-r-1) (by omega) r (p+(n+1)+1) _ (by omega) b]
      simp only [short]
      split_ifs <;> omega

/-- The polygon has `m` sides, and each one belongs to one triangle. -/
lemma sum_common (hm : 3 ≤ m) (h : Full 0 (m-1) M) : ∑ t ∈ triangles M, common m t = m := by
  have one : #{t ∈ triangles M | t.1.1 = 0 ∧ t.2.2 = m-1} = 1 := by
    obtain ⟨r, h₁, h₂, l, l'⟩ := h.exists_apex (by omega)
    rw [card_eq_one]
    refine ⟨((0, r), (r, m-1)), ?_⟩
    ext ⟨⟨i, j⟩, ⟨j', k⟩⟩
    rw [mem_filter, mem_singleton, mem_triangles]
    constructor
    · rintro ⟨⟨rfl, a, b, -⟩, e, e'⟩
      dsimp only at e e'
      subst e e'
      rw [h.apex_unique ⟨a, b⟩ ⟨l, l'⟩]
    · intro e
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
      exact ⟨⟨rfl, l, l', h.base (by omega)⟩, rfl, rfl⟩
  simp only [common]
  rw [sum_add_distrib, sum_short (m-2) 0 (m-1) M (by omega) h, ← card_filter, one,
    ite_eq_right (by omega)]
  omega

/-- The ears: the triangles with two sides on the polygon. -/
def ears (m : ℕ) (M : Finset (ℕ × ℕ)) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  {t ∈ triangles M | common m t = 2}

/-- There are exactly two ears. -/
theorem two_ears (hm : 4 ≤ m) (h : Full 0 (m-1) M) (o : Outer m M) : #(ears m M) = 2 := by
  have total := sum_common (by omega) h
  have number := card_triangles (m-2) 0 (m-1) M (by omega) h
  have each (t) (ht : t ∈ triangles M) : common m t = 1 + if common m t = 2 then 1 else 0 := by
    obtain ⟨⟨i, j⟩, ⟨j', k⟩⟩ := t
    obtain ⟨rfl, a, b, c⟩ := mem_triangles.mp ht
    have := h.bound a
    have := h.bound b
    have s := o i j k a b c
    simp only [mem_sides] at s
    have lo : 1 ≤ common m ((i, j), (j, k)) := by
      simp only [common, short]
      split_ifs <;> omega
    have hi : common m ((i, j), (j, k)) ≤ 2 := by
      simp only [common, short]
      split_ifs <;> omega
    split_ifs <;> omega
  rw [sum_congr rfl each, sum_add_distrib, ← card_filter, sum_const, number, smul_eq_mul] at total
  unfold ears
  omega

/-- The third side of the ear with the middle vertex `v`. -/
def third (m v : ℕ) : ℕ × ℕ :=
  if v = 0 then (1, m-1) else if v = m-1 then (0, m-2) else (v-1, v+1)

/-- The ear with the middle vertex `v`. -/
def ear (m v : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if v = 0 then ((0, 1), (1, m-1)) else if v = m-1 then ((0, m-2), (m-2, m-1))
    else ((v-1, v), (v, v+1))

/-- An ear is determined by its middle vertex. -/
lemma card_ears (hm : 4 ≤ m) (h : Full 0 (m-1) M) :
    #{v ∈ range m | third m v ∈ M} = #(ears m M) := by
  refine card_bij (fun v _ => ear m v) ?_ ?_ ?_
  · intro v hv
    rw [mem_filter, mem_range] at hv
    obtain ⟨hv, t⟩ := hv
    rw [ears, mem_filter]
    unfold third at t
    unfold ear
    split_ifs at t ⊢ with a b
    · refine ⟨mem_triangles.mpr ⟨rfl, h.side le_rfl (by omega), t, h.base (by omega)⟩, ?_⟩
      simp only [common, short, and_self, ↓reduceIte]
      split_ifs <;> omega
    · have s := h.side (i := m-2) (by omega) (by omega)
      rw [show m-2+1 = m-1 by omega] at s
      refine ⟨mem_triangles.mpr ⟨rfl, t, s, h.base (by omega)⟩, ?_⟩
      simp only [common, short, and_self, ↓reduceIte]
      split_ifs <;> omega
    · have s := h.side (i := v-1) (by omega) (by omega)
      rw [show v-1+1 = v by omega] at s
      refine ⟨mem_triangles.mpr ⟨rfl, s, h.side (by omega) (by omega), t⟩, ?_⟩
      simp only [common, short]
      split_ifs <;> omega
  · intro v hv w hw e
    rw [mem_filter, mem_range] at hv hw
    unfold ear at e
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega
  · rintro ⟨⟨i, j⟩, ⟨j', k⟩⟩ ht
    rw [ears, mem_filter] at ht
    obtain ⟨ht, two⟩ := ht
    obtain ⟨rfl, a, b, c⟩ := mem_triangles.mp ht
    have := h.bound a
    have := h.bound b
    simp only [common, short] at two
    by_cases x : i = 0 ∧ k = m-1
    · by_cases y : j = i+1
      · refine ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
        · rw [third, ite_eq_left rfl]
          rwa [show j = 1 by omega, x.2] at b
        · rw [ear, ite_eq_left rfl]
          simp only [Prod.mk.injEq]; omega
      · have z : k = j+1 := by split_ifs at two <;> omega
        refine ⟨m-1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
        · rw [third, ite_eq_right (by omega), ite_eq_left rfl]
          rwa [show j = m-2 by omega, x.1] at a
        · rw [ear, ite_eq_right (by omega), ite_eq_left rfl]
          simp only [Prod.mk.injEq]; omega
    · have y : j = i+1 ∧ k = j+1 := by split_ifs at two <;> omega
      refine ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
      · rw [third, ite_eq_right (by omega), ite_eq_right (by omega)]
        rwa [show i = j-1 by omega, y.2] at c
      · rw [ear, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [Prod.mk.injEq, true_and, and_true]; omega

/-! ### Step 2: the marked ear can be any vertex -/

/-- The chord that a rotation by one vertex moves to the given one. -/
def pre (m : ℕ) (c : ℕ × ℕ) : ℕ × ℕ := if c.1 = 0 then (c.2-1, m-1) else (c.1-1, c.2-1)

/-- The triangulation, rotated by one vertex. -/
noncomputable def turn (m : ℕ) (M : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  {c ∈ chords 0 (m-1) | pre m c ∈ M}

lemma mem_turn {a b : ℕ} : (a, b) ∈ turn m M ↔ (a < b ∧ b ≤ m-1) ∧ pre m (a, b) ∈ M := by
  rw [turn, mem_filter, mem_chords]
  simp

lemma pre_surj {a b : ℕ} (h : a < b) (h' : b ≤ m-1) :
    ∃ c d, (c < d ∧ d ≤ m-1) ∧ pre m (c, d) = (a, b) := by
  by_cases e : b = m-1
  · refine ⟨0, a+1, by omega, ?_⟩
    rw [pre, ite_eq_left rfl, Prod.mk.injEq]; omega
  · refine ⟨a+1, b+1, by omega, ?_⟩
    rw [pre, ite_eq_right (by omega), Prod.mk.injEq]; omega

lemma pre_cross {a b a' b' : ℕ} (h : a < b ∧ b ≤ m-1) (h' : a' < b' ∧ b' ≤ m-1) :
    Cross (pre m (a, b)) (pre m (a', b')) ↔ Cross (a, b) (a', b') := by
  unfold pre Cross
  dsimp only
  split_ifs <;> dsimp only <;> omega

lemma turn_full (h : Full 0 (m-1) M) : Full 0 (m-1) (turn m M) := by
  refine ⟨filter_subset _ _, ?_, ?_⟩
  · rintro ⟨a, b⟩ hc ⟨a', b'⟩ hd
    rw [mem_turn] at hc hd
    rw [← pre_cross hc.1 hd.1]
    exact h.apart _ hc.2 _ hd.2
  · rintro ⟨a, b⟩ hc w
    rw [mem_chords] at hc
    refine mem_turn.mpr ⟨hc.2, h.maximal _ ?_ ?_⟩
    · unfold pre
      dsimp only
      split_ifs <;> exact mem_chords.mpr (by omega)
    · rintro ⟨a', b'⟩ hd
      have bd := h.bound hd
      obtain ⟨c, d, i, e⟩ := pre_surj bd.2.1 bd.2.2
      rw [← e, pre_cross hc.2 i]
      exact w _ (mem_turn.mpr ⟨i, e ▸ hd⟩)

lemma turn_inj {M' : Finset (ℕ × ℕ)} (h : Full 0 (m-1) M) (h' : Full 0 (m-1) M')
    (e : turn m M = turn m M') : M = M' := by
  have half {M M' : Finset (ℕ × ℕ)} (h : Full 0 (m-1) M) (e : turn m M = turn m M') : M ⊆ M' := by
    rintro ⟨a, b⟩ hd
    have bd := h.bound hd
    obtain ⟨c, d, i, f⟩ := pre_surj bd.2.1 bd.2.2
    have : (c, d) ∈ turn m M := mem_turn.mpr ⟨i, f ▸ hd⟩
    rw [e, mem_turn, f] at this
    exact this.2
  exact subset_antisymm (half h e) (half h' e.symm)

lemma pre_side {a b : ℕ} (h : a < b ∧ b ≤ m-1) (hm : 3 ≤ m) :
    pre m (a, b) ∈ sides m → (a, b) ∈ sides m := by
  unfold pre
  dsimp only
  split_ifs <;> rw [mem_sides, mem_sides] <;> omega

lemma turn_outer (hm : 3 ≤ m) (o : Outer m M) : Outer m (turn m M) := by
  intro i j k a b c
  rw [mem_turn] at a b c
  have s := pre_side a.1 hm
  have s' := pre_side b.1 hm
  have s'' := pre_side c.1 hm
  have a₂ := a.2
  have b₂ := b.2
  have c₂ := c.2
  by_cases z : i = 0
  · rw [pre, ite_eq_left z] at a₂ c₂ s s''
    rw [pre, ite_eq_right (by dsimp only; omega)] at b₂ s'
    rcases o _ _ _ b₂ c₂ a₂ with w | w | w
    · exact .inr (.inl (s' w))
    · exact .inr (.inr (s'' w))
    · exact .inl (s w)
  · rw [pre, ite_eq_right z] at a₂ c₂ s s''
    rw [pre, ite_eq_right (by dsimp only; omega)] at b₂ s'
    rcases o _ _ _ a₂ b₂ c₂ with w | w | w
    · exact .inl (s w)
    · exact .inr (.inl (s' w))
    · exact .inr (.inr (s'' w))

lemma pre_third (hm : 4 ≤ m) {v : ℕ} (hv : v < m) :
    pre m (third m ((v+1) % m)) = third m v ∧
      (third m ((v+1) % m)).1 < (third m ((v+1) % m)).2 ∧ (third m ((v+1) % m)).2 ≤ m-1 := by
  have z : third m 0 = (1, m-1) := ite_eq_left rfl
  have l : third m (m-1) = (0, m-2) := by rw [third, ite_eq_right (by omega), ite_eq_left rfl]
  have mid {v : ℕ} (h : v ≠ 0) (h' : v ≠ m-1) : third m v = (v-1, v+1) := by
    rw [third, ite_eq_right h, ite_eq_right h']
  rcases (show v = m-1 ∨ v+1 < m by omega) with rfl | h
  · rw [show m-1+1 = m by omega, Nat.mod_self, z, l, pre, ite_eq_right (by dsimp only; omega), Prod.mk.injEq]
    dsimp only; omega
  rw [Nat.mod_eq_of_lt h]
  by_cases a : v+1 = m-1
  · rw [a, l, mid (by omega) (by omega), pre, ite_eq_left rfl, Prod.mk.injEq]
    dsimp only; omega
  rw [mid (v := v+1) (by omega) a]
  by_cases b : v = 0
  · subst b
    rw [z, pre, ite_eq_left rfl, Prod.mk.injEq]
    dsimp only; omega
  · rw [mid b (by omega), pre, ite_eq_right (by dsimp only; omega), Prod.mk.injEq]
    dsimp only; omega

/-- The number of the triangulations in question with an ear at the vertex `v`. -/
noncomputable def marked (m v : ℕ) : ℕ := #{M ∈ fulls 0 (m-1) | Outer m M ∧ third m v ∈ M}

lemma marked_le (hm : 4 ≤ m) {v : ℕ} (hv : v < m) : marked m v ≤ marked m ((v+1) % m) := by
  obtain ⟨e, b⟩ := pre_third hm hv
  refine card_le_card_of_injOn (turn m) ?_ ?_
  · intro M hM
    simp only [coe_filter, Set.mem_ofPred_eq, mem_fulls] at hM ⊢
    exact ⟨turn_full hM.1, turn_outer (by omega) hM.2.1, mem_turn.mpr ⟨b, (congrArg (· ∈ M) e).mpr hM.2.2⟩⟩
  · intro M hM M' hM' e
    simp only [coe_filter, Set.mem_ofPred_eq, mem_fulls] at hM hM'
    exact turn_inj hM.1 hM'.1 e

/-- By symmetry the number is the same for all vertices. -/
lemma marked_eq (hm : 4 ≤ m) {v : ℕ} (hv : v < m) : marked m v = marked m (m-1) := by
  have up (d : ℕ) : ∀ v, v + d < m → marked m v ≤ marked m (v+d) := by
    induction d with
    | zero => intro v _; exact le_rfl
    | succ d ih =>
      intro v h
      have := marked_le hm (v := v+d) (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact (ih v (by omega)).trans this
  have a := up (m-1-v) v (by omega)
  rw [show v+(m-1-v) = m-1 by omega] at a
  have b := marked_le hm (v := m-1) (by omega)
  rw [show m-1+1 = m by omega, Nat.mod_self] at b
  have c := up v 0 (by omega)
  rw [zero_add] at c
  exact le_antisymm a (b.trans c)

/-! ### Step 2: the strip of triangles -/

/-- Each triangle has a side of the form `(i,i+1)`. -/
def Strip (M : Finset (ℕ × ℕ)) : Prop :=
  ∀ i j k, (i, j) ∈ M → (j, k) ∈ M → (i, k) ∈ M → j = i+1 ∨ k = j+1

/-- The next triangle has one side on the polygon, so its third vertex is the neighbour of `p` or
the neighbour of `q`. -/
lemma strip_glue (hr : p < r) (hr' : r < q) (hA : Full p r A) (hB : Full r q B) :
    Strip (glue p q A B) ↔ (r = p+1 ∨ q = r+1) ∧ Strip A ∧ Strip B := by
  obtain ⟨-, -, t⟩ := triangles_glue hr hr' hA hB
  have key (M : Finset (ℕ × ℕ)) :
      Strip M ↔ ∀ x ∈ triangles M, x.1.2 = x.1.1+1 ∨ x.2.2 = x.2.1+1 := by
    constructor
    · rintro s ⟨⟨i, j⟩, ⟨j', k⟩⟩ h
      obtain ⟨rfl, a, b, c⟩ := mem_triangles.mp h
      exact s i j k a b c
    · exact fun s i j k a b c => s ((i, j), (j, k)) (mem_triangles.mpr ⟨rfl, a, b, c⟩)
  rw [key, key, key, t]
  simp only [mem_insert, mem_union, or_imp, forall_and, forall_eq]

noncomputable def strips (p q : ℕ) : ℕ := #{M ∈ fulls p q | Strip M}

lemma strips_segment (p : ℕ) : strips p (p+1) = 1 := by
  have : Strip {(p, p+1)} := by
    intro i j k a b c
    simp only [mem_singleton, Prod.mk.injEq] at a b c
    omega
  rw [strips, fulls_segment, filter_singleton, ite_eq_left this, card_singleton]

lemma strips_cut (hpq : p+1 < q) : strips p q =
    ∑ r ∈ Ioo p q, if r = p+1 ∨ q = r+1 then strips p r * strips r q else 0 := by
  rw [strips, card_cut hpq]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_Ioo] at hr
  have e : ∀ x ∈ fulls p r ×ˢ fulls r q, Strip (glue p q x.1 x.2) ↔
      (r = p+1 ∨ q = r+1) ∧ Strip x.1 ∧ Strip x.2 := fun x hx => by
    rw [mem_product, mem_fulls, mem_fulls] at hx
    exact strip_glue hr.1 hr.2 hx.1 hx.2
  rw [filter_congr e]
  split_ifs with c
  · simp only [c, true_and]
    rw [filter_product, card_product]; rfl
  · simp [c]

/-- There are two possibilities for each triangle except the last one. -/
lemma card_strips (n : ℕ) : ∀ p, strips p (p+n+2) = 2^n := by
  induction n with
  | zero =>
    intro p
    have : Ioo p (p+0+2) = {p+1} := by ext x; rw [mem_Ioo, mem_singleton]; omega
    rw [strips_cut (by omega), this, sum_singleton, ite_eq_left (.inl rfl), strips_segment,
      show p+0+2 = p+1+1 by omega, strips_segment]; rfl
  | succ n ih =>
    intro p
    have sub : ({p+1, p+n+2} : Finset ℕ) ⊆ Ioo p (p+(n+1)+2) := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rw [mem_Ioo]; omega
    rw [strips_cut (by omega), ← sum_subset sub, sum_pair (by omega), ite_eq_left (.inl rfl),
      ite_eq_left (.inr (by omega)), strips_segment, ih,
      show p+(n+1)+2 = (p+1)+n+2 by omega, ih, show (p+1)+n+2 = (p+n+2)+1 by omega,
      strips_segment, pow_succ]
    · ring
    · intro x hx no
      rw [mem_Ioo] at hx
      rw [mem_insert, mem_singleton] at no
      exact ite_eq_right (by omega)

/-- Remove the ear at the last vertex. The remaining polygon has the vertices `0,…,m-2`. -/
lemma marked_last (hm : 4 ≤ m) : marked m (m-1) = 2^(m-4) := by
  have t : third m (m-1) = (0, m-2) := by rw [third, ite_eq_right (by omega), ite_eq_left rfl]
  have F₁ : Full (m-2) (m-1) {(m-2, m-1)} := by
    have := fulls_segment (m-2)
    rw [show m-2+1 = m-1 by omega] at this
    rw [← mem_fulls, this, mem_singleton]
  -- The condition for the whole polygon is the condition for the strip.
  have cond {A : Finset (ℕ × ℕ)} (hA : Full 0 (m-2) A) :
      Outer m (glue 0 (m-1) A {(m-2, m-1)}) ↔ Strip A := by
    have G := glue_full (by omega) (by omega) hA F₁
    constructor
    · intro o i j k a b c
      have := o i j k (mem_glue.mpr (.inr (.inl a))) (mem_glue.mpr (.inr (.inl b)))
        (mem_glue.mpr (.inr (.inl c)))
      have := hA.bound a
      have := hA.bound b
      simp only [mem_sides] at *
      omega
    · intro s i j k a b c
      have ba := G.bound a
      have bb := G.bound b
      simp only [mem_sides]
      by_cases w : k ≤ m-2
      · have inA {x y : ℕ} (h : (x, y) ∈ glue 0 (m-1) A {(m-2, m-1)}) (hy : y ≤ m-2) :
            (x, y) ∈ A := by
          rcases mem_glue.mp h with h | h | h
          · rw [Prod.mk.injEq] at h; omega
          · exact h
          · rw [mem_singleton, Prod.mk.injEq] at h; omega
        have := s i j k (inA a (by omega)) (inA b w) (inA c w)
        omega
      · rcases mem_glue.mp b with h | h | h
        · rw [Prod.mk.injEq] at h; omega
        · have := hA.bound h; omega
        · rw [mem_singleton, Prod.mk.injEq] at h; omega
  have count : marked m (m-1) = strips 0 (m-2) := by
    symm
    refine card_bij (fun A _ => glue 0 (m-1) A {(m-2, m-1)}) ?_ ?_ ?_
    · intro A hA
      rw [mem_filter, mem_fulls] at hA
      rw [mem_filter, mem_fulls, t]
      exact ⟨glue_full (by omega) (by omega) hA.1 F₁, (cond hA.1).mpr hA.2,
        mem_glue.mpr (.inr (.inl (hA.1.base (by omega))))⟩
    · intro A hA A' hA' e
      rw [mem_filter, mem_fulls] at hA hA'
      rw [← (part_glue (by omega) (by omega) hA.1 F₁).1, e,
        (part_glue (by omega) (by omega) hA'.1 F₁).1]
    · intro M hM
      rw [mem_filter, mem_fulls, t] at hM
      have s := hM.1.side (i := m-2) (by omega) (by omega)
      rw [show m-2+1 = m-1 by omega] at s
      obtain ⟨a, b, e⟩ := hM.1.split (by omega) (by omega) hM.2.2 s
      have b' : part (m-2) (m-1) M = {(m-2, m-1)} := by
        have := mem_fulls.mpr b
        have seg := fulls_segment (m-2)
        rw [show m-2+1 = m-1 by omega] at seg
        rwa [seg, mem_singleton] at this
      rw [b'] at e
      refine ⟨_, mem_filter.mpr ⟨mem_fulls.mpr a, (cond a).mp ?_⟩, e⟩
      rw [e]; exact hM.2.1
  have := card_strips (m-4) 0
  rw [count, ← this]
  congr 1
  omega

/-- The number of the triangulations with one of the ears marked is `m·2^(m-4)`, and each
triangulation is counted twice. -/
theorem twice (hm : 4 ≤ m) : 2 * #{M ∈ fulls 0 (m-1) | Outer m M} = m * 2^(m-4) := by
  have E := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := ({M ∈ fulls 0 (m-1) | Outer m M} : Finset _)) (t := range m) (fun M v => third m v ∈ M)
  simp only [bipartiteAbove, bipartiteBelow, filter_filter] at E
  have row : ∀ M ∈ ({M ∈ fulls 0 (m-1) | Outer m M} : Finset _),
      #{v ∈ range m | third m v ∈ M} = 2 := fun M hM => by
    rw [mem_filter, mem_fulls] at hM
    rw [card_ears hm hM.1, two_ears hm hM.1 hM.2]
  have column : ∀ v ∈ range m,
      #{M ∈ fulls 0 (m-1) | Outer m M ∧ third m v ∈ M} = 2^(m-4) := fun v hv => by
    rw [← marked_last hm, ← marked_eq hm (mem_range.mp hv)]; rfl
  rw [sum_congr rfl row, sum_congr rfl column, sum_const, sum_const, card_range, smul_eq_mul,
    smul_eq_mul] at E
  omega

/-- x.comb.paths.ears.solution. Let `m ≥ 4`. The number of the triangulations of the polygon with
`m` vertices in which each triangle has a side in common with the polygon is `m·2^(m-5)`. For
`m = 4` this is `2`, and for `m = 5` it is `5`. -/
theorem ears_count :
    (∀ m : ℕ, 4 ≤ m →
      (#{T ∈ triangulations m | Outer m (T ∪ sides m)} : ℚ) = m * (2:ℚ)^((m:ℤ)-5)) ∧
    #{T ∈ triangulations 4 | Outer 4 (T ∪ sides 4)} = 2 ∧
    #{T ∈ triangulations 5 | Outer 5 (T ∪ sides 5)} = 5 := by
  have double (m : ℕ) (hm : 4 ≤ m) :
      2 * #{T ∈ triangulations m | Outer m (T ∪ sides m)} = m * 2^(m-4) := by
    rw [with_sides m (Outer m), twice hm]
  refine ⟨fun m hm => ?_, by have := double 4 le_rfl; omega, by have := double 5 (by omega); omega⟩
  have h : (2:ℚ) * #{T ∈ triangulations m | Outer m (T ∪ sides m)} = m * 2^(m-4) := by
    exact_mod_cast double m hm
  have e : (2:ℚ)^(m-4) = 2 * (2:ℚ)^((m:ℤ)-5) := by
    rw [← zpow_natCast, Nat.cast_sub hm, show ((m:ℤ)-(4:ℕ)) = 1 + (m-5) by push_cast; ring,
      zpow_add₀ two_ne_zero, zpow_one]
  rw [e] at h
  linarith

end Arche.Lessons.LatticePaths.Ears
