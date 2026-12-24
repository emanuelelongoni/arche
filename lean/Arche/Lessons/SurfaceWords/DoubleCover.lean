import Arche.Lessons.SurfaceWords.CoveringSpace

/-! top.surfaces.coverings.proof, Step 3: the covering with two sheets that belongs to the orientations.

The orientations of the triangles around a vertex can be transported and return unchanged, because the
triangles form a cycle (`exists_around`). So there are two of them for each vertex, and these are the points
over the vertex. Along an edge an orientation at the one end goes to the one at the other end that agrees
with it on the triangles at the edge (`flips`). `double_connected`: if the complex is not orientable, the
result is connected. `double_orientable`: it is always orientable. -/

open Set Topology
open Arche.Lessons.SurfaceWords.Complexes Arche.Lessons.SurfaceWords.Plans
open Arche.Lessons.SurfaceWords.Realisation Arche.Lessons.SurfaceWords.CoveringComplex
open Arche.Lessons.SurfaceWords.CoveringSpace
namespace Arche.Lessons.SurfaceWords.DoubleCover
noncomputable section
attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} [DecidableEq V] {K : Finset (Finset V)}

/-- `r a b` is true if `v → a → b` is the direction of the triangle `vab` in one orientation around `v`. -/
def Around (K : Finset (Finset V)) (v : V) (r : V → V → Bool) : Prop :=
  (∀ a b, Tri K v a b → r b a = !r a b) ∧
    ∀ a x y, x ≠ y → Tri K v a x → Tri K v a y → r a x = !r a y

lemma exists_around (s : IsSurface K) (v : V) : ∃ r, Around K v r := by
  obtain ⟨k, c, inj, nb, tri⟩ := s.link v
  have two : (1 : Fin (k + 3)) + 1 ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (by norm_num)
  have val (i j) : decide (∃ l, c i = c l ∧ c j = c (l + 1)) = decide (j = i + 1) := by
    refine decide_eq_decide.mpr ⟨?_, fun h => ⟨i, rfl, by rw [h]⟩⟩
    rintro ⟨l, h, h'⟩
    rw [inj h, inj h']
  have adj {i j} (t : Tri K v (c i) (c j)) : i = j + 1 ∨ j = i + 1 := by
    have h := (tri i j fun e => t.2.2.1 (congrArg c e)).mp t.2.2.2
    rw [SimpleGraph.cycleGraph_adj] at h
    exact h.imp (fun h => by rw [← h, add_sub_cancel]) (fun h => by rw [← h, add_sub_cancel])
  have names {a b} (t : Tri K v a b) : ∃ i j, c i = a ∧ c j = b := by
    obtain ⟨i, hi⟩ := (nb a).mpr (t.adj s)
    obtain ⟨j, hj⟩ := (nb b).mpr (t.flip.adj s)
    exact ⟨i, j, hi, hj⟩
  refine ⟨fun a b => decide (∃ l, a = c l ∧ b = c (l + 1)), fun a b t => ?_, fun a x y xy t t' => ?_⟩
  · obtain ⟨i, j, rfl, rfl⟩ := names t
    dsimp only
    rw [val, val]
    rcases adj t with h | h
    · have : ¬ j = i + 1 := fun h' => two (by
        rw [h] at h'
        have : j + 0 = j + (1 + 1) := by rw [add_zero, ← add_assoc]; exact h'
        exact (add_left_cancel this).symm)
      rw [decide_eq_true h, decide_eq_false this]; rfl
    · have : ¬ i = j + 1 := fun h' => two (by
        rw [h] at h'
        have : i + 0 = i + (1 + 1) := by rw [add_zero, ← add_assoc]; exact h'
        exact (add_left_cancel this).symm)
      rw [decide_eq_true h, decide_eq_false this]; rfl
  · obtain ⟨i, j, rfl, rfl⟩ := names t
    obtain ⟨i', j', h, rfl⟩ := names t'
    obtain rfl := inj h
    dsimp only
    rw [val, val]
    have ne : j ≠ j' := fun e => xy (congrArg c e)
    rcases adj t with h | h <;> rcases adj t' with h' | h'
    · exact absurd (add_right_cancel (h.symm.trans h')) ne
    · have : j ≠ i' + 1 := fun e => ne (e.trans h'.symm)
      rw [decide_eq_true h', decide_eq_false this]; rfl
    · have : j' ≠ i' + 1 := fun e => ne (h.trans e.symm)
      rw [decide_eq_true h, decide_eq_false this]; rfl
    · exact absurd (h.trans h'.symm) ne

/-- An orientation around `v`. -/
def rot (s : IsSurface K) (v : V) : V → V → Bool := (exists_around s v).choose
lemma rot_spec (s : IsSurface K) (v : V) : Around K v (rot s v) := (exists_around s v).choose_spec

/-- The orientations around `v` and `w` agree on the triangles at the edge `vw`. -/
def agree (s : IsSurface K) (v w : V) : Bool := decide (∃ x, Tri K v w x ∧ rot s v w x = rot s w x v)

variable (s : IsSurface K)

/-- It is sufficient to look at one of the two triangles. -/
lemma agree_eq {v w x : V} (t : Tri K v w x) : agree s v w = (rot s v w x == rot s w x v) := by
  have one {y : V} (t' : Tri K v w y) : (rot s v w x == rot s w x v) = (rot s v w y == rot s w y v) := by
    by_cases xy : x = y
    · rw [xy]
    have h1 := (rot_spec s v).2 w x y xy t t'
    have h2 := (rot_spec s w).2 v x y xy t.swap t'.swap
    have h3 := (rot_spec s w).1 v x t.swap
    have h4 := (rot_spec s w).1 v y t'.swap
    rw [h1, h3, h4, h2]
    cases rot s v w y <;> cases rot s w v y <;> rfl
  unfold agree
  by_cases h : rot s v w x = rot s w x v
  · rw [decide_eq_true ⟨x, t, h⟩, h, beq_self_eq_true]
  · rw [decide_eq_false, beq_eq_false_iff_ne.mpr h]
    rintro ⟨y, t', h'⟩
    have := one t'
    rw [h', beq_self_eq_true, beq_iff_eq] at this
    exact h this

/-- The two orientations around a vertex. -/
def Two : Type := Bool
instance : Fintype Two := inferInstanceAs (Fintype Bool)

/-- The other orientation. -/
def neg (b : Two) : Two := Bool.not b
lemma neg_neg (b : Two) : neg (neg b) = b := Bool.not_not b
lemma two_cases (b b' : Two) : b' = b ∨ b' = neg b := by
  cases b <;> cases b' <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- The transport of the orientations. -/
def flips : Transport K fun _ => Two where
  t v w b := if v = w then b else if agree s v w then b else neg b
  refl v x := ite_eq_left rfl
  symm v w h x := by
    obtain ⟨u, _, -, hu⟩ := two_triangles s h
    have t := (hu u).mpr (Or.inl rfl)
    have e : agree s w v = agree s v w := by
      rw [agree_eq s t, agree_eq s t.swap, (rot_spec s w).1 u v (Tri.rot t), (rot_spec s v).1 w u t]
      cases rot s v w u <;> cases rot s w u v <;> rfl
    rw [ite_eq_right h.1, ite_eq_right h.1.symm, e]
    split_ifs
    exacts [rfl, neg_neg x]
  tri v w u t x := by
    have h1 := agree_eq s t
    have h2 := agree_eq s (Tri.rot t)
    have h3 := agree_eq s t.flip
    have k1 := (rot_spec s v).1 w u t
    have k2 := (rot_spec s u).1 v w (Tri.rot (Tri.rot t))
    rw [k1, k2] at h3
    rw [ite_eq_right t.1, ite_eq_right t.2.1, ite_eq_right t.2.2.1, h1, h2, h3]
    cases rot s v w u <;> cases rot s w u v <;> cases rot s u v w <;>
      first | rfl | exact neg_neg x

/-- The two sheets are exchanged. -/
lemma flips_neg (v w : V) (b : Two) : (flips s).t v w (neg b) = neg ((flips s).t v w b) := by
  change (if v = w then neg b else if agree s v w then neg b else neg (neg b)) =
    neg (if v = w then b else if agree s v w then b else neg b)
  split_ifs <;> rfl

/-- The orientation of a triangle that belongs to a point over one of its vertices. -/
def val (b : Two) (c : Bool) : Bool := Bool.xor b c

/-- The transported orientation gives the same direction of the triangle. -/
lemma val_eq {a b c : V} (t : Tri K a b c) (x : Two) :
    val ((flips s).t a b x) (rot s b c a) = val x (rot s a b c) := by
  change val (if a = b then x else if agree s a b then x else neg x) _ = _
  rw [ite_eq_right t.1, agree_eq s t]
  cases x <;> cases rot s a b c <;> cases rot s b c a <;> rfl

/-- Points over the vertices with these properties give an orientation. -/
lemma orients {a b c : V} (t : Tri K a b c) {x y : Two} (e : (flips s).t a b x = y) :
    val y (rot s b c a) = val x (rot s a b c) ∧ val y (rot s b a c) = !val x (rot s a b c) := by
  subst e
  rw [← val_eq s t, (rot_spec s b).1 c a (Tri.rot t)]
  refine ⟨rfl, ?_⟩
  cases (flips s).t a b x <;> cases rot s b c a <;> rfl

lemma coherent {a b x y : V} (xy : x ≠ y) (t : Tri K a b x) (t' : Tri K a b y) (z : Two) :
    val z (rot s a b x) = !val z (rot s a b y) := by
  rw [(rot_spec s a).2 b x y xy t t']
  cases z <;> cases rot s a b y <;> rfl

variable [Fintype V]

/-- The covering is orientable. -/
theorem double_orientable : Orientable (total (flips s)) := by
  refine ⟨fun a b c => val a.2 (rot s a.1 b.1 c.1), fun a b c t => ?_, fun a b x y xy t t' => ?_⟩
  · obtain ⟨t, e, -⟩ := (tri_iff s).mp t
    exact orients s t e
  · obtain ⟨t, -, e⟩ := (tri_iff s).mp t
    obtain ⟨t', -, e'⟩ := (tri_iff s).mp t'
    refine coherent s (fun h => xy ?_) t t' _
    obtain ⟨x, u⟩ := x
    obtain ⟨y, w⟩ := y
    obtain rfl : x = y := h
    exact congrArg _ (e.symm.trans e')

/-- The covering is connected if the complex is not orientable. -/
theorem double_connected (no : ¬ Orientable K) : (graph (total (flips s))).Connected := by
  let R (a b : Σ _ : V, Two) : Prop := (graph (total (flips s))).Reachable a b
  have edge {v w : V} (h : (graph K).Adj v w) (b : Two) : R ⟨v, b⟩ ⟨w, (flips s).t v w b⟩ :=
    ((adj_iff s).mpr ⟨h, rfl⟩ : (graph (total (flips s))).Adj ⟨v, b⟩ ⟨w, (flips s).t v w b⟩).reachable
  -- a path of `K` has two copies
  have copies (v w : V) (b : Two) : ∃ b', R ⟨v, b⟩ ⟨w, b'⟩ ∧ R ⟨v, neg b⟩ ⟨w, neg b'⟩ := by
    obtain ⟨p⟩ := s.conn.preconnected v w
    induction p generalizing b with
    | nil => exact ⟨b, .refl _, .refl _⟩
    | cons h p ih =>
      obtain ⟨b', h1, h2⟩ := ih ((flips s).t _ _ b)
      refine ⟨b', (edge h b).trans h1, (edge h (neg b)).trans ?_⟩
      rw [flips_neg]; exact h2
  have : Nonempty V := s.conn.nonempty
  by_cases h : ∃ v, ∃ b : Two, R ⟨v, b⟩ ⟨v, neg b⟩
  · obtain ⟨v, b, h⟩ := h
    have all (a) : R ⟨v, b⟩ a := by
      obtain ⟨w, c⟩ := a
      obtain ⟨b', h1, h2⟩ := copies v w b
      rcases two_cases b' c with rfl | rfl
      · exact h1
      · exact h.trans h2
    exact { preconnected := fun a a' => (all a).symm.trans (all a'), nonempty := ⟨⟨v, b⟩⟩ }
  · -- otherwise one of the two parts gives an orientation
    refine absurd ?_ no
    push Not at h
    obtain ⟨v0⟩ := this
    let b0 : Two := true
    choose β hβ _ using fun w => copies v0 w b0
    have key {a b c : V} (t : Tri K a b c) : (flips s).t a b (β a) = β b := by
      have r : R ⟨b, β b⟩ ⟨b, (flips s).t a b (β a)⟩ := (hβ b).symm.trans ((hβ a).trans (edge (t.adj s) _))
      rcases two_cases (β b) ((flips s).t a b (β a)) with e | e
      · exact e
      · rw [e] at r; exact absurd r (h _ _)
    exact ⟨fun a b c => val (β a) (rot s a b c), fun a b c t => orients s t (key t),
      fun a b x y xy t t' => coherent s xy t t' _⟩

/-- A complex that is not orientable has an orientable covering with two sheets, which is a complex of the
same kind. -/
theorem double (s : IsSurface K) (no : ¬ Orientable K) : ∃ (V' : Type u) (_ : DecidableEq V') (_ : Fintype V') (L : Finset (Finset V')),
    IsSurface L ∧ Orientable L ∧ Complexes.chi L = 2 * Complexes.chi K ∧
      ∃ P : Real L → Real K, IsCoveringMap P ∧ ∀ z, Nat.card (P ⁻¹' {z}) = 2 :=
  ⟨Σ _ : V, Two, _, _, total (flips s), isSurface s (double_connected s no), double_orientable s,
    chi_eq s fun _ => rfl, P (flips s), covering (flips s) s, card_fibre (flips s) s fun _ => rfl⟩

end
end Arche.Lessons.SurfaceWords.DoubleCover
