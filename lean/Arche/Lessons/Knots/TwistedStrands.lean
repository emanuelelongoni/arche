import Arche.Lessons.Knots.AlternatingFaces
import Mathlib.Data.ZMod.Basic

/-! Helper for the trefoil and the Hopf link: two parallel strands that are twisted around each other
by `m + 1` crossings of the same kind, with the ends above joined to the ends below, the left one
with the left one and the right one with the right one. For three crossings this is the trefoil of
`top.knots.trefoil`, for two crossings it is the Hopf link. -/

namespace Arche.Lessons.Knots.TwistedStrands
open TauCeti TauCeti.PDCode StateCircles AlternatingCircles AlternatingFaces

variable {m : ℕ}

/-- The strands run upwards. The slots of a crossing are, counterclockwise: `0` below on the left,
`1` below on the right, `2` above on the right, `3` above on the left. The right end above a
crossing is joined with the right end below the next one, and the left end with the left one; after
the last crossing the first one follows. -/
def join (m : ℕ) : Equiv.Perm (Fin (m + 1) × Fin 4) where
  toFun p := (![p.1 - 1, p.1 - 1, p.1 + 1, p.1 + 1] p.2, ![3, 2, 1, 0] p.2)
  invFun p := (![p.1 - 1, p.1 - 1, p.1 + 1, p.1 + 1] p.2, ![3, 2, 1, 0] p.2)
  left_inv := by rintro ⟨i, k⟩; fin_cases k <;> simp
  right_inv := by rintro ⟨i, k⟩; fin_cases k <;> simp

theorem join_join (p : Fin (m + 1) × Fin 4) : join m (join m p) = p := (join m).left_inv p

theorem join_snd (i : Fin (m + 1)) (k : Fin 4) : (join m (i, k)).2 = ![3, 2, 1, 0] k := rfl

theorem join_ne (p : Fin (m + 1) × Fin 4) : join m p ≠ p := by
  obtain ⟨i, k⟩ := p
  intro h
  have h' := congrArg Prod.snd h
  rw [join_snd] at h'
  have : ∀ k : Fin 4, (![3, 2, 1, 0] k : Fin 4) ≠ k := by decide
  exact this _ h'

/-- The closed strands with `m + 1` crossings, both directed upwards. If `o` is `false`, the strand
from below on the left to above on the right is the upper one at each crossing; if `o` is `true`,
it is the lower one. -/
def strands (m : ℕ) (o : Bool) : OrientedPDCode (m + 1) where
  halfEdge := 1
  edgePair := PerfectMatching.congr (crossingSlotEquiv (m + 1))
    (PerfectMatching.mk (join m) join_join join_ne)
  crossinglessComponentCount := 0
  overPair := fun _ => o
  orientation := fun h => decide (2 ≤ ((crossingSlotEquiv (m + 1)).symm h).2.val)
  orientation_edgePair := by
    intro h
    obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv (m + 1)).surjective h
    rw [PerfectMatching.congr_val_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      PerfectMatching.val_mk, join_snd]
    change _ = !decide (2 ≤ k.val)
    revert k
    decide
  orientation_oppositeCrossingSlot := by
    intro i k
    simp only [Equiv.Perm.one_apply, Equiv.symm_apply_apply]
    revert k
    decide
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

/-- The code without the directions. -/
abbrev code (m : ℕ) (o : Bool) : PDCode (m + 1) := (strands m o).toPDCode

theorem slot (o : Bool) (i : Fin (m + 1)) (k : Fin 4) :
    (code m o).crossing i k = crossingSlotEquiv (m + 1) (i, k) := by
  rw [crossing_apply]; rfl

theorem arc (o : Bool) (i : Fin (m + 1)) (k : Fin 4) :
    (code m o).edgePair.val ((code m o).crossing i k) =
      (code m o).crossing (join m (i, k)).1 (join m (i, k)).2 := by
  rw [slot, slot]
  exact (PerfectMatching.congr_val_apply_apply _ _ _).trans
    (congrArg _ (by rw [PerfectMatching.val_mk]))

theorem arc_right (o : Bool) (i : Fin (m + 1)) : (code m o).edgePair.val ((code m o).crossing i 2) =
    (code m o).crossing (i + 1) 1 := arc o i 2

theorem arc_left (o : Bool) (i : Fin (m + 1)) : (code m o).edgePair.val ((code m o).crossing i 3) =
    (code m o).crossing (i + 1) 0 := arc o i 3

/-- All crossings are positive if the upper strand comes from below on the left, and negative
otherwise. -/
theorem sign (o : Bool) (i : Fin (m + 1)) :
    (strands m o).crossingSign i = if o then -1 else 1 := by
  rw [OrientedPDCode.crossingSign_def]
  simp only [crossing_apply, strands, Equiv.Perm.one_apply, Equiv.symm_apply_apply]
  cases o <;> decide

theorem writhe (o : Bool) : (strands m o).writhe = if o then -(m + 1 : ℤ) else m + 1 := by
  rw [OrientedPDCode.writhe_def, Finset.sum_congr rfl fun i _ => sign o i]
  cases o <;> simp

/-! ### Counting parts by a label -/

/-- If a label is constant along the steps, takes all values, and half-edges with the same label are
connected, then the number of parts is the number of labels. -/
theorem number_of_label {n : ℕ} {D : PDCode n} {L : Local n} {β : Type*} [Fintype β]
    (g : Fin n → Fin 4 → β)
    (harc : ∀ i k j l, D.edgePair.val (D.crossing i k) = D.crossing j l → g i k = g j l)
    (hloc : ∀ i k l, L i k l → g i k = g i l)
    (hsurj : ∀ b, ∃ i k, g i k = b)
    (hconn : ∀ i k j l, g i k = g j l → parts D L (D.crossing i k) (D.crossing j l)) :
    number D L = Fintype.card β := by
  let q : Fin (4 * n) → Fin n × Fin 4 := fun x => (crossingSlotEquiv n).symm (D.halfEdge.symm x)
  have hq : ∀ i k, q (D.crossing i k) = (i, k) := fun i k => by simp [q]
  let G : Fin (4 * n) → β := fun x => g (q x).1 (q x).2
  have hG : ∀ i k, G (D.crossing i k) = g i k := fun i k => by simp only [G, hq]
  have ker : ∀ x y, parts D L x y ↔ G x = G y := by
    intro x y
    constructor
    · refine parts_le (S := Setoid.ker G) (fun x => ?_) (fun i k l h => ?_)
      · obtain ⟨i, k, rfl⟩ := exists_slot (D := D) x
        obtain ⟨j, l, e⟩ := exists_slot (D := D) (D.edgePair.val (D.crossing i k))
        change G _ = G _
        rw [e, hG, hG]
        exact harc i k j l e
      · change G _ = G _
        rw [hG, hG]
        exact hloc i k l h
    · obtain ⟨i, k, rfl⟩ := exists_slot (D := D) x
      obtain ⟨j, l, rfl⟩ := exists_slot (D := D) y
      rw [hG, hG]
      exact hconn i k j l
  rw [← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => ker x y)).trans
    (Nat.card_congr (Setoid.quotientKerEquivOfSurjective G fun b => ?_))
  obtain ⟨i, k, h⟩ := hsurj b
  exact ⟨D.crossing i k, by rw [hG, h]⟩

/-- A label that agrees along the arcs above the crossings agrees along all arcs. -/
theorem label_arcs {β : Type*} (o : Bool) (g : Fin (m + 1) → Fin 4 → β)
    (hr : ∀ i, g i 2 = g (i + 1) 1) (hl : ∀ i, g i 3 = g (i + 1) 0) (i : Fin (m + 1)) (k : Fin 4)
    (j : Fin (m + 1)) (l : Fin 4)
    (h : (code m o).edgePair.val ((code m o).crossing i k) = (code m o).crossing j l) :
    g i k = g j l := by
  have inj : ∀ {i j : Fin (m + 1)} {k l : Fin 4}, (code m o).crossing i k = (code m o).crossing j l →
      g i k = g j l := fun h => by
    obtain ⟨rfl, rfl⟩ := (code m o).crossing_eq_crossing_iff.mp h
    rfl
  fin_cases k
  · have e := arc_left o (i - 1)
    rw [sub_add_cancel] at e
    have h' := congrArg (code m o).edgePair.val e
    rw [(code m o).edgePair.apply_apply] at h'
    have := inj (h'.trans h)
    rw [← this, hl, sub_add_cancel]
    rfl
  · have e := arc_right o (i - 1)
    rw [sub_add_cancel] at e
    have h' := congrArg (code m o).edgePair.val e
    rw [(code m o).edgePair.apply_apply] at h'
    have := inj (h'.trans h)
    rw [← this, hr, sub_add_cancel]
    rfl
  · exact (hr i).trans (inj ((arc_right o i).symm.trans h))
  · exact (hl i).trans (inj ((arc_left o i).symm.trans h))

/-- From every crossing one gets upwards to every other one. -/
theorem reach (i j : Fin (m + 1)) : ∃ r : ℕ, (· + 1)^[r] i = j := by
  have h : ∀ r : ℕ, ((· + 1)^[r] i).val = (i.val + r) % (m + 1) := by
    intro r
    induction r with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ r ih =>
      rw [Function.iterate_succ_apply', Fin.val_add, ih, Fin.val_one', ← Nat.add_mod, add_assoc]
  refine ⟨j.val + (m + 1) - i.val, Fin.ext ?_⟩
  rw [h, show i.val + (j.val + (m + 1) - i.val) = j.val + (m + 1) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt j.isLt]

/-! ### The circles of the states -/

/-- top.knots.two-trefoils.proof, step 1: if no smoothing cuts the strands across, the two parallel
strands remain, and two circles arise. -/
theorem no_cut (o : Bool) : circles (code m o) (fun _ => false) = 2 := by
  set R := parts (code m o) (fun _ => smooth false) with hR
  have left : ∀ i, R ((code m o).crossing i 0) ((code m o).crossing i 3) := fun i =>
    parts_slot slotSmoothing_false_zero.symm
  have right : ∀ i, R ((code m o).crossing i 1) ((code m o).crossing i 2) := fun i =>
    parts_slot slotSmoothing_false_one.symm
  have upl : ∀ i, R ((code m o).crossing i 0) ((code m o).crossing (i + 1) 0) := fun i => by
    rw [← arc_left]; exact R.trans (left i) (parts_arc _ _)
  have upr : ∀ i, R ((code m o).crossing i 1) ((code m o).crossing (i + 1) 1) := fun i => by
    rw [← arc_right]; exact R.trans (right i) (parts_arc _ _)
  have all : ∀ k, (∀ i, R ((code m o).crossing i k) ((code m o).crossing (i + 1) k)) → ∀ i j,
      R ((code m o).crossing i k) ((code m o).crossing j k) := by
    intro k h i j
    obtain ⟨r, rfl⟩ := reach i j
    induction r with
    | zero => exact R.refl _
    | succ r ih => rw [Function.iterate_succ_apply']; exact R.trans ih (h _)
  refine (number_of_label (β := Bool) (fun _ k => ![true, false, false, true] k)
    (label_arcs o _ (fun _ => rfl) (fun _ => rfl)) ?_ ?_ ?_).trans rfl
  · rintro i k l rfl
    revert k
    simp only [slotSmoothing_false]
    decide
  · intro b
    cases b
    · exact ⟨0, 1, rfl⟩
    · exact ⟨0, 0, rfl⟩
  · intro i k j l h
    -- each end is connected with the lower end on the same side
    have down : ∀ i k, R ((code m o).crossing i k)
        ((code m o).crossing i (![0, 1, 1, 0] k)) := by
      intro i k
      fin_cases k
      · exact R.refl _
      · exact R.refl _
      · exact R.symm (right i)
      · exact R.symm (left i)
    have e : (![0, 1, 1, 0] k : Fin 4) = ![0, 1, 1, 0] l := by
      revert h; revert k l; decide
    refine R.trans (down i k) (R.trans ?_ (R.symm (down j l)))
    rw [e]
    have : (![0, 1, 1, 0] l : Fin 4) = 0 ∨ (![0, 1, 1, 0] l : Fin 4) = 1 := by
      clear h e; revert l; decide
    rcases this with e | e <;> rw [e]
    · exact all 0 upl i j
    · exact all 1 upr i j

/-- top.knots.two-trefoils.proof, step 1: if `k ≥ 1` of the smoothings cut the strands across, `k`
circles arise: between each cut and the next one lies one circle. -/
theorem cuts (o : Bool) (x : Fin (m + 1) → Bool) (hx : ∃ i, x i = true) :
    circles (code m o) x = (Finset.univ.filter fun i => x i = true).card := by
  set R := parts (code m o) (fun i => smooth (x i)) with hR
  obtain ⟨i₀, h₀⟩ := hx
  have ex : ∀ i : Fin (m + 1), ∃ r : ℕ, x ((· + 1)^[r] i) = true := fun i => by
    obtain ⟨r, hr⟩ := reach i i₀
    exact ⟨r, by rw [hr]; exact h₀⟩
  -- the next cut, from the crossing `i` upwards
  let d : Fin (m + 1) → ℕ := fun i => Nat.find (ex i)
  let next : Fin (m + 1) → {i // x i = true} := fun i => ⟨(· + 1)^[d i] i, Nat.find_spec (ex i)⟩
  have next_self : ∀ i (h : x i = true), next i = ⟨i, h⟩ := fun i h => by
    have : d i = 0 := (Nat.find_eq_zero _).mpr h
    exact Subtype.ext (by simp [next, this])
  have d_up : ∀ i, x i = false → d i = d (i + 1) + 1 := fun i h =>
    Nat.find_comp_succ (ex i) (ex (i + 1)) (by simp [h])
  have next_up : ∀ i, x i = false → next i = next (i + 1) := fun i h => by
    apply Subtype.ext
    change (· + 1)^[d i] i = (· + 1)^[d (i + 1)] (i + 1)
    rw [d_up i h, Function.iterate_succ_apply]
  have cutb : ∀ i, x i = true → R ((code m o).crossing i 0) ((code m o).crossing i 1) := fun i h =>
    parts_slot (by rw [h]; exact slotSmoothing_true_zero.symm)
  have cuta : ∀ i, x i = true → R ((code m o).crossing i 2) ((code m o).crossing i 3) := fun i h =>
    parts_slot (by rw [h]; exact slotSmoothing_true_two.symm)
  have left : ∀ i, x i = false → R ((code m o).crossing i 0) ((code m o).crossing (i + 1) 0) :=
    fun i h => by
      rw [← arc_left]
      exact R.trans (parts_slot (by rw [h]; exact slotSmoothing_false_zero.symm)) (parts_arc _ _)
  have right : ∀ i, x i = false → R ((code m o).crossing i 1) ((code m o).crossing (i + 1) 1) :=
    fun i h => by
      rw [← arc_right]
      exact R.trans (parts_slot (by rw [h]; exact slotSmoothing_false_one.symm)) (parts_arc _ _)
  -- both ends below a crossing are connected with the lower side of the next cut
  have climb : ∀ (r : ℕ) (i : Fin (m + 1)), d i = r →
      R ((code m o).crossing i 0) ((code m o).crossing (next i).1 0) ∧
      R ((code m o).crossing i 1) ((code m o).crossing (next i).1 0) := by
    intro r
    induction r with
    | zero =>
      intro i h
      have hi : x i = true := (Nat.find_eq_zero (ex i)).mp h
      rw [next_self i hi]
      exact ⟨R.refl _, R.symm (cutb i hi)⟩
    | succ r ih =>
      intro i h
      have hi : x i = false := by
        by_contra k
        have : d i = 0 := (Nat.find_eq_zero _).mpr (by simpa using k)
        omega
      have hd := d_up i hi
      have := ih (i + 1) (by omega)
      rw [next_up i hi]
      exact ⟨R.trans (left i hi) this.1, R.trans (right i hi) this.2⟩
  have hcard : Fintype.card {i // x i = true} = (Finset.univ.filter fun i => x i = true).card :=
    Fintype.card_subtype _
  rw [← hcard]
  refine number_of_label (fun i k => ![next i, next i, next (i + 1), next (i + 1)] k)
    (label_arcs o _ (fun _ => rfl) (fun _ => rfl)) ?_ ?_ ?_
  · rintro i k l rfl
    cases hi : x i
    · have := next_up i hi
      simp only [this]
      generalize next (i + 1) = a
      have c : ∀ k : Fin 4, ![a, a, a, a] k = a := by intro k; fin_cases k <;> rfl
      rw [c, c]
    · fin_cases k
      · change next i = _; rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, slotSmoothing_true_zero]; rfl
      · change next i = _; rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, slotSmoothing_true_one]; rfl
      · change next (i + 1) = _
        rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, slotSmoothing_true_two]; rfl
      · change next (i + 1) = _
        rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, slotSmoothing_true_three]; rfl
  · rintro ⟨i, hi⟩
    exact ⟨i, 0, next_self i hi⟩
  · intro i k j l h
    have key : ∀ i k, R ((code m o).crossing i k) ((code m o).crossing
        ((![next i, next i, next (i + 1), next (i + 1)] : Fin 4 → _) k).1 0) := by
      intro i k
      fin_cases k
      · exact (climb _ i rfl).1
      · exact (climb _ i rfl).2
      · refine R.trans (parts_arc _ _) ?_
        change R ((code m o).edgePair.val ((code m o).crossing i 2)) _
        rw [arc_right]
        exact (climb _ (i + 1) rfl).2
      · refine R.trans (parts_arc _ _) ?_
        change R ((code m o).edgePair.val ((code m o).crossing i 3)) _
        rw [arc_left]
        exact (climb _ (i + 1) rfl).1
    have h' := key i k
    rw [show (![next i, next i, next (i + 1), next (i + 1)] : Fin 4 → _) k = _ from h] at h'
    exact R.trans h' (R.symm (key j l))

/-! ### The diagram is one in the plane -/

/-- The strands are connected. -/
theorem connected (o : Bool) : Connected (code m o) := by
  refine connected_iff.mpr (.inr ⟨by omega, rfl, ?_⟩)
  set R := parts (code m o) (fun _ => full) with hR
  have at_crossing : ∀ i k l, R ((code m o).crossing i k) ((code m o).crossing i l) :=
    fun i k l => parts_slot trivial
  have up : ∀ i j, R ((code m o).crossing i 0) ((code m o).crossing j 0) := by
    intro i j
    obtain ⟨r, rfl⟩ := reach i j
    induction r with
    | zero => exact R.refl _
    | succ r ih =>
      rw [Function.iterate_succ_apply', ← arc_left]
      exact R.trans ih (R.trans (at_crossing _ 0 3) (parts_arc _ _))
  exact (number_of_label (β := Unit) (fun _ _ => ()) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ => ⟨0, 0, rfl⟩) (fun i k j l _ => R.trans (at_crossing i k 0)
      (R.trans (up i j) (at_crossing j 0 l)))).trans rfl

/-- The strands alternate: each strand changes the side between two crossings. -/
theorem alternating (o : Bool) : Alternating (code m o) := by
  intro x
  obtain ⟨i, k, rfl⟩ := exists_slot (D := code m o) x
  rw [arc, upper_slot, upper_slot, isOver_def, isOver_def, join_snd]
  change (o == _) = !(o == _)
  revert k
  cases o <;> decide

/-- The diagram lies in the plane: it has `m + 3` faces. -/
theorem planar (o : Bool) : (code m o).IsPlanar := by
  rw [isPlanar_iff_faceCount_eq, ← circles_faces (alternating o), ← number_full]
  have h1 : number (code m o) (fun _ => full) = 1 := by
    rcases connected_iff.mp (connected (m := m) o) with ⟨h, -⟩ | ⟨-, -, h⟩
    · omega
    · exact h
  have hc : circles (code m o) (fun _ => true) = m + 1 := by
    rw [cuts o _ ⟨0, rfl⟩]; simp
  have e : ∀ d, extreme (code m o) d = fun _ => xor o d := fun d => rfl
  rw [h1, e, e]
  cases o
  · simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, no_cut, hc]; omega
  · simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, no_cut, hc]

/-! ### Components -/

/-- The components of a diagram through crossings are the parts that remain if one goes straight
through each crossing. -/
theorem components {n : ℕ} (D : PDCode n) :
    D.crossingComponentCount = number D (fun _ k l => l = oppositeCrossingSlot k) := by
  have h := D.isPerfectMatching_crossingTurn.two_mul_card_quotient_eqvGen D.edgePair.prop
  rw [D.crossingComponentCount_def, D.componentPerm_def, ← h, Nat.mul_div_cancel_left _ two_pos]
  refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => ?_)
  constructor
  · intro h
    refine Relation.EqvGen.mono (fun x y h => ?_) _ _ h
    rcases h with h | rfl
    · exact .inl h
    · obtain ⟨i, k, rfl⟩ := exists_slot (D := D) x
      exact .inr ⟨i, k, _, rfl, by rw [D.crossing_apply i k, D.crossingTurn_crossing], rfl⟩
  · intro h
    refine Relation.EqvGen.mono (fun x y h => ?_) _ _ h
    rcases h with h | ⟨i, k, l, rfl, rfl, rfl⟩
    · exact .inl h
    · exact .inr (by rw [D.crossing_apply i k, D.crossingTurn_crossing])

end Arche.Lessons.Knots.TwistedStrands
