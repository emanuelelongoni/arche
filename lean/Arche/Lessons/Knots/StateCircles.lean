import Mathlib.Tactic
import TauCeti.KnotTheory.PDCode.Planar
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Basic

/-! Helper for `top.knots.alternating.proof`: partly smoothed diagrams.

A diagram is a PD code of TauCeti. At each crossing of a partly smoothed diagram stands a relation
between its four slots: the crossing itself (all four slots hang together), one of the two
smoothings (two pairs), or nothing (the crossing is cut out). The connected parts of the partly
smoothed diagram are the classes of half-edges under the relation that these data and the arcs
generate. If all crossings are smoothed, these are the circles of the state. -/

namespace Arche.Lessons.Knots.StateCircles
open TauCeti TauCeti.PDCode

/-! ### Classes of an equivalence relation -/

/-- The equivalence relation that arises from `R` if the classes of `a` and `b` are united. -/
def unite {X : Type*} (R : Setoid X) (a b : X) : Setoid X where
  r x y := R x y ∨ (R x a ∧ R b y) ∨ (R x b ∧ R a y)
  iseqv := by
    refine ⟨fun x => .inl (R.refl x), ?_, ?_⟩
    · rintro x y (h | ⟨h, k⟩ | ⟨h, k⟩)
      · exact .inl (R.symm h)
      · exact .inr (.inr ⟨R.symm k, R.symm h⟩)
      · exact .inr (.inl ⟨R.symm k, R.symm h⟩)
    · rintro x y z (h | ⟨h, k⟩ | ⟨h, k⟩) (h' | ⟨h', k'⟩ | ⟨h', k'⟩)
      · exact .inl (R.trans h h')
      · exact .inr (.inl ⟨R.trans h h', k'⟩)
      · exact .inr (.inr ⟨R.trans h h', k'⟩)
      · exact .inr (.inl ⟨h, R.trans k h'⟩)
      · exact .inl (R.trans h (R.trans (R.symm (R.trans k h')) k'))
      · exact .inl (R.trans h k')
      · exact .inr (.inr ⟨h, R.trans k h'⟩)
      · exact .inl (R.trans h k')
      · exact .inl (R.trans h (R.trans (R.symm (R.trans k h')) k'))

theorem unite_of {X : Type*} (R : Setoid X) {a b : X} (h : R a b) : unite R a b = R := by
  ext x y
  constructor
  · rintro (h' | ⟨h', k⟩ | ⟨h', k⟩)
    · exact h'
    · exact R.trans h' (R.trans h k)
    · exact R.trans h' (R.trans (R.symm h) k)
  · exact .inl

/-- Uniting two different classes lowers the number of classes by one. -/
theorem card_unite {X : Type*} [Finite X] (R : Setoid X) {a b : X} (h : ¬ R a b) :
    Nat.card (Quotient R) = Nat.card (Quotient (unite R a b)) + 1 := by
  classical
  have := Fintype.ofFinite (Quotient R)
  let f : {q : Quotient R // q ≠ Quotient.mk R b} → Quotient (unite R a b) := fun q =>
    Quotient.map' (s₁ := R) (s₂ := unite R a b) id (fun _ _ h => .inl h) q.1
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
      induction x using Quotient.inductionOn with | _ x
      induction y using Quotient.inductionOn with | _ y
      have hx' : ¬ R x b := fun k => hx (Quotient.sound k)
      have hy' : ¬ R y b := fun k => hy (Quotient.sound k)
      have e' : (unite R a b) x y := Quotient.exact e
      apply Subtype.ext
      apply Quotient.sound
      rcases e' with k | ⟨_, k⟩ | ⟨k, _⟩
      · exact k
      · exact absurd (R.symm k) hy'
      · exact absurd k hx'
    · intro y
      induction y using Quotient.inductionOn with | _ y
      by_cases k : R y b
      · exact ⟨⟨Quotient.mk R a, fun e => h (Quotient.exact e)⟩,
          Quotient.sound (.inr (.inl ⟨R.refl a, R.symm k⟩))⟩
      · exact ⟨⟨Quotient.mk R y, fun e => k (Quotient.exact e)⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card (Quotient R) := Fintype.card_pos_iff.mpr ⟨Quotient.mk R a⟩
  omega

/-- A finite set with an involution without fixed points has an even number of elements. -/
theorem even_of_involution {X : Type*} [DecidableEq X] (s : Finset X) (f : X → X)
    (hs : ∀ x ∈ s, f x ∈ s) (hf : ∀ x ∈ s, f (f x) = x) (hn : ∀ x ∈ s, f x ≠ x) : Even s.card := by
  have h : ∑ _x ∈ s, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun x _ => f x) (fun _ _ => by decide) (fun x hx _ => hn x hx)
      hs hf
  rw [Finset.sum_const, nsmul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).mp h

/-! ### Partly smoothed diagrams -/

variable {n : ℕ} (D : PDCode n)

/-- What stands at a crossing: a relation between the four slots. -/
abbrev Local (n : ℕ) := Fin n → Fin 4 → Fin 4 → Prop

/-- The crossing itself. -/
def full : Fin 4 → Fin 4 → Prop := fun _ _ => True
/-- The crossing is cut out. -/
def cut : Fin 4 → Fin 4 → Prop := fun _ _ => False
/-- A smoothing. -/
def smooth (b : Bool) : Fin 4 → Fin 4 → Prop := fun k l => l = slotSmoothing b k

/-- One step along an arc or through a crossing. -/
def Step (L : Local n) (x y : Fin (4 * n)) : Prop :=
  y = D.edgePair.val x ∨ ∃ i k l, x = D.crossing i k ∧ y = D.crossing i l ∧ L i k l

/-- The connected parts of the partly smoothed diagram. -/
def parts (L : Local n) : Setoid (Fin (4 * n)) := Relation.EqvGen.setoid (Step D L)

/-- The number of connected parts. -/
noncomputable def number (L : Local n) : ℕ := Nat.card (Quotient (parts D L))

variable {D}

theorem exists_slot (x : Fin (4 * n)) : ∃ i k, x = D.crossing i k := by
  obtain ⟨y, rfl⟩ := D.halfEdge.surjective x
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
  exact ⟨i, k, by simp⟩

theorem parts_arc (L : Local n) (x : Fin (4 * n)) : parts D L x (D.edgePair.val x) :=
  .rel _ _ (.inl rfl)

theorem parts_slot {L : Local n} {i : Fin n} {k l : Fin 4} (h : L i k l) :
    parts D L (D.crossing i k) (D.crossing i l) :=
  .rel _ _ (.inr ⟨i, k, l, rfl, rfl, h⟩)

/-- An equivalence relation that contains all steps contains the generated one. -/
theorem parts_le {L : Local n} {S : Setoid (Fin (4 * n))}
    (ha : ∀ x, S x (D.edgePair.val x))
    (hs : ∀ i k l, L i k l → S (D.crossing i k) (D.crossing i l)) {x y : Fin (4 * n)}
    (h : parts D L x y) : S x y := by
  induction h with
  | rel x y h =>
    rcases h with rfl | ⟨i, k, l, rfl, rfl, h⟩
    · exact ha x
    · exact hs i k l h
  | refl => exact S.refl _
  | symm _ _ _ ih => exact S.symm ih
  | trans _ _ _ _ _ ih ih' => exact S.trans ih ih'

theorem parts_mono {L L' : Local n} (h : ∀ i k l, L i k l → L' i k l) {x y : Fin (4 * n)}
    (hx : parts D L x y) : parts D L' x y :=
  parts_le (parts_arc L') (fun i k l hl => parts_slot (h i k l hl)) hx

/-- At a crossing that is still present or smoothed, the slots are joined at least in pairs. -/
def Good (R : Fin 4 → Fin 4 → Prop) : Prop := ∃ b, ∀ k, R k (slotSmoothing b k)

theorem good_smooth (b : Bool) : Good (smooth b) := ⟨b, fun _ => rfl⟩
theorem good_full : Good full := ⟨true, fun _ => trivial⟩

/-- Each connected part of the rest has an even number of ends at the crossing `c`. So each end is
connected with another one in the rest. -/
theorem partner {L : Local n} (c : Fin n) (hL : ∀ i, i ≠ c → Good (L i)) (k : Fin 4) :
    ∃ l, l ≠ k ∧ parts D L (D.crossing c k) (D.crossing c l) := by
  classical
  by_contra hno
  push Not at hno
  choose! b hb using hL
  let C : Finset (Fin (4 * n)) := {x | parts D L (D.crossing c k) x}
  have hC : ∀ x, x ∈ C ↔ parts D L (D.crossing c k) x := by simp [C]
  -- the arcs pair the half-edges of the part
  have h₁ : Even C.card := even_of_involution C D.edgePair.val
    (fun x hx => (hC _).mpr ((parts D L).trans ((hC x).mp hx) (parts_arc L x)))
    (fun x _ => D.edgePair.apply_apply x)
    (fun x _ => D.edgePair.prop.apply_ne x)
  -- the smoothings of the other crossings pair all of them except the end at `c`
  have h₂ : Even (C.erase (D.crossing c k)).card := by
    have key : ∀ x ∈ C.erase (D.crossing c k), ∃ i l, i ≠ c ∧ x = D.crossing i l := by
      intro x hx
      obtain ⟨hx, hx'⟩ := Finset.mem_erase.mp hx
      obtain ⟨i, l, rfl⟩ := exists_slot (D := D) x
      refine ⟨i, l, ?_, rfl⟩
      rintro rfl
      exact hno l (fun e => hx (by rw [e])) ((hC _).mp hx')
    refine even_of_involution _ (D.smoothingTurn b) ?_ (fun x _ => D.smoothingTurn_apply_apply b x)
      (fun x _ => (D.isPerfectMatching_smoothingTurn b).apply_ne x)
    intro x hx
    obtain ⟨i, l, hi, rfl⟩ := key x hx
    have e : D.smoothingTurn b (D.crossing i l) = D.crossing i (slotSmoothing (b i) l) := by
      rw [D.crossing_apply i l, D.smoothingTurn_crossing]
    rw [e, Finset.mem_erase]
    refine ⟨fun h => hi (D.crossing_eq_crossing_iff.mp h).1, (hC _).mpr ?_⟩
    exact (parts D L).trans ((hC _).mp (Finset.mem_of_mem_erase hx)) (parts_slot (hb i hi l))
  have hk : D.crossing c k ∈ C := (hC _).mpr ((parts D L).refl _)
  rw [Finset.card_erase_of_mem hk] at h₂
  have : 0 < C.card := Finset.card_pos.mpr ⟨_, hk⟩
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  omega

/-- One of the two smoothings of the crossing `c` connects the opposite ends `0` and `2`. -/
theorem one_connects {L : Local n} (c : Fin n) (hL : ∀ i, i ≠ c → Good (L i)) :
    parts D (Function.update L c (smooth true)) (D.crossing c 0) (D.crossing c 2) ∨
    parts D (Function.update L c (smooth false)) (D.crossing c 0) (D.crossing c 2) := by
  have hcut : ∀ i, i ≠ c → Good (Function.update L c cut i) := fun i hi => by
    simpa [Function.update_of_ne hi] using hL i hi
  have up : ∀ b {x y}, parts D (Function.update L c cut) x y →
      parts D (Function.update L c (smooth b)) x y := fun b x y h => by
    refine parts_mono (fun i k l => ?_) h
    by_cases hi : i = c
    · subst hi; simp [cut]
    · simp [Function.update_of_ne hi]
  have st : ∀ b k, parts D (Function.update L c (smooth b)) (D.crossing c k)
      (D.crossing c (slotSmoothing b k)) := fun b k => parts_slot (by simp [smooth])
  obtain ⟨l, hl, h⟩ := partner (D := D) c hcut 0
  have t0 := st true 0
  have t2 := st true 2
  have f0 := st false 0
  have f1 := st false 1
  rw [slotSmoothing_true_zero] at t0
  rw [slotSmoothing_true_two] at t2
  rw [slotSmoothing_false_zero] at f0
  rw [slotSmoothing_false_one] at f1
  fin_cases l
  · exact absurd rfl hl
  · exact .inr ((parts D _).trans (up false h) f1)
  · exact .inl (up true h)
  · exact .inl ((parts D _).trans (up true h) ((parts D _).symm t2))

/-- The number of parts after a smoothing at `c`, compared with the diagram in which the crossing
`c` is present: it is the same, or one more if the smoothing separates the ends `0` and `2`. -/
theorem number_smooth (L : Local n) (c : Fin n) (b : Bool) :
    (parts D (Function.update L c (smooth b)) (D.crossing c 0) (D.crossing c 2) →
      number D (Function.update L c (smooth b)) = number D (Function.update L c full)) ∧
    (¬ parts D (Function.update L c (smooth b)) (D.crossing c 0) (D.crossing c 2) →
      number D (Function.update L c (smooth b)) = number D (Function.update L c full) + 1) := by
  set R := parts D (Function.update L c (smooth b)) with hR
  have e : parts D (Function.update L c full) = unite R (D.crossing c 0) (D.crossing c 2) := by
    have h02 : parts D (Function.update L c full) (D.crossing c 0) (D.crossing c 2) :=
      parts_slot (by simp [full])
    have mono : ∀ {x y}, R x y → parts D (Function.update L c full) x y := fun h => by
      refine parts_mono (fun i k l => ?_) h
      by_cases hi : i = c
      · subst hi; simp [full]
      · simp [Function.update_of_ne hi]
    ext x y
    constructor
    · refine parts_le (S := unite R _ _) (fun x => .inl (parts_arc _ x)) (fun i k l h => ?_)
      by_cases hi : i = c
      · subst hi
        have u : ∀ m, unite R (D.crossing i 0) (D.crossing i 2) (D.crossing i 0)
            (D.crossing i m) := by
          have st : ∀ k, R (D.crossing i k) (D.crossing i (slotSmoothing b k)) :=
            fun k => parts_slot (by simp [smooth])
          have h0 := st 0
          have h2 := st 2
          intro m
          cases b
          · rw [slotSmoothing_false_zero] at h0
            rw [slotSmoothing_false_two] at h2
            fin_cases m
            · exact .inl (R.refl _)
            · exact .inr (.inl ⟨R.refl _, h2⟩)
            · exact .inr (.inl ⟨R.refl _, R.refl _⟩)
            · exact .inl h0
          · rw [slotSmoothing_true_zero] at h0
            rw [slotSmoothing_true_two] at h2
            fin_cases m
            · exact .inl (R.refl _)
            · exact .inl h0
            · exact .inr (.inl ⟨R.refl _, R.refl _⟩)
            · exact .inr (.inl ⟨R.refl _, h2⟩)
        exact (unite R _ _).trans ((unite R _ _).symm (u k)) (u l)
      · exact .inl (parts_slot (by simpa [Function.update_of_ne hi] using h))
    · have S := parts D (Function.update L c full)
      rintro (h | ⟨h, k⟩ | ⟨h, k⟩)
      · exact mono h
      · exact (parts D _).trans (mono h) ((parts D _).trans h02 (mono k))
      · exact (parts D _).trans (mono h) ((parts D _).trans ((parts D _).symm h02) (mono k))
  unfold number
  rw [e]
  constructor
  · intro h
    rw [unite_of R h]
  · exact card_unite R

/-- If one smoothing is changed, the number of parts changes by at most one. -/
theorem number_change (L : Local n) (c : Fin n) (b b' : Bool) :
    number D (Function.update L c (smooth b)) ≤ number D (Function.update L c (smooth b')) + 1 := by
  have h := number_smooth (D := D) L c b
  have h' := number_smooth (D := D) L c b'
  by_cases k : parts D (Function.update L c (smooth b)) (D.crossing c 0) (D.crossing c 2) <;>
  by_cases k' : parts D (Function.update L c (smooth b')) (D.crossing c 0) (D.crossing c 2) <;>
  simp only [k, k', true_imp_iff, not_true, not_false_eq_true, false_imp_iff, and_true,
    true_and] at h h' <;> omega

/-- One of the two smoothings of the crossing `c` does not change the number of parts. -/
theorem connected_smoothing {L : Local n} (c : Fin n) (hL : ∀ i, i ≠ c → Good (L i)) :
    ∃ b, number D (Function.update L c (smooth b)) = number D (Function.update L c full) :=
  (one_connects c hL).elim (fun h => ⟨true, (number_smooth L c true).1 h⟩)
    (fun h => ⟨false, (number_smooth L c false).1 h⟩)

/-- If the two ends `0` and `2` lie on different parts after one smoothing, the other smoothing
joins these two parts to one. -/
theorem number_join {L : Local n} (c : Fin n) (hL : ∀ i, i ≠ c → Good (L i)) (b : Bool)
    (h : ¬ parts D (Function.update L c (smooth b)) (D.crossing c 0) (D.crossing c 2)) :
    number D (Function.update L c (smooth b)) =
      number D (Function.update L c (smooth (!b))) + 1 := by
  rw [(number_smooth L c b).2 h, (number_smooth L c (!b)).1]
  rcases one_connects (D := D) c hL with k | k <;> cases b <;> first | exact k | exact absurd k h

end Arche.Lessons.Knots.StateCircles
