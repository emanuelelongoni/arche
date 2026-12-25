import Arche.Developments.HalfOfGlass.Claim5

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.geo.projective.moulton.half-of-glass`: the problem "A game
without a draw". The plane over a field `K` is that of `Claim5.lean`, with the points `Pt K`, the
lines `Ln K` and the relation `On`.
-/

namespace Arche.Developments.HalfOfGlass.Claim8

open Module Projectivization Claim5
open scoped Matrix

section Game
variable {X L : Type*} (I : X → L → Prop)

/-- The set `S` contains all points of some line. -/
def HasLine (S : Set X) : Prop := ∃ l, ∀ x, I x l → x ∈ S

/-- `Wins S T`: the player whose turn it is has the points `S`, the other one has the points `T`,
nobody has a line, and the player whose turn it is can force to be the first with a line. Either a
free point completes a line. Or there is a free point such that afterwards a point is still free,
and whichever free point the other player takes, he gets no line and the first one can again force to
win. As an inductive definition this contains that the win comes after finitely many moves. -/
inductive Wins : Set X → Set X → Prop
  | now (S T : Set X) (x : X) (hS : x ∉ S) (hT : x ∉ T) (h : HasLine I (insert x S)) : Wins S T
  | later (S T : Set X) (x : X) (hS : x ∉ S) (hT : x ∉ T)
      (free : ∃ y, y ∉ insert x S ∧ y ∉ T)
      (safe : ∀ y, y ∉ insert x S → y ∉ T → ¬ HasLine I (insert y T))
      (next : ∀ y, y ∉ insert x S → y ∉ T → Wins (insert x S) (insert y T)) : Wins S T

end Game

section Transfer
variable {X L X' L' : Type*} {I : X → L → Prop} {J : X' → L' → Prop}

theorem hasLine_transfer (e : X' ≃ X) (f : L' ≃ L) (h : ∀ i j, I (e i) (f j) ↔ J i j) (S : Set X) :
    HasLine I S ↔ HasLine J (e ⁻¹' S) := by
  unfold HasLine
  rw [← f.exists_congr_right]
  simp only [← e.forall_congr_right, h, Set.mem_preimage]

theorem wins_transfer (e : X' ≃ X) (f : L' ≃ L) (h : ∀ i j, I (e i) (f j) ↔ J i j) {S T : Set X'}
    (hw : Wins J S T) : Wins I (e '' S) (e '' T) := by
  have mem : ∀ (y : X') (S : Set X'), e y ∈ e '' S ↔ y ∈ S := fun y S =>
    e.injective.mem_set_image
  have line : ∀ S : Set X', HasLine I (e '' S) ↔ HasLine J S := fun S => by
    rw [hasLine_transfer e f h, e.preimage_image]
  induction hw with
  | now S T x hS hT hl =>
    exact .now _ _ (e x) (by rwa [mem]) (by rwa [mem]) (by rwa [← Set.image_insert_eq, line])
  | later S T x hS hT free safe _ ih =>
    refine .later _ _ (e x) (by rwa [mem]) (by rwa [mem]) ?_ ?_ ?_
    · obtain ⟨y, h1, h2⟩ := free
      exact ⟨e y, by rwa [← Set.image_insert_eq, mem], by rwa [mem]⟩
    · intro y
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [← Set.image_insert_eq, ← Set.image_insert_eq, mem, mem, line]
      exact safe y
    · intro y
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [← Set.image_insert_eq, ← Set.image_insert_eq, mem, mem]
      exact ih y

end Transfer

/-! ### The plane with seven points -/

/-- `HasLine` on finite sets of numbers. -/
def Line7 (S : Finset (Fin 7)) : Prop := ∃ l, ∀ x, I7 x l → x ∈ S

instance (S : Finset (Fin 7)) : Decidable (Line7 S) := by unfold Line7; infer_instance

theorem hasLine_coe (S : Finset (Fin 7)) : HasLine I7 (S : Set (Fin 7)) ↔ Line7 S := Iff.rfl

/-- The player whose turn it is can force to win within `n` of his moves. -/
def Force : ℕ → Finset (Fin 7) → Finset (Fin 7) → Prop
  | 0, _, _ => False
  | n + 1, S, T => ∃ x, (x ∉ S ∧ x ∉ T) ∧ (Line7 (insert x S) ∨
      ((∃ y, y ∉ insert x S ∧ y ∉ T) ∧ ∀ y, y ∉ insert x S → y ∉ T →
        ¬ Line7 (insert y T) ∧ Force n (insert x S) (insert y T)))

instance decForce : ∀ n S T, Decidable (Force n S T)
  | 0, _, _ => inferInstanceAs (Decidable False)
  | n + 1, S, T => by
    have := decForce n
    unfold Force
    infer_instance

theorem Force.wins : ∀ {n : ℕ} {S T : Finset (Fin 7)}, Force n S T →
    Wins I7 (S : Set (Fin 7)) (T : Set (Fin 7))
  | 0, _, _, h => h.elim
  | n + 1, S, T, ⟨x, ⟨hS, hT⟩, h⟩ => by
    rcases h with h | ⟨⟨y, h1, h2⟩, h3⟩
    · exact .now _ _ x (by simpa using hS) (by simpa using hT)
        (by rw [← Finset.coe_insert]; exact (hasLine_coe _).2 h)
    · refine .later _ _ x (by simpa using hS) (by simpa using hT) ⟨y, ?_, by simpa using h2⟩ ?_ ?_
      · rw [← Finset.coe_insert]; simpa using h1
      · intro z h4 h5
        rw [← Finset.coe_insert, Finset.mem_coe] at h4
        rw [← Finset.coe_insert, hasLine_coe]
        exact (h3 z h4 (by simpa using h5)).1
      · intro z h4 h5
        rw [← Finset.coe_insert, Finset.mem_coe] at h4
        rw [← Finset.coe_insert, ← Finset.coe_insert]
        exact (h3 z h4 (by simpa using h5)).2.wins

theorem force_start : Force 4 ∅ ∅ := by decide +kernel

/-- Four points that contain no line leave a line. -/
theorem four7 : ∀ S : Finset (Fin 7), S.card = 4 → ¬ Line7 S → ∃ l, ∀ x, I7 x l ↔ x ∉ S := by
  decide +kernel

theorem two7 : ∀ S : Finset (Fin 7), Line7 S ∨ Line7 Sᶜ := by decide +kernel

theorem four_points (S : Set (Pt (ZMod 2))) (h4 : S.ncard = 4) (h : ¬ HasLine On S) :
    ∃ l, ∀ x, On x l ↔ x ∉ S := by
  classical
  obtain ⟨e, f, hef⟩ := exists_seven
  have h5 : (e ⁻¹' S).toFinset.card = 4 := by
    rw [← Set.ncard_eq_toFinset_card', ← h4, ← e.image_symm_eq_preimage,
      Set.ncard_image_of_injective _ e.symm.injective]
  rw [hasLine_transfer e f hef, ← Set.coe_toFinset (e ⁻¹' S), hasLine_coe] at h
  obtain ⟨l, hl⟩ := four7 _ h5 h
  refine ⟨f l, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [hef, hl]
  simp

theorem no_draw (S : Set (Pt (ZMod 2))) : HasLine On S ∨ HasLine On Sᶜ := by
  classical
  obtain ⟨e, f, hef⟩ := exists_seven
  rw [hasLine_transfer e f hef, hasLine_transfer e f hef, Set.preimage_compl,
    ← Set.coe_toFinset (e ⁻¹' S), ← Finset.coe_compl, hasLine_coe, hasLine_coe]
  exact two7 _

theorem first_wins : Wins (On (K := ZMod 2)) ∅ ∅ := by
  obtain ⟨e, f, hef⟩ := exists_seven
  simpa using wins_transfer e f hef force_start.wins

/-! ### The plane with thirteen points -/

instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- One vector of each point of the plane over the field with three elements. The first six are those
of the problem. -/
def thirteen : Fin 13 → Fin 3 → ZMod 3 :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 2, 0], ![0, 1, 2], ![1, 0, 2], ![0, 1, 1], ![1, 1, 1],
    ![1, 1, 0], ![1, 0, 1], ![1, 1, 2], ![1, 2, 1], ![1, 2, 2]]

theorem thirteen_ne : ∀ i, thirteen i ≠ 0 := by decide

theorem exists_thirteen : ∃ (e : Fin 13 ≃ Pt (ZMod 3)) (f : Fin 13 ≃ Ln (ZMod 3)),
    (∀ i, e i = mk (ZMod 3) (thirteen i) (thirteen_ne i)) ∧
    (∀ j, (f j).1 = eqn (thirteen j)) ∧
    ∀ i j, On (e i) (f j) ↔ thirteen j ⬝ᵥ thirteen i = 0 :=
  exists_list thirteen thirteen_ne (by decide +kernel) (by decide +kernel)

/-- The six points of the first player. -/
def six : Set (Pt (ZMod 3)) :=
  {mk (ZMod 3) ![1, 0, 0] (by decide), mk (ZMod 3) ![0, 1, 0] (by decide),
    mk (ZMod 3) ![0, 0, 1] (by decide), mk (ZMod 3) ![1, 2, 0] (by decide),
    mk (ZMod 3) ![0, 1, 2] (by decide), mk (ZMod 3) ![1, 0, 2] (by decide)}

theorem mem_six {e : Fin 13 ≃ Pt (ZMod 3)}
    (he : ∀ i, e i = mk (ZMod 3) (thirteen i) (thirteen_ne i)) (i : Fin 13) :
    e i ∈ six ↔ i.val < 6 := by
  have h : six = e '' {i | i.val < 6} := by
    have h1 : {i : Fin 13 | i.val < 6} = {0, 1, 2, 3, 4, 5} := by
      ext i; revert i; decide
    rw [h1]
    simp only [Set.image_insert_eq, Set.image_singleton, he]
    rfl
  rw [h, e.injective.mem_set_image]
  rfl

/-- The claim `m8`. -/
theorem certificate :
    -- seven points: if four points contain no line, the other three are the points of a line
    (∀ S : Set (Pt (ZMod 2)), S.ncard = 4 → ¬ HasLine On S → ∃ l, ∀ x, On x l ↔ x ∉ S) ∧
    -- for every partition into two sets one of them contains a line
    (∀ S : Set (Pt (ZMod 2)), HasLine On S ∨ HasLine On Sᶜ) ∧
    -- the player who begins can force to be the first with a line
    Wins (On (K := ZMod 2)) ∅ ∅ ∧
    -- thirteen points and lines, four points on each line
    (Nat.card (Pt (ZMod 3)) = 13 ∧ Nat.card (Ln (ZMod 3)) = 13 ∧
      ∀ l : Ln (ZMod 3), Nat.card {p : Pt (ZMod 3) // On p l} = 4) ∧
    -- the six points contain no line and meet every line, and so the other seven contain no line
    (six.ncard = 6 ∧ sixᶜ.ncard = 7 ∧ ¬ HasLine On six ∧ (∀ l, ∃ x ∈ six, On x l) ∧
      ¬ HasLine On sixᶜ) ∧
    -- the four points of `x = 0`
    (∀ l : Ln (ZMod 3), (∀ v, v ∈ l.1 ↔ v 0 = 0) → ∀ p, On p l ↔
      p = mk (ZMod 3) ![0, 1, 0] (by decide) ∨ p = mk (ZMod 3) ![0, 0, 1] (by decide) ∨
      p = mk (ZMod 3) ![0, 1, 2] (by decide) ∨ p = mk (ZMod 3) ![0, 1, 1] (by decide)) ∧
    -- the four points of `x + y + z = 0`
    (∀ l : Ln (ZMod 3), (∀ v, v ∈ l.1 ↔ v 0 + v 1 + v 2 = 0) → ∀ p, On p l ↔
      p = mk (ZMod 3) ![1, 2, 0] (by decide) ∨ p = mk (ZMod 3) ![0, 1, 2] (by decide) ∨
      p = mk (ZMod 3) ![1, 0, 2] (by decide) ∨ p = mk (ZMod 3) ![1, 1, 1] (by decide)) ∧
    -- the fourth points belong to the other player
    mk (ZMod 3) ![0, 1, 1] (by decide) ∉ six ∧ mk (ZMod 3) ![1, 1, 1] (by decide) ∉ six := by
  obtain ⟨e, f, he, hf, hef⟩ := exists_thirteen
  have hm := mem_six he
  have c13 : Nat.card (Pt (ZMod 3)) = 13 := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have : Finite (Pt (ZMod 3)) := Finite.of_equiv _ e
  have c6 : six.ncard = 6 := by
    have h : six = e '' ((Finset.univ.filter fun i : Fin 13 => i.val < 6 : Finset _) : Set _) := by
      ext p
      obtain ⟨i, rfl⟩ := e.surjective p
      rw [hm, e.injective.mem_set_image]
      simp
    rw [h, Set.ncard_image_of_injective _ e.injective, Set.ncard_coe_finset]
    decide
  have meets : ∀ l, ∃ x ∈ six, On x l := by
    intro l
    obtain ⟨j, rfl⟩ := f.surjective l
    have h : ∀ j : Fin 13, ∃ i : Fin 13, i.val < 6 ∧ thirteen j ⬝ᵥ thirteen i = 0 := by
      decide +kernel
    obtain ⟨i, h1, h2⟩ := h j
    exact ⟨e i, (hm i).2 h1, (hef i j).2 h2⟩
  have pts : ∀ (l : Ln (ZMod 3)) (i : Fin 13), On (e i) l ↔ thirteen i ∈ l.1 := by
    intro l i
    rw [he]
    exact (isPt_mk _).on_iff l
  refine ⟨four_points, no_draw, first_wins, ⟨c13, ?_, ?_⟩, ⟨c6, ?_, ?_, meets, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro l
    obtain ⟨j, rfl⟩ := f.surjective l
    rw [← Nat.card_congr (e.subtypeEquiv (p := fun i => thirteen j ⬝ᵥ thirteen i = 0)
      fun i => (hef i j).symm), Nat.card_eq_fintype_card]
    revert j
    decide +kernel
  · have := Set.ncard_add_ncard_compl six
    omega
  · rintro ⟨l, hl⟩
    obtain ⟨j, rfl⟩ := f.surjective l
    have h : ∀ j : Fin 13, ∃ i : Fin 13, ¬ i.val < 6 ∧ thirteen j ⬝ᵥ thirteen i = 0 := by
      decide +kernel
    obtain ⟨i, h1, h2⟩ := h j
    exact h1 ((hm i).1 (hl _ ((hef i j).2 h2)))
  · rintro ⟨l, hl⟩
    obtain ⟨x, h1, h2⟩ := meets l
    exact hl x h2 h1
  · intro l hl p
    obtain ⟨i, rfl⟩ := e.surjective p
    have h : ∀ i : Fin 13, thirteen i 0 = 0 ↔ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 6 := by decide
    rw [pts, hl, h, ← e.injective.eq_iff (b := 1), ← e.injective.eq_iff (b := 2),
      ← e.injective.eq_iff (b := 4), ← e.injective.eq_iff (b := 6), he 1, he 2, he 4, he 6]
    rfl
  · intro l hl p
    obtain ⟨i, rfl⟩ := e.surjective p
    have h : ∀ i : Fin 13, thirteen i 0 + thirteen i 1 + thirteen i 2 = 0 ↔
        i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 7 := by decide
    rw [pts, hl, h, ← e.injective.eq_iff (b := 3), ← e.injective.eq_iff (b := 4),
      ← e.injective.eq_iff (b := 5), ← e.injective.eq_iff (b := 7), he 3, he 4, he 5, he 7]
    rfl
  · have := (hm 6).not.2 (by decide)
    rwa [he] at this
  · have := (hm 7).not.2 (by decide)
    rwa [he] at this

end Arche.Developments.HalfOfGlass.Claim8
