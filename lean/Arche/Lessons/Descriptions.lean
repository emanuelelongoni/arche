import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Descriptions: "the F is G"

Certificates for the cluster `logic-descriptions`: the proofs of `logic.descriptions.denials`,
`logic.descriptions.presupposed`, `logic.descriptions.stand-ins` and `logic.descriptions.pointing`, and
the witnesses against `logic.descriptions.false-middle` and `logic.descriptions.false-is-itself`.
A property of the elements of `M` is a map `M → Prop`. The type `M` may be empty.
The examples in the definitions are `the_examples` (`logic.descriptions.the`), `king_example`
(`logic.descriptions.gap`) and `division_example` (`logic.descriptions.stand-in`).
-/

set_option autoImplicit false

namespace Arche.Lessons.Descriptions

universe u

variable {M : Type u}

/-! ### The definitions -/

/-- Exactly one element is `F`: there is an `x` with `F x` such that every `y` with `F y` is `x`. -/
def ExactlyOne (F : M → Prop) : Prop := ∃ x, F x ∧ ∀ y, F y → y = x

/-- "The `F` is `G`" in Russell's reading. -/
def The (F G : M → Prop) : Prop := ∃ x, F x ∧ (∀ y, F y → y = x) ∧ G x

/-- The narrow denial: exactly one element is `F`, and it is not `G`. -/
def Narrow (F G : M → Prop) : Prop := ∃ x, F x ∧ (∀ y, F y → y = x) ∧ ¬ G x

/-- The wide denial: it is not so that exactly one element is `F` and that it is `G`. -/
def Wide (F G : M → Prop) : Prop := ¬ ∃ x, F x ∧ (∀ y, F y → y = x) ∧ G x

/-- "Exactly one", as the text explains it, is Mathlib's `∃!`. -/
theorem exactlyOne_iff (F : M → Prop) : ExactlyOne F ↔ ∃! x, F x := Iff.rfl

/-- The three claims in "the `F` is `G`": at least one element is `F`, at most one is, and one that is
`F` is also `G`. -/
theorem the_iff_three (F G : M → Prop) :
    The F G ↔ (∃ x, F x) ∧ (∀ x y, F x → F y → x = y) ∧ ∃ x, F x ∧ G x := by
  constructor
  · rintro ⟨x, hx, h, hG⟩
    exact ⟨⟨x, hx⟩, fun y z hy hz => (h y hy).trans (h z hz).symm, x, hx, hG⟩
  · rintro ⟨-, h, x, hx, hG⟩
    exact ⟨x, hx, fun y hy => h y x hy hx, hG⟩

/-- If `x` is the only element that is `F`, then "the `F` is `G`" says that `x` is `G`. -/
theorem the_iff_of_only {F : M → Prop} {x : M} (hx : F x) (h : ∀ y, F y → y = x) (G : M → Prop) :
    The F G ↔ G x := by
  constructor
  · rintro ⟨y, hy, -, hG⟩
    exact h y hy ▸ hG
  · exact fun hG => ⟨x, hx, h, hG⟩

/-- The same for the narrow denial, which is "the `F` is not-`G`". -/
theorem narrow_iff_of_only {F : M → Prop} {x : M} (hx : F x) (h : ∀ y, F y → y = x)
    (G : M → Prop) : Narrow F G ↔ ¬ G x :=
  the_iff_of_only hx h fun y => ¬ G y

theorem The.exactlyOne {F G : M → Prop} (h : The F G) : ExactlyOne F :=
  let ⟨x, hx, h, _⟩ := h
  ⟨x, hx, h⟩

theorem Narrow.exactlyOne {F G : M → Prop} (h : Narrow F G) : ExactlyOne F :=
  let ⟨x, hx, h, _⟩ := h
  ⟨x, hx, h⟩

/-- Two different elements that are `F` exclude that exactly one is. -/
theorem not_exactlyOne_of_two {F : M → Prop} {x y : M} (hx : F x) (hy : F y) (hxy : x ≠ y) :
    ¬ ExactlyOne F :=
  fun ⟨_, _, h⟩ => hxy ((h x hx).trans (h y hy).symm)

/-- The example in `logic.descriptions.the`: in `ℤ`, "the solution of `x + 3 = 5` is even" is true.
"The solution of `x * x = 1` is odd" is false, although every solution is odd, because the solutions are
exactly the two different numbers `1` and `-1`. -/
theorem the_examples :
    The (fun x : ℤ => x + 3 = 5) (fun x => Even x) ∧
    ¬ The (fun x : ℤ => x * x = 1) (fun x => Odd x) ∧
    (∀ x : ℤ, x * x = 1 → Odd x) ∧
    (∀ x : ℤ, x * x = 1 ↔ x = 1 ∨ x = -1) ∧ (1 : ℤ) ≠ -1 := by
  have two : ∀ x : ℤ, x * x = 1 ↔ x = 1 ∨ x = -1 := fun x => mul_self_eq_one_iff
  refine ⟨⟨2, by norm_num, fun y hy => by linarith, by decide⟩, fun h => ?_, fun x hx => ?_, two,
    by decide⟩
  · exact not_exactlyOne_of_two (F := fun x : ℤ => x * x = 1) (x := 1) (y := -1)
      (by norm_num) (by norm_num) (by decide) h.exactlyOne
  · rcases (two x).1 hx with rfl | rfl <;> decide

/-! ### The two denials -/

/-- **logic.descriptions.denials.proof.** With `S = The F G`, `N = Narrow F G`, `W = Wide F G`:
Step 1 of the proof (what `S` and `N` need); (a) `S` and `N` are not both true, and `N` gives `W`;
(b) exactly one of `S` and `W` is true; (c) if not exactly one element is `F`, then `S` and `N` are false
and `W` is true, for every `G`; (d) `N` and `W` have the same truth value if and only if exactly one
element is `F`, and `S` or `N` is true if and only if exactly one element is `F`. -/
theorem denials (F G : M → Prop) :
    ((The F G ↔ ExactlyOne F ∧ ∀ x, F x → G x) ∧
      (Narrow F G ↔ ExactlyOne F ∧ ∀ x, F x → ¬ G x)) ∧
    (¬ (The F G ∧ Narrow F G) ∧ (Narrow F G → Wide F G)) ∧
    ((The F G ∨ Wide F G) ∧ ¬ (The F G ∧ Wide F G)) ∧
    (¬ ExactlyOne F → ∀ G' : M → Prop, ¬ The F G' ∧ ¬ Narrow F G' ∧ Wide F G') ∧
    ((Narrow F G ↔ Wide F G) ↔ ExactlyOne F) ∧
    (The F G ∨ Narrow F G ↔ ExactlyOne F) := by
  -- Step 1
  have s1 : ∀ G' : M → Prop, The F G' ↔ ExactlyOne F ∧ ∀ x, F x → G' x := by
    intro G'
    constructor
    · rintro ⟨x, hx, h, hG⟩
      exact ⟨⟨x, hx, h⟩, fun y hy => (h y hy).symm ▸ hG⟩
    · rintro ⟨⟨x, hx, h⟩, hG⟩
      exact ⟨x, hx, h, hG x hx⟩
  -- Step 2
  have s2 : ¬ ExactlyOne F → ∀ G' : M → Prop, ¬ The F G' ∧ ¬ Narrow F G' ∧ Wide F G' :=
    fun h G' => ⟨fun hS => h hS.exactlyOne, fun hN => h hN.exactlyOne,
      fun hS => h (The.exactlyOne (G := G') hS)⟩
  -- Step 3
  have s3 : ExactlyOne F →
      (The F G ∨ Narrow F G) ∧ ¬ (The F G ∧ Narrow F G) ∧ (Narrow F G ↔ Wide F G) := by
    rintro ⟨x, hx, h⟩
    have hS := the_iff_of_only hx h G
    have hN := narrow_iff_of_only hx h G
    have hW : Wide F G ↔ ¬ G x := not_congr hS
    rw [hS, hN, hW]
    exact ⟨Classical.em _, fun h => h.2 h.1, Iff.rfl⟩
  -- Step 4
  refine ⟨⟨s1 G, s1 fun x => ¬ G x⟩, ?_, ⟨Classical.em _, fun h => h.2 h.1⟩, s2, ?_, ?_⟩
  · by_cases h : ExactlyOne F
    · exact ⟨(s3 h).2.1, (s3 h).2.2.1⟩
    · exact ⟨fun h' => (s2 h G).1 h'.1, fun _ => (s2 h G).2.2⟩
  · refine ⟨fun h => ?_, fun h => (s3 h).2.2⟩
    by_contra h'
    exact (s2 h' G).2.1 (h.2 (s2 h' G).2.2)
  · exact ⟨fun h => h.elim The.exactlyOne Narrow.exactlyOne, fun h => (s3 h).1⟩

/-- **logic.descriptions.false-middle.witness.** The claim is false; in `ℤ` no number has the square `-1`,
and for `F x := x * x = -1` and `G x := 0 < x` both sentences are false; for `F x := x * x = 1` the
numbers `1` and `-1` are `F`, not exactly one number is `F`, and both sentences are false.
On every `M`, both are false for every `G` if no element is `F`, or if two different ones are. -/
theorem false_middle :
    (¬ ∀ (M : Type u) (F G : M → Prop), The F G ∨ Narrow F G) ∧
    ((∀ x : ℤ, x * x ≠ -1) ∧
      ¬ The (fun x : ℤ => x * x = -1) (fun x => 0 < x) ∧
      ¬ Narrow (fun x : ℤ => x * x = -1) (fun x => 0 < x)) ∧
    (((1 : ℤ) * 1 = 1 ∧ (-1 : ℤ) * -1 = 1) ∧ ¬ ExactlyOne (fun x : ℤ => x * x = 1) ∧
      ¬ The (fun x : ℤ => x * x = 1) (fun x => 0 < x) ∧
      ¬ Narrow (fun x : ℤ => x * x = 1) (fun x => 0 < x)) ∧
    ∀ (M : Type u) (F : M → Prop), ((∀ x, ¬ F x) ∨ ∃ x y, F x ∧ F y ∧ x ≠ y) →
      ∀ G : M → Prop, ¬ The F G ∧ ¬ Narrow F G := by
  have none : ∀ x : ℤ, x * x ≠ -1 := fun x h => by have := mul_self_nonneg x; linarith
  have h0 : ¬ ExactlyOne (fun x : ℤ => x * x = -1) := fun ⟨x, hx, _⟩ => none x hx
  have h2 : ¬ ExactlyOne (fun x : ℤ => x * x = 1) :=
    not_exactlyOne_of_two (x := 1) (y := -1) (by norm_num) (by norm_num) (by decide)
  have gen : ∀ (M : Type u) (F : M → Prop), ((∀ x, ¬ F x) ∨ ∃ x y, F x ∧ F y ∧ x ≠ y) →
      ∀ G : M → Prop, ¬ The F G ∧ ¬ Narrow F G := by
    intro M F h G
    have h' : ¬ ExactlyOne F := by
      rcases h with h | ⟨x, y, hx, hy, hxy⟩
      · exact fun ⟨x, hx, _⟩ => h x hx
      · exact not_exactlyOne_of_two hx hy hxy
    exact ⟨fun h => h' h.exactlyOne, fun h => h' h.exactlyOne⟩
  refine ⟨fun h => ?_, ⟨none, fun h => h0 h.exactlyOne, fun h => h0 h.exactlyOne⟩,
    ⟨⟨by norm_num, by norm_num⟩, h2, fun h => h2 h.exactlyOne, fun h => h2 h.exactlyOne⟩, gen⟩
  have := gen (ULift.{u} ℤ) (fun x => x.down * x.down = -1) (.inl fun x => none x.down)
    fun x => 0 < x.down
  exact (h _ _ _).elim this.1 this.2

/-! ### Sentences with gaps -/

section Gaps

variable {Ω : Type u}

/-- A sentence with gaps: `some true` is `1`, `some false` is `0`, and `none` is `*`. -/
abbrev Gapped (Ω : Type u) : Type u := Ω → Option Bool

/-- The denial: false where `S` is true, true where `S` is false, neither where `S` is neither. -/
def deny (S : Gapped Ω) : Gapped Ω := fun w =>
  match S w with
  | some true => some false
  | some false => some true
  | none => none

/-- The value `*` does not occur. -/
def NoGap (S : Gapped Ω) : Prop := ∀ w, S w ≠ none

/-- `S` presupposes `P`: `S w ≠ *` holds only for `w ∈ P`. -/
def Presupposes (S : Gapped Ω) (P : Set Ω) : Prop := ∀ w, S w ≠ none → w ∈ P

theorem deny_true (S : Gapped Ω) (w : Ω) : deny S w = some true ↔ S w = some false := by
  unfold deny; rcases S w with _ | _ | _ <;> simp

theorem deny_ne_none (S : Gapped Ω) (w : Ω) : deny S w ≠ none ↔ S w ≠ none := by
  unfold deny; rcases S w with _ | _ | _ <;> simp

/-- `S w ≠ *` means that `S` is true in `w` or its denial is. -/
theorem ne_none_iff (S : Gapped Ω) (w : Ω) :
    S w ≠ none ↔ S w = some true ∨ deny S w = some true := by
  rw [deny_true]; rcases S w with _ | _ | _ <;> simp

/-- **logic.descriptions.presupposed.proof.** (a) `S` presupposes `P` if and only if `P` holds wherever `S`
is true and wherever the denial of `S` is true; (b) if `S` has no gap and presupposes `P`, then `P` is
everything; (c) a sentence that presupposes `P` is neither true nor false outside `P`, and for every `P`
and all values `1`, `0` on `P` there is exactly one sentence that presupposes `P` and has these values. -/
theorem presupposed :
    (∀ (S : Gapped Ω) (P : Set Ω), Presupposes S P ↔
      (∀ w, S w = some true → w ∈ P) ∧ ∀ w, deny S w = some true → w ∈ P) ∧
    (∀ (S : Gapped Ω) (P : Set Ω), NoGap S → Presupposes S P → P = Set.univ) ∧
    (∀ (S : Gapped Ω) (P : Set Ω), Presupposes S P →
      ∀ w, w ∉ P → S w ≠ some true ∧ S w ≠ some false) ∧
    ∀ (P : Set Ω) (v : P → Bool),
      ∃! S : Gapped Ω, Presupposes S P ∧ ∀ w : P, S w = some (v w) := by
  -- outside `P` there is only the gap
  have out : ∀ (S : Gapped Ω) (P : Set Ω), Presupposes S P → ∀ w, w ∉ P → S w = none :=
    fun S P h w hw => by_contra fun h' => hw (h w h')
  refine ⟨fun S P => ?_, fun S P h hP => Set.eq_univ_of_forall fun w => hP w (h w),
    fun S P h w hw => by simp [out S P h w hw], fun P v => ?_⟩
  · unfold Presupposes
    constructor
    · exact fun h => ⟨fun w hw => h w ((ne_none_iff S w).2 (.inl hw)),
        fun w hw => h w ((ne_none_iff S w).2 (.inr hw))⟩
    · exact fun h w hw => ((ne_none_iff S w).1 hw).elim (h.1 w) (h.2 w)
  · classical
    refine ⟨fun w => if hw : w ∈ P then some (v ⟨w, hw⟩) else none, ⟨fun w hw => ?_, fun w => ?_⟩,
      fun S hS => funext fun w => ?_⟩
    · by_contra h
      exact hw (dite_eq_right h)
    · exact dite_eq_left w.2
    · by_cases hw : w ∈ P
      · simpa [hw] using hS.2 ⟨w, hw⟩
      · simpa [hw] using out S P hS.1 w hw

end Gaps

/-- The situations of the example: no king, one king who is bald, one king who is not bald. -/
inductive Country : Type
  | noKing
  | bald
  | notBald

/-- "The king is bald": neither, true, false. -/
def kingIsBald : Gapped Country
  | .noKing => none
  | .bald => some true
  | .notBald => some false

/-- The example in `logic.descriptions.gap`: the sentence and its denial both presuppose that there is a
king. The denial is neither, false and true in the three situations. -/
theorem king_example :
    Presupposes kingIsBald {w | w ≠ .noKing} ∧ Presupposes (deny kingIsBald) {w | w ≠ .noKing} ∧
    deny kingIsBald .noKing = none ∧ deny kingIsBald .bald = some false ∧
    deny kingIsBald .notBald = some true := by
  have h : Presupposes kingIsBald {w | w ≠ .noKing} := by
    rintro w hw rfl
    exact hw rfl
  exact ⟨h, fun w hw => h w ((deny_ne_none _ w).1 hw), rfl, rfl, rfl⟩

/-! ### Stand-ins -/

/-- A choice of stand-ins on `M`: a map from the properties to `M` that gives the only element that is
`F`, if there is exactly one. Nothing is demanded for other properties. -/
structure StandIn (M : Type u) where
  /-- The element `e(F)`. -/
  pick : (M → Prop) → M
  /-- If `x` is the only element that is `F`, then `e(F) = x`. -/
  pick_eq : ∀ (F : M → Prop) (x : M), F x → (∀ y, F y → y = x) → pick F = x

open Classical in
/-- The choice of stand-ins that gives `d` to every property without exactly one element. -/
noncomputable def agree (d : M) : StandIn M where
  pick F := if h : ExactlyOne F then h.choose else d
  pick_eq F x hx h := by
    have h1 : ExactlyOne F := ⟨x, hx, h⟩
    rw [dite_eq_left h1]
    exact h _ h1.choose_spec.1

theorem agree_pick (d : M) {F : M → Prop} (h : ¬ ExactlyOne F) : (agree d).pick F = d := dite_eq_right h

/-- There is a choice of stand-ins on `M` if and only if `M` is not empty. -/
theorem nonempty_standIn : Nonempty (StandIn M) ↔ Nonempty M :=
  ⟨fun ⟨e⟩ => ⟨e.pick fun _ => False⟩, fun ⟨d⟩ => ⟨agree d⟩⟩

open Classical in
/-- Change the agreement for the one property `F`, which does not have exactly one element. -/
noncomputable def StandIn.change (e : StandIn M) (F : M → Prop) (hF : ¬ ExactlyOne F) (u : M) :
    StandIn M where
  pick F' := if F' = F then u else e.pick F'
  pick_eq F' x hx h := by
    have hne : F' ≠ F := by
      rintro rfl
      exact hF ⟨x, hx, h⟩
    rw [ite_eq_right hne]
    exact e.pick_eq F' x hx h

theorem StandIn.change_pick (e : StandIn M) {F : M → Prop} (hF : ¬ ExactlyOne F) (u : M) :
    (e.change F hF u).pick F = u ∧ ∀ F', F' ≠ F → (e.change F hF u).pick F' = e.pick F' :=
  ⟨ite_eq_left rfl, fun _ h => ite_eq_right h⟩

/-- **logic.descriptions.stand-ins.proof.** For every choice `e` and all `F`, `G`: (a) if exactly one
element is `F`, then `G (e F)` is true if and only if "the `F` is `G`" is; (b) exactly one of `G (e F)` and
`¬ G (e F)` is true; (c) "the `F` is `G`" gives `G (e F)`, and the converse fails in `ℤ` for
`F x := x * x = -1`, `G x := x = 0` and the agreement on `0`; (d) if not exactly one element is `F`, some
element is `G` and some is not, then there are `e₁`, `e₂`, equal to `e` at all properties but `F`, with
`G (e₁ F)` true and `G (e₂ F)` false. -/
theorem stand_ins :
    (∀ (e : StandIn M) (F G : M → Prop),
      (ExactlyOne F → (G (e.pick F) ↔ The F G)) ∧
      ((G (e.pick F) ∨ ¬ G (e.pick F)) ∧ ¬ (G (e.pick F) ∧ ¬ G (e.pick F))) ∧
      (The F G → G (e.pick F)) ∧
      (¬ ExactlyOne F → (∃ u, G u) → (∃ v, ¬ G v) →
        ∃ e₁ e₂ : StandIn M, G (e₁.pick F) ∧ ¬ G (e₂.pick F) ∧
          ∀ F', F' ≠ F → e₁.pick F' = e.pick F' ∧ e₂.pick F' = e.pick F')) ∧
    ((agree (0 : ℤ)).pick (fun x => x * x = -1) = 0 ∧
      ¬ The (fun x : ℤ => x * x = -1) (fun x => x = 0)) := by
  -- Step 1
  have s1 : ∀ (e : StandIn M) (F G : M → Prop), ExactlyOne F → (G (e.pick F) ↔ The F G) := by
    rintro e F G ⟨x, hx, h⟩
    rw [e.pick_eq F x hx h, the_iff_of_only hx h G]
  have h0 : ¬ ExactlyOne (fun x : ℤ => x * x = -1) := fun ⟨x, hx, _⟩ => false_middle.{0}.2.1.1 x hx
  refine ⟨fun e F G => ⟨s1 e F G, ⟨Classical.em _, fun h => h.2 h.1⟩,
    fun h => (s1 e F G h.exactlyOne).2 h, ?_⟩, agree_pick 0 h0, fun h => h0 h.exactlyOne⟩
  -- Step 4
  rintro hF ⟨u, hu⟩ ⟨v, hv⟩
  have h1 := e.change_pick hF u
  have h2 := e.change_pick hF v
  exact ⟨e.change F hF u, e.change F hF v, by rwa [h1.1], by rwa [h2.1],
    fun F' h => ⟨h1.2 F' h, h2.2 F' h⟩⟩

/-- The example in `logic.descriptions.stand-in`, in every field `K`: for `b ≠ 0` exactly one `x` has
`x * b = a`; for `b = 0` this is not so, whatever `a` is; and the choice of stand-ins that agrees on `0`
gives the quotient `a / b` of Mathlib, in which `a / 0 = 0`. -/
theorem division_example (K : Type u) [Field K] :
    (∀ a b : K, b ≠ 0 → ExactlyOne fun x => x * b = a) ∧
    (∀ a : K, ¬ ExactlyOne fun x => x * 0 = a) ∧
    (∀ a b : K, (agree (0 : K)).pick (fun x => x * b = a) = a / b) ∧ ∀ a : K, a / 0 = 0 := by
  have h1 : ∀ a b : K, b ≠ 0 → a / b * b = a ∧ ∀ y, y * b = a → y = a / b :=
    fun a b hb => ⟨div_mul_cancel₀ a hb, fun y hy => (eq_div_iff hb).2 hy⟩
  have h2 : ∀ a : K, ¬ ExactlyOne fun x => x * 0 = a := by
    rintro a ⟨x, hx, h⟩
    have ha : a = 0 := by rw [← hx, mul_zero]
    have all : ∀ y : K, y * 0 = a := fun y => by rw [ha, mul_zero]
    exact zero_ne_one ((h 0 (all 0)).trans (h 1 (all 1)).symm)
  refine ⟨fun a b hb => ⟨a / b, h1 a b hb⟩, h2, fun a b => ?_, div_zero⟩
  by_cases hb : b = 0
  · subst hb
    rw [agree_pick 0 (h2 a), div_zero]
  · exact (agree 0).pick_eq _ _ (h1 a b hb).1 (h1 a b hb).2

/-- **logic.descriptions.false-is-itself.witness.** The claim is false, and it fails on every `M` that has a
choice of stand-ins; in `ℚ` no number has `x * 0 = 1`, so `e(F)` is not `F` for every choice `e`; the
agreement on `0` gives `1 / 0 = 0`, and `(1 / 0) * 0 = 0 ≠ 1`; in `ℤ` the numbers `1` and `-1` solve
`x * x = 1`, and the agreement on `0` gives `0`, which does not solve it. If exactly one element is `F`,
then `e(F)` is `F`. -/
theorem false_is_itself :
    (¬ ∀ (M : Type u) (e : StandIn M) (F : M → Prop), F (e.pick F)) ∧
    (∀ (M : Type u) (e : StandIn M), ∃ F : M → Prop, ¬ F (e.pick F)) ∧
    ((∀ x : ℚ, x * 0 ≠ 1) ∧ (∀ e : StandIn ℚ, e.pick (fun x => x * 0 = 1) * 0 ≠ 1) ∧
      (agree (0 : ℚ)).pick (fun x => x * 0 = 1) = 1 / 0 ∧ (1 / 0 : ℚ) = 0 ∧
      (1 / 0 : ℚ) * 0 = 0 ∧ (0 : ℚ) ≠ 1) ∧
    (((1 : ℤ) * 1 = 1 ∧ (-1 : ℤ) * -1 = 1) ∧ (agree (0 : ℤ)).pick (fun x => x * x = 1) = 0 ∧
      (0 : ℤ) * 0 ≠ 1) ∧
    ∀ (M : Type u) (e : StandIn M) (F : M → Prop), ExactlyOne F → F (e.pick F) := by
  have none : ∀ x : ℚ, x * 0 ≠ 1 := fun x => by rw [mul_zero]; exact zero_ne_one
  refine ⟨fun h => h (ULift ℤ) (agree ⟨0⟩) fun _ => False, fun M e => ⟨fun _ => False, id⟩,
    ⟨none, fun e => none _, (division_example ℚ).2.2.1 1 0, div_zero 1, mul_zero _, zero_ne_one⟩,
    ⟨⟨by norm_num, by norm_num⟩, agree_pick 0 false_middle.{0}.2.2.1.2.1, by norm_num⟩, ?_⟩
  rintro M e F ⟨x, hx, h⟩
  rwa [e.pick_eq F x hx h]

/-- When it is certain that `e(F)` is `F`: this holds for every choice of stand-ins if and only if exactly
one element is `F` or every element is. -/
theorem always_itself_iff (F : M → Prop) :
    (∀ e : StandIn M, F (e.pick F)) ↔ ExactlyOne F ∨ ∀ x, F x := by
  constructor
  · intro h
    by_contra! h'
    obtain ⟨h1, v, hv⟩ := h'
    exact hv (agree_pick v h1 ▸ h (agree v))
  · rintro (h | h) e
    · exact false_is_itself.2.2.2.2 M e F h
    · exact h _

/-! ### Describing and pointing -/

/-- **logic.descriptions.pointing.proof.** (a) If `a` is the only element that is `F`, then "the `F` is `G`"
and `G a` have the same truth value for every `G`; (b) if `a` is not the only element that is `F`, or is not
`F`, then for `G x := x = a` the sentence `G a` is true and "the `F` is `G`" is false; (c) if exactly one
element is `F` and it is not `a`, then each of the four combinations of truth values occurs. -/
theorem pointing (F : M → Prop) (a : M) :
    (F a → (∀ y, F y → y = a) → ∀ G : M → Prop, The F G ↔ G a) ∧
    (¬ (F a ∧ ∀ y, F y → y = a) →
      (∃ G : M → Prop, G a ∧ ¬ The F G) ∧ ¬ The F fun x => x = a) ∧
    (ExactlyOne F → ¬ F a → ∀ p q : Prop, ∃ G : M → Prop, (The F G ↔ p) ∧ (G a ↔ q)) := by
  -- Step 2
  have s2 : ¬ (F a ∧ ∀ y, F y → y = a) → ¬ The F fun x => x = a := by
    rintro h ⟨x, hx, hF, rfl⟩
    exact h ⟨hx, hF⟩
  refine ⟨fun ha h G => the_iff_of_only ha h G, fun h => ⟨⟨fun x => x = a, rfl, s2 h⟩, s2 h⟩, ?_⟩
  -- Step 3, with the four properties of the text
  rintro ⟨b, hb, h⟩ ha p q
  have hab : a ≠ b := fun e => ha (e ▸ hb)
  by_cases hp : p <;> by_cases hq : q
  · exact ⟨fun _ => True, by simp [the_iff_of_only hb h, hp], by simp [hq]⟩
  · exact ⟨fun x => x = b, by simp [the_iff_of_only hb h, hp], by simp [hab, hq]⟩
  · exact ⟨fun x => x = a, by simp [the_iff_of_only hb h, hab.symm, hp], by simp [hq]⟩
  · exact ⟨fun _ => False, by simp [the_iff_of_only hb h, hp], by simp [hq]⟩

end Arche.Lessons.Descriptions
