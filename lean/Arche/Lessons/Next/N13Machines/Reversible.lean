import Arche.Lessons.Next.N13Machines.Runs
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic

/-! A machine that can be run backwards, and the walk through a house
(x.logic.machines.reversible). -/
namespace Arche.Lessons.Next.N13Machines.Reversible
open Arche.Lessons.Next.N13Machines.Shared
open Arche.Lessons.Next.N13Machines.Runs (successor endless finitelyMany occurring)

/-! ### Part (a) -/
section
variable {C : Type*} {s : Sys C}

/-- Step 1. No configuration occurs twice. The induction on the smaller time `i` is the choice of
the smallest `i`. -/
lemma noRepetition (inj : ∀ c c' d, s c = some d → s c' = some d → c = c') {c₀ : C}
    (start : ∀ c, s c ≠ some c₀) (i : ℕ) :
    ∀ j d, i < j → Steps s i c₀ d → Steps s j c₀ d → False := by
  induction i with
  | zero =>
    intro j d l hi hj
    cases hi
    cases hj with
    | zero => omega
    | succ _ hs => exact start _ hs
  | succ i ih =>
    intro j d l hi hj
    cases hi with
    | succ hi hs =>
      cases hj with
      | zero => omega
      | succ hj hs' => exact ih _ _ (by omega) hi (inj _ _ _ hs hs' ▸ hj)

/-- Steps 1 and 2. -/
theorem stops [Finite C] (inj : ∀ c c' d, s c = some d → s c' = some d → c = c') {c₀ : C}
    (start : ∀ c, s c ≠ some c₀) : Halts s c₀ := by
  have fin : (occurring s c₀).Finite := Set.toFinite _
  rcases finitelyMany fin.encard_eq_coe_toFinset_card with ⟨d, hd⟩ | ⟨-, i, j, d, l, -, hi, hj⟩
  · exact ⟨d, _, hd⟩
  · exact (noRepetition inj start i j d l hi hj).elim
end

/-! ### Part (b) -/

/-- A house with the rooms `R` and the doors `E`. A place is a room `some r` or the garden `none`.
Each door joins two different places, and no room has more than two doors. Two rooms may be joined
by two doors, and several doors may lead to the garden. -/
structure House (R E : Type*) where
  ends : E → Sym2 (Option R)
  different : ∀ e, ¬ (ends e).IsDiag
  two : ∀ r, {e | some r ∈ ends e}.encard ≤ 2

variable {R E : Type*} (H : House R E)

/-- `(e, x)`: one has just come through the door `e` to the place `x`. From a room one goes on
through a door `e' ≠ e` of this room to the place on its other side. From the garden one does not go
on. -/
def House.Go (c d : E × Option R) : Prop :=
  ∃ r, c.2 = some r ∧ d.1 ≠ c.1 ∧ H.ends d.1 = s(some r, d.2)

open Classical in
/-- The walk as a system: one goes on if this is possible. -/
noncomputable def House.walk : Sys (E × Option R) := fun c =>
  if h : ∃ d, H.Go c d then some h.choose else none

variable {H}

/-- Among three doors of a room two are equal. -/
lemma among {r : R} {e f g : E} (he : some r ∈ H.ends e) (hf : some r ∈ H.ends f)
    (hg : some r ∈ H.ends g) (n : e ≠ f) : g = e ∨ g = f := by
  by_contra k
  push Not at k
  have sub : ({e, f, g} : Set E) ⊆ {e | some r ∈ H.ends e} := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have := (Set.encard_le_encard sub).trans (H.two r)
  rw [Set.encard_eq_three.mpr ⟨e, f, g, n, k.1.symm, k.2.symm, rfl⟩] at this
  exact absurd this (by decide)

/-- The two sides of a door are different. -/
lemma sides {e : E} {x y : Option R} (h : H.ends e = s(x, y)) : x ≠ y := fun k =>
  H.different e (by rw [h, k]; exact rfl)

/-- The other side of a door is determined. -/
lemma other {e : E} {x y z : Option R} (h : H.ends e = s(x, y)) (k : H.ends e = s(x, z)) :
    y = z := Sym2.congr_right.mp (h.symm.trans k)

/-- The walk does what the rule says; there is never a choice, since a room has at most two doors
and one of them is the door by which one came in. For this, `c.1` must be a door of the room. -/
lemma walk_go {c d : E × Option R} (h : H.walk c = some d) : H.Go c d := by
  unfold House.walk at h
  split at h
  · next k => cases h; exact k.choose_spec
  · cases h

lemma go_unique {c d d' : E × Option R} (hc : c.2 ∈ H.ends c.1) (h : H.Go c d) (k : H.Go c d') :
    d = d' := by
  obtain ⟨r, hr, n, he⟩ := h
  obtain ⟨r', hr', n', he'⟩ := k
  cases Option.some.inj (hr.symm.trans hr')
  have : d'.1 = d.1 := (among (hr ▸ hc) (by simp [he]) (by simp [he']) n.symm).resolve_left n'
  exact Prod.ext this.symm (other he (this ▸ he'))

lemma walk_iff {c d : E × Option R} (hc : c.2 ∈ H.ends c.1) : H.walk c = some d ↔ H.Go c d := by
  refine ⟨walk_go, fun h => ?_⟩
  have k : ∃ d, H.Go c d := ⟨d, h⟩
  have : H.walk c = some k.choose := dite_eq_left k
  rw [this, go_unique hc k.choose_spec h]

/-- One always stands behind the door through which one has just come. -/
lemma walk_door {t : ℕ} {c d : E × Option R} (hc : c.2 ∈ H.ends c.1) (h : Steps H.walk t c d) :
    d.2 ∈ H.ends d.1 := by
  cases h with
  | zero => exact hc
  | succ _ hs => obtain ⟨r, -, -, he⟩ := walk_go hs; simp [he]

/-- Step 3, the main part. The time `j` is that of the first room that is entered a second time: up
to then every room was entered only once (`first`). -/
lemma once {e₀ : E} {r₀ : R} (h₀ : H.ends e₀ = s(none, some r₀)) (j : ℕ) :
    ∀ i e e' r, i < j → Steps H.walk i (e₀, some r₀) (e, some r) →
      Steps H.walk j (e₀, some r₀) (e', some r) → False := by
  induction j using Nat.strong_induction_on with
  | _ j first =>
  intro i e e' r l hi hj
  have door := fun {t d} => walk_door (H := H) (t := t) (d := d) (c := (e₀, some r₀)) (by simp [h₀])
  -- on the first visit one came in by `e` and went out by the other door `f`
  obtain ⟨⟨f, y⟩, hs, hf⟩ := successor hi hj l
  obtain ⟨_, hr, nf, ef⟩ := walk_go hs
  cases hr
  dsimp only at nf ef
  -- the second time one comes in by `e'` from the room `q`
  cases hj with
  | zero => omega
  | @succ j _ d _ hj' hs' =>
  obtain ⟨g, x⟩ := d
  obtain ⟨q, hq, ng, eq⟩ := walk_go hs'
  dsimp only at hq ng eq
  subst hq
  have mf : some r ∈ H.ends f := by rw [ef]; exact Sym2.mem_mk_left _ _
  have me' : some r ∈ H.ends e' := by rw [eq]; exact Sym2.mem_mk_right _ _
  have eq' : H.ends e' = s(some r, some q) := eq.trans Sym2.eq_swap
  rcases among (door hi) mf me' nf.symm with rfl | rfl
  · -- one comes in by the same door as the first time
    cases hi with
    | zero =>
      -- on the other side of this door is the garden
      have := other (h₀.trans Sym2.eq_swap) eq'
      cases this
    | @succ i _ d _ hi' hs'' =>
      -- one has left `q` by this door twice
      obtain ⟨g', x'⟩ := d
      obtain ⟨p, hp, -, ep⟩ := walk_go hs''
      dsimp only at hp ep
      subst hp
      have := other (ep.trans Sym2.eq_swap) eq'
      cases this
      exact first j (by omega) i g' g _ (by omega) hi' hj'
  · -- one comes in by the door by which one went out: `q` was entered by it at the time `i + 1`
    have := other ef eq'
    subst this
    rcases Nat.lt_trichotomy (i + 1) j with k | k | k
    · exact first j (by omega) (i + 1) _ g q k hf hj'
    · subst k
      exact ng (congrArg Prod.fst (hf.unique hj'))
    · obtain rfl : i = j := by omega
      exact sides eq (congrArg Prod.snd (hi.unique hj')).symm

/-- Where the walk ends: in the garden, or in a room without another door. -/
lemma final {e : E} {x : Option R} (h : H.walk (e, x) = none) :
    x = none ∨ ∃ r, x = some r ∧ ∀ e', some r ∈ H.ends e' → e' = e := by
  rcases x with _ | r
  · exact .inl rfl
  · refine .inr ⟨r, rfl, fun e' he' => ?_⟩
    by_contra n
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp he'
    have k : ∃ d, H.Go (e, some r) d := ⟨(e', y), r, rfl, n, hy⟩
    have : H.walk (e, some r) = some k.choose := dite_eq_left k
    rw [h] at this; cases this

/-- x.logic.machines.reversible.solution, (b). One goes in from the garden through the door `e₀`
into the room `r₀`. Then no room is entered twice, and the walk ends in the garden or in a room with
only one door. -/
theorem house [Finite R] (H : House R E) {e₀ : E} {r₀ : R} (h₀ : H.ends e₀ = s(none, some r₀)) :
    (∀ i j e e' r, Steps H.walk i (e₀, some r₀) (e, some r) →
      Steps H.walk j (e₀, some r₀) (e', some r) → i = j) ∧
    ∃ e x, StopsAt H.walk (e₀, some r₀) (e, x) ∧
      (x = none ∨ ∃ r, x = some r ∧ {e' | some r ∈ H.ends e'} = {e}) := by
  have one : ∀ i j e e' r, Steps H.walk i (e₀, some r₀) (e, some r) →
      Steps H.walk j (e₀, some r₀) (e', some r) → i = j := by
    intro i j e e' r hi hj
    rcases lt_trichotomy i j with l | l | l
    · exact (once h₀ j i e e' r l hi hj).elim
    · exact l
    · exact (once h₀ i j e' e r l hj hi).elim
  refine ⟨one, ?_⟩
  -- there are finitely many rooms, so the walk ends
  have ends : Halts H.walk (e₀, some r₀) := by
    by_contra h
    have rooms : ∀ t, ∃ p : E × R, Steps H.walk t (e₀, some r₀) (p.1, some p.2) := fun t => by
      obtain ⟨⟨e, x⟩, hd⟩ := endless.mp h t
      obtain ⟨d', hd'⟩ := endless.mp h (t + 1)
      obtain ⟨_, hs, -⟩ := successor hd hd' (Nat.lt_succ_self t)
      obtain ⟨r, hr, -⟩ := walk_go hs
      dsimp only at hr
      subst hr
      exact ⟨(e, r), hd⟩
    choose p hp using rooms
    exact not_injective_infinite_finite (fun t => (p t).2) fun i j k =>
      one i j _ (p j).1 _ (hp i) (by have := hp j; dsimp only at k; rwa [← k] at this)
  obtain ⟨⟨e, x⟩, t, ht, hx⟩ := ends
  refine ⟨e, x, ⟨t, ht, hx⟩, (final hx).imp_right ?_⟩
  rintro ⟨r, rfl, h⟩
  refine ⟨r, rfl, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, h⟩⟩
  exact walk_door (c := (e₀, some r₀)) (by simp [h₀]) ht

/-- x.logic.machines.reversible.solution, both parts. In (b) the first clause says that the walk
follows the rule: from a room one goes on to `d` exactly if `d` lies behind the other door. -/
theorem reversible :
    (∀ (C : Type*) [Finite C] (s : Sys C),
      (∀ c c' d, s c = some d → s c' = some d → c = c') →
        ∀ c₀, (∀ c, s c ≠ some c₀) → Halts s c₀) ∧
    (∀ (R E : Type*) [Finite R] (H : House R E) (e₀ : E) (r₀ : R),
      H.ends e₀ = s(none, some r₀) →
      (∀ t c d, Steps H.walk t (e₀, some r₀) c → (H.walk c = some d ↔ H.Go c d)) ∧
      (∀ i j e e' r, Steps H.walk i (e₀, some r₀) (e, some r) →
        Steps H.walk j (e₀, some r₀) (e', some r) → i = j) ∧
      ∃ e x, StopsAt H.walk (e₀, some r₀) (e, x) ∧
        (x = none ∨ ∃ r, x = some r ∧ {e' | some r ∈ H.ends e'} = {e})) :=
  ⟨fun _ _ _ inj _ start => stops inj start, fun _ _ _ H _ _ h₀ =>
    ⟨fun _ _ _ h => walk_iff (walk_door (by simp [h₀]) h), house H h₀⟩⟩

end Arche.Lessons.Next.N13Machines.Reversible
