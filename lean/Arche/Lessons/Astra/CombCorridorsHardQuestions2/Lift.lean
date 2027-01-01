import Arche.Lessons.Astra.CombCorridorsHardQuestions2.Four
import Arche.Lessons.Astra.CombCorridorsHardQuestions2.Table

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions2.Lift

open Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Rooms
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Patch
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cost
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Segment

open Arche.Lessons.Astra.CombCorridorsHardQuestions2
open Sum

variable {I : Type} {K : Block I} {t s : Port → ℕ}

/-- A walk starting and ending at the two indicated neighbours of u.
This also fixes the direction, with the path initially ending at z. -/
def Passage (K : Block I) (m : ℕ) :=
  ∃ P Q L, IsRoom (plug triangle K) (.inl 0) (.inr (K.pin 0)) P ∧
    IsRoom (plug triangle K) (.inl 0) (.inr (K.pin 0)) Q ∧
    P.getLast? = some (.inl 2) ∧ Q.getLast? = some (.inl 1) ∧
    Steps (Door (plug triangle K) (.inl 0)) unitCost P L Q m

/-- Only the walk part of the insertion rule is needed here. Keep the two
outside endpoints and the exact charge, for every choice of host. -/
def Carries (K : Block I) (t s : Port → ℕ) : Prop :=
  ∀ (O : Type) [Finite O] (H : Host O), Cubic (old H) →
    ∀ (u : O) (v : O ⊕ Unit), (old H).Adj (.inl u) v →
      ∀ (P Q : Outside H point u v) (L : List (O ⊕ Unit)) (m : ℕ),
      Steps (Door (old H) (.inl u)) (cost H t s) P.val L Q.val m →
        ∃ (Z W : Outside H K u v) (M : List (O ⊕ I)),
          (∃ x : O, P.val.getLast? = some (inl x) ∧ Z.val.getLast? = some (inl x)) ∧
          (∃ y : O, Q.val.getLast? = some (inl y) ∧ W.val.getLast? = some (inl y)) ∧
          Walk H K u Z.val M W.val m

theorem charges [Finite I] (e : Exact K) :
    ∃ t s, (∀ p, 1 ≤ t p) ∧ (Subsingleton I → ∀ p, t p = 1 ∧ s p = 0) ∧ Carries K t s := by
  obtain ⟨t, s, pos, init, rule⟩ := Insert.certificate e
  refine ⟨t, s, pos, init, ?_⟩
  intro O _ H c u v d P Q L m steps
  obtain ⟨f, hf, lift⟩ := (rule O H c).2.2 u v d
  obtain ⟨x, p, z⟩ := (hf P).2
  obtain ⟨y, q, w⟩ := (hf Q).2
  obtain ⟨M, walk, _⟩ := lift P Q L m steps
  exact ⟨f P, f Q, M, ⟨x, p, z⟩, ⟨y, q, w⟩, walk⟩

private def start : Outside triangle point 0 (k Port) :=
  ⟨Four.word 0, ⟨⟨Four.tour 0, rfl⟩, rfl⟩, 2, rfl⟩

private def stop : Outside triangle point 0 (k Port) :=
  ⟨Four.word 1, ⟨⟨Four.tour 1, rfl⟩, rfl⟩, 1, rfl⟩

private theorem one (t s : Port → ℕ) :
    Steps (Door (old triangle) (.inl 0)) (cost triangle t s) start.val [k Port] stop.val
      (t 0) := by
  have d : Door (old triangle) (.inl 0) start.val (k Port) stop.val :=
    ⟨⟨[inl 0], [inl 1, inl 2], rfl, rfl, by decide, inl 2, rfl, ⟨2,rfl,rfl⟩⟩, by decide⟩
  have entry0 : entry triangle start.val = 0 :=
    entry_small (H := triangle) (p := 0) (A := [0]) rfl [1,2]
  have h := Steps.cons (cost := cost triangle t s) d (.nil _) (by simp)
  rwa [cost_pass start.property.2, entry0, Nat.add_zero] at h

/-- The through charge is measured by the one step in K₄. -/
theorem through (h : Carries K t s) : Passage K (t 0) := by
  obtain ⟨P,Q,L,⟨x,hx,p⟩,⟨y,hy,q⟩,r⟩ := h Port triangle Four.four_cubic 0 (k Port)
    ⟨0,rfl,rfl⟩ start stop _ _ (one t s)
  obtain rfl : (2 : Port) = x := Sum.inl.inj (Option.some.inj hx)
  obtain rfl : (1 : Port) = y := Sum.inl.inj (Option.some.inj hy)
  have orient (Z : Outside triangle K 0 (k Port)) :
      IsRoom (plug triangle K) (inl 0) (inr (K.pin 0)) Z.val := by
    obtain ⟨i, hi, hz⟩ := start_in_piece Z.property.1
    obtain rfl : (0 : Port) = i := hi
    exact ⟨Z.property.1.1, hz⟩
  exact ⟨P.val, Q.val, L, orient P, orient Q, p, q, r⟩

/-- Relabeling vertices preserves both the entire reversed suffix and the
prohibition on using the same pivot twice in succession. -/
private theorem relabel {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V ≃ W) (edge : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    {u : V} {P L Q : List V} {m : ℕ} (h : Steps (Door G u) unitCost P L Q m) :
    Steps (Door H (f u)) unitCost (P.map f) (L.map f) (Q.map f) m := by
  induction h with
  | nil => exact .nil _
  | @cons P T Q x xs n d _ avoid ih =>
    refine .cons ?_ ih ?_
    · refine ⟨?_, fun he => d.2 (f.injective he)⟩
      obtain ⟨A, B, rfl, rfl, len, w, last, adj⟩ := d.1
      refine ⟨A.map f, B.map f, ?_, ?_, by simpa using len, f w, ?_, edge _ _ adj⟩
      · simp
      · simp
      · simpa using Slice.lm f last
    · cases xs with
      | nil => simp
      | cons y ys =>
        exact fun e => avoid (congrArg some (f.injective (Option.some.inj e)))

/-- The lower two layers described as (triangle + six) + K, or triangle + (six + K). -/
private abbrev assocI (I : Type) := Equiv.sumAssoc Port (Fin 6) I

private theorem assoc_edge (K : Block I) (x y : (Port ⊕ Fin 6) ⊕ I)
    (h : (plug nested K).Adj x y) :
    (plug triangle (wrap K)).Adj (assocI I x) (assocI I y) := by
  rcases x with (a|b)|i <;> rcases y with (c|d)|j
  · exact h
  · obtain ⟨p,hp,hq⟩ := h
    exact ⟨p,hp,congrArg Sum.inl hq⟩
  · obtain ⟨p,hp,_⟩ := h
    contradiction
  · obtain ⟨p,hp,hq⟩ := h
    exact ⟨p,hp,congrArg Sum.inl hq⟩
  · exact h
  · obtain ⟨p,hp,hq⟩ := h
    exact ⟨p,Sum.inr.inj hp,hq⟩
  · obtain ⟨p,hp,_⟩ := h
    contradiction
  · obtain ⟨p,hp,hq⟩ := h
    exact ⟨p,Sum.inr.inj hp,hq⟩
  · exact h

private theorem assoc_room (K : Block I) (Z : Outside nested K (.inl 0) (.inl (.inr 0))) :
    IsRoom (plug triangle (wrap K)) (inl 0) (inr ((wrap K).pin 0)) (Z.val.map (assocI I)) := by
  obtain ⟨⟨⟨tour, head⟩, next⟩, _⟩ := Z.property
  have hn : Z.val.tail.head? = some (inl (inr 0)) := by
    cases h : Z.val.tail.head? with
    | none => rw [h] at next; contradiction
    | some a =>
      rw [h] at next
      cases a with
      | inl z => exact congrArg some (congrArg Sum.inl (Sum.inl.inj (Option.some.inj next)))
      | inr i => simp [proj] at next
  refine ⟨⟨⟨tour.simple.map (assocI I).injective, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x
    obtain ⟨a,rfl⟩ := (assocI I).surjective x
    exact List.mem_map.mpr ⟨a, tour.all a, rfl⟩
  · exact (List.isChain_map _).mpr (tour.path.imp (fun {_ _} a => assoc_edge K _ _ a))
  · exact Slice.hm (assocI I) head
  · rw [← List.map_tail]
    exact Slice.hm (assocI I) hn

/-- Each of the two visits through D costs tₐ. All other charges are retained. -/
theorem twice (h : Carries K t s) : Passage (wrap K) (8 + s 2 + 2 * t 0) := by
  obtain ⟨P,Q,L,⟨x,hx,p⟩,⟨y,hy,q⟩,r⟩ := h Table.O nested Table.cubic
    (.inl 0) (.inl (.inr 0)) ⟨0,rfl,rfl⟩ Table.first Table.last _ _ (Table.ten t s)
  obtain rfl : (inl 2 : Table.O) = x := Sum.inl.inj (Option.some.inj hx)
  obtain rfl : (inl 1 : Table.O) = y := Sum.inl.inj (Option.some.inj hy)
  exact ⟨_, _, _, assoc_room K P, assoc_room K Q, Slice.lm (assocI I) p,
    Slice.lm (assocI I) q, relabel (assocI I) (assoc_edge K) r⟩

end Arche.Lessons.Astra.CombCorridorsHardQuestions2.Lift
