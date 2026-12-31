import Arche.Lessons.Astra.CombCorridorsHardQuestions3.Rooms
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions3.Cycles

open Rooms
open scoped Classical

variable {k : ℕ} {V : Type*} {G : SimpleGraph V} {u v : V}

abbrev Ordering (k : ℕ) (G : SimpleGraph V) :=
  {e : Fin (k + 3) ≃ V // ∀ i, G.Adj (e i) (e (i + 1))}

noncomputable instance [Finite V] : Fintype (Ordering k G) := Fintype.ofFinite _

noncomputable def edgeSet (c : Ordering k G) : Finset (Sym2 V) :=
  Finset.univ.image fun i => s(c.val i, c.val (i + 1))

/-- Count a Hamilton cycle by its undirected edges, independent of start and direction. -/
noncomputable def cyclesThrough [Finite V] (k : ℕ) (G : SimpleGraph V) (u v : V) :
    Finset (Finset (Sym2 V)) :=
  (Finset.univ.image (edgeSet (k := k) (G := G))).filter fun E => s(u, v) ∈ E

private theorem next_val (i : Fin (k + 3)) (hi : i.val + 1 < k + 3) :
    (i + 1 : Fin (k + 3)).val = i.val + 1 := by
  rw [Fin.val_add]
  change (i.val + 1) % (k + 3) = i.val + 1
  exact Nat.mod_eq_of_lt hi

private theorem last_next : last k + 1 = (0 : Fin (k + 3)) := by
  apply Fin.ext
  rw [Fin.val_add]
  change (k + 2 + 1) % (k + 3) = 0
  exact Nat.mod_self _

private def close (p : ClosedRoom k G u v) : Ordering k G := by
  refine ⟨p.val.val, fun i => ?_⟩
  by_cases h : i.val + 1 < k + 3
  · exact p.val.property.2.2 i (i + 1) (next_val i h)
  · have hl : i = last k := Fin.ext (by change i.val = k + 2; omega)
    rw [hl, last_next]
    simpa only [p.val.property.1] using p.property

private def openAtAnchors (c : Ordering k G) (h0 : c.val 0 = u) (h1 : c.val 1 = v) :
    ClosedRoom k G u v := by
  refine ⟨⟨c.val, h0, h1, ?_⟩, ?_⟩
  · intro i j hj
    have h : i.val + 1 < k + 3 := hj ▸ j.isLt
    have he : j = i + 1 := Fin.ext (hj.trans (next_val i h).symm)
    exact he ▸ c.property i
  · simpa only [last_next, h0] using c.property (last k)

private def shift (c : Ordering k G) (j : Fin (k + 3)) : Ordering k G :=
  ⟨(Equiv.addRight j).trans c.val, fun i => by
    change G.Adj (c.val (i + j)) (c.val ((i + 1) + j))
    rw [show i + 1 + j = i + j + 1 by abel]
    exact c.property (i + j)⟩

private def backwards (c : Ordering k G) (a : Fin (k + 3)) : Ordering k G :=
  ⟨(show Equiv.Perm (Fin (k + 3)) from
    (show Function.Involutive (fun i : Fin (k + 3) => a - i) by
      intro i
      change a - (a - i) = i
      abel).toPerm _).trans c.val, fun i => by
    change G.Adj (c.val (a - i)) (c.val (a - (i + 1)))
    rw [show a - i = (a - (i + 1)) + 1 by abel]
    exact (c.property (a - (i + 1))).symm⟩

private theorem edgeSet_shift (c : Ordering k G) (j : Fin (k + 3)) :
    edgeSet (shift c j) = edgeSet c := by
  classical
  ext E
  simp only [edgeSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i + j, ?_⟩
    change s(c.val (i + j), c.val (i + 1 + j)) = E at hi
    rwa [show i + 1 + j = i + j + 1 by abel] at hi
  · rintro ⟨i, hi⟩
    refine ⟨i - j, ?_⟩
    change s(c.val (i - j + j), c.val (i - j + 1 + j)) = E
    rwa [show i - j + j = i by abel, show i - j + 1 + j = i + 1 by abel]

private theorem edgeSet_backwards (c : Ordering k G) (a : Fin (k + 3)) :
    edgeSet (backwards c a) = edgeSet c := by
  classical
  ext E
  simp only [edgeSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨a - (i + 1), ?_⟩
    change s(c.val (a - i), c.val (a - (i + 1))) = E at hi
    rwa [show a - (i + 1) + 1 = a - i by abel, Sym2.eq_swap]
  · rintro ⟨i, hi⟩
    refine ⟨a - (i + 1), ?_⟩
    change s(c.val (a - (a - (i + 1))), c.val (a - (a - (i + 1) + 1))) = E
    rwa [show a - (a - (i + 1)) = i + 1 by abel,
      show a - (a - (i + 1) + 1) = i by abel, Sym2.eq_swap]

private theorem close_image [Finite V] :
    Finset.univ.image (fun p : ClosedRoom k G u v => edgeSet (close p)) =
      cyclesThrough k G u v := by
  classical
  ext E
  simp only [cyclesThrough, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨⟨close p, rfl⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
    change s(p.val.val 0, p.val.val (0 + 1)) = s(u, v)
    rw [zero_add, p.val.property.1, p.val.property.2.1]
  · rintro ⟨⟨c, rfl⟩, h⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    rcases Sym2.eq_iff.mp hj with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have h0 : (shift c j).val 0 = u := by
        change c.val (0 + j) = u
        simpa only [zero_add] using hu
      have h1 : (shift c j).val 1 = v := by
        change c.val (1 + j) = v
        simpa only [add_comm 1 j] using hv
      exact ⟨openAtAnchors (shift c j) h0 h1, edgeSet_shift c j⟩
    · have h0 : (backwards c (j + 1)).val 0 = u := by
        change c.val (j + 1 - 0) = u
        simpa only [sub_zero] using hu
      have h1 : (backwards c (j + 1)).val 1 = v := by
        change c.val (j + 1 - 1) = v
        simpa only [add_sub_cancel_right] using hv
      exact ⟨openAtAnchors (backwards c (j + 1)) h0 h1, edgeSet_backwards c (j + 1)⟩

private theorem close_injective :
    Function.Injective (fun p : ClosedRoom k G u v => edgeSet (close p)) := by
  classical
  intro p q he
  change edgeSet (close p) = edgeSet (close q) at he
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  have hall (n : ℕ) (hn : n < k + 3) :
      p.val.val ⟨n, hn⟩ = q.val.val ⟨n, hn⟩ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact p.val.property.1.trans q.val.property.1.symm
      | 1 => exact p.val.property.2.1.trans q.val.property.2.1.symm
      | n + 2 =>
        let i : Fin (k + 3) := ⟨n + 1, by omega⟩
        let prev : Fin (k + 3) := ⟨n, by omega⟩
        have hnext : i + 1 = ⟨n + 2, hn⟩ := Fin.ext (next_val i hn)
        have hprev : prev + 1 = i := Fin.ext (next_val prev (show n + 1 < k + 3 by omega))
        have hi : p.val.val i = q.val.val i := ih (n + 1) (by omega) i.isLt
        have hp : p.val.val prev = q.val.val prev := ih n (by omega) prev.isLt
        have hm : s(p.val.val i, p.val.val (i + 1)) ∈ edgeSet (close p) :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        rw [he] at hm
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
        change s(q.val.val j, q.val.val (j + 1)) = s(p.val.val i, p.val.val (i + 1)) at hj
        rcases Sym2.eq_iff.mp hj with ⟨hj, hh⟩ | ⟨hh, hj⟩
        · have hj' : j = i := q.val.val.injective (hj.trans hi)
          simpa only [hj', hnext] using hh.symm
        · have hj' : j + 1 = i := q.val.val.injective (hj.trans hi)
          have hjp : j = prev := add_right_cancel (hj'.trans hprev.symm)
          have heq : prev = i + 1 := p.val.val.injective (hp.trans (hjp ▸ hh))
          have hval := congrArg Fin.val (heq.trans hnext)
          change n = n + 2 at hval
          omega
  intro i
  exact hall i.val i.isLt

theorem cycle_count [Finite V] :
    (cyclesThrough k G u v).card = Fintype.card (ClosedRoom k G u v) := by
  classical
  rw [← close_image, Finset.card_image_of_injective _ close_injective, Finset.card_univ]

theorem even_hamiltonCyclesThrough [Fintype V] (G : SimpleGraph V) (u v : V)
    (_huv : G.Adj u v) (_hsize : 3 ≤ Fintype.card V)
    (ho : ∀ w, w ≠ u → w ≠ v → Odd (G.degree w)) :
    Even (cyclesThrough (Fintype.card V - 3) G u v).card := by
  rw [cycle_count]
  exact even_closedRooms ho

private def triangleRoom : ClosedRoom 0 (⊤ : SimpleGraph (Fin 3)) 0 1 := by
  refine ⟨⟨Equiv.refl _, rfl, rfl, ?_⟩, ?_⟩
  · intro i j h
    simp only [SimpleGraph.top_adj, Equiv.refl_apply]
    intro he
    subst j
    omega
  · decide

private theorem triangleRoom_unique (p : ClosedRoom 0 (⊤ : SimpleGraph (Fin 3)) 0 1) :
    p = triangleRoom := by
  have h0 := p.val.property.1
  have h1 := p.val.property.2.1
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · change p.val.val 2 = 2
    have hz : p.val.val 2 ≠ 0 := by
      intro h
      have := p.val.val.injective (h.trans h0.symm)
      contradiction
    have ho : p.val.val 2 ≠ 1 := by
      intro h
      have := p.val.val.injective (h.trans h1.symm)
      contradiction
    exact (show ∀ x : Fin 3, x ≠ 0 → x ≠ 1 → x = 2 by decide) _ hz ho

theorem triangle_counterexample :
    (∀ w : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree w = 2) ∧
    ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v →
      (cyclesThrough 0 (⊤ : SimpleGraph (Fin 3)) u v).card = 1 := by
  classical
  constructor
  · intro w
    exact SimpleGraph.complete_graph_degree w
  · intro u v huv
    have h01 : (cyclesThrough 0 (⊤ : SimpleGraph (Fin 3)) 0 1).card = 1 := by
      rw [cycle_count]
      exact Fintype.card_eq_one_iff.mpr ⟨triangleRoom, triangleRoom_unique⟩
    rw [cycle_count] at h01 ⊢
    let e : Equiv.Perm (Fin 3) := (Equiv.swap 0 u).trans (Equiv.swap ((Equiv.swap 0 u) 1) v)
    have he0 : e 0 = u := by
      have hne : (Equiv.swap 0 u) 1 ≠ u := by
        intro h
        have hz : (Equiv.swap 0 u) 0 = u := Equiv.swap_apply_left _ _
        exact (by decide : (1 : Fin 3) ≠ 0) ((Equiv.swap 0 u).injective (h.trans hz.symm))
      simpa only [e, Equiv.trans_apply, Equiv.swap_apply_left] using
        Equiv.swap_apply_of_ne_of_ne hne.symm ((SimpleGraph.top_adj _ _).mp huv)
    have he1 : e 1 = v := Equiv.swap_apply_left _ _
    let mapRoom {a b : Fin 3} (f : Equiv.Perm (Fin 3)) (p :
        ClosedRoom 0 (⊤ : SimpleGraph (Fin 3)) a b) :
        ClosedRoom 0 (⊤ : SimpleGraph (Fin 3)) (f a) (f b) := by
      refine ⟨⟨p.val.val.trans f, congrArg f p.val.property.1, congrArg f p.val.property.2.1,
        fun i j h => (SimpleGraph.top_adj _ _).mpr
          (f.injective.ne ((SimpleGraph.top_adj _ _).mp (p.val.property.2.2 i j h)))⟩,
        (SimpleGraph.top_adj _ _).mpr (f.injective.ne ((SimpleGraph.top_adj _ _).mp p.property))⟩
    have hinj : Function.Injective (mapRoom (a := u) (b := v) e.symm) := by
      intro p q h
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply e.symm.injective
      change (mapRoom e.symm p).val.val i = (mapRoom e.symm q).val.val i
      exact congrArg (fun r => r.val.val i) h
    have he0' : e.symm u = 0 := e.symm_apply_eq.mpr he0.symm
    have he1' : e.symm v = 1 := e.symm_apply_eq.mpr he1.symm
    have hle := Fintype.card_le_of_injective _ hinj
    rw [he0', he1', h01] at hle
    have hpos : 0 < Fintype.card (ClosedRoom 0 (⊤ : SimpleGraph (Fin 3)) u v) := by
      apply Fintype.card_pos_iff.mpr
      exact ⟨he0 ▸ he1 ▸ mapRoom e triangleRoom⟩
    omega

private def completeSixRoom : Room 3 (⊤ : SimpleGraph (Fin 6)) 0 1 := by
  refine ⟨Equiv.refl _, rfl, rfl, ?_⟩
  intro i j h
  apply (SimpleGraph.top_adj _ _).mpr
  intro he
  change i = j at he
  subst j
  omega

theorem three_doors :
    (roomGraph 3 (⊤ : SimpleGraph (Fin 6)) 0 1).degree completeSixRoom = 3 := by
  rw [degree_eq]
  have hd : (⊤ : SimpleGraph (Fin 6)).degree (completeSixRoom.val (last 3)) = 5 :=
    SimpleGraph.complete_graph_degree _
  have ha : (⊤ : SimpleGraph (Fin 6)).Adj (completeSixRoom.val (last 3)) 0 :=
    (SimpleGraph.top_adj _ _).mpr (by decide)
  rw [ite_eq_left ha, ← SimpleGraph.ncard_neighborSet]
  rw [← SimpleGraph.ncard_neighborSet] at hd
  exact congrArg (· - 2) hd

universe u

theorem solution :
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (u v : V),
      G.Adj u v → 3 ≤ Fintype.card V →
      (∀ w, w ≠ u → w ≠ v → Odd (G.degree w)) →
      Even (cyclesThrough (Fintype.card V - 3) G u v).card) ∧
    (∀ w : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree w = 2) ∧
    ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v →
      (cyclesThrough 0 (⊤ : SimpleGraph (Fin 3)) u v).card = 1 :=
  ⟨fun G u v huv hsize ho => even_hamiltonCyclesThrough G u v huv hsize ho,
    triangle_counterexample⟩

end Arche.Lessons.Astra.CombCorridorsHardQuestions3.Cycles
