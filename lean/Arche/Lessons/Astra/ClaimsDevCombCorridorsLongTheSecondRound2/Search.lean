import Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Shared

/-! Finite enumeration with an ordered first edge, linked to the undirected cycle count. -/

namespace Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Search

open Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Shared Arche.Lessons.Astra.CombCorridorsHardQuestions3.Rooms Arche.Lessons.Astra.CombCorridorsHardQuestions3.Cycles

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every step extends the path by one fresh adjacent vertex. The last must
close at the original start u. -/
def tails (u : V) : ℕ → V → List V → Finset (List V)
  | 0, v, _ => if G.Adj v u then {[]} else ∅
  | n+1, v, seen =>
    Finset.univ.biUnion fun x =>
      if G.Adj v x ∧ x ∉ seen then (tails u n x (x :: seen)).image (x :: ·) else ∅

theorem mem_tails (u : V) (n : ℕ) (v : V) (seen xs : List V) :
    xs ∈ tails G u n v seen ↔
      xs.length = n ∧ xs.Nodup ∧ (∀ y ∈ xs, y ∉ seen) ∧
        (v :: xs).IsChain G.Adj ∧ G.Adj ((v :: xs).getLastD v) u := by
  induction n generalizing v seen xs with
  | zero =>
    cases xs <;> by_cases he : G.Adj v u <;> simp [tails,he]
  | succ n ih =>
    cases xs with
    | nil =>
      simp only [tails, Finset.mem_biUnion, Finset.mem_univ, true_and, List.length_nil,
        Nat.zero_ne_add_one, false_and, iff_false]
      rintro ⟨x,h⟩
      split at h <;> simp at h
    | cons x xs =>
      have step : x :: xs ∈ tails G u (n+1) v seen ↔
          (G.Adj v x ∧ x ∉ seen) ∧ xs ∈ tails G u n x (x :: seen) := by
        rw [tails, Finset.mem_biUnion]
        constructor
        · rintro ⟨y,_,h⟩
          split at h
          · rename_i ok
            obtain ⟨ys,hys,e⟩ := Finset.mem_image.mp h
            obtain ⟨rfl,rfl⟩ := List.cons.inj e
            exact ⟨ok,hys⟩
          · simp at h
        · rintro ⟨ok,h⟩
          exact ⟨x,Finset.mem_univ _,by rw [ite_eq_left ok]; exact Finset.mem_image_of_mem _ h⟩
      rw [step,ih]
      simp only [List.length_cons,Nat.succ.injEq,List.nodup_cons,
        List.mem_cons,List.isChain_cons_cons,List.getLastD_cons]
      grind

/-- All complete closed paths written from u towards v, without a repeated final u. -/
def words (k : ℕ) (u v : V) :=
  (tails G u (k+1) v [u,v]).image (fun xs => u :: v :: xs)

lemma mem_words {u v : V} (he : G.Adj u v) (k : ℕ) (p : List V) :
    p ∈ words G k u v ↔ p.length = k + 3 ∧ p.Nodup ∧
      p.take 2 = [u,v] ∧ p.IsChain G.Adj ∧ G.Adj (p.getLastD u) u := by
  have ne := he.ne
  cases p with
  | nil => simp [words]
  | cons a t =>
    cases t with
    | nil => simp [words]
    | cons b xs =>
      simp only [words,Finset.mem_image,List.cons.injEq]
      have hlast : (u :: v :: xs).getLastD u = (v :: xs).getLastD v := by
        simp only [List.getLastD_cons]
      constructor
      · rintro ⟨ys,hy,rfl,rfl,rfl⟩
        obtain ⟨hl,hd,hfresh,hc,ha⟩ := (mem_tails G _ _ _ _ _).mp hy
        refine ⟨by simp [hl],?_,rfl,List.isChain_cons_cons.mpr ⟨he,hc⟩,hlast.symm ▸ ha⟩
        simp only [List.nodup_cons,List.mem_cons]
        exact ⟨not_or.mpr ⟨ne,fun h => hfresh u h (by simp)⟩,fun h => hfresh v h (by simp),hd⟩
      · rintro ⟨hl,hd,heads,hc,ha⟩
        have h : [a,b] = [u,v] := heads
        simp only [List.cons.injEq] at h
        obtain ⟨rfl,rfl,_⟩ := h
        refine ⟨xs,?_,rfl,rfl,rfl⟩
        apply (mem_tails G _ _ _ _ _).mpr
        simp only [List.nodup_cons,List.mem_cons] at hd
        refine ⟨by simp only [List.length_cons] at hl; omega,hd.2.2,?_,
          (List.isChain_cons_cons.mp hc).2,hlast ▸ ha⟩
        intro y hy
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        grind

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma last_entry {k : ℕ} (f : Fin (k+3) → V) (u : V) :
    (List.ofFn f).getLastD u = f (last k) := by
  have ne : List.ofFn f ≠ [] := by simp
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne, List.getLast_ofFn]
  rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma anchors {k : ℕ} (f : Fin (k+3) → V) (u v : V) :
    (List.ofFn f).take 2 = [u,v] ↔ f 0 = u ∧ f 1 = v := by
  rw [List.ofFn_succ, List.ofFn_succ]
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma consecutive {k : ℕ} (f : Fin (k+3) → V) :
    (List.ofFn f).IsChain G.Adj ↔ ∀ i j, j.val = i.val + 1 → G.Adj (f i) (f j) := by
  rw [List.isChain_iff_getElem]
  constructor
  · intro h i j hj
    have e := h i.val (by rw [List.length_ofFn, ← hj]; exact j.isLt)
    rw [List.getElem_ofFn,List.getElem_ofFn] at e
    convert e using 2
    exact Fin.ext hj
  · intro h i hi
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact h _ _ rfl

/-- Exhaustive enumeration equals the count used in parity. The fixed orientation
selects exactly one word for each undirected cycle through the specified edge. -/
theorem count {u v : V} (he : G.Adj u v) (hn : 3 ≤ Fintype.card V) :
    (through G u v).card = (words G (Fintype.card V - 3) u v).card := by
  classical
  let k := Fintype.card V - 3
  have nk : k + 3 = Fintype.card V := Nat.sub_add_cancel hn
  rw [through, cycle_count, ← Finset.card_univ]
  refine Finset.card_bij (fun p _ => List.ofFn p.val.val) ?_ ?_ ?_
  · intro p _
    apply (mem_words G he k _).mpr
    exact ⟨List.length_ofFn, List.nodup_ofFn.mpr p.val.val.injective,
      (anchors _ _ _).mpr ⟨p.val.property.1,p.val.property.2.1⟩,
      (consecutive G _).mpr p.val.property.2.2, by rw [last_entry]; exact p.property⟩
  · intro p _ q _ e
    exact Subtype.ext (Subtype.ext (Equiv.ext (congrFun (List.ofFn_inj.mp e))))
  · intro p hp
    obtain ⟨hl,hd,h0,hc,ha⟩ := (mem_words G he k p).mp hp
    obtain ⟨f,rfl⟩ : ∃ f : Fin (k+3) → V, List.ofFn f = p :=
      ⟨_,(List.ofFn_congr hl p.get).symm.trans (List.ofFn_get _)⟩
    have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨List.nodup_ofFn.mp hd, (Fintype.card_fin _).trans nk⟩
    obtain ⟨a,b⟩ := (anchors _ _ _).mp h0
    rw [last_entry] at ha
    let r : ClosedRoom k G u v := ⟨⟨Equiv.ofBijective f bij,a,b,(consecutive G f).mp hc⟩,ha⟩
    exact ⟨r, Finset.mem_univ _,rfl⟩

end Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Search
