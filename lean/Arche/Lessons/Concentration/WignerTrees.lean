import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.Nat.Factorial.BigOperators
import Arche.Lessons.Concentration.WignerWalks

/-!
The walks around trees and the balanced sequences. A walk is read step by step. The *stack* is the
path from the starting vertex to the present one, the present vertex first. A step to a new vertex
is a step up and enlarges the stack, and a step back along the last edge of the stack is a step
down.
-/

namespace Arche.Lessons.Concentration.WignerTrees

open Finset DyckStep WignerWalks

variable {V : Type*} [DecidableEq V]

/-- The edges of the walk that starts at `x` and then visits the entries of the list. -/
def steps : V → List V → List (Sym2 V)
  | _, [] => []
  | x, y :: l => s(x, y) :: steps y l

/-- `Trace p st S l`: from the stack `st` and the set `S` of visited vertices, the walk through `l`
has the pattern `p`. -/
inductive Trace : List DyckStep → List V → Finset V → List V → Prop
  | nil (st S) : Trace [] st S []
  | up {p st S y l} (hy : y ∉ S) (h : Trace p (y :: st) (insert y S) l) :
      Trace (U :: p) st S (y :: l)
  | down {p x q st S l} (h : Trace p (q :: st) S l) : Trace (D :: p) (x :: q :: st) S (q :: l)

/-- The pattern starts at height `h`, never goes below `0` and ends at `0`. -/
def Fits : List DyckStep → ℕ → Prop
  | [], h => h = 0
  | U :: p, h => Fits p (h + 1)
  | D :: _, 0 => False
  | D :: p, h + 1 => Fits p h

theorem fits_iff (p : List DyckStep) (h : ℕ) : Fits p h ↔
    p.count D = p.count U + h ∧ ∀ i, (p.take i).count D ≤ (p.take i).count U + h := by
  induction p generalizing h with
  | nil => simp [Fits, eq_comm]
  | cons a p ih =>
    cases a with
    | U =>
      rw [Fits, ih]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by simp; omega, fun i => ?_⟩
        cases i with
        | zero => simp
        | succ i => have := h2 i; simp; omega
      · rintro ⟨h1, h2⟩
        refine ⟨by simp at h1; omega, fun i => ?_⟩
        have := h2 (i + 1); simp at this; omega
    | D =>
      cases h with
      | zero =>
        simp only [Fits, false_iff, not_and, not_forall]
        intro _
        exact ⟨1, by simp⟩
      | succ h =>
        rw [Fits, ih]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨by simp; omega, fun i => ?_⟩
          cases i with
          | zero => simp
          | succ i => have := h2 i; simp; omega
        · rintro ⟨h1, h2⟩
          refine ⟨by simp at h1; omega, fun i => ?_⟩
          have := h2 (i + 1); simp at this; omega

/-- The balanced sequences of `l` steps up and `l` steps down. -/
def patterns (l : ℕ) : Finset (List DyckStep) :=
  (univ : Finset {p : DyckWord // p.semilength = l}).image fun p => p.1.toList

theorem card_patterns (l : ℕ) : #(patterns l) = catalan l := by
  rw [patterns, card_image_of_injective, Finset.card_univ,
    DyckWord.card_dyckWord_semilength_eq_catalan]
  intro p q h
  exact Subtype.ext (DyckWord.ext h)

theorem mem_patterns (l : ℕ) (p : List DyckStep) :
    p ∈ patterns l ↔ Fits p 0 ∧ p.length = 2 * l := by
  rw [patterns, mem_image, fits_iff]
  constructor
  · rintro ⟨⟨q, rfl⟩, -, rfl⟩
    exact ⟨⟨q.count_U_eq_count_D.symm, q.count_D_le_count_U⟩, q.two_mul_semilength_eq_length.symm⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    let q : DyckWord := ⟨p, h1.symm, h2⟩
    refine ⟨⟨q, ?_⟩, mem_univ _, rfl⟩
    have := q.two_mul_semilength_eq_length
    change _ = p.length at this
    omega

/-! ### The names of the vertices -/

section Names

variable [Fintype V]

/-- All walks with a given pattern. -/
def names : List DyckStep → List V → Finset V → Finset (List V)
  | [], _, _ => {[]}
  | U :: p, st, S => Sᶜ.biUnion fun y => (names p (y :: st) (insert y S)).image (y :: ·)
  | D :: p, _ :: q :: st, S => (names p (q :: st) S).image (q :: ·)
  | D :: _, _, _ => ∅

theorem mem_names (p : List DyckStep) (st : List V) (S : Finset V) (l : List V) :
    l ∈ names p st S ↔ Trace p st S l := by
  induction p generalizing st S l with
  | nil =>
    simp only [names, mem_singleton]
    exact ⟨fun h => h ▸ .nil _ _, fun h => by cases h; rfl⟩
  | cons a p ih =>
    cases a with
    | U =>
      simp only [names, mem_biUnion, mem_compl, mem_image, ih]
      constructor
      · rintro ⟨y, hy, l, hl, rfl⟩; exact .up hy hl
      · intro h; cases h with | up hy hl => exact ⟨_, hy, _, hl, rfl⟩
    | D =>
      match st with
      | [] => simp only [names, notMem_empty, false_iff]; intro h; cases h
      | [x] => simp only [names, notMem_empty, false_iff]; intro h; cases h
      | x :: q :: st =>
        simp only [names, mem_image, ih]
        constructor
        · rintro ⟨l, hl, rfl⟩; exact .down hl
        · intro h; cases h with | down hl => exact ⟨_, hl, rfl⟩

/-- A pattern with `u` steps up leaves the choice of `u` different new vertices. -/
theorem card_names (p : List DyckStep) (st : List V) (S : Finset V) (h : ℕ)
    (hf : Fits p h) (hst : st.length = h + 1) :
    #(names p st S) = (Fintype.card V - #S).descFactorial (p.count U) := by
  induction p generalizing st S h with
  | nil => simp [names]
  | cons a p ih =>
    cases a with
    | U =>
      rw [names, card_biUnion]
      · have : ∀ y ∈ Sᶜ, #((names p (y :: st) (insert y S)).image (y :: ·)) =
            (Fintype.card V - #S - 1).descFactorial (p.count U) := by
          intro y hy
          rw [card_image_of_injective _ (List.cons_injective), ih _ _ (h + 1) hf (by simp [hst]),
            card_insert_of_notMem (mem_compl.mp hy), Nat.sub_sub]
        rw [sum_congr rfl this, sum_const, card_compl, smul_eq_mul, List.count_cons_self]
        cases Fintype.card V - #S with
        | zero => simp
        | succ r => rw [Nat.succ_descFactorial_succ]; rfl
      · intro y _ z _ hyz
        rw [Function.onFun, disjoint_left]
        intro l h1 h2
        obtain ⟨a, -, rfl⟩ := mem_image.mp h1
        obtain ⟨b, -, hb⟩ := mem_image.mp h2
        exact hyz (List.cons.inj hb).1.symm
    | D =>
      match st, h with
      | x :: q :: st, h + 1 =>
        rw [names, card_image_of_injective _ (List.cons_injective), ih _ _ h hf (by simpa using hst)]
        simp

end Names

/-! ### What a walk with a pattern looks like -/

theorem Trace.length {p : List DyckStep} {st : List V} {S : Finset V} {l : List V}
    (h : Trace p st S l) : l.length = p.length := by
  induction h <;> simp_all

/-- The pattern can be read off from the walk. -/
theorem Trace.unique {p p' : List DyckStep} {st : List V} {S : Finset V} {l : List V}
    (h : Trace p st S l) (h' : Trace p' st S l) (hS : ∀ v ∈ st, v ∈ S) : p = p' := by
  induction h generalizing p' with
  | nil => cases h'; rfl
  | up hy _ ih =>
    cases h' with
    | up _ h' => rw [ih h' (by simp; grind)]
    | down h' => exact absurd (hS _ (by simp)) hy
  | down _ ih =>
    cases h' with
    | up hy h' => exact absurd (hS _ (by simp)) hy
    | down h' => rw [ih h' (by grind)]

theorem Trace.vertices {p : List DyckStep} {st : List V} {S : Finset V} {l : List V}
    (h : Trace p st S l) (hS : ∀ v ∈ st, v ∈ S) : #(S ∪ l.toFinset) = #S + p.count U := by
  induction h with
  | nil => simp
  | @up p st S y l hy _ ih =>
    have := ih (by simp; grind)
    rw [card_insert_of_notMem hy] at this
    rw [List.toFinset_cons, union_insert, ← insert_union, this, List.count_cons_self]; omega
  | @down p x q st S l _ ih =>
    have := ih (by grind)
    have hq : q ∈ S := hS _ (by simp)
    rw [List.toFinset_cons, union_insert, insert_eq_of_mem (mem_union_left _ hq), this]
    simp

/-- The walk ends at the bottom of the stack. -/
theorem Trace.last {p : List DyckStep} {st : List V} {S : Finset V} {l : List V}
    (h : Trace p st S l) (x : V) (hx : st.head? = some x) (hf : Fits p (st.length - 1)) :
    (x :: l).getLast? = st.getLast? := by
  induction h generalizing x with
  | nil st S =>
    match st with
    | [y] => simpa [eq_comm] using hx
    | y :: z :: st => simp [Fits] at hf
  | @up p st S y l hy _ ih =>
    match st with
    | z :: st =>
      have := ih y rfl (by simpa [Fits] using hf)
      simp_all
  | @down p x q st S l _ ih =>
    have := ih q rfl (by simpa [Fits] using hf)
    simp_all

/-- Together with the stack, the walk uses each edge an even number of times. -/
theorem Trace.even {p : List DyckStep} {st : List V} {S : Finset V} {l : List V}
    (h : Trace p st S l) (x : V) (r : List V) (hx : st = x :: r) (hf : Fits p r.length)
    (s : Sym2 V) : Even ((steps x l).count s + (steps x r).count s) := by
  induction h generalizing x r with
  | nil st S =>
    match r with
    | [] => simp [steps]
    | y :: r => simp [Fits] at hf
  | @up p st S y l hy _ ih =>
    subst hx
    have := ih y (x :: r) rfl (by simpa [Fits] using hf)
    simp only [steps, List.count_cons, Sym2.eq_swap (a := y)] at this ⊢
    convert this using 1; omega
  | @down p z q st S l _ ih =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hx
    have := ih q st rfl (by simpa [Fits] using hf)
    simp only [steps, List.count_cons] at this ⊢
    rw [Nat.even_iff] at this ⊢
    omega

/-! ### Every walk around a tree has a pattern -/

omit [DecidableEq V] in
theorem steps_mem (x : V) (l : List V) (s : Sym2 V) (hs : s ∈ steps x l) (v : V) (hv : v ∈ s) :
    v ∈ x :: l := by
  induction l generalizing x with
  | nil => simp [steps] at hs
  | cons y l ih =>
    rw [steps, List.mem_cons] at hs
    rcases hs with rfl | hs
    · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (ih y hs)

/-- Each new vertex comes with a new edge. -/
theorem grow (l : List V) (x : V) (S : Finset V) (E : Finset (Sym2 V)) (hx : x ∈ S)
    (hE : ∀ s ∈ E, ∀ v ∈ s, v ∈ S) :
    #(S ∪ l.toFinset) + #E ≤ #S + #(E ∪ (steps x l).toFinset) := by
  induction l generalizing x S E with
  | nil => simp [steps]
  | cons y l ih =>
    have e1 : S ∪ (y :: l).toFinset = insert y S ∪ l.toFinset := by
      rw [List.toFinset_cons, union_insert, insert_union]
    have e2 : E ∪ (steps x (y :: l)).toFinset = insert s(x, y) E ∪ (steps y l).toFinset := by
      rw [steps, List.toFinset_cons, union_insert, insert_union]
    have := ih y (insert y S) (insert s(x, y) E) (mem_insert_self _ _) (by
      intro s hs v hv
      rcases mem_insert.mp hs with rfl | hs
      · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [hx]
      · exact mem_insert_of_mem (hE s hs v hv))
    rw [e1, e2]
    by_cases hy : y ∈ S
    · rw [insert_eq_of_mem hy] at this ⊢
      have := card_le_card (subset_insert s(x, y) E)
      omega
    · have he : s(x, y) ∉ E := fun h => hy (hE _ h y (by simp))
      rw [card_insert_of_notMem hy, card_insert_of_notMem he] at this
      omega

/-- A step to an old vertex goes back along the last edge of the stack, since only the edges of the
stack have been used exactly once. -/
theorem trace_exists (l : List V) (x : V) (st : List V) (S : Finset V) (E : Finset (Sym2 V))
    (hS : ∀ v ∈ x :: st, v ∈ S) (hE : ∀ s ∈ E, ∀ v ∈ s, v ∈ S) (hd : (x :: st).Nodup)
    (hst : ∀ s ∈ steps x st, s ∈ E)
    (tight : #(S ∪ l.toFinset) + #E = #S + #(E ∪ (steps x l).toFinset))
    (old : ∀ s ∈ E, (steps x l).count s = (steps x st).count s)
    (new : ∀ s ∉ E, s ∈ steps x l → (steps x l).count s = 2) :
    ∃ p, Trace p (x :: st) S l ∧ Fits p st.length := by
  induction l generalizing x st S E with
  | nil =>
    refine ⟨[], .nil _ _, ?_⟩
    match st with
    | [] => rfl
    | y :: st =>
      have := old s(x, y) (hst _ (by simp [steps]))
      simp [steps] at this
  | cons y l ih =>
    have e1 : S ∪ (y :: l).toFinset = insert y S ∪ l.toFinset := by
      rw [List.toFinset_cons, union_insert, insert_union]
    have e2 : E ∪ (steps x (y :: l)).toFinset = insert s(x, y) E ∪ (steps y l).toFinset := by
      rw [steps, List.toFinset_cons, union_insert, insert_union]
    rw [e1, e2] at tight
    have hx : x ∈ S := hS x (by simp)
    have hE' : ∀ s ∈ insert s(x, y) E, ∀ v ∈ s, v ∈ insert y S := by
      intro s hs v hv
      rcases mem_insert.mp hs with rfl | hs
      · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [hx]
      · exact mem_insert_of_mem (hE s hs v hv)
    by_cases hy : y ∈ S
    · have he : s(x, y) ∈ E := by
        by_contra he
        have := grow l y (insert y S) (insert s(x, y) E) (mem_insert_self _ _) hE'
        rw [card_insert_of_notMem he] at this
        rw [insert_eq_of_mem hy] at this tight
        omega
      have hin : s(x, y) ∈ steps x st := by
        rw [← List.count_pos_iff, ← old _ he, steps, List.count_cons_self]; omega
      match st with
      | [] => simp [steps] at hin
      | q :: st =>
        have hxq : x ∉ q :: st := (List.nodup_cons.mp hd).1
        have hyq : y = q := by
          rw [steps, List.mem_cons] at hin
          rcases hin with hin | hin
          · rcases Sym2.eq_iff.mp hin with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · exact absurd h (by grind)
          · exact absurd (steps_mem _ _ _ hin x (by simp)) hxq
        subst hyq
        rw [insert_eq_of_mem hy, insert_eq_of_mem he] at tight
        obtain ⟨p, hp, hf⟩ := ih y st S E (by grind) hE (List.nodup_cons.mp hd).2
          (fun s hs => hst s (by rw [steps]; exact List.mem_cons_of_mem _ hs)) tight
          (fun s hs => by have := old s hs; simpa [steps, List.count_cons] using this)
          (fun s hs hs' => by
            have h1 := new s hs (by rw [steps]; exact List.mem_cons_of_mem _ hs')
            have h2 : s(x, y) ≠ s := fun h => hs (h ▸ he)
            rwa [steps, List.count_cons_of_ne h2] at h1)
        exact ⟨D :: p, .down hp, hf⟩
    · have he : s(x, y) ∉ E := fun h => hy (hE _ h y (by simp))
      have swap : s(y, x) = s(x, y) := Sym2.eq_swap
      obtain ⟨p, hp, hf⟩ := ih y (x :: st) (insert y S) (insert s(x, y) E)
        (by simp only [List.mem_cons, mem_insert] at hS ⊢; grind) hE'
        (List.nodup_cons.mpr ⟨fun h => hy (hS y h), hd⟩)
        (by
          intro s hs
          rw [steps, List.mem_cons, swap] at hs
          exact mem_insert.mpr (hs.imp id (hst s)))
        (by rw [card_insert_of_notMem he, card_insert_of_notMem hy]; omega)
        (by
          intro s hs
          rw [steps, swap]
          by_cases hs' : s = s(x, y)
          · subst hs'
            have h1 := new _ he (by simp [steps])
            rw [steps, List.count_cons_self] at h1
            rw [List.count_cons_self, List.count_eq_zero_of_not_mem fun h => he (hst _ h)]
            omega
          · have := old s ((mem_insert.mp hs).resolve_left hs')
            rw [steps, List.count_cons_of_ne (Ne.symm hs')] at this
            rw [List.count_cons_of_ne (Ne.symm hs')]
            exact this)
        (by
          intro s hs hs'
          have h1 := new s (fun h => hs (mem_insert_of_mem h))
            (by rw [steps]; exact List.mem_cons_of_mem _ hs')
          have h2 : s(x, y) ≠ s := by rintro rfl; exact hs (mem_insert_self _ _)
          rwa [steps, List.count_cons_of_ne h2] at h1)
      exact ⟨U :: p, .up hy hp, hf⟩

/-! ### Closed walks as functions -/

variable {m : ℕ}

/-- The vertices of a closed walk after the first one; the last entry is again the first vertex. -/
def tour (w : Fin (m + 1) → V) : List V := List.ofFn fun t => w (t + 1)

omit [DecidableEq V] in
theorem steps_ofFn (n : ℕ) (u : ℕ → V) :
    steps (u 0) (List.ofFn fun t : Fin n => u (t + 1)) =
      List.ofFn fun t : Fin n => s(u t, u (t + 1)) := by
  induction n generalizing u with
  | zero => simp [steps]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, steps]
    have := ih fun t => u (t + 1)
    simpa using this

open Fin.NatCast in
omit [DecidableEq V] in
theorem steps_tour (w : Fin (m + 1) → V) : steps (w 0) (tour w) = List.ofFn (edge w) := by
  have := steps_ofFn (m + 1) fun t : ℕ => w (t : Fin (m + 1))
  simpa [tour, edge] using this

theorem count_steps (w : Fin (m + 1) → V) (s : Sym2 V) :
    (steps (w 0) (tour w)).count s = uses (edge w) s := by
  rw [steps_tour, List.count_ofFn]
  simp only [uses, eq_comm]

theorem tour_vertices (w : Fin (m + 1) → V) : {w 0} ∪ (tour w).toFinset = univ.image w := by
  ext x
  simp only [tour, mem_union, mem_singleton, List.mem_toFinset, List.mem_ofFn, mem_image, mem_univ,
    true_and]
  constructor
  · rintro (rfl | ⟨t, rfl⟩) <;> exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩; exact Or.inr ⟨t - 1, by simp⟩

/-- A closed walk of length `m + 1` with `(m + 1) / 2 + 1` vertices that uses no edge just once. -/
def Around (w : Fin (m + 1) → V) : Prop :=
  2 * #(univ.image w) = m + 1 + 2 ∧ ∀ t, 2 ≤ uses (edge w) (edge w t)

theorem Around.edges {w : Fin (m + 1) → V} (h : Around w) :
    2 * #(univ.image (edge w)) = m + 1 ∧ ∀ t, uses (edge w) (edge w t) = 2 := by
  have h1 := (pair w w ⟨0, 0, rfl⟩).1
  rw [union_self, union_self] at h1
  have h2 := half (edge w) h.2
  rw [Fintype.card_fin] at h2
  have h3 := h.1
  have h4 : 2 * #(univ.image (edge w)) = m + 1 := by omega
  exact ⟨h4, half_eq _ h.2 (by rw [h4, Fintype.card_fin])⟩

theorem around_iff {l : ℕ} (hl : m + 1 = 2 * l) (w : Fin (m + 1) → V) :
    Around w ↔ ∃ p ∈ patterns l, Trace p [w 0] {w 0} (tour w) := by
  have e : (steps (w 0) (tour w)).toFinset = univ.image (edge w) := by
    rw [steps_tour]; ext s
    simp only [List.mem_toFinset, List.mem_ofFn, mem_image, mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h.edges
    have h3 := h.1
    obtain ⟨p, hp, hf⟩ := trace_exists (tour w) (w 0) [] {w 0} ∅ (by simp) (by simp) (by simp)
      (by simp [steps]) (by
        rw [tour_vertices, empty_union, e, card_empty, card_singleton]; omega) (by simp)
      (by
        intro s _ hs
        rw [steps_tour, List.mem_ofFn] at hs
        obtain ⟨t, rfl⟩ := hs
        rw [count_steps, h2])
    refine ⟨p, (mem_patterns l p).mpr ⟨hf, ?_⟩, hp⟩
    rw [← hp.length, tour, List.length_ofFn, hl]
  · rintro ⟨p, hp, h⟩
    obtain ⟨hf, hlen⟩ := (mem_patterns l p).mp hp
    have hU : p.count U = l := by
      have h1 := ((fits_iff p 0).mp hf).1
      have h2 : p.count U + p.count D = p.length := by
        clear * -
        induction p with
        | nil => rfl
        | cons a p ih => cases a <;> simp <;> omega
      omega
    have h1 := h.vertices (by simp)
    rw [tour_vertices, card_singleton, hU] at h1
    refine ⟨by omega, fun t => ?_⟩
    have h2 := h.even (w 0) [] rfl hf (edge w t)
    rw [count_steps] at h2
    have h3 := uses_pos (edge w) t
    simp only [steps, List.count_nil, add_zero] at h2
    obtain ⟨a, ha⟩ := h2
    omega

omit [DecidableEq V] in
theorem tour_injective : Function.Injective fun w : Fin (m + 1) → V => tour w := by
  intro w w' h
  have := List.ofFn_injective h
  funext t
  simpa using congrFun this (t - 1)

omit [DecidableEq V] in
theorem tour_surjective (l : List V) (x : V) (hl : l.length = m + 1) (hx : l.getLast? = some x) :
    ∃ w : Fin (m + 1) → V, w 0 = x ∧ tour w = l := by
  refine ⟨fun t => l[((t - 1 : Fin (m + 1)) : ℕ)], ?_, ?_⟩
  · rw [List.getLast?_eq_getElem?] at hx
    have : ((0 - 1 : Fin (m + 1)) : ℕ) = m := by simp
    rw [List.getElem?_eq_getElem (by omega)] at hx
    simpa [hl] using hx
  · apply List.ext_getElem
    · simp [tour, hl]
    · intro i h1 h2
      simp only [tour, List.getElem_ofFn, add_sub_cancel_right]

open Classical in
/-- **The count of the walks around trees.** Each of the `catalan l` balanced sequences belongs to
`n (n - 1) ⋯ (n - l)` walks, one for each choice of the names of the vertices. -/
theorem card_around [Fintype V] {l : ℕ} (hl : m + 1 = 2 * l) :
    #{w : Fin (m + 1) → V | Around w} = catalan l * (Fintype.card V).descFactorial (l + 1) := by
  let L : (Fin (m + 1) → V) → V × List V := fun w => (w 0, tour w)
  have hL : Function.Injective L := fun w w' h => tour_injective (Prod.ext_iff.mp h).2
  have hU : ∀ p ∈ patterns l, p.count U = l := by
    intro p hp
    obtain ⟨hf, hlen⟩ := (mem_patterns l p).mp hp
    have h1 := ((fits_iff p 0).mp hf).1
    have h2 : p.count U + p.count D = p.length := by
      clear * -
      induction p with
      | nil => rfl
      | cons a p ih => cases a <;> simp <;> omega
    omega
  have key : ({w : Fin (m + 1) → V | Around w} : Finset _).image L =
      (univ ×ˢ patterns l).biUnion fun a : V × List DyckStep =>
        (names a.2 [a.1] {a.1}).image (Prod.mk a.1) := by
    ext ⟨x, r⟩
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_biUnion, mem_product, Prod.exists,
      mem_names, L, Prod.mk.injEq]
    constructor
    · rintro ⟨w, hw, rfl, rfl⟩
      obtain ⟨p, hp, h⟩ := (around_iff hl w).mp hw
      exact ⟨w 0, p, hp, _, h, rfl, rfl⟩
    · rintro ⟨x, p, hp, r, h, rfl, rfl⟩
      obtain ⟨hf, hlen⟩ := (mem_patterns l p).mp hp
      have h1 := h.length
      have h2 := h.last x rfl hf
      have h3 : r.getLast? = some x := by
        cases r with
        | nil => simp at h1; omega
        | cons y r => simpa using h2
      obtain ⟨w, rfl, rfl⟩ := tour_surjective (m := m) r x (by omega) h3
      exact ⟨w, (around_iff hl w).mpr ⟨p, hp, h⟩, rfl, rfl⟩
  rw [← card_image_of_injective _ hL, key, card_biUnion]
  · have : ∀ a ∈ (univ : Finset V) ×ˢ patterns l,
        #((names a.2 [a.1] {a.1}).image (Prod.mk a.1)) =
          (Fintype.card V - 1).descFactorial l := by
      intro a ha
      have hp := (mem_product.mp ha).2
      rw [card_image_of_injective _ (Prod.mk_right_injective _),
        card_names _ _ _ 0 ((mem_patterns l _).mp hp).1 rfl, card_singleton, hU _ hp]
    rw [sum_congr rfl this, sum_const, card_product, card_patterns, Finset.card_univ, smul_eq_mul,
      mul_comm (Fintype.card V), mul_assoc]
    congr 1
    cases Fintype.card V with
    | zero => simp
    | succ r => rw [Nat.succ_descFactorial_succ]; rfl
  · rintro ⟨x, p⟩ hp ⟨y, q⟩ hq hne
    rw [Function.onFun, disjoint_left]
    intro r h1 h2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
    obtain ⟨b, hb, hab⟩ := mem_image.mp h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    have h3 := ((mem_names _ _ _ _).mp ha).unique ((mem_names _ _ _ _).mp hb) (by simp)
    exact hne (Prod.ext rfl h3)

end Arche.Lessons.Concentration.WignerTrees
