import Arche.Lessons.IsingModel.Contours
import Mathlib.Combinatorics.SimpleGraph.Trails

/-!
Cycles in the dual grid, for `prob.ising.peierls.proof`: a finite even set of dual edges contains
a cycle, an even set around `x` contains a cycle around `x` (step 2), and the number of cycles
of length `ℓ` around `x` (step 3).
-/

noncomputable section
namespace Arche.Lessons.IsingModel.Cycles
open Finset Contours

/-- The dual grid; `(i, j)` stands for `(i + 1/2, j + 1/2)`. -/
def dual : SimpleGraph (ℤ × ℤ) where
  Adj p q := |p.1 - q.1| + |p.2 - q.2| = 1
  symm := ⟨fun p q h => by simpa only [abs_sub_comm] using h⟩
  loopless := ⟨fun p h => by simp at h⟩

/-- A dual edge as an edge of the graph. -/
def sym : D → Sym2 (ℤ × ℤ)
  | (true, a, b) => s((a, b - 1), (a, b))
  | (false, a, b) => s((a - 1, b), (a, b))

lemma mem_sym {e : D} {p : ℤ × ℤ} : p ∈ sym e ↔ p ∈ ends e := by
  obtain ⟨_ | _, a, b⟩ := e <;> simp [sym, ends]

lemma sym_inj : Function.Injective sym := by
  rintro ⟨_ | _, a, b⟩ ⟨_ | _, c, d⟩ h <;>
    simp only [sym, Sym2.eq_iff, Prod.mk.injEq] at h <;> simp <;> omega

lemma sym_adj {e : D} {p q : ℤ × ℤ} (h : sym e = s(p, q)) : dual.Adj p q := by
  have : ∀ e : D, sym e ∈ dual.edgeSet := by
    rintro ⟨_ | _, a, b⟩ <;> simp [sym, dual, SimpleGraph.mem_edgeSet]
  have := this e
  rwa [h, SimpleGraph.mem_edgeSet] at this

lemma exists_sym {e : Sym2 (ℤ × ℤ)} (h : e ∈ dual.edgeSet) : ∃ d, sym d = e := by
  induction e with
  | _ p q =>
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    have h : |a - c| + |b - d| = 1 := h
    have : (a = c ∧ b = d - 1) ∨ (a = c ∧ d = b - 1) ∨ (b = d ∧ a = c - 1) ∨ (b = d ∧ c = a - 1) := by
      rcases abs_cases (a - c) with h | h <;> rcases abs_cases (b - d) with k | k <;> omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(true, a, d), rfl⟩
    · exact ⟨(true, a, b), Sym2.eq_swap⟩
    · exact ⟨(false, c, b), rfl⟩
    · exact ⟨(false, a, b), Sym2.eq_swap⟩

/-- `γ` is the set of the edges of the closed walk `p`. -/
def Trace (γ : Finset D) {u v : ℤ × ℤ} (p : dual.Walk u v) : Prop := ∀ e, e ∈ γ ↔ sym e ∈ p.edges

/-- A set of dual edges that is the set of the edges of a cycle. -/
def IsContour (γ : Finset D) : Prop := ∃ u, ∃ p : dual.Walk u u, p.IsCycle ∧ Trace γ p

lemma trace_image {γ : Finset D} {u v : ℤ × ℤ} {p : dual.Walk u v} (h : Trace γ p) :
    γ.image sym = p.edges.toFinset := by
  ext e
  rw [mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact (h d).mp hd
  · intro he
    obtain ⟨d, rfl⟩ := exists_sym (p.edges_subset_edgeSet he)
    exact ⟨d, (h d).mpr he, rfl⟩

/-- The number of the edges of a trail is its length. -/
lemma trace_card {γ : Finset D} {u v : ℤ × ℤ} {p : dual.Walk u v} (h : Trace γ p)
    (t : p.IsTrail) : #γ = p.length := by
  rw [← card_image_of_injective γ sym_inj, trace_image h, List.toFinset_card_of_nodup t.edges_nodup,
    p.length_edges]

/-- Edges at `x`, counted in a set and in a trail. -/
lemma count_at {F : Finset D} {u v : ℤ × ℤ} {p : dual.Walk u v} (t : p.IsTrail) (x : ℤ × ℤ)
    (h : ∀ e, x ∈ ends e → (e ∈ F ↔ sym e ∈ p.edges)) :
    #{e ∈ F | x ∈ ends e} = p.edges.countP fun e => x ∈ e := by
  rw [← card_image_of_injective _ sym_inj, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (t.edges_nodup.filter _)]
  congr 1
  ext e
  simp only [mem_image, mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨d, ⟨hd, hx⟩, rfl⟩; exact ⟨(h d hx).mp hd, mem_sym.mpr hx⟩
  · rintro ⟨he, hx⟩
    obtain ⟨d, rfl⟩ := exists_sym (p.edges_subset_edgeSet he)
    have := mem_sym.mp hx
    exact ⟨d, ⟨(h d this).mpr he, this⟩, rfl⟩

lemma contour_ev {γ : Finset D} (h : IsContour γ) : Ev γ := by
  obtain ⟨u, p, cyc, tr⟩ := h
  intro x
  rw [count_at cyc.isTrail x fun e _ => tr e]
  exact (cyc.isTrail.even_countP_edges_iff x).mpr fun h => absurd rfl h

/-- A finite even set that is not empty contains a cycle: a longest trail is closed. -/
lemma contains_contour {F : Finset D} (ev : Ev F) (ne : F.Nonempty) : ∃ γ ⊆ F, IsContour γ := by
  classical
  let P (n : ℕ) : Prop := ∃ u v, ∃ p : dual.Walk u v, p.IsTrail ∧
    (∀ e ∈ p.edges, ∃ d ∈ F, sym d = e) ∧ p.length = n
  have bdd : ∀ n, P n → n ≤ #F := by
    rintro n ⟨u, v, p, t, sub, rfl⟩
    rw [← p.length_edges, ← List.toFinset_card_of_nodup t.edges_nodup]
    refine (card_le_card (t := F.image sym) fun e he => ?_).trans card_image_le
    exact mem_image.mpr (sub e (List.mem_toFinset.mp he))
  have one : P 1 := by
    obtain ⟨d, hd⟩ := ne
    obtain ⟨u, v, huv⟩ : ∃ u v, sym d = s(u, v) := by
      induction h : sym d with | _ u v => exact ⟨u, v, rfl⟩
    refine ⟨u, v, .cons (sym_adj huv) .nil, by simp, fun e he => ⟨d, hd, ?_⟩, by simp⟩
    simp at he; rw [he, huv]
  have max := Nat.findGreatest_spec (P := P) (bdd 1 one) one
  have pos := Nat.le_findGreatest (P := P) (bdd 1 one) one
  obtain ⟨u, v, p, t, sub, len⟩ := max
  have closed : u = v := by
    by_contra huv
    -- an edge at `u` that is not used continues the trail
    have odd : ¬ Even (p.edges.countP fun e => u ∈ e) := fun h =>
      ((t.even_countP_edges_iff u).mp h huv).1 rfl
    have : ∃ d ∈ F, u ∈ ends d ∧ sym d ∉ p.edges := by
      by_contra no
      push Not at no
      refine odd ((count_at t u fun e he => ⟨fun h => no e h he, fun h => ?_⟩) ▸ ev u)
      obtain ⟨d, hd, e'⟩ := sub _ h
      exact sym_inj e' ▸ hd
    obtain ⟨d, hd, hu, new⟩ := this
    obtain ⟨w, hw⟩ := mem_sym.mpr hu
    have hw' : sym d = s(w, u) := hw.trans Sym2.eq_swap
    have longer : P (p.length + 1) := by
      refine ⟨w, v, .cons (sym_adj hw') p, ?_, fun e he => ?_, by simp⟩
      · rw [SimpleGraph.Walk.isTrail_cons]; exact ⟨t, hw' ▸ new⟩
      · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨d, hd, hw'⟩
        · exact sub e he
    have := Nat.le_findGreatest (P := P) (bdd _ longer) longer
    omega
  subst closed
  have nonnil : p ≠ .nil := by rintro rfl; simp at len; omega
  refine ⟨F.filter fun e => sym e ∈ p.cycleBypass.edges, filter_subset _ _, u, _,
    t.isCycle_cycleBypass nonnil, fun e => ?_⟩
  rw [mem_filter, and_iff_right_iff_imp]
  intro he
  obtain ⟨d, hd, e'⟩ := sub _ (p.edges_cycleBypass_subset_edges he)
  exact sym_inj e' ▸ hd

/-- Take cycles away one after the other: if the even set `F` surrounds `x`, then one of its
cycles surrounds `x`. -/
lemma contour_around {F : Finset D} (ev : Ev F) (x : Fin 2 → ℤ) (hx : inn F x = 1) :
    ∃ γ ⊆ F, IsContour γ ∧ inn γ x = 1 := by
  induction F using Finset.strongInduction with
  | H F ih =>
    have ne : F.Nonempty := by
      by_contra no
      rw [not_nonempty_iff_eq_empty.mp no] at hx
      simp [inn] at hx
    obtain ⟨γ, sub, con⟩ := contains_contour ev ne
    have evγ := contour_ev con
    have chi_add (e : D) : chi F e = chi γ e + chi (F \ γ) e := by
      have := @sub e
      simp only [chi, mem_sdiff]
      by_cases h1 : e ∈ F <;> by_cases h2 : e ∈ γ <;> simp [h1, h2]; tauto
    have evr : Ev (F \ γ) := by
      refine ev_iff.mpr fun a b => ?_
      have h1 := ev_iff.mp ev a b
      have h2 := ev_iff.mp evγ a b
      simp only [chi_add] at h1
      linear_combination h1 - h2
    -- by uniqueness the functions add up
    have add : inn F = fun y => inn γ y + inn (F \ γ) y := by
      refine unique (fun e => ?_) (inn_far ev) ?_
      · rw [inn_change ev, chi_add, ← inn_change evγ, ← inn_change evr]; ring
      · obtain ⟨N, hN⟩ := inn_far evγ
        obtain ⟨M, hM⟩ := inn_far evr
        refine ⟨N + M, fun y ⟨i, hi⟩ => ?_⟩
        push_cast at hi
        rw [hN y ⟨i, by omega⟩, hM y ⟨i, by omega⟩, add_zero]
    by_cases h : inn γ x = 1
    · exact ⟨γ, sub, con, h⟩
    · have hr : inn (F \ γ) x = 1 := by
        rw [add] at hx
        dsimp only at hx
        generalize inn γ x = a at *
        generalize inn (F \ γ) x = b at *
        clear * - hx h
        revert a b; decide
      have small : F \ γ ⊂ F := by
        refine sdiff_ssubset sub ?_
        by_contra no
        rw [not_nonempty_iff_eq_empty.mp no] at con
        obtain ⟨u, p, cyc, tr⟩ := con
        have := trace_card tr cyc.isTrail
        have := cyc.three_le_length
        simp at *; omega
      obtain ⟨γ', sub', con', h'⟩ := ih _ small evr hr
      exact ⟨γ', sub'.trans sdiff_subset, con', h'⟩

/-! ### The number of cycles around a point -/

/-- The sets of edges of the walks that start with the step from `u` to `v`, have `n` more steps
and do not turn back. -/
def traces : ℕ → ℤ × ℤ → ℤ × ℤ → Finset (Finset (Sym2 (ℤ × ℤ)))
  | 0, u, v => {{s(u, v)}}
  | n + 1, u, v => (({(v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1), (v.1, v.2 - 1)} :
      Finset (ℤ × ℤ)).erase u).biUnion fun w => (traces n v w).image (insert s(u, v))

lemma adj_iff {u v : ℤ × ℤ} : dual.Adj v u ↔
    u ∈ ({(v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1), (v.1, v.2 - 1)} : Finset (ℤ × ℤ)) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  simp only [dual, mem_insert, mem_singleton, Prod.mk.injEq]
  rcases abs_cases (c - a) with h | h <;> rcases abs_cases (d - b) with k | k <;> omega

/-- At each step there are at most three choices. -/
lemma card_traces (n : ℕ) {u v : ℤ × ℤ} (h : dual.Adj v u) : #(traces n u v) ≤ 3 ^ n := by
  induction n generalizing u v with
  | zero => simp [traces]
  | succ n ih =>
    rw [traces, pow_succ']
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (3 ^ n) fun w hw => ?_).trans ?_)
    · exact card_image_le.trans (ih (adj_iff.mpr (mem_of_mem_erase hw)).symm)
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      rw [card_erase_of_mem (adj_iff.mp h)]
      have := card_le_four (a := (v.1 + 1, v.2)) (b := (v.1 - 1, v.2)) (c := (v.1, v.2 + 1))
        (d := (v.1, v.2 - 1))
      omega

lemma mem_traces {v z : ℤ × ℤ} (q : dual.Walk v z) {u : ℤ × ℤ} (h : dual.Adj u v)
    (t : (SimpleGraph.Walk.cons h q).IsTrail) :
    (SimpleGraph.Walk.cons h q).edges.toFinset ∈ traces q.length u v := by
  induction q generalizing u with
  | nil => simp [traces]
  | @cons v w z h' q ih =>
    rw [SimpleGraph.Walk.isTrail_cons] at t
    rw [SimpleGraph.Walk.length_cons, traces, mem_biUnion]
    refine ⟨w, mem_erase.mpr ⟨?_, adj_iff.mp h'⟩, mem_image.mpr ⟨_, ih h' t.1, ?_⟩⟩
    · rintro rfl
      exact t.2 (by simp [Sym2.eq_swap])
    · simp

/-- A walk through a dart, cut at the dart. -/
lemma cut {u v a b : ℤ × ℤ} (p : dual.Walk a b) (d : dual.Dart) (hd : d ∈ p.darts)
    (h1 : d.fst = u) (h2 : d.snd = v) :
    ∃ (h : dual.Adj u v) (p1 : dual.Walk a u) (p2 : dual.Walk v b), p = p1.append (.cons h p2) := by
  induction p with
  | nil => simp at hd
  | @cons a c b h p ih =>
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · obtain rfl : a = u := h1
      obtain rfl : c = v := h2
      exact ⟨h, .nil, p, rfl⟩
    · obtain ⟨k, p1, p2, rfl⟩ := ih hd
      exact ⟨k, .cons h p1, p2, rfl⟩

/-- A cycle can be started with each of its edges, in each direction. -/
lemma start {γ : Finset D} (h : IsContour γ) {u v : ℤ × ℤ} {e : D} (he : e ∈ γ)
    (huv : sym e = s(u, v)) : ∃ (k : dual.Adj u v) (q : dual.Walk v u),
      (SimpleGraph.Walk.cons k q).IsTrail ∧ Trace γ (.cons k q) := by
  obtain ⟨w, p, cyc, tr⟩ := h
  have : ∃ p : dual.Walk w w, p.IsTrail ∧ Trace γ p ∧ ∃ d ∈ p.darts, d.fst = u ∧ d.snd = v := by
    have := (tr e).mp he
    rw [huv] at this
    obtain ⟨⟨⟨a, b⟩, k⟩, hk, hab⟩ := List.mem_map.mp this
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p, cyc.isTrail, tr, _, hk, rfl, rfl⟩
    · refine ⟨p.reverse, cyc.isTrail.reverse, fun e => by rw [tr e]; simp, ⟨(_, _), k.symm⟩, ?_, rfl, rfl⟩
      rw [SimpleGraph.Walk.darts_reverse]
      exact List.mem_reverse.mpr (List.mem_map.mpr ⟨_, hk, rfl⟩)
  obtain ⟨p, t, tr, d, hd, h1, h2⟩ := this
  obtain ⟨k, p1, p2, rfl⟩ := cut p d hd h1 h2
  have perm : (SimpleGraph.Walk.cons k (p2.append p1)).edges.Perm (p1.append (.cons k p2)).edges := by
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_append]
    exact (List.perm_append_comm (l₁ := s(u, v) :: p2.edges) (l₂ := p1.edges))
  refine ⟨k, p2.append p1, ⟨perm.nodup_iff.mpr t.edges_nodup⟩, fun e => ?_⟩
  rw [tr e, perm.mem_iff]

/-- Each step changes the first coordinate by at most 1. -/
lemma steps {u v : ℤ × ℤ} (p : dual.Walk u v) : |u.1 - v.1| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have h : |u.1 - w.1| + |u.2 - w.2| = 1 := h
    have := abs_sub_le u.1 w.1 v.1
    have := abs_nonneg (u.2 - w.2)
    rw [SimpleGraph.Walk.length_cons]; push_cast; omega

/-- Each step changes the parity of the sum of the coordinates. -/
lemma parity {u v : ℤ × ℤ} (p : dual.Walk u v) : (u.1 + u.2 + v.1 + v.2 + p.length) % 2 = 0 := by
  induction p with
  | nil => simp; omega
  | @cons u w v h p ih =>
    have h : |u.1 - w.1| + |u.2 - w.2| = 1 := h
    rw [SimpleGraph.Walk.length_cons]; push_cast
    rcases abs_cases (u.1 - w.1) with a | a <;> rcases abs_cases (u.2 - w.2) with b | b <;> omega

/-- A cycle in the grid has at least four edges. -/
lemma four_le {γ : Finset D} (h : IsContour γ) : 4 ≤ #γ := by
  obtain ⟨u, p, cyc, tr⟩ := h
  rw [trace_card tr cyc.isTrail]
  have := cyc.three_le_length
  have := parity p
  omega

/-- A cycle around `x` crosses the row of `x` on the right and on the left of `x`. -/
lemma crossings {γ : Finset D} (ev : Ev γ) {x : Fin 2 → ℤ} (hx : inn γ x = 1) :
    (∃ k : ℕ, (true, x 0 + k, x 1) ∈ γ) ∧ ∃ a < x 0, (true, a, x 1) ∈ γ := by
  constructor
  · by_contra no
    push Not at no
    rw [inn_right] at hx
    · exact absurd hx (by decide)
    · rintro ⟨t, a, b⟩ he p q
      simp only at p q ⊢
      subst p q
      by_contra lt
      exact no (a - x 0).toNat (by rwa [show x 0 + ((a - x 0).toNat : ℤ) = a by omega])
  · by_contra no
    push Not at no
    obtain ⟨N, hN⟩ := inn_far ev
    have go (n : ℕ) : inn γ ![x 0, x 1] = inn γ ![x 0 - n, x 1] := by
      induction n with
      | zero => simp
      | succ n ih =>
        have := inn_row γ (x 0 - (n + 1 : ℕ)) (x 1)
        rw [chi, ite_eq_right (no _ (by omega)),
          show x 0 - (n + 1 : ℕ) + 1 = x 0 - n by push_cast; ring] at this
        rw [ih]; exact ((CharTwo.add_eq_zero).mp this).symm
    have b1 : (N : ℤ) < -(x 0 - (N + 1 + (x 0).natAbs : ℕ)) := by omega
    have g := go (N + 1 + (x 0).natAbs)
    rw [vec, hx, hN _ ⟨0, lt_abs.mpr (.inr b1)⟩] at g
    exact absurd g (by decide)

/-- Step 3 of `prob.ising.peierls.proof`: at most `ℓ / 2 * 3 ^ (ℓ - 1)` cycles of length `ℓ`
surround `x`. -/
lemma number (x : Fin 2 → ℤ) (ℓ : ℕ) (S : Finset (Finset D))
    (hS : ∀ γ ∈ S, IsContour γ ∧ inn γ x = 1 ∧ #γ = ℓ) : #S ≤ ℓ / 2 * 3 ^ (ℓ - 1) := by
  have inj : Function.Injective fun γ : Finset D => γ.image sym := image_injective sym_inj
  rw [← card_image_of_injective S inj]
  have sub : S.image (fun γ => γ.image sym) ⊆ (range (ℓ / 2)).biUnion fun k =>
      traces (ℓ - 1) (x 0 + k, x 1 - 1) (x 0 + k, x 1) := by
    intro s hs
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hs
    obtain ⟨con, hx, len⟩ := hS γ hγ
    obtain ⟨⟨k, hk⟩, a, ha, hl⟩ := crossings (contour_ev con) hx
    -- start with the edge that crosses at `k`, upwards
    obtain ⟨adj, q, t, tr⟩ := start con hk rfl
    have card := (trace_card tr t).symm.trans len
    rw [SimpleGraph.Walk.length_cons] at card
    -- the way to the crossing on the left and back
    have far : (a, x 1) ∈ (SimpleGraph.Walk.cons adj q).support :=
      SimpleGraph.Walk.snd_mem_support_of_mem_edges _ ((tr _).mp hl)
    have far' : (a, x 1) ∈ q.support := by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at far
      rcases far with h | h
      · simp at h; omega
      · exact h
    have l1 := steps (q.takeUntil _ far')
    have l2 := steps (q.dropUntil _ far')
    have l3 := congrArg SimpleGraph.Walk.length (q.take_spec far')
    rw [SimpleGraph.Walk.length_append] at l3
    simp only at l1 l2
    rw [abs_le] at l1 l2
    refine mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), ?_⟩
    rw [trace_image tr, show ℓ - 1 = q.length by omega]
    exact mem_traces q adj t
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ (3 ^ (ℓ - 1)) fun k _ => card_traces _ ?_).trans (by simp)
  simp [dual]

end Arche.Lessons.IsingModel.Cycles
