import Arche.Lessons.SurfaceWords.Stages
import Arche.Lessons.SurfaceWords.Points

/-! top.surfaces.words.proof, Step 2, the end: all triangles are attached (`complete`), and the sides with the
same edge are glued (`letters`, `fibres`): two points of the polygon have the same image in `|K|` exactly if
they are the same point of the glued polygon. For the corners this uses that the triangles at a vertex form
a cycle. -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Words
open Arche.Lessons.SurfaceWords.Points Arche.Lessons.SurfaceWords.Complexes
open Arche.Lessons.SurfaceWords.Plans Arche.Lessons.SurfaceWords.PlanSteps
open Arche.Lessons.SurfaceWords.Realisation Arche.Lessons.SurfaceWords.Stages
namespace Arche.Lessons.SurfaceWords.Fibres
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {K : Finset (Finset V)}

/-- All triangles are attached one after the other. -/
theorem complete (s : IsSurface K) : ∃ U ω F, Stage K (triangles K) U ω F := by
  obtain ⟨u⟩ := s.conn.nonempty
  obtain ⟨v, uv⟩ := exists_neighbour s u
  obtain ⟨w, _, -, hw⟩ := two_triangles s uv
  have t := (hw w).mpr (Or.inl rfl)
  have key (n : ℕ) : n + 1 ≤ (triangles K).card → ∃ T U ω F, Stage K T U ω F ∧ T.card = n + 1 := by
    induction n with
    | zero =>
      intro _
      obtain ⟨F, hF⟩ := first s t
      exact ⟨_, _, _, F, hF, rfl⟩
    | succ n ih =>
      intro h
      obtain ⟨T, U, ω, F, st, hT⟩ := ih (by omega)
      obtain ⟨p, q, x, m, tx, new⟩ := exists_next s st.toPlan (Finset.card_pos.mp (by omega)) (by
        rintro rfl; omega)
      obtain ⟨A, B, rfl⟩ := List.append_of_mem m
      -- begin after the side from `p` to `q`
      obtain ⟨F, st⟩ : ∃ F, Stage K T ((B ++ A) ++ [(p, q)]) ω F := by
        have e : A ++ (p, q) :: B = (A ++ [(p, q)]) ++ B := by simp
        rw [e] at st
        obtain ⟨F, h⟩ := rotated st
        exact ⟨F, by rwa [← List.append_assoc] at h⟩
      have ne : B ++ A ≠ [] := by
        intro e
        have := st.len
        rw [e] at this
        simp only [List.nil_append, List.length_singleton] at this
        omega
      obtain ⟨F', st'⟩ := attach s st ne tx new
      exact ⟨_, _, _, F', st', by rw [Finset.card_insert_of_notMem new, hT]⟩
  have pos : 0 < (triangles K).card := Finset.card_pos.mpr ⟨_, tri_mem t⟩
  obtain ⟨T, U, ω, F, st, hT⟩ := key ((triangles K).card - 1) (by omega)
  obtain rfl := Finset.eq_of_subset_of_card_le st.sub (by omega)
  exact ⟨U, ω, F, st⟩

/-! ### The word -/

/-- A number for each vertex. -/
def num (v : V) : ℕ := Fintype.equivFin V v

omit [DecidableEq V] in
lemma num_inj {v w : V} (h : num v = num w) : v = w := (Fintype.equivFin V).injective (Fin.ext h)

/-- The letters are the edges. A side has no exponent if it passes its edge in the direction of the numbers. -/
def letters (U : List (V × V)) : Word (Sym2 V) := U.map fun e => (s(e.1, e.2), decide (num e.1 < num e.2))

omit [DecidableEq V] in
lemma letters_get (U : List (V × V)) (i : Fin (letters U).length) : ∃ h : (i : ℕ) < U.length,
    (letters U)[i] = (s(U[(i : ℕ)].1, U[(i : ℕ)].2), decide (num U[(i : ℕ)].1 < num U[(i : ℕ)].2)) := by
  have h : (i : ℕ) < U.length := i.2.trans_eq (List.length_map _)
  exact ⟨h, List.getElem_map _⟩

variable {U : List (V × V)} {ω : V → V → V → Bool} {F : Disc → V → ℝ}

omit [Fintype V] in
lemma count_names {a b : V} (ab : a ≠ b) :
    (U.map fun e => s(e.1, e.2)).count s(a, b) = U.count (a, b) + U.count (b, a) := by
  induction U with
  | nil => rfl
  | cons e U ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, List.count_cons, ih]
    obtain ⟨c, d⟩ := e
    by_cases h1 : c = a ∧ d = b
    · obtain ⟨rfl, rfl⟩ := h1
      simp [ab]; omega
    · by_cases h2 : c = b ∧ d = a
      · obtain ⟨rfl, rfl⟩ := h2
        simp [ab.symm]; omega
      · simp [h1, h2]

theorem isWord (s : IsSurface K) (h : Stage K (triangles K) U ω F) : IsWord (letters U) := by
  refine ⟨fun e => ?_, fun l hl => ?_⟩
  · have k := (List.length_map _).symm.trans (congrArg List.length e)
    have := h.len
    rw [k] at this
    simp only [List.length_nil] at this
    omega
  · have e : names (letters U) = U.map fun e => s(e.1, e.2) := by simp [names, letters]
    rw [e] at hl ⊢
    obtain ⟨⟨a, b⟩, m, rfl⟩ := List.mem_map.mp hl
    have ad := h.adj _ m
    rw [count_names ad.1]
    exact (last_count s h.toPlan ad (Or.inl m)).1

/-! ### The points of the sides -/

/-- The point of an edge with the parameter `t`, in the direction of the numbers. -/
def on (a b : V) (t : ℝ) : V → ℝ := if num a < num b then lin a b t else lin b a t

omit [Fintype V] in
lemma lin_eq {p q : V} (pq : p ≠ q) {t u : ℝ} (h : lin p q t = lin p q u) : t = u := by
  have := congrFun h q; rwa [lin_snd pq, lin_snd pq] at this

/-- The image of a side. -/
lemma F_path (h : Stage K (triangles K) U ω F) (i : Fin (letters U).length) : ∃ a b, (graph K).Adj a b ∧
    num a < num b ∧ (letters U)[i].1 = s(a, b) ∧ ∀ t, F ((poly (letters U)).path i t) = lin a b t := by
  obtain ⟨hi, e⟩ := letters_get U i
  have ad := h.adj _ (List.getElem_mem hi)
  have ln : (letters U).length = U.length := by simp [letters]
  have val (t : I) : F ((poly (letters U)).path i t) =
      lin U[(i : ℕ)].1 U[(i : ℕ)].2 (dir (letters U)[i].2 t) := by
    change F (circ _ _) = _
    refine (congrArg (fun n => F (circ n _)) ln).trans ?_
    exact h.bord i hi _ (dir_mem _ t)
  by_cases lt : num U[(i : ℕ)].1 < num U[(i : ℕ)].2
  · refine ⟨_, _, ad, lt, by rw [e], fun t => ?_⟩
    rw [val, e]; simp [dir, lt]
  · refine ⟨_, _, ad.symm, lt_of_le_of_ne (not_lt.mp lt) fun k => ad.1 (num_inj k).symm,
      by rw [e]; exact Sym2.eq_swap, fun t => ?_⟩
    rw [val, e]
    simp only [dir, lt, decide_false, Bool.false_eq_true, ite_false]
    exact lin_symm _ _ _

/-- A point of the border lies on a side. -/
lemma exists_path {α : Type*} {W : Word α} (hW : 0 < W.length) {z : Disc} (hz : ‖(z : ℂ)‖ = 1) :
    ∃ i t, z = (poly W).path i t := by
  obtain ⟨y, hy, e⟩ := circ_surj hW hz
  obtain rfl : circ W.length y = z := Subtype.ext e
  obtain ⟨i, hi, r, hr, rfl⟩ : ∃ i : ℕ, i < W.length ∧ ∃ r ∈ I, y = i + r := by
    rcases hy.2.eq_or_lt with k | k
    · refine ⟨W.length - 1, by omega, 1, by simp, ?_⟩
      rw [k, Nat.cast_sub hW]; simp
    · exact ⟨⌊y⌋₊, (Nat.floor_lt hy.1).mpr k, y - ⌊y⌋₊,
        ⟨by linarith [Nat.floor_le hy.1], by linarith [Nat.lt_floor_add_one y]⟩, by ring⟩
  refine ⟨⟨i, hi⟩, ⟨dir W[i].2 r, dir_mem _ ⟨r, hr⟩⟩, ?_⟩
  change _ = circ _ (i + dir W[i].2 (dir W[i].2 r))
  congr 2
  cases W[i].2 <;> simp [dir]

variable (s : IsSurface K) (h : Stage K (triangles K) U ω F)
include s h

omit s in
/-- Only points of the border go to vertices. -/
lemma border {z : Disc} {v : V} (e : F z = Pi.single v 1) : ‖(z : ℂ)‖ = 1 := by
  refine (mem_closedBall_zero_iff.mp z.2).lt_or_eq.resolve_left fun hz => ?_
  rcases h.inner z hz with k | ⟨a, b, ab, k, -⟩ <;> rw [e, supp_single] at k
  · have := (Finset.mem_filter.mp k).2
    rw [Finset.card_singleton] at this; omega
  · have := congrArg Finset.card k
    rw [Finset.card_pair ab, Finset.card_singleton] at this; omega

/-- Points with the same image are glued, if the image is not a vertex. -/
lemma glued {z z' : Disc} (e : F z = F z') (no : ∀ v, supp (F z) ≠ {v}) :
    (poly (letters U)).pt z = (poly (letters U)).pt z' := by
  have hW : 0 < (letters U).length := List.length_pos_iff.mpr (isWord s h).1
  rcases (mem_closedBall_zero_iff.mp z.2).lt_or_eq with hz | hz
  · rw [h.inj z z' hz e]
  rcases (mem_closedBall_zero_iff.mp z'.2).lt_or_eq with hz' | hz'
  · rw [h.inj z' z hz' e.symm]
  obtain ⟨i, t, rfl⟩ := exists_path hW hz
  obtain ⟨j, u, rfl⟩ := exists_path hW hz'
  obtain ⟨a, b, ab, lt, li, hi⟩ := F_path h i
  obtain ⟨c, d, cd, lt', lj, hj⟩ := F_path h j
  have inner {a b : V} {t : I} (no : ∀ v, supp (lin a b t) ≠ {v}) : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne t.2.1 fun k => no a ?_, lt_of_le_of_ne t.2.2 fun k => no b ?_⟩
    · rw [← k, lin_zero, supp_single]
    · rw [k, lin_one, supp_single]
  have ht := inner (hi t ▸ no)
  have hu := inner (hj u ▸ e ▸ no)
  have se : ({a, b} : Finset V) = {c, d} := by
    rw [← supp_lin ab.1 ht, ← supp_lin cd.1 hu, ← hi, ← hj, e]
  -- the two sides have the same edge
  have : a = c ∧ b = d := by
    have h1 : a ∈ ({c, d} : Finset V) := se ▸ Finset.mem_insert_self _ _
    have h2 : b ∈ ({c, d} : Finset V) := se ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega
  obtain ⟨rfl, rfl⟩ := this
  rw [hi, hj] at e
  obtain rfl := Subtype.ext (lin_eq ab.1 e)
  exact Gluing.pt_eq_of _ (li.trans lj.symm) t

/-- Corners with the same vertex are glued. -/
lemma corners_glued {z z' : Disc} {v : V} (e : F z = Pi.single v 1) (e' : F z' = Pi.single v 1) :
    (poly (letters U)).pt z = (poly (letters U)).pt z' := by
  have hW : 0 < (letters U).length := List.length_pos_iff.mpr (isWord s h).1
  let G := poly (letters U)
  have cp : Continuous G.pt := continuous_quot_mk
  -- a copy of each triangle in the polygon
  have sect (r : Finset V) : ∃ E : (V → ℝ) → Disc, r ∈ triangles K → ContinuousOn E (Simplex r) ∧
      ∀ y ∈ Simplex r, F (E y) = y := by
    by_cases hr : r ∈ triangles K
    · obtain ⟨E, cE, hE⟩ := h.sect r hr
      refine ⟨Function.extend Subtype.val E fun _ => z, fun _ => ⟨?_, fun y hy => ?_⟩⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        convert cE using 1
        funext y
        exact Subtype.val_injective.extend_apply _ _ y
      · rw [show Function.extend Subtype.val E (fun _ => z) y = E ⟨y, hy⟩ from
          Subtype.val_injective.extend_apply _ _ ⟨y, hy⟩]
        exact hE ⟨y, hy⟩
    · exact ⟨fun _ => z, fun k => absurd k hr⟩
  choose E hE using sect
  have no {a b : V} (ab : a ≠ b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : V) : supp (lin a b t) ≠ {v} := by
    rw [supp_lin ab ht]
    intro k
    have := congrArg Finset.card k
    rw [Finset.card_pair ab, Finset.card_singleton] at this
    omega
  have ends {f g : ℝ → G.Space} (cf : ContinuousOn f I) (cg : ContinuousOn g I)
      (k : EqOn f g (Ioo 0 1)) : EqOn f g I :=
    k.of_subset_closure cf cg Ioo_subset_Icc_self (closure_Ioo zero_ne_one).symm.subset
  have maps {a b c : V} : MapsTo (lin a b) I (Simplex {a, b, c}) := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := lin_mem a b ht
    exact ⟨h1, h2, h3.trans (by intro x; simp; tauto)⟩
  have cE {a b c : V} (t : Tri K a b c) : ContinuousOn (fun t => G.pt (E {a, b, c} (lin a b t))) I :=
    cp.comp_continuousOn ((hE _ (tri_mem t)).1.comp (continuous_lin a b).continuousOn maps)
  -- the copies of the vertex `v` in two triangles with a common edge are glued
  have step {w x y : V} (t : Tri K v w x) (t' : Tri K v w y) :
      G.pt (E {v, w, x} (Pi.single v 1)) = G.pt (E {v, w, y} (Pi.single v 1)) := by
    have := ends (cE t) (cE t') (fun u hu => ?_) ⟨le_rfl, zero_le_one⟩
    · simpa only [lin_zero] using this
    · have hu' : u ∈ I := ⟨hu.1.le, hu.2.le⟩
      have e1 := (hE _ (tri_mem t)).2 _ (maps hu')
      have e2 := (hE _ (tri_mem t')).2 _ (maps hu')
      exact glued s h (e1.trans e2.symm) fun v => e1.symm ▸ no t.1 hu v
  -- so all copies of `v` are glued
  have all {w x a y : V} (t : Tri K v w x) (t' : Tri K v a y) :
      G.pt (E {v, w, x} (Pi.single v 1)) = G.pt (E {v, a, y} (Pi.single v 1)) := by
    have : ∀ y, Tri K v a y → G.pt (E {v, w, x} (Pi.single v 1)) = G.pt (E {v, a, y} (Pi.single v 1)) :=
      link_induction s v (fun a => ∀ y, Tri K v a y →
        G.pt (E {v, w, x} (Pi.single v 1)) = G.pt (E {v, a, y} (Pi.single v 1)))
        (fun a b k ih y hy => (ih b k).trans (by
          rw [show ({v, a, b} : Finset V) = {v, b, a} by rw [Finset.pair_comm]]
          exact step k.flip hy)) (t.adj s) (t'.adj s) (fun y hy => step t hy)
    exact this y t'
  -- and a corner of the polygon is glued with the copy of its vertex
  have corner {z : Disc} (e : F z = Pi.single v 1) :
      ∃ w x, Tri K v w x ∧ G.pt z = G.pt (E {v, w, x} (Pi.single v 1)) := by
    have hz := border h e
    obtain ⟨i, t, rfl⟩ := exists_path hW hz
    obtain ⟨a, b, ab, -, -, hi⟩ := F_path h i
    obtain ⟨x, _, -, hx⟩ := two_triangles s ab
    have tx := (hx x).mpr (Or.inl rfl)
    have cpa : Continuous (G.path i) := (regular_poly (letters U)).cont i
    have := ends (f := fun t => G.pt (G.path i (projIcc 0 1 zero_le_one t)))
      (by have := cp.comp (cpa.comp (continuous_projIcc (h := zero_le_one' ℝ))); exact this.continuousOn)
      (cE tx) (fun u hu => ?_) t.2
    · dsimp only at this
      rw [projIcc_val, ← hi, e] at this
      rw [this]
      have va : v = a ∨ v = b := by
        have k : v ∈ supp (lin a b t) := by rw [← hi, e, supp_single]; exact Finset.mem_singleton_self v
        simpa using (lin_mem a b t.2).2.2 k
      rcases va with rfl | rfl
      · exact ⟨b, x, tx, rfl⟩
      · exact ⟨a, x, tx.swap, by rw [show ({v, a, x} : Finset V) = {a, v, x} from Finset.insert_comm _ _ _]⟩
    · have hu' : u ∈ I := ⟨hu.1.le, hu.2.le⟩
      have e1 := (hE _ (tri_mem tx)).2 _ (maps hu')
      have e2 := hi (projIcc 0 1 zero_le_one u)
      rw [projIcc_of_mem _ hu'] at e2
      dsimp only
      rw [projIcc_of_mem _ hu']
      exact glued s h (e2.trans e1.symm) fun v => e2.symm ▸ no ab.1 hu v
  obtain ⟨w, x, t, k⟩ := corner e
  obtain ⟨w', x', t', k'⟩ := corner e'
  exact k.trans ((all t t').trans k'.symm)

/-- Two points have the same image in `|K|` exactly if they are glued. -/
theorem fibres (z z' : Disc) :
    (poly (letters U)).pt z = (poly (letters U)).pt z' ↔ F z = F z' := by
  constructor
  · intro e
    have := Quot.eqvGen_exact e
    induction this with
    | rel p q k =>
      obtain ⟨i, j, t, l, rfl, rfl⟩ := k
      obtain ⟨a, b, ab, lt, li, hi⟩ := F_path h i
      obtain ⟨c, d, cd, lt', lj, hj⟩ := F_path h j
      rw [hi, hj]
      have : s(a, b) = s(c, d) := li.symm.trans (l.trans lj)
      rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · omega
    | refl p => rfl
    | symm p q k ih => exact (ih (Quot.eqvGen_sound k)).symm
    | trans p q u k l ih ih' => exact (ih (Quot.eqvGen_sound k)).trans (ih' (Quot.eqvGen_sound l))
  · intro e
    by_cases no : ∃ v, supp (F z) = {v}
    · obtain ⟨v, hv⟩ := no
      -- a point whose support is one vertex is this vertex
      have : F z = Pi.single v 1 := by
        obtain ⟨r, -, h0, h1, -⟩ := (h.image _).mp ⟨z, rfl⟩
        have out (w) (hw : w ≠ v) : F z w = 0 := by
          refine le_antisymm (not_lt.mp fun k => hw ?_) (h0 w)
          have := mem_supp.mpr k
          rwa [hv, Finset.mem_singleton] at this
        funext w
        by_cases hw : w = v
        · subst hw
          rw [Finset.sum_eq_single w (fun x _ hx => out x hx) (fun k => absurd (Finset.mem_univ w) k)] at h1
          simp [h1]
        · simp [out w hw, hw]
      exact corners_glued s h this (e.symm.trans this)
    · push Not at no
      exact glued s h e no

end
end Arche.Lessons.SurfaceWords.Fibres
