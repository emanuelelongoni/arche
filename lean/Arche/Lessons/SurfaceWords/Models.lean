import Arche.Lessons.SurfaceWords.CoveringSpace

/-! Complexes that are given by a list of triangles, for top.surfaces.coverings: the text there takes `S_h` and
`N_k` to be spaces of complexes, which needs a triangulation of each of them.

`Good T L`: the triangles in the list `T` form a complex as in (b) of top.surfaces.words, where `L v` are the
neighbours of `v` in their cyclic order. All conditions are finite comparisons. `isSurface` and `chi_eq` are
the consequences, and `oriented` and `moebius` decide the orientability. -/

open Finset
open Arche.Lessons.SurfaceWords.Complexes Arche.Lessons.SurfaceWords.Plans
namespace Arche.Lessons.SurfaceWords.Models

variable {n : ℕ}

/-- A triangle with an order of its vertices. -/
abbrev Tr (n : ℕ) := Fin n × Fin n × Fin n

/-- The vertices of a triangle. -/
def verts (t : Tr n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}

/-- `v` is a vertex of `t`. -/
def isIn (v : Fin n) (t : Tr n) : Prop := v = t.1 ∨ v = t.2.1 ∨ v = t.2.2
instance (v : Fin n) (t : Tr n) : Decidable (isIn v t) := by unfold isIn; infer_instance

lemma mem_verts {v : Fin n} {t : Tr n} : v ∈ verts t ↔ isIn v t := by simp [verts, isIn]

/-- The faces of the triangles. -/
def cx (T : List (Tr n)) : Finset (Finset (Fin n)) := univ.filter fun s => s ≠ ∅ ∧ ∃ t ∈ T, s ⊆ verts t

lemma mem_cx {T : List (Tr n)} {s : Finset (Fin n)} : s ∈ cx T ↔ s ≠ ∅ ∧ ∃ t ∈ T, s ⊆ verts t := by simp [cx]

/-- The conditions. -/
structure Good (T : List (Tr n)) (L : Fin n → List (Fin n)) : Prop where
  diff : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  nodup : T.Pairwise fun t t' => ¬ (isIn t.1 t' ∧ isIn t.2.1 t' ∧ isIn t.2.2 t')
  three : ∀ v, 3 ≤ (L v).length ∧ (L v).Nodup
  nb : ∀ v w, w ∈ L v ↔ v ≠ w ∧ ∃ t ∈ T, isIn v t ∧ isIn w t
  tri : ∀ v, ∀ i j : Fin (L v).length, i ≠ j → ((∃ t ∈ T, isIn v t ∧ isIn ((L v)[i]) t ∧ isIn ((L v)[j]) t) ↔
    (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val + 1 = (L v).length ∧ j.val = 0) ∨
      (j.val + 1 = (L v).length ∧ i.val = 0)))
  conn : ∀ v w, v = w ∨ w ∈ L v ∨ ∃ u ∈ L v, w ∈ L u
  some : 0 < n

variable {T : List (Tr n)} {L : Fin n → List (Fin n)}

lemma adj_iff {v w : Fin n} : (graph (cx T)).Adj v w ↔ v ≠ w ∧ ∃ t ∈ T, isIn v t ∧ isIn w t := by
  change v ≠ w ∧ {v, w} ∈ cx T ↔ _
  rw [mem_cx]
  simp only [insert_subset_iff, singleton_subset_iff, mem_verts]
  simp

lemma tri_iff {v w x : Fin n} : {v, w, x} ∈ cx T ↔ ∃ t ∈ T, isIn v t ∧ isIn w t ∧ isIn x t := by
  rw [mem_cx]
  simp only [insert_subset_iff, singleton_subset_iff, mem_verts]
  simp

lemma cycle_adj {k : ℕ} (i j : Fin (k + 3)) : (SimpleGraph.cycleGraph (k + 3)).Adj i j ↔
    (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val + 1 = k + 3 ∧ j.val = 0) ∨ (j.val + 1 = k + 3 ∧ i.val = 0)) := by
  have key (i j : Fin (k + 3)) : i - j = 1 ↔ (j.val + 1 = i.val ∨ (j.val + 1 = k + 3 ∧ i.val = 0)) := by
    rw [sub_eq_iff_eq_add', ← Fin.val_inj, Fin.val_add_one]
    have h1 := i.2
    have h2 := j.2
    by_cases h : j = Fin.last (k + 2)
    · rw [ite_eq_left h]
      have : j.val = k + 2 := by rw [h]; rfl
      omega
    · rw [ite_eq_right h]
      have : j.val ≠ k + 2 := fun e => h (Fin.ext e)
      omega
  rw [SimpleGraph.cycleGraph_adj, key, key]
  tauto

/-- The complex is as in (b) of top.surfaces.words. -/
theorem isSurface (g : Good T L) : IsSurface (cx T) where
  nonempty h := (mem_cx.mp h).1 rfl
  vertex v := by
    obtain ⟨h3, -⟩ := g.three v
    obtain ⟨-, t, ht, hv, -⟩ := (g.nb v ((L v)[0])).mp (List.getElem_mem _)
    exact mem_cx.mpr ⟨by simp, t, ht, singleton_subset_iff.mpr (mem_verts.mpr hv)⟩
  down s hs r sub ne := by
    obtain ⟨-, t, ht, k⟩ := mem_cx.mp hs
    exact mem_cx.mpr ⟨ne, t, ht, sub.trans k⟩
  dim s hs := by
    obtain ⟨-, t, -, k⟩ := mem_cx.mp hs
    exact (card_le_card k).trans card_le_three
  conn := by
    have ad {v w : Fin n} (h : w ∈ L v) : (graph (cx T)).Reachable v w :=
      (adj_iff.mpr ((g.nb v w).mp h)).reachable
    refine { preconnected := fun v w => ?_, nonempty := ⟨⟨0, g.some⟩⟩ }
    rcases g.conn v w with rfl | h | ⟨u, h, h'⟩
    exacts [.refl _, ad h, (ad h).trans (ad h')]
  link v := by
    obtain ⟨h3, nd⟩ := g.three v
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h3
    refine ⟨k, fun i => (L v)[(Fin.cast hk.symm i).val], fun i j e => ?_, fun w => ?_, fun i j ij => ?_⟩
    · have := (List.Nodup.getElem_inj_iff nd).mp e
      exact Fin.ext this
    · rw [adj_iff, ← g.nb]
      constructor
      · rintro ⟨i, rfl⟩; exact List.getElem_mem _
      · intro h
        obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
        exact ⟨⟨i, hk ▸ hi⟩, e⟩
    · rw [tri_iff, cycle_adj]
      have := g.tri v (Fin.cast hk.symm i) (Fin.cast hk.symm j) fun e => ij (Fin.ext (by have := congrArg Fin.val e; exact this))
      refine this.trans ?_
      simp only [Fin.val_cast, hk]

lemma card_verts (g : Good T L) {t : Tr n} (ht : t ∈ T) : (verts t).card = 3 := by
  obtain ⟨h1, h2, h3⟩ := g.diff t ht
  exact card_eq_three.mpr ⟨_, _, _, h1, h2, h3, rfl⟩

/-- The characteristic. -/
theorem chi_eq (g : Good T L) : 2 * chi (cx T) = 2 * n - T.length := by
  have e : triangles (cx T) = (T.map verts).toFinset := by
    ext s
    rw [List.mem_toFinset, List.mem_map, triangles, mem_filter, mem_cx]
    constructor
    · rintro ⟨⟨-, t, ht, sub⟩, h3⟩
      exact ⟨t, ht, (eq_of_subset_of_card_le sub (by rw [card_verts g ht, h3])).symm⟩
    · rintro ⟨t, ht, rfl⟩
      have := card_verts g ht
      exact ⟨⟨fun e => by rw [e] at this; simp at this, t, ht, subset_rfl⟩, this⟩
  have nd : (T.map verts).Nodup := by
    refine List.pairwise_map.mpr (g.nodup.imp fun {t t'} h e => h ?_)
    refine ⟨?_, ?_, ?_⟩ <;> rw [← mem_verts, ← e] <;> simp [verts]
  have h := three_two (isSurface g)
  rw [e, List.toFinset_card_of_nodup nd, List.length_map] at h
  unfold chi
  rw [e, List.toFinset_card_of_nodup nd, List.length_map, Fintype.card_fin]
  omega

/-! ### Orientability -/

/-- The three ways to pass a triangle in its direction. -/
def turns (t : Tr n) : List (Tr n) := [t, (t.2.1, t.2.2, t.1), (t.2.2, t.1, t.2.1)]

/-- The orientation that the list gives. -/
def dirs (T : List (Tr n)) (a b c : Fin n) : Bool := decide (∃ t ∈ T, (a, b, c) ∈ turns t)

/-- No edge is passed twice in the same direction. -/
def Oriented (T : List (Tr n)) : Prop := T.Pairwise fun t t' =>
  ¬ (t.1 = t'.1 ∧ t.2.1 = t'.2.1) ∧ ¬ (t.1 = t'.2.1 ∧ t.2.1 = t'.2.2) ∧ ¬ (t.1 = t'.2.2 ∧ t.2.1 = t'.1) ∧
  ¬ (t.2.1 = t'.1 ∧ t.2.2 = t'.2.1) ∧ ¬ (t.2.1 = t'.2.1 ∧ t.2.2 = t'.2.2) ∧ ¬ (t.2.1 = t'.2.2 ∧ t.2.2 = t'.1) ∧
  ¬ (t.2.2 = t'.1 ∧ t.1 = t'.2.1) ∧ ¬ (t.2.2 = t'.2.1 ∧ t.1 = t'.2.2) ∧ ¬ (t.2.2 = t'.2.2 ∧ t.1 = t'.1)
instance (T : List (Tr n)) : Decidable (Oriented T) := by unfold Oriented; infer_instance

theorem oriented (g : Good T L) (o : Oriented T) : Orientable (cx T) := by
  have hd {a b c : Fin n} : dirs T a b c = true ↔ ∃ t ∈ T, (a, b, c) ∈ turns t := by
    unfold dirs; exact decide_eq_true_iff
  have cyc {a b c : Fin n} (h : dirs T a b c = true) : dirs T b c a = true := by
    obtain ⟨t, ht, m⟩ := hd.mp h
    refine hd.mpr ⟨t, ht, ?_⟩
    simp only [turns, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at m ⊢
    tauto
  have one {a b c : Fin n} (t : Tri (cx T) a b c) : dirs T a b c = true ∨ dirs T b a c = true := by
    obtain ⟨ab, ac, bc, h⟩ := t
    obtain ⟨t, ht, h1, h2, h3⟩ := tri_iff.mp h
    have : (a, b, c) ∈ turns t ∨ (b, a, c) ∈ turns t := by
      obtain ⟨x, y, z⟩ := t
      simp only [turns, isIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2 h3 ⊢
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;>
        first | exact absurd rfl ab | exact absurd rfl ac | exact absurd rfl bc | simp
    exact this.imp (fun h => hd.mpr ⟨t, ht, h⟩) fun h => hd.mpr ⟨t, ht, h⟩
  have two {a b c : Fin n} (h : dirs T a b c = true) (h' : dirs T b a c = true) : False := by
    obtain ⟨⟨x, y, z⟩, ht, m⟩ := hd.mp h
    obtain ⟨⟨x', y', z'⟩, ht', m'⟩ := hd.mp h'
    have d := g.diff _ ht
    by_cases e : (x, y, z) = (x', y', z')
    · obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using e
      simp only [turns, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m m'
      rcases m with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp_all
    · have pw := g.nodup.imp (S := fun t t' => ¬ (isIn t.1 t' ∧ isIn t.2.1 t' ∧ isIn t.2.2 t') ∨
        ¬ (isIn t'.1 t ∧ isIn t'.2.1 t ∧ isIn t'.2.2 t)) fun h => Or.inl h
      have : Std.Symm fun t t' : Tr n => ¬ (isIn t.1 t' ∧ isIn t.2.1 t' ∧ isIn t.2.2 t') ∨
        ¬ (isIn t'.1 t ∧ isIn t'.2.1 t ∧ isIn t'.2.2 t) := ⟨fun _ _ h => Or.symm h⟩
      refine (pw.forall ht ht' e).elim ?_ ?_ <;> intro k <;> apply k <;>
        simp only [turns, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m m' <;>
        rcases m with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases m' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [isIn]
  have eq {a b x y : Fin n} (h : dirs T a b x = true) (h' : dirs T a b y = true) : x = y := by
    obtain ⟨⟨p, q, r⟩, ht, m⟩ := hd.mp h
    obtain ⟨⟨p', q', r'⟩, ht', m'⟩ := hd.mp h'
    have d := g.diff _ ht
    simp only [turns, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m m'
    by_cases e : (p, q, r) = (p', q', r')
    · obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using e
      dsimp only at d
      rcases m with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases m' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        first | exact h3.symm | exact absurd h1 d.1 | exact absurd h1.symm d.1 | exact absurd h1 d.2.1 |
          exact absurd h1.symm d.2.1 | exact absurd h1 d.2.2 | exact absurd h1.symm d.2.2
    · exfalso
      have : Std.Symm fun t t' : Tr n => ∀ a b x y, (a, b, x) ∈ turns t → (a, b, y) ∉ turns t' :=
        ⟨fun _ _ h a b x y m m' => h a b y x m' m⟩
      have := (List.Pairwise.imp (S := fun t t' : Tr n => ∀ a b x y, (a, b, x) ∈ turns t → (a, b, y) ∉ turns t') (by
        rintro ⟨p, q, r⟩ ⟨p', q', r'⟩ k a b x y m m'
        simp only [turns, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m m'
        dsimp only at k
        rcases m with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases m' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp at k) o).forall
        ht ht' e a b x y
      simp only [turns, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
      exact this m m'
  refine ⟨dirs T, fun a b c t => ⟨?_, ?_⟩, fun a b x y xy t t' => ?_⟩
  · rw [Bool.eq_iff_iff]; exact ⟨fun h => cyc (cyc h), cyc⟩
  · cases h : dirs T a b c
    · exact (one t).resolve_left (by rw [h]; decide)
    · exact Bool.eq_false_iff.mpr fun h' => two h h'
  · cases h : dirs T a b x <;> cases h' : dirs T a b y
    · have k := (one t).resolve_left (by rw [h]; decide)
      have k' := (one t').resolve_left (by rw [h']; decide)
      exact absurd (eq k k') xy
    · rfl
    · rfl
    · exact absurd (eq h h') xy

/-- A band of five triangles that closes up with a twist cannot be oriented. -/
theorem moebius {V : Type*} [DecidableEq V] {K : Finset (Finset V)} (m : Fin 5 → V)
    (h : ∀ i, Tri K (m i) (m (i + 1)) (m (i + 2))) (ne : ∀ i, m i ≠ m (i + 3)) : ¬ Orientable K := by
  rintro ⟨ω, o, co⟩
  have step (i) : ω (m i) (m (i + 1)) (m (i + 2)) = !ω (m (i + 1)) (m (i + 1 + 1)) (m (i + 1 + 2)) := by
    have e1 : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
    have e2 : i + 1 + 2 = i + 3 := by rw [add_assoc]; rfl
    rw [e1, e2, ← (o _ _ _ (h i)).1]
    refine co _ _ _ _ (ne i) (h i).swap.flip ?_
    have := h (i + 1)
    rwa [e1, e2] at this
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  have h3 := step 3
  have h4 := step 4
  simp only [Fin.isValue, show (0 : Fin 5) + 1 = 1 from rfl, show (1 : Fin 5) + 1 = 2 from rfl,
    show (2 : Fin 5) + 1 = 3 from rfl, show (3 : Fin 5) + 1 = 4 from rfl, show (4 : Fin 5) + 1 = 0 from rfl] at h0 h1 h2 h3 h4
  rw [h1, h2, h3, h4] at h0
  cases ω (m 0) (m 1) (m (0 + 2)) <;> simp at h0

end Arche.Lessons.SurfaceWords.Models
