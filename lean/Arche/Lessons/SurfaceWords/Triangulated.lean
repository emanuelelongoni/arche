import Arche.Lessons.SurfaceWords.Fibres
import Arche.Lessons.SurfaceWords.CornerCount
import Arche.Lessons.SurfaceWords.SurfacePoints

/-! top.surfaces.words.proof: the theorem. `triangulated` is Step 2, with two additions that
top.surfaces.coverings needs: the characteristic of the complex is the one of the word, and the complex is
orientable exactly if each letter occurs with both exponents. -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Words
open Arche.Lessons.SurfaceWords.Points Arche.Lessons.SurfaceWords.Complexes
open Arche.Lessons.SurfaceWords.Plans Arche.Lessons.SurfaceWords.PlanSteps
open Arche.Lessons.SurfaceWords.Realisation Arche.Lessons.SurfaceWords.Stages
open Arche.Lessons.SurfaceWords.Fibres
namespace Arche.Lessons.SurfaceWords.Triangulated
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {K : Finset (Finset V)}

omit [Fintype V] in
/-- Each simplex lies in a triangle. -/
lemma exists_sup (s : IsSurface K) {r : Finset V} (hr : r ∈ K) : ∃ t ∈ triangles K, r ⊆ t := by
  have edge {a b : V} (ab : (graph K).Adj a b) : ∃ t ∈ triangles K, {a, b} ⊆ t := by
    obtain ⟨x, _, -, hx⟩ := two_triangles s ab
    refine ⟨_, tri_mem ((hx x).mpr (Or.inl rfl)), ?_⟩
    intro y; simp; tauto
  have h0 : 0 < r.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp fun e => s.nonempty (e ▸ hr))
  have h3 := s.dim r hr
  rcases (by omega : r.card = 1 ∨ r.card = 2 ∨ r.card = 3) with h | h | h
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨w, vw⟩ := exists_neighbour s v
    obtain ⟨t, ht, k⟩ := edge vw
    exact ⟨t, ht, fun x hx => k (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hx)))⟩
  · obtain ⟨a, b, ab, rfl⟩ := Finset.card_eq_two.mp h
    exact edge ⟨ab, hr⟩
  · exact ⟨r, Finset.mem_filter.mpr ⟨hr, h⟩, subset_rfl⟩

variable {U : List (V × V)} {ω : V → V → V → Bool} {F : Disc → V → ℝ}

/-- The image of the polygon is `|K|`. -/
lemma range_eq (s : IsSurface K) (h : Stage K (triangles K) U ω F) : range F = Real K := by
  ext y
  rw [h.image]
  constructor
  · rintro ⟨t, ht, hy⟩
    refine ⟨fun v => ⟨hy.1 v, simplex_le hy v⟩, hy.2.1, ?_⟩
    exact s.down t (Finset.mem_filter.mp ht).1 _ hy.2.2 (supp_nonempty hy.2.1).ne_empty
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨t, ht, k⟩ := exists_sup s h3
    exact ⟨t, ht, fun v => (h1 v).1, h2, k⟩

lemma single_mem (s : IsSurface K) (v : V) : (Pi.single v 1 : V → ℝ) ∈ Real K := by
  refine ⟨fun w => ?_, by simp, by rw [supp_single]; exact s.vertex v⟩
  rw [Pi.single_apply]; split_ifs <;> simp

/-- The classes of corners are the vertices. -/
lemma card_corners (s : IsSurface K) (h : Stage K (triangles K) U ω F) :
    Classification.V (letters U) = Fintype.card V := by
  let G := poly (letters U)
  have hW : 0 < (letters U).length := List.length_pos_iff.mpr (isWord s h).1
  have ex (v : V) : ∃ z, F z = Pi.single v 1 := by
    have := single_mem s v
    rwa [← range_eq s h] at this
  choose c hc using ex
  have inj : Function.Injective fun v => G.pt (c v) := by
    intro v w e
    have e := (fibres s h _ _).mp e
    rw [hc, hc] at e
    have := congrArg supp e
    rw [supp_single, supp_single] at this
    exact Finset.singleton_injective this
  have eq : Classification.corners (letters U) = range fun v => G.pt (c v) := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, corner (letters U) (i, b) = i := by
        refine ⟨!(letters U)[i].2, ?_⟩
        unfold corner; cases (letters U)[i].2 <;> rfl
      have e := path_tip (letters U) (i, b)
      rw [hb] at e
      obtain ⟨x, y, -, -, -, hi⟩ := F_path h i
      have k := hi (tip b)
      have : ∃ v, F (circ (letters U).length i) = Pi.single v 1 := by
        rw [← e, k]
        cases b
        · exact ⟨x, lin_zero x y⟩
        · exact ⟨y, lin_one x y⟩
      obtain ⟨v, hv⟩ := this
      exact ⟨v, (fibres s h _ _).mpr ((hc v).trans hv.symm)⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨i, t, e⟩ := exists_path hW (border h (hc v))
      obtain ⟨x, y, xy, -, -, hi⟩ := F_path h i
      have k : lin x y t = Pi.single v 1 := by rw [← hi, ← e, hc]
      have ht : IsEnd t := by
        by_contra no
        have : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne t.2.1 fun e => no (Or.inl (Subtype.ext e.symm)),
          lt_of_le_of_ne t.2.2 fun e => no (Or.inr (Subtype.ext e))⟩
        have := congrArg Finset.card ((supp_lin xy.1 this).symm.trans ((congrArg supp k).trans (supp_single v)))
        rw [Finset.card_pair xy.1, Finset.card_singleton] at this
        omega
      obtain ⟨b, rfl⟩ := ht.eq_tip
      refine ⟨⟨corner (letters U) (i, b) % (letters U).length, Nat.mod_lt _ hW⟩, ?_⟩
      dsimp only
      rw [circ_nat hW, ← path_tip, ← e]
  rw [Classification.V, eq, ← Nat.card_coe_set_eq, Nat.card_range_of_injective inj, Nat.card_eq_fintype_card]

/-- Step 2 of top.surfaces.words.proof, with the characteristic and the orientability. -/
theorem triangulated (s : IsSurface K) : ∃ W : Word (Sym2 V), IsWord W ∧ Nonempty (Real K ≃ₜ Surface W) ∧
    Complexes.chi K = Classification.chi W ∧ (Orientable K ↔ Classification.Both W) := by
  obtain ⟨U, ω, F, h⟩ := complete s
  refine ⟨letters U, isWord s h, ?_, ?_, ?_⟩
  · let f : Disc → Real K := fun z => ⟨F z, by rw [← range_eq s h]; exact ⟨z, rfl⟩⟩
    have cf : Continuous f := h.cont.subtype_mk _
    have sf : Function.Surjective f := fun y => by
      obtain ⟨z, hz⟩ : (y : V → ℝ) ∈ range F := by rw [range_eq s h]; exact y.2
      exact ⟨z, Subtype.ext hz⟩
    obtain ⟨e, -⟩ := same_fibres (cf.isClosedMap.isQuotientMap cf sf) isQuotientMap_quot_mk
      fun z z' => by
        rw [Subtype.ext_iff]
        exact (fibres s h z z').symm
    exact ⟨e⟩
  · have h1 := card_corners s h
    have h2 := CornerCount.length_eq (isWord s h)
    have h3 : (letters U).length = U.length := List.length_map _
    have h4 := h.len
    have h5 := three_two s
    unfold Complexes.chi Classification.chi
    rw [h1]
    omega
  · rw [orientable_iff s h.toPlan]
    have mem (a b : V) (ab : num a < num b) : (((s(a, b), true) ∈ letters U) ↔ (a, b) ∈ U) ∧
        (((s(a, b), false) ∈ letters U) ↔ (b, a) ∈ U) := by
      unfold letters
      simp only [List.mem_map, Prod.mk.injEq, Prod.exists, decide_eq_true_eq, decide_eq_false_iff_not]
      constructor
      · constructor
        · rintro ⟨c, d, m, e, lt⟩
          rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact m
          · omega
        · exact fun m => ⟨a, b, m, rfl, ab⟩
      · constructor
        · rintro ⟨c, d, m, e, lt⟩
          rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd ab lt
          · exact m
        · exact fun m => ⟨b, a, m, Sym2.eq_swap, by omega⟩
    constructor
    · intro both l hl
      obtain ⟨⟨l, b⟩, k, rfl⟩ := List.mem_map.mp hl
      obtain ⟨⟨a, c⟩, m, e⟩ := List.mem_map.mp k
      obtain rfl : s(a, c) = l := congrArg Prod.fst e
      have m' := both a c m
      have ne := (h.adj _ m).1
      dsimp only at ne ⊢
      rcases lt_or_gt_of_ne fun k => ne (num_inj k) with lt | lt
      · exact ⟨(mem a c lt).1.mpr m, (mem a c lt).2.mpr m'⟩
      · rw [Sym2.eq_swap]
        exact ⟨(mem c a lt).1.mpr m', (mem c a lt).2.mpr m⟩
    · intro both a b m
      have ne := (h.adj _ m).1
      dsimp only at ne
      rcases lt_or_gt_of_ne fun k => ne (num_inj k) with lt | lt
      · have m1 := (mem a b lt).1.mpr m
        exact (mem a b lt).2.mp (both _ (List.mem_map.mpr ⟨_, m1, rfl⟩)).2
      · have m1 := (mem b a lt).2.mpr m
        exact (mem b a lt).1.mp (both _ (List.mem_map.mpr ⟨_, m1, rfl⟩)).1

/-- top.surfaces.words.proof. (a) For each word `W` the space `|W|` is compact, connected and Hausdorff, and
each point has a neighbourhood that is homeomorphic to an open disc. (b) For each complex `K` as in the text the
space `|K|` is homeomorphic to `|W|` for some word `W`. -/
theorem words :
    (∀ {α : Type*} [DecidableEq α] {W : Word α}, IsWord W →
      CompactSpace (Surface W) ∧ ConnectedSpace (Surface W) ∧ T2Space (Surface W) ∧
      ∀ x : Surface W, ∃ N : Set (Surface W), IsOpen N ∧ x ∈ N ∧ Nonempty (N ≃ₜ Metric.ball (0 : ℂ) 1)) ∧
    ∀ {V : Type*} [DecidableEq V] [Fintype V] {K : Finset (Finset V)}, IsSurface K →
      ∃ W : Word (Sym2 V), IsWord W ∧ Nonempty (Real K ≃ₜ Surface W) :=
  ⟨fun hW => SurfacePoints.closed_surface hW, fun s => by
    obtain ⟨W, hW, e, -⟩ := triangulated s
    exact ⟨W, hW, e⟩⟩

end
end Arche.Lessons.SurfaceWords.Triangulated
