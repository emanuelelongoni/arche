import Arche.Lessons.SimplicialCohomology.Duality
import Arche.Lessons.SimplicialCohomology.Orientations
import Arche.Lessons.SimplicialCohomology.FalseSquare
import Arche.Lessons.Simplicial.Euler

/-! The Euler characteristic of a closed surface whose triangles can be oriented is even and at most
2. So the projective plane with 6 vertices has no such orientation. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.Even
open Finset Module Relation Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared
open DualEdges DualCycles Orientations
open Arche.Lessons.Morse.HeightsSurface (IsSurface IsCycle)
open Arche.Lessons.Morse.Paths (Connected chi connectedBetti edgeIff three)
open Arche.Lessons.Morse.OneSimplex (betti)
open Arche.Lessons.Morse.SurfaceTrees (Neighbours)
open Arche.Lessons.Simplicial.Components (Vertex edge)

section neighbours
variable {V : Type} [Finite V] [LinearOrder V] {K : Complex V} (hK : IsSurface K)
include hK

/-- Each vertex lies in a triangle, and any two triangles at a vertex can be joined by a chain of
neighbours, since they form a cycle. -/
lemma at_vertex (v : Vertex K) : (∃ t : Face K 3, v.val ∈ t.val) ∧
    ∀ s t : Face K 3, v.val ∈ s.val → v.val ∈ t.val → EqvGen (Neighbours K) s t := by
  obtain ⟨m, c, three, inj, link⟩ := hK v.val v.property
  have := NeZero.mk (show m ≠ 0 by omega)
  have e1 (i : ZMod m) : v.val ∉ ({c i} : Finset V) ∧ insert v.val {c i} ∈ K.faces :=
    (link _).mpr (.inr (.inl ⟨i, rfl⟩))
  have e2 (i : ZMod m) : v.val ∉ ({c i, c (i+1)} : Finset V) ∧
      insert v.val {c i, c (i+1)} ∈ K.faces := (link _).mpr (.inr (.inr ⟨i, rfl⟩))
  let tr (i : ZMod m) : Face K 3 := ⟨insert v.val {c i, c (i+1)}, (e2 i).2, by
    rw [card_insert_of_notMem (e2 i).1,
      card_pair (inj.ne (Arche.Lessons.Morse.HeightsSurface.neOne three i))]⟩
  have step (i : ZMod m) : EqvGen (Neighbours K) (tr i) (tr (i+1)) := by
    by_cases h : tr i = tr (i+1)
    · rw [← h]; exact .refl _
    · refine .rel _ _ ⟨h, insert v.val {c (i+1)}, (e1 _).2, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem (e1 _).1, card_singleton]
      · exact insert_subset_insert _ (by simp)
      · exact insert_subset_insert _ (by simp)
  have walk (n : ℕ) : EqvGen (Neighbours K) (tr 0) (tr n) := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact .refl _
    | succ n ih => rw [Nat.cast_succ]; exact .trans _ _ _ ih (step _)
  have all (t : Face K 3) (h : v.val ∈ t.val) : EqvGen (Neighbours K) (tr 0) t := by
    have back : insert v.val (t.val.erase v.val) = t.val := insert_erase h
    have size := card_erase_add_one h
    rw [t.property.2] at size
    rcases (link (t.val.erase v.val)).mp ⟨notMem_erase _ _, by rw [back]; exact t.property.1⟩ with
      g | ⟨i, g⟩ | ⟨i, g⟩
    · rw [g, card_empty] at size; omega
    · rw [g, card_singleton] at size; omega
    · rw [show t = tr i from Subtype.ext (by rw [← back, g])]
      have := walk i.val
      rwa [ZMod.natCast_zmod_val] at this
  exact ⟨⟨tr 0, mem_insert_self _ _⟩, fun s t hs ht => .trans _ _ _ (.symm _ _ (all s hs)) (all t ht)⟩

/-- Any two triangles can be joined by a chain of neighbours. -/
lemma joined (conn : Connected K) (s t : Face K 3) : EqvGen (Neighbours K) s t := by
  have move : ∀ v w : Vertex K, EqvGen (edge K) v w → ∀ s t : Face K 3, v.val ∈ s.val →
      w.val ∈ t.val → EqvGen (Neighbours K) s t := by
    intro v w h
    induction h with
    | rel v w h =>
      intro s t hs ht
      obtain ⟨u, _, _, hu, _, _⟩ := two hK ⟨{v.val, w.val}, h.2,
        card_pair (Subtype.coe_injective.ne h.1)⟩
      exact .trans _ _ _ ((at_vertex hK v).2 s u hs (hu (by simp)))
        ((at_vertex hK w).2 u t (hu (by simp)) ht)
    | refl v => exact (at_vertex hK v).2
    | symm v w _ ih => exact fun s t hs ht => .symm _ _ (ih t s ht hs)
    | trans v w x _ _ ih ih' =>
      intro s t hs ht
      obtain ⟨u, hu⟩ := (at_vertex hK w).1
      exact .trans _ _ _ (ih s u hs hu) (ih' u t hu ht)
  obtain ⟨v, hv⟩ := card_pos.mp (by rw [s.property.2]; norm_num : 0 < s.val.card)
  obtain ⟨w, hw⟩ := card_pos.mp (by rw [t.property.2]; norm_num : 0 < t.val.card)
  refine move ⟨v, K.down s.property.1 (singleton_subset_iff.mpr hv)⟩
    ⟨w, K.down t.property.1 (singleton_subset_iff.mpr hw)⟩ ?_ s t hv hw
  have := conn.2 ⟨v, K.down s.property.1 (singleton_subset_iff.mpr hv)⟩
    ⟨w, K.down t.property.1 (singleton_subset_iff.mpr hw)⟩
  exact this.mono fun a b h => (edgeIff a b).mp h
end neighbours

section numbers
variable {R : Type} [Field R] {V : Type} [Finite V] [LinearOrder V] {K : Complex V}

/-- In a cycle the coefficients of two neighbouring triangles agree, compared with `[K]`. So all cycles
are multiples of `[K]`. -/
lemma multiples (hK : IsSurface K) (conn : Connected K) {ε : Face K 3 → R}
    (h : ∀ t, ε t = 1 ∨ ε t = -1) (hε : (chains R K).bd 1 (whole ε) = 0)
    {x : (chains R K).X 2} (hx : (chains R K).bd 1 x = 0) : ∃ r : R, x = r • whole ε := by
  let c : Face K 3 → R := fun t => (Chains.basis R).repr x.val t.val
  have ex : x = whole c := expand (K := K) (k := 3) x
  rw [ex] at hx
  have sq : ∀ t, ε t * ε t = 1 := fun t => by rcases h t with g | g <;> simp [g]
  have near : ∀ s t, Neighbours K s t → c s * ε s = c t * ε t := by
    rintro s t ⟨n, e, he, ce, hs, ht⟩
    obtain ⟨a, b, n', ha, hb, only⟩ := two hK ⟨e, he, ce⟩
    have zero : ∀ f : Face K 3 → R, (chains R K).bd 1 (whole f) = 0 →
        f a * inc R a.val e + f b * inc R b.val e = 0 := by
      intro f hf
      rw [← sum_two n' ha hb only fun r => f r * inc R r.val e]
      refine Eq.trans ?_ ((whole_cycle f).mp hf ⟨e, he, ce⟩)
      refine sum_congr rfl fun r _ => ?_
      split
      · rfl
      · next g => rw [inc_zero g, mul_zero]
    have z₁ := zero c hx
    have z₂ := zero ε hε
    have ab : c a * ε a = c b * ε b := by
      rcases inc_unit (R := R) ha (by rw [a.property.2, ce]) with p | p <;>
        rcases inc_unit (R := R) hb (by rw [b.property.2, ce]) with q | q <;>
        rw [p, q] at z₁ z₂
      · linear_combination ε a * z₁ - c b * z₂
      · linear_combination ε a * z₁ + c b * z₂
      · linear_combination -ε a * z₁ - c b * z₂
      · linear_combination -ε a * z₁ + c b * z₂
    rcases only s hs with rfl | rfl <;> rcases only t ht with rfl | rfl
    · rfl
    · exact ab
    · exact ab.symm
    · rfl
  have const : ∀ s t, EqvGen (Neighbours K) s t → c s * ε s = c t * ε t := by
    intro s t g
    induction g with
    | rel _ _ g => exact near _ _ g
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ p q => exact p.trans q
  rcases isEmpty_or_nonempty (Face K 3) with none | ⟨⟨t₀⟩⟩
  · exact ⟨0, by rw [ex]; simp [whole]⟩
  · refine ⟨c t₀ * ε t₀, ?_⟩
    rw [ex, whole, whole, smul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [smul_smul, const t₀ t (joined hK conn _ _), mul_assoc, sq, mul_one]

/-- `b₂ = 1`. -/
lemma second (hK : IsSurface K) (conn : Connected K) {ε : Face K 3 → R}
    (h : ∀ t, ε t = 1 ∨ ε t = -1) (hε : (chains R K).bd 1 (whole ε) = 0) : betti R K 2 = 1 := by
  rw [betti, (bridge R K 2).finrank_eq]
  let z : (chains R K).Z 2 := ⟨whole ε, hε⟩
  refine finrank_eq_one (Cx.hcl z) (fun e => ?_) fun w => ?_
  · -- there are no simplices of dimension 3
    obtain ⟨y, hy⟩ := (Cx.hcl_zero z).mp e
    have none : IsEmpty (Face K 4) := ⟨fun s => by
      have := Arche.Lessons.Morse.TorusHeights.dim hK s.val s.property.1
      have := s.property.2
      omega⟩
    have y0 : y = 0 := by
      rw [expand (K := K) (k := 4) y]; exact Fintype.sum_empty _
    rw [y0, map_zero] at hy
    obtain ⟨t, _⟩ := (at_vertex hK conn.1.some).1
    have := Fintype.linearIndependent_iff.mp (faceBasis R K 3).linearIndependent ε hy.symm t
    rcases h t with g | g <;> simp [g] at this
  · obtain ⟨w, rfl⟩ := Cx.hcl_onto w
    obtain ⟨r, hr⟩ := multiples hK conn h hε (LinearMap.mem_ker.mp w.property)
    exact ⟨r, congrArg Cx.hcl (Subtype.ext hr.symm : r • z = w)⟩

/-- Step 1. `χ(K) = 2 - b₁`, where `b₁` is the dimension of `H¹(K;R)`. -/
lemma characteristic (hK : IsSurface K) (conn : Connected K) {ε : Face K 3 → R}
    (h : ∀ t, ε t = 1 ∨ ε t = -1) (hε : (chains R K).bd 1 (whole ε) = 0) :
    betti R K 0 = 1 ∧ betti R K 2 = 1 ∧ chi K = 2 - betti R K 1 := by
  have b0 := (connectedBetti R).mp conn
  have b2 := second hK conn h hε
  have empty : ∀ n, 3 ≤ n ∨ Nat.card V ≤ n → betti R K n = 0 := by
    intro n hn
    have none : IsEmpty (Face K (n+1)) := ⟨fun s => by
      have a := Arche.Lessons.Morse.TorusHeights.dim hK s.val s.property.1
      have b := s.property.2
      have c := Set.ncard_le_card (s.val : Set V)
      rw [Set.ncard_coe_finset] at c
      omega⟩
    rw [betti]
    have zero : ∀ x : C R K (n+1), x = 0 := fun x => by
      rw [expand x]; exact Fintype.sum_empty _
    have : Subsingleton (Z R K false (n+1)) := ⟨fun x y => Subtype.ext
      ((congrArg Subtype.val (zero ⟨x.val, x.property.1⟩)).trans
        (congrArg Subtype.val (zero ⟨y.val, y.property.1⟩)).symm)⟩
    have : Subsingleton (H R K false (n+1)) := (Submodule.mkQ_surjective _).subsingleton
    exact finrank_zero_of_subsingleton
  refine ⟨b0, b2, ?_⟩
  have e : chi K = ∑ n ∈ range (Nat.card V), (-1 : ℤ)^n * betti R K n := Euler.dimensions R K
  rw [e, three (V := V) (betti R K) (fun n hn => empty n (.inl hn)) fun n hn => empty n (.inr hn),
    b0, b2]
  push_cast
  ring

/-- By top.cohomology.universal the space `H¹` has the dimension `b₁`. -/
lemma first : finrank R ((chains R K).HC 1) = betti R K 1 := by
  rw [betti, (bridge R K 1).finrank_eq, (Universal.dual (chains R K) 1).finrank_eq,
    Subspace.dual_finrank_eq]
end numbers

section plane
open FalseSquare (plane)

instance : DecidablePred (· ∈ plane.faces) := fun s =>
  inferInstanceAs (Decidable (s ∈ plane.faces))

/-- The neighbours of each vertex of the projective plane in their cyclic order. -/
def ring : Fin 6 → Fin 5 → Fin 6 :=
  ![![1, 3, 2, 4, 5], ![2, 4, 3, 0, 5], ![3, 0, 4, 1, 5], ![4, 1, 0, 2, 5], ![0, 2, 1, 3, 5],
    ![0, 1, 2, 3, 4]]

lemma plane_surface : IsSurface plane := by
  refine fun v _ => ⟨5, ring v, by norm_num, ?_, ?_⟩
  · have : ∀ v : Fin 6, ∀ i j : Fin 5, ring v i = ring v j → i = j := by decide +kernel
    exact fun i j => this v i j
  · have : ∀ v : Fin 6, ∀ s : Finset (Fin 6), (v ∉ s ∧ insert v s ∈ plane.faces) ↔
        s = ∅ ∨ (∃ i : Fin 5, s = {ring v i}) ∨ ∃ i : Fin 5, s = {ring v i, ring v (i+1)} := by
      decide +kernel
    exact this v

lemma plane_connected : Connected plane := by
  have point : {0} ∈ plane.faces := by decide +kernel
  have adj : ∀ v w : Fin 6, v ≠ w → {v, w} ∈ plane.faces := by decide +kernel
  refine ⟨⟨⟨0, point⟩⟩, fun a b => ?_⟩
  by_cases h : a = b
  · rw [h]; exact .refl _
  · exact .rel _ _ ((edgeIff a b).mpr ⟨h, adj _ _ (Subtype.coe_injective.ne h)⟩)

/-- Step 2. There are 6 vertices, 15 edges and 10 triangles, so `χ = 1`. -/
lemma plane_chi : Nat.card (Face plane 1) = 6 ∧ Nat.card (Face plane 2) = 15 ∧
    Nat.card (Face plane 3) = 10 ∧ chi plane = 1 := by
  have card (n : ℕ) : Nat.card (Face plane n) =
      (univ.filter fun s : Finset (Fin 6) => s ∈ plane.faces ∧ s.card = n).card :=
    Nat.subtype_card _ (by simp)
  have a : Nat.card (Face plane 1) = 6 := by rw [card]; decide +kernel
  have b : Nat.card (Face plane 2) = 15 := by rw [card]; decide +kernel
  have c : Nat.card (Face plane 3) = 10 := by rw [card]; decide +kernel
  refine ⟨a, b, c, ?_⟩
  rw [Arche.Lessons.Morse.SurfaceMatching.chiThree
    (Arche.Lessons.Morse.TorusHeights.dim plane_surface), a, b, c]
  norm_num
end plane

/-- x.top.cohomology.even.solution. Let `K` be a connected complex in which the neighbours of each
vertex form a cycle, and suppose that its triangles are oriented such that the orientations of
neighbouring triangles cancel on the common edge. Then `b₀ = b₂ = 1` over ℚ, `b₁` is even, and
`χ(K) = 2 - b₁` is even and at most 2. The projective plane with 6 vertices is such a complex with
`χ = 1`, so it has no such orientation. -/
theorem even :
    (∀ (V : Type) [Finite V] [LinearOrder V] (K : Complex V), IsSurface K → Connected K →
      ∀ o : Orientation K, o.Cancels →
        betti ℚ K 0 = 1 ∧ betti ℚ K 2 = 1 ∧ _root_.Even (betti ℚ K 1) ∧
        chi K = 2 - betti ℚ K 1 ∧ _root_.Even (chi K) ∧ chi K ≤ 2) ∧
    (IsSurface FalseSquare.plane ∧ Connected FalseSquare.plane ∧ chi FalseSquare.plane = 1 ∧
      ∀ o : Orientation FalseSquare.plane, ¬ o.Cancels) := by
  have main : ∀ (V : Type) [Finite V] [LinearOrder V] (K : Complex V), IsSurface K → Connected K →
      ∀ o : Orientation K, o.Cancels →
        betti ℚ K 0 = 1 ∧ betti ℚ K 2 = 1 ∧ _root_.Even (betti ℚ K 1) ∧
        chi K = 2 - betti ℚ K 1 ∧ _root_.Even (chi K) ∧ chi K ≤ 2 := by
    intro V _ _ K hK conn o ho
    have hε := fundamental (R := ℚ) o hK ho
    obtain ⟨b0, b2, e⟩ := characteristic hK conn (sign_or o) hε
    have ev : _root_.Even (betti ℚ K 1) := by
      rw [← first]
      refine ((Duality.duality K hK ℚ).2 _ (sign_or o) hε).2 fun h => ?_
      exact two_ne_zero (CharTwo.two_eq_zero (R := ℚ))
    refine ⟨b0, b2, ev, e, ?_, by omega⟩
    rw [e]
    exact even_two.sub ((Int.even_natCast _).mpr ev)
  refine ⟨main, plane_surface, plane_connected, plane_chi.2.2.2, fun o ho => ?_⟩
  have := (main _ _ plane_surface plane_connected o ho).2.2.2.2.1
  rw [plane_chi.2.2.2] at this
  exact absurd this (by decide)
end Arche.Lessons.SimplicialCohomology.Even
