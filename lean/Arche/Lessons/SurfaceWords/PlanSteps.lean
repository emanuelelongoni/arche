import Arche.Lessons.SurfaceWords.Plans

/-! top.surfaces.words.proof, Step 2, the combinatorial part: attaching a triangle (`attach`), and the
sides at the end, when all triangles are used (`last_count`, `orientable_iff`). -/

open Finset
open Arche.Lessons.SurfaceWords.Complexes Arche.Lessons.SurfaceWords.Plans
namespace Arche.Lessons.SurfaceWords.PlanSteps

variable {V : Type*} [DecidableEq V] [Fintype V] {K T : Finset (Finset V)}
  {U P : List (V × V)} {ω : V → V → V → Bool}

/-- One can begin with any side of the polygon. -/
lemma perm {U' : List (V × V)} (h : Plan K T U ω) (p : U.Perm U') : Plan K T U' ω where
  sub := h.sub
  len := p.length_eq ▸ h.len
  adj s hs := h.adj s (p.mem_iff.mpr hs)
  ori := h.ori
  edge a b ab := by
    have := h.edge a b ab
    unfold Closed at this ⊢
    rwa [← p.count_eq, ← p.count_eq]
  uniq := h.uniq

/-- The new orientation. -/
def extend (ω : V → V → V → Bool) (p q x a b c : V) : Bool :=
  if ({a, b, c} : Finset V) = {p, q, x} then pos q p x a b c else ω a b c

section
variable (s : IsSurface K) {p q x : V} (h : Plan K T (P ++ [(p, q)]) ω) (t : Tri K p q x)
  (new : {p, q, x} ∉ T)
include s h t new

/-- The side along which a triangle is attached is the only side at its edge, and the other triangle at this
edge is used in the direction of the side. -/
lemma alone : P.count (p, q) = 0 ∧ P.count (q, p) = 0 ∧ deg T ω p q = 1 ∧ deg T ω q p = 0 := by
  have nt : ¬ Tri T p q x := fun h => new h.2.2.2
  obtain ⟨a, b, ab, hab⟩ := two_triangles s (t.adj s)
  obtain ⟨y, hy⟩ : ∃ y, ∀ z, Tri T p q z → z = y := by
    rcases (hab x).mp t with rfl | rfl
    · exact ⟨b, fun z hz => ((hab z).mp (tri_sub h.sub hz)).resolve_left fun e => nt (e ▸ hz)⟩
    · exact ⟨a, fun z hz => ((hab z).mp (tri_sub h.sub hz)).resolve_right fun e => nt (e ▸ hz)⟩
  have le : deg T ω p q + deg T ω q p ≤ 1 := by
    rw [deg_add h.ori]
    refine card_le_one.mpr fun u hu v hv => ?_
    rw [hy u (mem_filter.mp hu).2, hy v (mem_filter.mp hv).2]
  have other : ∃ z, x ≠ z ∧ Tri K p q z := by
    rcases (hab x).mp t with rfl | rfl
    · exact ⟨b, ab, (hab b).mpr (Or.inr rfl)⟩
    · exact ⟨a, ab.symm, (hab a).mpr (Or.inl rfl)⟩
  obtain ⟨z, xz, hz⟩ := other
  have h1 := (h.edge p q (t.adj s)).resolve_right fun c => nt (c.2.2 x z xz t hz).1
  have h2 := (h.edge q p (t.adj s).symm).resolve_right fun c => nt (c.2.2 x z xz t.swap hz.swap).1.swap
  simp only [List.count_append, List.count_singleton_self] at h1 h2
  omega

/-- Attach the triangle `pqx` along the side from `p` to `q`. -/
theorem attach : Plan K (insert {p, q, x} T) (P ++ [(p, x), (x, q)]) (extend ω p q x) := by
  obtain ⟨c1, c2, d1, d2⟩ := alone s h t new
  have nt : ¬ Tri T p q x := fun h => new h.2.2.2
  have pq := t.1; have px := t.2.1; have qx := t.2.2.1
  have eq : ({p, q, x} : Finset V) = {q, p, x} := insert_comm _ _ _
  have tri (a b c : V) : Tri (insert {p, q, x} T) a b c ↔ Tri T a b c ∨ Tri {{p, q, x}} a b c := by
    unfold Tri; rw [mem_insert, mem_singleton]; tauto
  have old {a b c : V} (k : Tri T a b c) : extend ω p q x a b c = ω a b c := by
    have : ({a, b, c} : Finset V) ≠ {p, q, x} := fun e => new (e ▸ k.2.2.2)
    unfold extend; rw [ite_eq_right this]
  have fresh {a b c : V} (k : Tri {{p, q, x}} a b c) : extend ω p q x a b c = pos q p x a b c := by
    unfold extend; rw [ite_eq_left (mem_singleton.mp k.2.2.2)]
  -- the numbers of triangles at an edge
  have dg (a b : V) : deg (insert {p, q, x} T) (extend ω p q x) a b =
      deg T ω a b + [(q, p), (p, x), (x, q)].count (a, b) := by
    rw [← deg_pos pq.symm qx px, ← eq]
    unfold deg
    rw [← card_union_of_disjoint]
    · congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_union, tri]
      constructor
      · rintro ⟨k | k, e⟩
        · exact Or.inl ⟨k, old k ▸ e⟩
        · exact Or.inr ⟨k, fresh k ▸ e⟩
      · rintro (⟨k, e⟩ | ⟨k, e⟩)
        · exact ⟨Or.inl k, (old k).trans e⟩
        · exact ⟨Or.inr k, (fresh k).trans e⟩
    · refine disjoint_left.mpr fun y h1 h2 => new ?_
      have h1 := (mem_filter.mp h1).2.1.2.2.2
      have h2 := (mem_filter.mp h2).2.1.2.2.2
      rwa [mem_singleton.mp h2] at h1
  refine ⟨insert_subset (tri_mem t) h.sub, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.len
    rw [card_insert_of_notMem new]
    simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
    omega
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h.adj e (List.mem_append.mpr (Or.inl he))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      exacts [t.flip.adj s, (Tri.rot t).adj s |>.symm]
  · intro a b c k
    rcases (tri a b c).mp k with k | k
    · rw [old (Tri.rot k), old k.swap, old k]; exact h.ori a b c k
    · rw [fresh (Tri.rot k), fresh k.swap, fresh k]
      exact pos_ori pq.symm qx px k.1 k.2.1 k.2.2.1 ((mem_singleton.mp k.2.2.2).trans eq)
  · intro a b ab
    by_cases e1 : (a = p ∧ b = q) ∨ (a = q ∧ b = p)
    · -- the edge is now inside
      right
      have zero : (P ++ [(p, x), (x, q)]).count (p, q) = 0 ∧ (P ++ [(p, x), (x, q)]).count (q, p) = 0 := by
        simp [List.count_append, c1, c2, pq, px, px.symm, qx.symm, pq.symm]
      -- the other triangle is used in the direction of the side
      have dir {y : V} (hy : Tri K p q y) (yx : y ≠ x) : Tri T p q y ∧ ω p q y = true := by
        obtain ⟨z, hz⟩ := card_pos.mp (by rw [show (univ.filter fun x => Tri T p q x ∧ ω p q x = true).card = 1 from d1]; exact one_pos)
        have hz := (mem_filter.mp hz).2
        have zx : z ≠ x := fun e => nt (e ▸ hz.1)
        obtain ⟨u, v, -, huv⟩ := two_triangles s (t.adj s)
        have k1 := (huv x).mp t
        have k2 := (huv y).mp hy
        have k3 := (huv z).mp (tri_sub h.sub hz.1)
        have : y = z := by
          rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl <;> rcases k3 with rfl | rfl <;>
            first | rfl | exact absurd rfl yx | exact absurd rfl zx
        exact this ▸ hz
      have tx : Tri {{p, q, x}} p q x := ⟨pq, px, qx, mem_singleton_self _⟩
      have ox : extend ω p q x p q x = false := by
        rw [fresh tx]; simp [pos, pq, px, qx.symm]
      have main (y z : V) (yz : y ≠ z) (hy : Tri K p q y) (hz : Tri K p q z) :
          Tri (insert {p, q, x} T) p q y ∧ Tri (insert {p, q, x} T) p q z ∧
            extend ω p q x p q y = !extend ω p q x p q z := by
        have or : y = x ∨ z = x := by
          by_contra hh
          push Not at hh
          obtain ⟨u, v, -, huv⟩ := two_triangles s (t.adj s)
          have k1 := (huv x).mp t
          have k2 := (huv y).mp hy
          have k3 := (huv z).mp hz
          rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl <;> rcases k3 with rfl | rfl <;>
            first | exact yz rfl | exact hh.1 rfl | exact hh.2 rfl
        rcases or with rfl | rfl
        · obtain ⟨k, e⟩ := dir hz yz.symm
          exact ⟨(tri _ _ _).mpr (Or.inr tx), (tri _ _ _).mpr (Or.inl k), by rw [ox, old k, e]; rfl⟩
        · obtain ⟨k, e⟩ := dir hy yz
          exact ⟨(tri _ _ _).mpr (Or.inl k), (tri _ _ _).mpr (Or.inr tx), by rw [ox, old k, e]; rfl⟩
      rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨zero.1, zero.2, main⟩
      · refine ⟨zero.2, zero.1, fun y z yz hy hz => ?_⟩
        obtain ⟨k1, k2, e⟩ := main y z yz hy.swap hz.swap
        refine ⟨k1.swap, k2.swap, ?_⟩
        have flip {y : V} (k : Tri (insert {b, a, x} T) b a y) :
            extend ω b a x a b y = !extend ω b a x b a y := by
          rcases (tri _ _ _).mp k with k | k
          · rw [old k.swap, old k]; exact (h.ori _ _ _ k).2
          · rw [fresh k.swap, fresh k]
            exact (pos_ori pq.symm qx px k.1 k.2.1 k.2.2.1 ((mem_singleton.mp k.2.2.2).trans eq)).2
        rw [flip k1, flip k2, e]
    · have cn : (P ++ [(p, x), (x, q)]).count (a, b) + [(p, q)].count (a, b) =
          (P ++ [(p, q)]).count (a, b) + [(q, p), (p, x), (x, q)].count (a, b) := by
        have : ¬ (q = a ∧ p = b) := fun k => e1 (Or.inr ⟨k.1.symm, k.2.symm⟩)
        simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq, this, ite_false]
        omega
      have cz : [(p, q)].count (a, b) = 0 := by
        have : ¬ (p = a ∧ q = b) := fun k => e1 (Or.inl ⟨k.1.symm, k.2.symm⟩)
        simp [this]
      rcases h.edge a b ab with e | c
      · left; rw [dg, ← e]; omega
      · right
        -- the edge is not an edge of the new triangle
        obtain ⟨u, v, uv, huv⟩ := two_triangles s ab
        obtain ⟨tu, tv, -⟩ := c.2.2 u v uv ((huv u).mpr (Or.inl rfl)) ((huv v).mpr (Or.inr rfl))
        have no {y : V} (hy : ({a, b, y} : Finset V) = {p, q, x}) (ky : Tri K a b y) : False := by
          rcases (huv y).mp ky with rfl | rfl
          exacts [new (hy ▸ tu.2.2.2), new (hy ▸ tv.2.2.2)]
        have ne1 {y : V} (a' b' : V) (k : Tri K a' b' y) (hs : ({a', b', y} : Finset V) = {p, q, x}) :
            ¬ (a' = a ∧ b' = b) ∧ ¬ (b' = a ∧ a' = b) := by
          refine ⟨?_, ?_⟩
          · rintro ⟨rfl, rfl⟩; exact no hs k
          · rintro ⟨rfl, rfl⟩; exact no ((insert_comm _ _ _).trans hs) k.swap
        have n1 := ne1 p x t.flip (by ext; simp; tauto)
        have n2 := ne1 x q (Tri.rot t).swap (by ext; simp; tauto)
        refine ⟨?_, ?_, fun y z yz hy hz => ?_⟩
        · have := c.1
          rw [List.count_append] at this ⊢
          simp only [List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq, n1.1, n2.1, ite_false]
          omega
        · have := c.2.1
          have n1' : ¬ (p = b ∧ x = a) := fun k => n1.2 ⟨k.2, k.1⟩
          have n2' : ¬ (x = b ∧ q = a) := fun k => n2.2 ⟨k.2, k.1⟩
          rw [List.count_append] at this ⊢
          simp only [List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq, n1', n2', ite_false]
          omega
        · obtain ⟨k1, k2, e⟩ := c.2.2 y z yz hy hz
          exact ⟨(tri _ _ _).mpr (Or.inl k1), (tri _ _ _).mpr (Or.inl k2), by rw [old k1, old k2, e]⟩
  · intro ω' o co
    -- the orientation of the new triangle is determined by the one of its neighbour
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [show (univ.filter fun x => Tri T p q x ∧ ω p q x = true).card = 1 from d1]; exact one_pos)
    obtain ⟨ty, oy⟩ := (mem_filter.mp hy).2
    have yx : y ≠ x := fun e => nt (e ▸ ty)
    have ne := co p q y x yx (tri_sub h.sub ty) t
    have ne' : ω' q p x = ω' p q y := by rw [(o _ _ _ t).2, ne]
    rcases h.uniq ω' o co with u | u
    · refine Or.inl fun a b c k => ?_
      rcases (tri a b c).mp k with k | k
      · rw [old k, u _ _ _ k]
      · rw [fresh k, pos_unique o t.swap k.1 k.2.1 k.2.2.1 ((mem_singleton.mp k.2.2.2).trans eq), ne',
          u _ _ _ ty, oy]; rfl
    · refine Or.inr fun a b c k => ?_
      rcases (tri a b c).mp k with k | k
      · rw [old k, u _ _ _ k]
      · rw [fresh k, pos_unique o t.swap k.1 k.2.1 k.2.2.1 ((mem_singleton.mp k.2.2.2).trans eq), ne',
          u _ _ _ ty, oy]; rfl

end

/-! ### The last stage -/

omit [Fintype V] in
lemma tri_all {a b c : V} (t : Tri K a b c) : Tri (triangles K) a b c := ⟨t.1, t.2.1, t.2.2.1, tri_mem t⟩

variable (s : IsSurface K) (h : Plan K (triangles K) U ω)
include s h

/-- At the end each edge that is a side of the polygon is a side exactly twice. -/
theorem last_count {a b : V} (ab : (graph K).Adj a b) (m : (a, b) ∈ U ∨ (b, a) ∈ U) :
    U.count (a, b) + U.count (b, a) = 2 ∧ U.count (a, b) = deg (triangles K) ω a b ∧
      U.count (b, a) = deg (triangles K) ω b a := by
  have no : ¬ Closed K (triangles K) U ω a b := fun c => by
    rcases m with m | m
    exacts [(List.count_pos_iff.mpr m).ne' c.1, (List.count_pos_iff.mpr m).ne' c.2.1]
  have no' : ¬ Closed K (triangles K) U ω b a := fun c => by
    rcases m with m | m
    exacts [(List.count_pos_iff.mpr m).ne' c.2.1, (List.count_pos_iff.mpr m).ne' c.1]
  have h1 := (h.edge a b ab).resolve_right no
  have h2 := (h.edge b a ab.symm).resolve_right no'
  refine ⟨?_, h1, h2⟩
  rw [h1, h2, deg_add h.ori]
  obtain ⟨u, v, uv, huv⟩ := two_triangles s ab
  rw [show (univ.filter fun x => Tri (triangles K) a b x) = {u, v} from ?_, card_pair uv]
  ext x
  rw [mem_filter, mem_insert, mem_singleton, ← huv x]
  exact ⟨fun k => tri_sub Subset.rfl k.2, fun k => ⟨mem_univ _, tri_all k⟩⟩

/-- The complex is orientable exactly if each edge that is a side is passed once in each direction. -/
theorem orientable_iff : Orientable K ↔ ∀ a b, (a, b) ∈ U → (b, a) ∈ U := by
  -- the coherence of `ω`
  have key : Coherent K ω ↔ ∀ a b, (a, b) ∈ U → (b, a) ∈ U := by
    constructor
    · intro co a b m
      by_contra no
      obtain ⟨h1, h2, h3⟩ := last_count s h (h.adj _ m) (Or.inl m)
      rw [List.count_eq_zero.mpr no, add_zero] at h1
      rw [h1] at h2
      -- both triangles pass the edge in the same direction
      obtain ⟨x, y, xy, e⟩ := card_eq_two.mp h2.symm
      have hx := (mem_filter.mp (e ▸ mem_insert_self x {y})).2
      have hy := (mem_filter.mp (e ▸ mem_insert_of_mem (mem_singleton_self y) : y ∈ _)).2
      have := co a b x y xy (tri_sub Subset.rfl hx.1) (tri_sub Subset.rfl hy.1)
      rw [hx.2, hy.2] at this
      exact absurd this (by decide)
    · intro both a b x y xy hx hy
      have ab := hx.adj s
      by_cases m : (a, b) ∈ U ∨ (b, a) ∈ U
      · obtain ⟨h1, h2, h3⟩ := last_count s h ab m
        have m1 : (a, b) ∈ U := m.elim id (both b a)
        have m2 : (b, a) ∈ U := m.elim (both a b) id
        have p1 := List.count_pos_iff.mpr m1
        have p2 := List.count_pos_iff.mpr m2
        have d1 : deg (triangles K) ω a b = 1 := by omega
        have d2 : deg (triangles K) ω b a = 1 := by omega
        have one {a b : V} (d : deg (triangles K) ω a b = 1) {x y : V} (xy : x ≠ y) (hx : Tri K a b x)
            (hy : Tri K a b y) (e : ω a b x = true) (e' : ω a b y = true) : False :=
          xy (card_le_one.mp d.le x (mem_filter.mpr ⟨mem_univ _, tri_all hx, e⟩) y
            (mem_filter.mpr ⟨mem_univ _, tri_all hy, e'⟩))
        have fx := (h.ori _ _ _ (tri_all hx)).2
        have fy := (h.ori _ _ _ (tri_all hy)).2
        cases ex : ω a b x <;> cases ey : ω a b y
        · exact (one d2 xy hx.swap hy.swap (by rw [fx, ex]; rfl) (by rw [fy, ey]; rfl)).elim
        · rfl
        · rfl
        · exact (one d1 xy hx hy ex ey).elim
      · rcases h.edge a b ab with e | c
        · push Not at m
          rcases h.edge b a ab.symm with e' | c
          · -- one of the two directions occurs
            have hx' := tri_all hx
            have := deg_add h.ori a b
            rw [← e, ← e', List.count_eq_zero.mpr m.1, List.count_eq_zero.mpr m.2] at this
            exact absurd (mem_filter.mpr ⟨mem_univ x, hx'⟩) (by rw [card_eq_zero.mp this.symm]; simp)
          · obtain ⟨-, -, k⟩ := c.2.2 x y xy hx.swap hy.swap
            have fx := (h.ori _ _ _ (tri_all hx)).2
            have fy := (h.ori _ _ _ (tri_all hy)).2
            rw [fx, fy] at k
            exact Bool.not_inj k
        · exact (c.2.2 x y xy hx hy).2.2
  rw [← key]
  constructor
  · rintro ⟨ω', o, co⟩ a b x y xy hx hy
    have := co a b x y xy hx hy
    rcases h.uniq ω' o co with u | u
    · rwa [u _ _ _ (tri_all hx), u _ _ _ (tri_all hy)] at this
    · rw [u _ _ _ (tri_all hx), u _ _ _ (tri_all hy)] at this
      exact Bool.not_inj this
  · exact fun co => ⟨ω, fun a b c t => h.ori a b c (tri_all t), co⟩

end Arche.Lessons.SurfaceWords.PlanSteps
