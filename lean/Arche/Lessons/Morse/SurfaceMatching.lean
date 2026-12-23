import Arche.Lessons.Morse.SurfaceTrees

/-! Perfect matchings on closed surfaces (top.morse.surfaces). -/
noncomputable section
namespace Arche.Lessons.Morse.SurfaceMatching
open Relation Matching Finset Paths SurfaceTrees SurfaceBounds
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components (Vertex edge)
open Arche.Lessons.Morse.Inequalities (critical inequalities)

variable {V : Type} [Finite V] [LinearOrder V] {K : Complex V}
variable {ρ : Face K 3} {d : Face K 3 → ℕ} {p : Face K 3 → Face K 3} (T : Tree K ρ d p)
  (hK : IsClosed K)

omit [LinearOrder V] in
lemma allDown (ρ : Face K 3) (p : Face K 3 → Face K 3) : Down ρ p {τ | τ ≠ ρ} :=
  ⟨fun h => h rfl,fun τ _ => em (p τ = ρ)⟩

/-- The graph `G` of the remaining edges and all vertices. -/
def graph : Complex V := cut T hK (allDown ρ p)

lemma vertexIff (v : V) : {v} ∈ (graph T hK).faces ↔ {v} ∈ K.faces := by
  refine ⟨fun h => h.1,fun h => ⟨h,fun e => ?_,fun τ hτ => ⟨fun e => ?_,fun e => ?_⟩⟩⟩
  · have := ρ.prop.2; rw [← e] at this; simp at this
  · have := τ.prop.2; rw [← e] at this; simp at this
  · have := doorCard T hτ; rw [← e] at this; simp at this

variable {T hK} {r : Vertex (graph T hK)} {c : Vertex (graph T hK) → ℕ}
  {q : Vertex (graph T hK) → Vertex (graph T hK)}

/-- The first edge on the way of `v` to the root. -/
def way (q : Vertex (graph T hK) → Vertex (graph T hK)) (v : Vertex (graph T hK)) : Finset V :=
  {v.val,(q v).val}

variable (hq : ∀ v, v ≠ r → edge (graph T hK) v (q v) ∧ c (q v) < c v)
include hq

lemma wayCard {v : Vertex (graph T hK)} (h : v ≠ r) : (way q v).card = 2 :=
  card_pair (Subtype.coe_injective.ne (hq v h).1.1)

/-- Different vertices have different first edges. -/
lemma wayInj {v w : Vertex (graph T hK)} (h : v ≠ r) (g : w ≠ r) (e : way q v = way q w) : v = w := by
  by_contra ne
  have a : v.val ∈ way q w := e ▸ mem_insert_self _ _
  have b : w.val ∈ way q v := e ▸ mem_insert_self _ _
  simp only [way,mem_insert,mem_singleton,← Subtype.ext_iff] at a b
  have a := a.resolve_left ne
  have b := b.resolve_left (Ne.symm ne)
  have x := (hq v h).2
  have y := (hq w g).2
  rw [← b] at x
  rw [← a] at y
  omega

lemma wayNotDoor {v : Vertex (graph T hK)} (h : v ≠ r) {τ : Face K 3} (g : τ ≠ ρ) :
    way q v ≠ door p τ := ((hq v h).1.2.2.2 τ g).2

/-- Steps 1 and 2. Match each triangle `τ ≠ ρ` with the edge in the direction of `ρ`, and each vertex
`v ≠ r` with the first edge on its way to `r`. -/
def matching : SimplexMatching K where
  pairs := {x | (∃ τ, τ ≠ ρ ∧ x = (door p τ,τ.val)) ∨ ∃ v, v ≠ r ∧ x = ({v.val},way q v)}
  lower := by
    rintro _ (⟨τ,h,rfl⟩ | ⟨v,h,rfl⟩)
    · exact ⟨K.down τ.prop.1 inter_subset_left,card_pos.mp (by rw [doorCard T h]; norm_num)⟩
    · exact ⟨v.prop.1,singleton_nonempty _⟩
  upper := by
    rintro _ (⟨τ,h,rfl⟩ | ⟨v,h,rfl⟩)
    · exact ⟨τ.prop.1,card_pos.mp (by rw [τ.prop.2]; norm_num)⟩
    · exact ⟨(hq v h).1.2.1,insert_nonempty _ _⟩
  under := by
    rintro _ (⟨τ,h,rfl⟩ | ⟨v,h,rfl⟩)
    · exact ⟨inter_subset_left,by rw [doorCard T h,τ.prop.2]⟩
    · exact ⟨by simp [way],by simp [wayCard hq h]⟩
  disjoint := by
    have ne {s t : Finset V} (h : s.card ≠ t.card) : s ≠ t := fun e => h (congrArg card e)
    rintro _ (⟨τ,h,rfl⟩ | ⟨v,h,rfl⟩) _ (⟨σ,g,rfl⟩ | ⟨w,g,rfl⟩) no
    · have e : τ ≠ σ := by rintro rfl; exact no rfl
      refine ⟨fun x => e (doorInj T hK h g x),ne ?_,ne ?_,fun x => e (Subtype.ext x)⟩
      · rw [doorCard T h,σ.prop.2]; norm_num
      · rw [doorCard T g,τ.prop.2]; norm_num
    · refine ⟨ne ?_,(wayNotDoor hq g h).symm,ne ?_,ne ?_⟩
      · rw [doorCard T h,card_singleton]; norm_num
      · rw [τ.prop.2,card_singleton]; norm_num
      · rw [τ.prop.2,wayCard hq g]; norm_num
    · refine ⟨ne ?_,ne ?_,wayNotDoor hq h g,ne ?_⟩
      · rw [doorCard T g,card_singleton]; norm_num
      · rw [σ.prop.2,card_singleton]; norm_num
      · rw [σ.prop.2,wayCard hq h]; norm_num
    · have e : v ≠ w := by rintro rfl; exact no rfl
      refine ⟨fun x => e (Subtype.ext (singleton_injective x)),ne ?_,ne ?_,
        fun x => e (wayInj hq h g x)⟩
      · rw [wayCard hq g,card_singleton]; norm_num
      · rw [wayCard hq h,card_singleton]; norm_num

/-- Step 3. In a path of triangles and edges the distance from the root increases, and in a path of
vertices and edges it decreases. So the matching is acyclic. -/
theorem acyclic : (matching hq).Acyclic := by
  classical
  obtain ⟨B,hB⟩ : ∃ B, ∀ τ, d τ ≤ B := by
    obtain ⟨B,hB⟩ := (Set.finite_range d).bddAbove
    exact ⟨B,fun x => hB ⟨x,rfl⟩⟩
  -- the number of a pair
  let f (s : Finset V) : ℕ :=
    if h : ∃ τ, τ ≠ ρ ∧ s = door p τ then B - d h.choose
    else if h : ∃ v : Vertex (graph T hK), s = {v.val} then c h.choose else 0
  have f1 {τ} (h : τ ≠ ρ) : f (door p τ) = B - d τ := by
    have e : ∃ σ, σ ≠ ρ ∧ door p τ = door p σ := ⟨τ,h,rfl⟩
    rw [show f _ = _ from dite_eq_left e,← doorInj T hK h e.choose_spec.1 e.choose_spec.2]
  have f2 (v : Vertex (graph T hK)) : f {v.val} = c v := by
    have no : ¬ ∃ σ, σ ≠ ρ ∧ ({v.val} : Finset V) = door p σ := by
      rintro ⟨σ,h,e⟩
      have := doorCard T h
      rw [← e] at this
      simp at this
    have e : ∃ w : Vertex (graph T hK), ({v.val} : Finset V) = {w.val} := ⟨v,rfl⟩
    rw [show f _ = _ from (dite_eq_right no).trans (dite_eq_left e),
      ← (Subtype.ext (singleton_injective e.choose_spec) : v = e.choose)]
  refine acyclicOf (f := f) ?_
  rintro _ (⟨τ,h,rfl⟩ | ⟨v,h,rfl⟩) _ (⟨σ,g,rfl⟩ | ⟨w,g,rfl⟩) no card sub
  · have ne : τ ≠ σ := by rintro rfl; exact no rfl
    have a : p σ = τ := by
      refine (noThird hK.two (doorCard T g) ne sub inter_subset_left inter_subset_right).resolve_right
        (T.step σ g).1.symm
    have l := T.less σ g
    have := hB σ
    rw [a] at l
    rw [f1 h,f1 g]
    omega
  · rw [doorCard T h,card_singleton] at card
    norm_num at card
  · rw [doorCard T g,card_singleton] at card
    norm_num at card
  · have ne : w ≠ v := by rintro rfl; exact no rfl
    have a : w = q v := by
      have : w.val ∈ way q v := singleton_subset_iff.mp sub
      simp only [way,mem_insert,mem_singleton,← Subtype.ext_iff] at this
      exact this.resolve_left ne
    rw [f2,f2,a]
    exact (hq v h).2

/-- The critical simplices: the root `ρ`, the vertex `r` and the edges that remain. -/
lemma criticalIff (s : Finset V) : (matching hq).Critical s ↔ s = {r.val} ∨ s = ρ.val ∨
    (s ∈ K.faces ∧ s.card = 2 ∧ (∀ τ, τ ≠ ρ → s ≠ door p τ) ∧ ∀ v, v ≠ r → s ≠ way q v) := by
  have ne {s t : Finset V} (h : s.card ≠ t.card) : s ≠ t := fun e => h (congrArg card e)
  constructor
  · rintro ⟨⟨hs,pos⟩,no⟩
    have a := hK.dim s hs
    have b := pos.card_pos
    obtain h | h | h : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
    · left
      obtain ⟨v,rfl⟩ := card_eq_one.mp h
      by_contra e
      let w : Vertex (graph T hK) := ⟨v,(vertexIff T hK v).mpr hs⟩
      exact (no _ (.inr ⟨w,fun g => e (by rw [← g]),rfl⟩)).1 rfl
    · exact .inr (.inr ⟨hs,h,fun τ g => (no _ (.inl ⟨τ,g,rfl⟩)).1,
        fun v g => (no _ (.inr ⟨v,g,rfl⟩)).2⟩)
    · right; left
      by_contra e
      exact (no _ (.inl ⟨⟨s,hs,h⟩,fun g => e (congrArg Subtype.val g),rfl⟩)).2 rfl
  · rintro (rfl | rfl | ⟨hs,h,a,b⟩)
    · refine ⟨⟨r.prop.1,singleton_nonempty _⟩,?_⟩
      rintro _ (⟨τ,g,rfl⟩ | ⟨v,g,rfl⟩)
      · refine ⟨ne ?_,ne ?_⟩
        · rw [doorCard T g,card_singleton]; norm_num
        · rw [τ.prop.2,card_singleton]; norm_num
      · refine ⟨fun e => g (Subtype.ext (singleton_injective e)).symm,ne ?_⟩
        rw [wayCard hq g,card_singleton]; norm_num
    · refine ⟨⟨ρ.prop.1,card_pos.mp (by rw [ρ.prop.2]; norm_num)⟩,?_⟩
      rintro _ (⟨τ,g,rfl⟩ | ⟨v,g,rfl⟩)
      · refine ⟨ne ?_,fun e => g (Subtype.ext e).symm⟩
        rw [doorCard T g,ρ.prop.2]; norm_num
      · refine ⟨ne ?_,ne ?_⟩
        · rw [ρ.prop.2,card_singleton]; norm_num
        · rw [ρ.prop.2,wayCard hq g]; norm_num
    · refine ⟨⟨hs,card_pos.mp (by omega)⟩,?_⟩
      rintro _ (⟨τ,g,rfl⟩ | ⟨v,g,rfl⟩)
      · exact ⟨a τ g,ne (by rw [h,τ.prop.2]; norm_num)⟩
      · exact ⟨ne (by rw [h,card_singleton]; norm_num),b v g⟩

lemma one {s : Finset V} (n : ℕ) (c : s.card = n + 1) (h : ∀ t, (matching hq).Critical t →
    t.card = n + 1 → t = s) (g : (matching hq).Critical s) : critical (matching hq) n = 1 := by
  rw [critical,Set.ncard_eq_one]
  exact ⟨s,Set.ext fun t => ⟨fun a => h t a.1 a.2,fun a => a ▸ ⟨g,c⟩⟩⟩

/-- There is one critical vertex and one critical triangle. -/
lemma ends : critical (matching hq) 0 = 1 ∧ critical (matching hq) 2 = 1 := by
  constructor
  · refine one hq (s := {r.val}) 0 (card_singleton _) (fun t a b => ?_)
      ((criticalIff hq _).mpr (.inl rfl))
    rcases (criticalIff hq t).mp a with e | rfl | ⟨_,c,_⟩
    · exact e
    · have := ρ.prop.2; omega
    · omega
  · refine one hq (s := ρ.val) 2 ρ.prop.2 (fun t a b => ?_) ((criticalIff hq _).mpr (.inr (.inl rfl)))
    rcases (criticalIff hq t).mp a with rfl | e | ⟨_,c,_⟩
    · simp at b
    · exact e
    · omega

/-- Step 2. Of the `E` edges `E - (F-1) - (V-1)` remain. -/
lemma remaining : critical (matching hq) 1 + (Nat.card (Face K 3) - 1) + (Nat.card (Face K 1) - 1) =
    Nat.card (Face K 2) := by
  classical
  let A : Set (Finset V) := {s | (matching hq).Critical s ∧ s.card = 1 + 1}
  let D : Set (Finset V) := door p '' {τ | τ ≠ ρ}
  let W : Set (Finset V) := way q '' {v | v ≠ r}
  have cD : D.ncard = Nat.card (Face K 3) - 1 := by
    rw [Set.InjOn.ncard_image fun τ h σ g e => doorInj T hK h g e]
    rw [show {τ | τ ≠ ρ} = Set.univ \ {ρ} by ext; simp,Set.ncard_sdiff_singleton_of_mem trivial,
      Set.ncard_univ]
  have cW : W.ncard = Nat.card (Face K 1) - 1 := by
    rw [Set.InjOn.ncard_image fun τ h σ g e => wayInj hq h g e]
    rw [show {τ | τ ≠ r} = Set.univ \ {r} by ext; simp,Set.ncard_sdiff_singleton_of_mem trivial,
      Set.ncard_univ]
    congr 1
    refine Nat.card_congr (Equiv.ofBijective
      (fun v => (⟨{v.val},v.prop.1,card_singleton _⟩ : Face K 1)) ⟨fun v w e => ?_,fun s => ?_⟩)
    · exact Subtype.ext (singleton_injective (congrArg Subtype.val e))
    · obtain ⟨s,hs,h⟩ := s
      obtain ⟨v,rfl⟩ := card_eq_one.mp h
      exact ⟨⟨v,(vertexIff T hK v).mpr hs⟩,rfl⟩
  have AD : Disjoint A D := by
    rw [Set.disjoint_left]
    rintro _ a ⟨τ,h,rfl⟩
    exact (a.1.2 _ (.inl ⟨τ,h,rfl⟩)).1 rfl
  have AW : Disjoint (A ∪ D) W := by
    rw [Set.disjoint_left]
    rintro _ a ⟨v,h,rfl⟩
    rcases a with a | ⟨τ,g,e⟩
    · exact (a.1.2 _ (.inr ⟨v,h,rfl⟩)).2 rfl
    · exact wayNotDoor hq h g e.symm
  have all : {s | s ∈ K.faces ∧ s.card = 2} = A ∪ D ∪ W := by
    ext s
    constructor
    · rintro ⟨hs,h⟩
      by_cases a : s ∈ D
      · exact .inl (.inr a)
      by_cases b : s ∈ W
      · exact .inr b
      refine .inl (.inl ⟨(criticalIff hq s).mpr (.inr (.inr ⟨hs,h,fun τ g e => a ⟨τ,g,e.symm⟩,
        fun v g e => b ⟨v,g,e.symm⟩⟩)),h⟩)
    · rintro ((a | ⟨τ,g,rfl⟩) | ⟨v,g,rfl⟩)
      · exact ⟨a.1.1.1,a.2⟩
      · exact ⟨K.down τ.prop.1 inter_subset_left,doorCard T g⟩
      · exact ⟨(hq v g).1.2.1,wayCard hq g⟩
  change A.ncard + _ + _ = _
  rw [← cD,← cW,← Set.ncard_union_eq AD (Set.toFinite _) (Set.toFinite _),
    ← Set.ncard_union_eq AW (Set.toFinite _) (Set.toFinite _),← all]
  rfl

omit [LinearOrder V] hq in
/-- For a complex of dimension 2 we have `χ = V - E + F`. -/
lemma chiThree (dim : ∀ s ∈ K.faces, s.card ≤ 3) :
    chi K = Nat.card (Face K 1) - Nat.card (Face K 2) + Nat.card (Face K 3) := by
  refine three (V := V) (fun n => Nat.card (Face K (n+1))) (fun n hn => ?_) fun n hn => ?_
  · have : IsEmpty (Face K (n+1)) := ⟨fun s => by
      have := dim _ s.prop.1
      have := s.prop.2
      omega⟩
    exact Nat.card_of_isEmpty
  · have : IsEmpty (Face K (n+1)) := ⟨fun s => by
      let := Fintype.ofFinite V
      have := card_le_univ s.val
      rw [Nat.card_eq_fintype_card] at hn
      have := s.prop.2
      omega⟩
    exact Nat.card_of_isEmpty

omit hq in
/-- top.morse.surfaces.proof. A connected complex of dimension 2 in which each vertex lies on an edge,
each edge lies in exactly two triangles and the triangles are connected through common edges has an
acyclic matching with one critical vertex, one critical triangle and `2 - χ(K)` critical edges. No
acyclic matching has fewer critical simplices in any dimension. -/
theorem surfaces (K : Complex V) (hK : IsClosed K) :
    ∃ M : SimplexMatching K, M.Acyclic ∧ critical M 0 = 1 ∧ critical M 2 = 1 ∧
      (critical M 1 : ℤ) = 2 - chi K ∧
      ∀ M' : SimplexMatching K, M'.Acyclic → ∀ n, critical M n ≤ critical M' n := by
  obtain ⟨t,ht,h3⟩ := hK.tri
  let ρ : Face K 3 := ⟨t,ht,h3⟩
  obtain ⟨d,p,h⟩ := tree (Neighbours K) (fun s t ⟨a,e,b,c,x,y⟩ => ⟨a.symm,e,b,c,y,x⟩) ρ
    fun x => hK.strong x ρ
  have T : Tree K ρ d p := ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩
  -- the graph `G` is connected
  have conn : Connected (graph T hK) := cutConnected T hK (allDown ρ p)
  obtain ⟨r⟩ := conn.1
  obtain ⟨c,q,hq⟩ := tree (edge (graph T hK)) (fun a b h => ⟨h.1.symm,by rw [pair_comm]; exact h.2⟩) r
    fun x => (conn.2 x r).mono fun a b => (edgeIff a b).mp
  have e := ends hq
  have E := remaining hq
  have P3 : 0 < Nat.card (Face K 3) := Nat.card_pos_iff.mpr ⟨⟨ρ⟩,inferInstance⟩
  have P1 : 0 < Nat.card (Face K 1) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨{r.val},r.prop.1,card_singleton _⟩⟩,inferInstance⟩
  have one : (critical (matching hq) 1 : ℤ) = 2 - chi K := by
    rw [chiThree hK.dim]
    omega
  refine ⟨matching hq,acyclic hq,e.1,e.2,one,fun M' hM' n => ?_⟩
  obtain ⟨a,b,_,l⟩ := bounds hK.dim hK.tri hK.conn hK.two M' hM'
  match n with
  | 0 => rw [e.1]; exact a
  | 1 => exact_mod_cast one.trans_le l
  | 2 => rw [e.2]; exact b
  | n + 3 =>
    have : critical (matching hq) (n+3) = 0 := by
      rw [critical,Set.ncard_eq_zero (Set.toFinite _),Set.eq_empty_iff_forall_notMem]
      rintro s ⟨g,k⟩
      have := hK.dim s g.1.1
      omega
    omega

end Arche.Lessons.Morse.SurfaceMatching
