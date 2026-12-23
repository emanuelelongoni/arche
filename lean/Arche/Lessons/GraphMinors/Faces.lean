import Arche.Lessons.GraphMinors.Drawing

open Equiv Equiv.Perm SimpleGraph Relation
namespace Arche.Lessons.GraphMinors.Faces
open Surgery
universe u v w
variable {V : Type u} {D : Type w} {G : SimpleGraph V} {σ α : Perm D} {t : D → V}

/-! ### Step 1: subgraphs -/

lemma sub_aux : ∀ (n : ℕ) (D : Type w) [Finite D] (σ α : Perm D) (t : D → V) (G H : SimpleGraph V),
    Nat.card D = n → Draw G σ α t → H ≤ G → Planar H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D _ σ α t G H hn h le
    by_cases q : G ≤ H
    · rw [le_antisymm le q]; exact h.planar
    -- an edge that does not belong to the subgraph is removed
    obtain ⟨a, b, e, ne⟩ : ∃ a b, G.Adj a b ∧ ¬ H.Adj a b := by
      by_contra k; push Not at k; exact q fun a b e => k a b e
    obtain ⟨d, rfl, rfl⟩ := (h.adj a b).1 e
    refine ih _ ?_ _ _ _ _ _ H rfl (h.remove d) fun x y k => ⟨le k, fun r => ?_⟩
    · rw [← hn]
      exact Finite.card_subtype_lt (x := d) (by simp)
    · rcases Sym2.eq_iff.1 r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [ne k, ne k.symm]

/-- (a), for graphs with the same vertices. -/
lemma planar_mono [Finite V] {H : SimpleGraph V} (le : H ≤ G) (h : Planar G) : Planar H := by
  obtain ⟨σ, r, f⟩ := h
  exact sub_aux _ _ _ _ _ _ H rfl (Draw.ofRotation r f) le

/-- (a) in general: vertices without neighbours do not matter. -/
lemma planar_of_inj [Finite V] {W : Type v} {H : SimpleGraph W} (f : W → V)
    (inj : Function.Injective f) (hom : ∀ a b, H.Adj a b → G.Adj (f a) (f b)) (h : Planar G) :
    Planar H := by
  let f' : W ↪ V := ⟨f, inj⟩
  have le : H.map f' ≤ G := by
    intro a b e
    obtain ⟨x, y, e', rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 e
    exact hom _ _ e'
  obtain ⟨σ, r, k⟩ := planar_mono le h
  obtain ⟨t', d', _⟩ := (Draw.ofRotation r k).comap inj (H := H)
    (fun a b => (SimpleGraph.map_adj_apply (f := f')).symm) (fun x => by
      obtain ⟨a, b, _, h, _⟩ := (SimpleGraph.map_adj _ _ _ _).1 x.adj
      exact ⟨a, h⟩)
  exact d'.planar

lemma planar_map {W : Type v} {H : SimpleGraph W} {f : W → V} (inj : Function.Injective f)
    {G : SimpleGraph V} (hG : ∀ a b, G.Adj a b ↔ ∃ x y, H.Adj x y ∧ f x = a ∧ f y = b)
    (h : Planar H) : Planar G := by
  obtain ⟨σ, r, k⟩ := h
  exact ((Draw.ofRotation r k).map inj hG).planar

/-! ### Step 2: a face passes a vertex only once -/

/-- Darts whose vertices are joined by a path that avoids `v` are in one component, even if the
darts at `v` are ordered in another way. -/
lemma link_comp [Finite D] (h : Draw G σ α t) {σ' : Perm D} {v : V}
    (same : ∀ x, t x ≠ v → σ' x = σ x) {a b : V} (l : Link G {v}ᶜ a b) (ha : a ≠ v) :
    ∀ x y, t x = a → t y = b → SameComp σ' α x y := by
  have here : ∀ x y, t x ≠ v → t x = t y → SameComp σ' α x y := by
    intro x y hx q
    obtain ⟨i, rfl⟩ := ((h.rot x y).2 q).exists_nat_pow_eq
    clear q
    have : t ((σ ^ i) x) = t x ∧ SameComp σ' α x ((σ ^ i) x) := by
      induction i with
      | zero => exact ⟨rfl, .refl _⟩
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply]
        refine ⟨(h.tail_rot _).trans ih.1, ih.2.trans ?_⟩
        rw [← same _ (by rw [ih.1]; exact hx)]; exact .left _
    exact this.2
  induction l with
  | refl => exact fun x y hx hy => here x y (hx ▸ ha) (hx.trans hy.symm)
  | @tail c b _ s ih =>
    intro x y hx hy
    obtain ⟨d, rfl, rfl⟩ := (h.adj c b).1 s.1
    exact ((ih x d hx rfl).trans (.right d)).trans (here _ _ s.2.2 hy.symm)

/-- If the graph without `v` is connected, a face contains only one dart that leaves `v`: otherwise
the vertex could be divided, and its two parts would be in different components. -/
lemma once [Finite D] (h : Draw G σ α t) {v : V}
    (con : ∀ x y, t x ≠ v → t y ≠ v → Link G {v}ᶜ (t x) (t y)) {a b : D} (ha : t a = v)
    (hb : t b = v) (f : (σ * α).SameCycle a b) : a = b := by
  classical
  by_contra ne
  obtain ⟨_, _, n⟩ := flat_split h.flat ne ((h.rot _ _).2 (ha.trans hb.symm)) f
  have na : t (α a) ≠ v := fun q => (h.dart a).ne (ha.trans q.symm)
  have nb : t (α b) ≠ v := fun q => (h.dart b).ne (hb.trans q.symm)
  refine n (((SameComp.right a).trans (link_comp h (σ' := swap a b * σ) ?_ (con _ _ na nb) na
    _ _ rfl rfl)).trans (SameComp.right b).symm)
  intro x hx
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne] <;> intro q <;> apply hx <;>
    rw [← h.tail_rot, q] <;> assumption

/-- (b), first part, where the graph may have further vertices without neighbours. -/
lemma face_nodup [Finite D] (h : Draw G σ α t)
    (con : ∀ v x y, t x ≠ v → t y ≠ v → Link G {v}ᶜ (t x) (t y)) {l : List D}
    (c : Cyc (σ * α) l) : (l.map t).Nodup :=
  List.Nodup.map_on (fun x hx _ hy q => once h (v := t x) (con _) rfl q.symm ((c.mem_iff hx).1 hy))
    c.nodup

/-- (b): the vertices of a face are different, and there are at least three. -/
lemma face_cycle [Finite V] [Finite D] (two : TwoConnected G) (h : Draw G σ α t) {l : List D}
    (c : Cyc (σ * α) l) : (l.map t).Nodup ∧ 3 ≤ l.length := by
  have con : ∀ v a b, a ≠ v → b ≠ v → Link G {v}ᶜ a b := fun v a b ha hb =>
    (connected_iff.1 (two.2.2 v)).2 a ha b hb
  refine ⟨face_nodup h (fun v x y => con _ _ _) c, ?_⟩
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c', l⟩⟩⟩
  · exact c.elim
  · -- one dart goes to another vertex than the one that it leaves
    have := h.tail_face a
    rw [c.next_one] at this
    exact absurd this (h.dart a).ne
  · -- of two darts the second goes back, and its vertex has only one neighbour
    have e1 : (σ * α) a = b := c.next
    have e2 : (σ * α) b = a := Cyc.next (l := []) (Cyc.rot (A := [a]) c)
    have q1 := h.tail_face a; rw [e1] at q1
    have q2 := h.tail_face b; rw [e2] at q2
    have : b = α a := h.simple _ _ q1 (by rw [← q2, h.inv])
    have fix : σ (α a) = α a := by rw [← this]; exact this ▸ e1
    obtain ⟨u, hu⟩ : ∃ u, u ∉ ({t a, t (α a)} : Set V) := by
      by_contra k
      push Not at k
      have := Set.ncard_le_ncard (fun x _ => k x : (Set.univ : Set V) ⊆ {t a, t (α a)})
        (Set.toFinite _)
      have p := Set.ncard_insert_le (t a) {t (α a)}
      have q := two.1
      rw [Set.ncard_univ] at this
      rw [Set.ncard_singleton] at p
      omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    have ne := (h.dart a).ne
    obtain ⟨x, rfl, y, hy, e, _, ya⟩ := (con (t a) (t (α a)) u ne.symm hu.1).exit
      (A := {t (α a)}) rfl hu.2
    obtain ⟨d, hd, rfl⟩ := (h.adj _ _).1 e
    obtain ⟨i, hi⟩ := (h.rot (α a) d).2 hd.symm
    rw [zpow_apply_eq_self_of_apply_eq_self fix] at hi
    rw [← hi, h.inv] at ya
    exact absurd rfl ya
  · simp

/-! ### Step 3: a new edge in a face -/

section add
variable [DecidableEq D]

/-- The new darts `f` (`false`) and `f̄` (`true`) form an edge, and `f` is put before `p`. -/
def σ₁ (σ : Perm D) (p : D) : Perm (D ⊕ Bool) := swap (.inl p) (.inr false) * Perm.sumCongr σ 1
def α₁ (α : Perm D) : Perm (D ⊕ Bool) := Perm.sumCongr α (swap false true)
/-- Then `f̄` is put before `p'`. -/
def σ₂ (σ : Perm D) (p p' : D) : Perm (D ⊕ Bool) := swap (.inl p') (.inr true) * σ₁ σ p

lemma first_flat [Finite D] (h : Draw G σ α t) (p : D) : FlatPair (σ₁ σ p) (α₁ α) ∧
    Rot (σ₁ σ p) (Sum.elim (fun d => some (t d)) fun b => if b then none else some (t p)) := by
  have s := sum_cycle σ (1 : Perm Bool)
  have fl := h.flat.sum flat_edge
  have r0 : Rot (Perm.sumCongr σ (1 : Perm Bool)) (Sum.map t id) := by
    rintro (x | x) (y | y)
    · rw [s.1, h.rot]; simp
    · simp [s.2.2]
    · rw [sameCycle_comm]; simp [s.2.2]
    · rw [s.2.1, sameCycle_one]; simp
  constructor
  · refine flat_join fl (Or.inl fun c => ?_)
    let r : D ⊕ Bool → D ⊕ Bool → Prop := fun x y => x.isLeft = y.isLeft
    have := SameComp.lift (r := r) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (by rintro (x | x) <;> rfl)
      (by rintro (x | x) <;> rfl) c
    simp [r] at this
  · refine r0.join (by simp) _ ?_
    rintro (x | x | x) (y | y | y) <;> simp [eq_comm]

lemma first_faces [Finite D] (p : D) : (∀ P, Cyc (σ * α) (p :: P) →
      Cyc (σ₁ σ p * α₁ α) (.inr false :: .inr true :: .inl p :: P.map .inl)) ∧
    ∀ l, Cyc (σ * α) l → p ∉ l → Cyc (σ₁ σ p * α₁ α) (l.map .inl) := by
  have e : σ₁ σ p * α₁ α = swap (Sum.inl p) (Sum.inr false) *
      Perm.sumCongr (σ * α) (1 * swap false true) := by
    rw [σ₁, α₁, mul_assoc, sum_mul]
  have up : ∀ l, Cyc (σ * α) l → Cyc (Perm.sumCongr (σ * α) (1 * swap false true))
      (l.map Sum.inl) := fun l h => (Cyc.map Sum.inl_injective fun x => rfl).2 h
  rw [e]
  constructor
  · intro P h
    have k : Cyc (Perm.sumCongr (σ * α) (1 * swap false true))
        ([.inr false, .inr true] : List (D ⊕ Bool)) := by
      refine ⟨by simp, ?_⟩
      simp
    have := Cyc.join (a := Sum.inl p) (b := Sum.inr false) (B := [Sum.inr true]) (up _ h) k
      (by simp [List.disjoint_left])
    exact this.rot
  · intro l h hp
    exact (up l h).keep (by simpa) (by simp)

lemma second_faces [Finite D] {p p' : D} {P P' : List D} (h : Cyc (σ * α) (p :: P ++ p' :: P')) :
    Cyc (σ₂ σ p p' * α₁ α) (.inr false :: (p' :: P').map .inl) ∧
    Cyc (σ₂ σ p p' * α₁ α) (.inr true :: (p :: P).map .inl) ∧
    (∀ l, Cyc (σ * α) l → p ∉ l → Cyc (σ₂ σ p p' * α₁ α) (l.map .inl)) ∧
    (σ₁ σ p * α₁ α).SameCycle (.inl p') (.inr true) := by
  have k := (first_faces (σ := σ) (α := α) p).1 _ h
  have k' : Cyc (σ₁ σ p * α₁ α) ((.inr false :: .inr true :: .inl p :: P.map .inl) ++
      .inl p' :: P'.map .inl) := by simpa using k
  have k3 : Cyc (σ₁ σ p * α₁ α) ((.inl p' :: (P'.map .inl ++ [.inr false])) ++
      .inr true :: .inl p :: P.map .inl) := by simpa using k'.rot
  have s := k3.split
  have mul : σ₂ σ p p' * α₁ α = swap (.inl p') (.inr true) * (σ₁ σ p * α₁ α) := mul_assoc _ _ _
  refine ⟨?_, by rw [mul]; exact s.2, ?_, (k3.mem_iff (by simp)).1 (by simp)⟩
  · rw [mul]
    exact Cyc.rot (A := Sum.inl p' :: P'.map Sum.inl) (B := []) s.1
  · intro l hl hp
    rw [mul]
    refine ((first_faces p).2 l hl hp).keep ?_ (by simp)
    intro m
    have m' : p' ∈ l := by simpa using m
    exact hp ((hl.mem_iff m').2 ((h.mem_iff (by simp)).1 (by simp)))

omit [DecidableEq D] in
/-- A drawing with one more edge from `u` to `w`. -/
lemma add_draw (h : Draw G σ α t) {σ' : Perm (D ⊕ Bool)} {u w : V} (ne : u ≠ w)
    (na : ¬ G.Adj u w) (fl : FlatPair σ' (α₁ α))
    (r : Rot σ' (Sum.elim t fun b => if b then w else u)) :
    Draw (G ⊔ edge u w) σ' (α₁ α) (Sum.elim t fun b => if b then w else u) := by
  have i : ∀ d, α₁ α (.inl d) = .inl (α d) := fun _ => rfl
  have j : ∀ b, α₁ α (.inr b) = .inr (!b) := by intro b; cases b <;> rfl
  have na' : ¬ G.Adj w u := fun e => na e.symm
  have old := h.dart
  refine ⟨fl, r, ?_, fun a b => ?_⟩
  · rintro (x | x | x) (y | y | y) q1 q2 <;> simp only [i, j, Sum.elim_inl, Sum.elim_inr] at q1 q2 <;>
      first
      | rfl
      | exact congrArg Sum.inl (h.simple _ _ q1 q2)
      | (exfalso; have o := old x; simp_all; done)
      | (exfalso; have o := old y; simp_all; done)
      | (exfalso; simp_all; done)
  · rw [sup_adj, edge_adj, h.adj]
    constructor
    · rintro (⟨d, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
      exacts [⟨.inl d, rfl, rfl⟩, ⟨.inr false, rfl, rfl⟩, ⟨.inr true, rfl, rfl⟩]
    · rintro ⟨d | d | d, rfl, rfl⟩
      · exact Or.inl ⟨d, rfl, rfl⟩
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, ne⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, ne.symm⟩

/-- (c), second claim: a new vertex `w`, joined to the vertex of `p`. -/
lemma pendant [Finite D] (h : Draw G σ α t) (p : D) {w : V} (new : ∀ a, ¬ G.Adj w a) :
    Draw (G ⊔ edge (t p) w) (σ₁ σ p) (α₁ α) (Sum.elim t fun b => if b then w else t p) := by
  have nt : ∀ d, t d ≠ w := fun d q => new _ (q ▸ h.dart d)
  obtain ⟨f, r⟩ := first_flat h p
  refine add_draw h (nt p) (fun e => new _ e.symm) f fun x y => (r x y).trans ?_
  have nt' : ∀ d, w ≠ t d := fun d => (nt d).symm
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [nt, nt']

/-- (c), first claim: a new edge between two vertices of one face. -/
lemma chord [Finite D] (h : Draw G σ α t) {p p' : D} {P P' : List D}
    (c : Cyc (σ * α) (p :: P ++ p' :: P')) (ne : t p ≠ t p') (na : ¬ G.Adj (t p) (t p')) :
    Draw (G ⊔ edge (t p) (t p')) (σ₂ σ p p') (α₁ α)
      (Sum.elim t fun b => if b then t p' else t p) := by
  obtain ⟨f, r⟩ := first_flat h p
  have sc := (second_faces c).2.2.2
  have dv : ¬ (σ₁ σ p).SameCycle (.inl p') (.inr true) := by rw [r]; simp
  refine add_draw h ne na (flat_join f (Or.inr ⟨sc, dv⟩)) (r.join (by simp) _ ?_)
  have ne' := ne.symm
  rintro (x | x | x) (y | y | y) <;> simp [ne, ne'] <;> grind
end add

/-! ### Step 4: a vertex is taken away -/

/-- `vs` is the list of the vertices of a face of some flat rotation of `G`. -/
def FaceOf (G : SimpleGraph V) (vs : List V) : Prop :=
  ∃ (D : Type u) (_ : Finite D) (σ α : Perm D) (t : D → V), Draw G σ α t ∧
    ∃ l, Cyc (σ * α) l ∧ l.map t = vs

/-- `G` without the vertex `v`, which stays without neighbours. -/
def away (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ≠ v ∧ b ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The edges at `v` are removed one after another. The set `U` contains the neighbours whose edge
is already gone; they lie in faces that contain `v`, by darts that do not go to `v`. -/
lemma peel [Finite V] (v : V) : ∀ (n : ℕ) (D : Type u) [Finite D] (σ α : Perm D) (t : D → V)
    (G : SimpleGraph V) (U : Set V), Draw G σ α t → (G.neighborSet v).ncard = n + 1 →
    (∀ x y, t x ≠ v → t y ≠ v → Link G {v}ᶜ (t x) (t y)) →
    (∀ u, G.Adj v u → ∃ w, w ≠ v ∧ G.Adj u w) →
    (∀ u ∈ U, u ≠ v ∧ ∃ c e, t c = u ∧ t (α c) ≠ v ∧ t e = v ∧ (σ * α).SameCycle e c) →
    ∃ vs, FaceOf (away G v) vs ∧ ∀ u, u ∈ U ∨ G.Adj v u → u ∈ vs := by
  intro n
  induction n with
  | zero =>
    -- the last edge
    intro D _ σ α t G U h deg con more hU
    obtain ⟨u, hN⟩ := Set.ncard_eq_one.1 deg
    have only : ∀ w, G.Adj v w → w = u := fun w e => by
      have : w ∈ G.neighborSet v := e
      rw [hN] at this; exact this
    have vu : G.Adj v u := by
      have : u ∈ G.neighborSet v := by rw [hN]; rfl
      exact this
    obtain ⟨d, dv, du⟩ := (h.adj _ _).1 vu
    have alone : ∀ e, t e = v → e = d := fun e he =>
      h.simple _ _ (he.trans dv.symm) ((only _ (he ▸ h.dart e)).trans du.symm)
    have fix : (σ * α) (α d) = d := by
      rw [Perm.mul_apply, h.inv]; exact alone _ ((h.tail_rot d).trans dv)
    have nx : (σ * α) d ≠ α d := by
      intro q
      obtain ⟨w, wv, e⟩ := more u vu
      obtain ⟨d', h1, h2⟩ := (h.adj _ _).1 e
      obtain ⟨i, hi⟩ := (h.rot (α d) d').2 (du.trans h1.symm)
      rw [zpow_apply_eq_self_of_apply_eq_self (show σ (α d) = α d from q)] at hi
      rw [← hi, h.inv, dv] at h2; exact wv h2.symm
    have same : (σ * α).SameCycle d (α d) := by
      have := (SameCycle.refl (σ * α) (α d)).apply_left
      rwa [fix] at this
    obtain ⟨P, Q, hc, hP, -⟩ | ⟨P, Q, ns, _⟩ := (faces_cut h.flat.1 h.flat.2.1 d).1
    swap; · exact absurd same ns
    have hQ : Q = [] := by
      rcases Q with _ | ⟨q, Q⟩
      · rfl
      have : (σ * α) (α d) = q := hc.rot.next
      have nd := hc.nodup
      rw [← this, fix] at nd
      simp at nd
    subst hQ
    rcases P with _ | ⟨r, P⟩
    · exact absurd hc.next nx
    have hr : (σ * α) d = r := hc.next
    obtain ⟨l', hl, cy⟩ := hP.resolve_left (by simp)
    have gr : Draw.erase G (t d) (t (α d)) = away G v := by
      ext a b
      rw [dv, du]
      constructor
      · rintro ⟨e, ne⟩
        refine ⟨e, ?_, ?_⟩
        · rintro rfl; exact ne (by rw [only _ e])
        · rintro rfl; exact ne (by rw [only _ e.symm, Sym2.eq_swap])
      · rintro ⟨e, h1, h2⟩
        refine ⟨e, fun q => ?_⟩
        rcases Sym2.eq_iff.1 q with ⟨rfl, _⟩ | ⟨_, rfl⟩
        exacts [h1 rfl, h2 rfl]
    refine ⟨_, ⟨_, inferInstance, _, _, _, gr ▸ h.remove d, l', cy, rfl⟩, fun w hw => ?_⟩
    have im : l'.map (fun x => t x.1) = (r :: P).map t := by rw [← hl]; simp
    rw [im]
    rcases hw with hw | hw
    · obtain ⟨wv, c, e, h1, h2, h3, h4⟩ := hU w hw
      have ed := alone e h3
      subst ed
      have m := (hc.mem_iff (by simp)).2 h4
      have c1 : c ≠ e := fun q => wv (by rw [← h1, q, h3])
      have c2 : c ≠ α e := fun q => h2 (by rw [q, h.inv, h3])
      refine List.mem_map.2 ⟨c, ?_, h1⟩
      simpa [c1, c2] using m
    · rw [only w hw, ← du, ← h.tail_face d, hr]; simp
  | succ n ih =>
    intro D _ σ α t G U h deg con more hU
    obtain ⟨u, vu⟩ : (G.neighborSet v).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    have vu : G.Adj v u := vu
    obtain ⟨d, dv, du⟩ := (h.adj _ _).1 vu
    have uv := vu.ne.symm
    -- `v` has another edge
    have nd : σ d ≠ d := by
      intro q
      have : (G.neighborSet v) ⊆ {u} := by
        intro w hw
        obtain ⟨d', h1, h2⟩ := (h.adj _ _).1 hw
        obtain ⟨i, hi⟩ := (h.rot d d').2 (dv.trans h1.symm)
        rw [zpow_apply_eq_self_of_apply_eq_self q] at hi
        rw [← hi, du] at h2; exact h2.symm
      have := Set.ncard_le_ncard this (Set.toFinite _)
      rw [Set.ncard_singleton] at this; omega
    have fb : (σ * α) (α d) = σ d := by rw [Perm.mul_apply, h.inv]
    have nx : (σ * α) d ≠ α d := by
      intro q
      obtain ⟨w, wv, e⟩ := more u vu
      obtain ⟨d', h1, h2⟩ := (h.adj _ _).1 e
      obtain ⟨i, hi⟩ := (h.rot (α d) d').2 (du.trans h1.symm)
      rw [zpow_apply_eq_self_of_apply_eq_self (show σ (α d) = α d from q)] at hi
      rw [← hi, h.inv, dv] at h2; exact wv h2.symm
    -- so the two directions of the edge are in different faces
    have ns : ¬ (σ * α).SameCycle d (α d) := by
      intro q
      have q' := q.apply_right
      rw [fb] at q'
      exact nd (once h con dv ((h.tail_rot d).trans dv) q').symm
    obtain ⟨cases, others⟩ := faces_cut (σ := σ) h.flat.1 h.flat.2.1 d
    obtain ⟨P, Q, hc, _⟩ | ⟨P, Q, _, hP, hQ, new⟩ := cases
    · exact absurd ((hc.mem_iff (by simp)).1 (by simp)) ns
    have c0 : (σ * α) d ∈ P := by
      rcases P with _ | ⟨r, P⟩
      · have := h.tail_face d
        rw [hP.next_one] at this; exact absurd this (h.dart d).ne
      · rw [hP.next]; simp
    have e0 : σ d ∈ Q := by
      rcases Q with _ | ⟨r, Q⟩
      · have := h.tail_rot d
        rw [← fb, hQ.next_one] at this; exact absurd this (h.dart d).ne.symm
      · rw [← fb, hQ.next]; simp
    -- darts of one new face
    have face : ∀ l, Cyc (cut σ α d * rest h.flat.1 d) l → ∀ x ∈ l.map Subtype.val,
        ∀ y ∈ l.map Subtype.val, ∃ x' y' : Rest α d, x'.1 = x ∧ y'.1 = y ∧
          (cut σ α d * rest h.flat.1 d).SameCycle x' y' := by
      intro l hl x hx y hy
      obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
      exact ⟨x', y', rfl, rfl, (hl.mem_iff hx').1 hy'⟩
    obtain ⟨l', hl', cy⟩ := new.resolve_left fun q => by
      rw [(List.append_eq_nil_iff.1 q).1] at c0; simp at c0
    have joined := face l' cy
    rw [hl'] at joined
    have h' := h.remove d
    rw [dv, du] at h'
    have main : ∃ vs, FaceOf (away (Draw.erase G v u) v) vs ∧
        ∀ w, w ∈ U ∪ {u} ∨ (Draw.erase G v u).Adj v w → w ∈ vs := by
      refine ih (Rest α d) _ _ _ _ _ h' ?_ ?_ ?_ ?_
      · have : (Draw.erase G v u).neighborSet v = G.neighborSet v \ {u} := by
          ext w
          change (G.Adj v w ∧ s(v, w) ≠ s(v, u)) ↔ _
          simp [uv.symm]
        rw [this, Set.ncard_sdiff_singleton_of_mem vu, deg]; rfl
      · intro x y hx hy
        refine (con x.1 y.1 hx hy).mono (fun a ha b hb e => ⟨e, fun q => ?_⟩) subset_rfl
        rcases Sym2.eq_iff.1 q with ⟨rfl, _⟩ | ⟨_, rfl⟩
        exacts [ha rfl, hb rfl]
      · rintro w ⟨e, _⟩
        obtain ⟨z, zv, k⟩ := more w e
        refine ⟨z, zv, k, fun q => ?_⟩
        rcases Sym2.eq_iff.1 q with ⟨rfl, _⟩ | ⟨_, rfl⟩
        exacts [e.ne rfl, zv rfl]
      · rintro w (hw | rfl)
        · obtain ⟨wv, c, e, h1, h2, h3, h4⟩ := hU w hw
          refine ⟨wv, ?_⟩
          have c1 : c ≠ d := fun q => wv (by rw [← h1, q, dv])
          have c2 : c ≠ α d := fun q => h2 (by rw [q, h.inv, dv])
          by_cases m : c ∈ P ++ Q
          · obtain ⟨x, y, hx, hy, k⟩ := joined (σ d) (List.mem_append_right _ e0) c m
            exact ⟨y, x, by rw [hy, h1], by change t (α y.1) ≠ v; rw [hy]; exact h2,
              by rw [hx, h.tail_rot, dv], k⟩
          · obtain ⟨A, hA⟩ := Cyc.exists_cons (σ * α) c
            simp only [List.mem_append, not_or] at m
            have a1 : d ∉ c :: A := fun q => by
              have := (hP.mem_iff (List.mem_cons_self ..)).2 ((hA.mem_iff (x := c) (by simp)).1 q).symm
              simp [c1, m.1] at this
            have a2 : α d ∉ c :: A := fun q => by
              have := (hQ.mem_iff (List.mem_cons_self ..)).2 ((hA.mem_iff (x := c) (by simp)).1 q).symm
              simp [c2, m.2] at this
            obtain ⟨l, hl, cl⟩ := others _ hA a1 a2
            have j := face l cl
            rw [hl] at j
            obtain ⟨x, y, hx, hy, k⟩ := j e ((hA.mem_iff (x := c) (by simp)).2 h4.symm) c (by simp)
            exact ⟨y, x, by rw [hy, h1], by change t (α y.1) ≠ v; rw [hy]; exact h2,
              by rw [hx, h3], k⟩
        · refine ⟨uv, ?_⟩
          obtain ⟨x, y, hx, hy, k⟩ := joined (σ d) (List.mem_append_right _ e0) _
            (List.mem_append_left _ c0)
          have ty : t ((σ * α) d) = w := (h.tail_face d).trans du
          refine ⟨y, x, by rw [hy, ty], ?_, by rw [hx, h.tail_rot, dv], k⟩
          change t (α y.1) ≠ v
          rw [hy]
          exact fun q => nx (h.simple _ _ (ty.trans du.symm) (q.trans (by rw [h.inv, dv])))
    obtain ⟨vs, F, inn⟩ := main
    have gr : away (Draw.erase G v u) v = away G v := by
      ext a b
      refine ⟨fun k => ⟨k.1.1, k.2⟩, fun k => ⟨⟨k.1, fun q => ?_⟩, k.2⟩⟩
      rcases Sym2.eq_iff.1 q with ⟨rfl, _⟩ | ⟨_, rfl⟩
      exacts [k.2.1 rfl, k.2.2 rfl]
    refine ⟨vs, gr ▸ F, fun w hw => inn w ?_⟩
    by_cases q : w = u
    · exact Or.inl (Or.inr q)
    rcases hw with hw | hw
    · exact Or.inl (Or.inl hw)
    · refine Or.inr ⟨hw, fun k => ?_⟩
      rcases Sym2.eq_iff.1 k with ⟨_, k⟩ | ⟨k, _⟩
      exacts [q k, uv k.symm]

/-- (d), where the remaining graph may have further vertices without neighbours. -/
lemma drop_vertex [Finite V] (h : Planar G) (v : V) (some : ∃ u, G.Adj v u)
    (con : ∀ a b, a ≠ v → b ≠ v → (∃ c, G.Adj a c) → (∃ c, G.Adj b c) → Link G {v}ᶜ a b)
    (more : ∀ u, G.Adj v u → ∃ w, w ≠ v ∧ G.Adj u w) :
    ∃ vs, FaceOf (away G v) vs ∧ ∀ u, G.Adj v u → u ∈ vs := by
  obtain ⟨σ, r, f⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, (G.neighborSet v).ncard = n + 1 := by
    exact Nat.exists_eq_succ_of_ne_zero
      ((Set.ncard_pos (s := G.neighborSet v) (Set.toFinite _)).2 some).ne'
  obtain ⟨vs, F, k⟩ := peel v n _ _ _ _ _ ∅ (Draw.ofRotation r f) hn
    (fun x y hx hy => con _ _ hx hy ⟨_, x.adj⟩ ⟨_, y.adj⟩) more (by simp)
  exact ⟨vs, F, fun u e => k u (Or.inr e)⟩

/-! ### Step 5: two graphs are glued -/

/-- Two rotations side by side, whose darts leave different vertices. -/
lemma sum_rot {E : Type w} {τ : Perm E} {t' : E → V} (r : Rot σ t) (r' : Rot τ t') :
    Rot (Perm.sumCongr σ τ) (Sum.map t t') := by
  have s := sum_cycle σ τ
  rintro (x | x) (y | y)
  · rw [s.1, r]; simp
  · simp [s.2.2]
  · rw [sameCycle_comm]; simp [s.2.2]
  · rw [s.2.1, r']; simp

lemma glue_one [Finite V] {G₁ G₂ : SimpleGraph V} (h₁ : Planar G₁) (h₂ : Planar G₂)
    (com : ∀ v a b v' a' b', G₁.Adj v a → G₂.Adj v b → G₁.Adj v' a' → G₂.Adj v' b' → v = v') :
    Planar (G₁ ⊔ G₂) := by
  classical
  obtain ⟨σ₁, r₁, f₁⟩ := h₁
  obtain ⟨σ₂, r₂, f₂⟩ := h₂
  have d₁ := Draw.ofRotation r₁ f₁
  have d₂ := Draw.ofRotation r₂ f₂
  set α₁ := Graphs.KFive.reversal G₁
  set α₂ := Graphs.KFive.reversal G₂
  have com' : ∀ (x x' : G₁.Dart) (y y' : G₂.Dart), x.fst = y.fst → x'.fst = y'.fst →
      x.fst = x'.fst := fun x x' y y' h h' =>
    com _ _ _ _ _ _ x.adj (h ▸ y.adj) x'.adj (h' ▸ y'.adj)
  have fin : ∀ σ : Perm (G₁.Dart ⊕ G₂.Dart), FlatPair σ (Perm.sumCongr α₁ α₂) →
      Rot σ (Sum.elim (fun d => d.fst) fun d => d.fst) → Planar (G₁ ⊔ G₂) := by
    intro σ f r
    refine Draw.planar (D := G₁.Dart ⊕ G₂.Dart) ⟨f, r, ?_, fun a b => ?_⟩
    · rintro (x | x) (y | y) h k
      · exact congrArg _ (d₁.simple _ _ h k)
      · exact absurd (com' x (α₁ x) y (α₂ y) h k) x.adj.ne
      · exact absurd (com' y (α₁ y) x (α₂ x) h.symm k.symm) y.adj.ne
      · exact congrArg _ (d₂.simple _ _ h k)
    · rw [sup_adj, d₁.adj, d₂.adj]
      constructor
      · rintro (⟨d, h⟩ | ⟨d, h⟩)
        exacts [⟨.inl d, h⟩, ⟨.inr d, h⟩]
      · rintro ⟨d | d, h⟩
        exacts [Or.inl ⟨d, h⟩, Or.inr ⟨d, h⟩]
  have f := f₁.sum f₂
  have r := sum_rot d₁.rot d₂.rot
  by_cases c : ∃ (a : G₁.Dart) (b : G₂.Dart), a.fst = b.fst
  · -- a common vertex
    obtain ⟨a, b, ab⟩ := c
    refine fin (swap (.inl a) (.inr b) * Perm.sumCongr σ₁ σ₂) (flat_join f (Or.inl fun q => ?_))
      (r.join (by simp) _ ?_)
    · let r : G₁.Dart ⊕ G₂.Dart → G₁.Dart ⊕ G₂.Dart → Prop := fun x y => x.isLeft = y.isLeft
      have := SameComp.lift (r := r) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (by rintro (x | x) <;> rfl)
        (by rintro (x | x) <;> rfl) q
      simp [r] at this
    · rintro (x | x) (y | y)
      · simp
      · simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr]
        have := com' x a y b
        grind
      · simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr]
        have := com' y a x b
        grind
      · simp
  · push Not at c
    refine fin _ f fun x y => (r x y).trans ?_
    rcases x with x | x <;> rcases y with y | y <;> simp [c, fun a b => (c a b).symm]

lemma glue_edge [Finite V] {G₁ G₂ : SimpleGraph V} (h₁ : Planar G₁) (h₂ : Planar G₂) {x y : V}
    (e₁ : G₁.Adj x y) (e₂ : G₂.Adj x y)
    (com : ∀ v a b, G₁.Adj v a → G₂.Adj v b → v = x ∨ v = y) : Planar (G₁ ⊔ G₂) := by
  classical
  obtain ⟨σ₁, r₁, f₁⟩ := h₁
  obtain ⟨σ₂, r₂, f₂⟩ := h₂
  have d₁ := Draw.ofRotation r₁ f₁
  have d₂ := Draw.ofRotation r₂ f₂
  set α₁ := Graphs.KFive.reversal G₁
  set α₂ := Graphs.KFive.reversal G₂
  have ne := e₁.ne
  have com' : ∀ (d : G₁.Dart) (d' : G₂.Dart), d.fst = d'.fst → d.fst = x ∨ d.fst = y :=
    fun d d' h => com _ _ _ d.adj (h ▸ d'.adj)
  let a₁ : G₁.Dart := ⟨(x, y), e₁⟩
  let a₂ : G₂.Dart := ⟨(x, y), e₂⟩
  let D := G₁.Dart ⊕ G₂.Dart
  let σ := Perm.sumCongr σ₁ σ₂
  let α : Perm D := Perm.sumCongr α₁ α₂
  have f : FlatPair σ α := f₁.sum f₂
  have r : Rot σ (Sum.map (fun d : G₁.Dart => d.fst) fun d : G₂.Dart => d.fst) :=
    sum_rot d₁.rot d₂.rot
  -- the two copies of `x` are joined
  let σ' : Perm D := swap (.inl a₁) (.inr a₂) * σ
  have nc : ¬ SameComp σ α (.inl a₁) (.inr a₂) := by
    intro q
    let r : D → D → Prop := fun x y => x.isLeft = y.isLeft
    have := SameComp.lift (r := r) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (by rintro (x | x) <;> rfl)
      (by rintro (x | x) <;> rfl) q
    simp [r] at this
  have f' : FlatPair σ' α := flat_join f (Or.inl nc)
  let t' : D → V ⊕ V := Sum.elim (fun d => .inl d.fst)
    fun d => if d.fst = y then .inr y else .inl d.fst
  have r' : Rot σ' t' := by
    refine r.join (by simp) _ ?_
    have ax : a₁.fst = x := rfl
    have ax' : a₂.fst = x := rfl
    rintro (d | d) (d' | d') <;>
      simp only [t', Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, ax, ax']
    · simp
    · have := com' d d'; split_ifs <;> simp <;> grind
    · have := com' d' d; split_ifs <;> simp <;> grind
    · split_ifs <;> simp <;> grind
  -- the darts that follow leave the two copies of `y`, and they are in one face
  let c₁ : D := .inl ((σ₁ * α₁) a₁)
  let c₂ : D := .inr ((σ₂ * α₂) a₂)
  have t₁ : ((σ₁ * α₁) a₁).fst = y := d₁.tail_face a₁
  have t₂ : ((σ₂ * α₂) a₂).fst = y := d₂.tail_face a₂
  have mul : σ' * α = swap (.inl a₁) (.inr a₂) * (σ * α) := mul_assoc _ _ _
  have s₀ := (swap_join (p := σ * α) (a := .inl a₁) (b := .inr a₂) fun q => nc (.of_face q)).1
  rw [← mul] at s₀
  have s₁ : (σ' * α) (.inl a₁) = c₁ := by
    rw [mul, Perm.mul_apply]
    refine swap_apply_of_ne_of_ne ?_ (show (Sum.inl _ : D) ≠ Sum.inr _ by simp)
    intro q
    have : (σ₁ * α₁) a₁ = a₁ := Sum.inl_injective q
    rw [this] at t₁; exact ne t₁
  have s₂ : (σ' * α) (.inr a₂) = c₂ := by
    rw [mul, Perm.mul_apply]
    refine swap_apply_of_ne_of_ne (show (Sum.inr _ : D) ≠ Sum.inl _ by simp) ?_
    intro q
    have : (σ₂ * α₂) a₂ = a₂ := Sum.inr_injective q
    rw [this] at t₂; exact ne t₂
  have sc : (σ' * α).SameCycle c₁ c₂ := by
    rw [← s₁, ← s₂]; exact s₀.apply_left.apply_right
  have tc : t' c₁ ≠ t' c₂ := by
    simp only [t', c₁, c₂, Sum.elim_inl, Sum.elim_inr]
    rw [ite_eq_left t₂]; simp
  let σ'' : Perm D := swap c₁ c₂ * σ'
  have f'' : FlatPair σ'' α := flat_join f' (Or.inr ⟨sc, by rwa [r']⟩)
  let t : D → V := Sum.elim (fun d => d.fst) fun d => d.fst
  have r'' : Rot σ'' t := by
    refine r'.join tc _ ?_
    rintro (d | d) (d' | d') <;>
      simp only [t, t', c₁, c₂, Sum.elim_inl, Sum.elim_inr, t₁, t₂]
    · simp
    · have := com' d d'; split_ifs <;> simp <;> grind
    · have := com' d' d; split_ifs <;> simp <;> grind
    · split_ifs <;> simp <;> grind
  -- one of the two copies of the edge is removed
  obtain ⟨g, s⟩ := flat_cut f'' (.inr a₂)
  have both : ∀ (d : G₁.Dart) (d' : G₂.Dart), d.fst = d'.fst → d.snd = d'.snd →
      d' = a₂ ∨ d' = α₂ a₂ := by
    intro d d' h k
    have u₁ := com' d d' h
    have u₂ : d.snd = x ∨ d.snd = y := com' (α₁ d) (α₂ d') k
    have n := d.adj.ne
    have q : (d'.fst = x ∧ d'.snd = y) ∨ (d'.fst = y ∧ d'.snd = x) := by grind
    rcases q with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inl (d₂.simple _ _ p q)
    · exact Or.inr (d₂.simple _ _ p q)
  refine Draw.planar (D := Rest α (.inr a₂)) (σ := cut σ'' α (.inr a₂)) (α := rest f''.1 (.inr a₂))
    (t := fun d => t d.1) ⟨g, fun p q => (s p q).trans (r'' _ _), ?_, fun a b => ?_⟩
  · rintro ⟨d | d, n, n'⟩ ⟨d' | d', m, m'⟩ h k <;> apply Subtype.ext
    · exact congrArg Sum.inl (d₁.simple _ _ h k)
    · exfalso
      rcases both d d' h k with rfl | rfl
      exacts [m rfl, m' rfl]
    · exfalso
      rcases both d' d h.symm k.symm with rfl | rfl
      exacts [n rfl, n' rfl]
    · exact congrArg Sum.inr (d₂.simple _ _ h k)
  · rw [sup_adj, d₁.adj, d₂.adj]
    constructor
    · rintro (⟨d, h⟩ | ⟨d, h, k⟩)
      · exact ⟨⟨.inl d, Sum.inl_ne_inr, Sum.inl_ne_inr⟩, h⟩
      · by_cases q : d = a₂
        · subst q; exact ⟨⟨.inl a₁, Sum.inl_ne_inr, Sum.inl_ne_inr⟩, h, k⟩
        by_cases q' : d = α₂ a₂
        · subst q'; exact ⟨⟨.inl (α₁ a₁), Sum.inl_ne_inr, Sum.inl_ne_inr⟩, h, k⟩
        exact ⟨⟨.inr d, fun h => q (Sum.inr_injective h), fun h => q' (Sum.inr_injective h)⟩, h, k⟩
    · rintro ⟨⟨d | d, _⟩, h⟩
      exacts [Or.inl ⟨d, h⟩, Or.inr ⟨d, h⟩]

/-! ### The theorem -/

/-- The permutation whose cycles are the faces of a rotation of `G`. -/
abbrev faces (G : SimpleGraph V) (σ : Perm G.Dart) : Perm G.Dart := σ * Graphs.KFive.reversal G

/-- A flat rotation. -/
def FlatRotation (G : SimpleGraph V) (σ : Perm G.Dart) : Prop :=
  Graphs.KFive.Rotation G σ ∧ FlatPair σ (Graphs.KFive.reversal G)

/-- A dart of `G` as a dart of `G` with one more edge. -/
def old (u w : V) (d : G.Dart) : (G ⊔ edge u w).Dart := ⟨d.toProd, Or.inl d.adj⟩

lemma to_new [Finite V] {u w : V} {σ' : Perm (G.Dart ⊕ Bool)}
    (h : Draw (G ⊔ edge u w) σ' (α₁ (Graphs.KFive.reversal G))
      (Sum.elim (fun d => d.fst) fun b => if b then w else u)) :
    ∃ (f : (G ⊔ edge u w).Dart) (τ : Perm (G ⊔ edge u w).Dart), f.toProd = (u, w) ∧
      FlatRotation _ τ ∧ ∀ l, Cyc (σ' * α₁ (Graphs.KFive.reversal G)) l →
        Cyc (faces _ τ) (l.map (Sum.elim (old u w) fun b => if b then f.symm else f)) := by
  obtain ⟨e, τ, r, k, q, c⟩ := h.toDarts
  refine ⟨e (.inr false), τ, Prod.ext (q _).1 (q _).2, ⟨r, k⟩, fun l hl => ?_⟩
  convert (c l).2 hl using 2
  funext d
  apply Dart.ext
  rcases d with d | d | d
  · exact Prod.ext (q (.inl d)).1.symm (q (.inl d)).2.symm
  · rfl
  · refine Prod.ext ?_ ?_
    · exact (q (.inr false)).2.trans (q (.inr true)).1.symm
    · exact (q (.inr false)).1.trans (q (.inr true)).2.symm

/-- comb.minors.faces.proof. The five parts of the statement. Faces are cycles of `faces G σ`,
written as lists of darts. In (c) the new vertex `w` is a vertex without neighbours, and in (e) the
two graphs are subgraphs of `G` that cover it. -/
theorem planarFaces [Finite V] (G : SimpleGraph V) :
    -- (a)
    (∀ H : G.Subgraph, Planar G → Planar H.coe) ∧
    -- (b)
    (TwoConnected G → ∀ σ, FlatRotation G σ → ∀ l, Cyc (faces G σ) l →
      (l.map fun d => d.fst).Nodup ∧ 3 ≤ l.length ∧ ∀ d ∈ l, (faces G σ d).fst = d.snd) ∧
    -- (c)
    (∀ σ, FlatRotation G σ →
      (∀ p P p' P', Cyc (faces G σ) (p :: P ++ p' :: P') → p.fst ≠ p'.fst →
        ¬ G.Adj p.fst p'.fst → ∃ f τ, f.toProd = (p.fst, p'.fst) ∧ FlatRotation _ τ ∧
          Cyc (faces (G ⊔ edge p.fst p'.fst) τ) (f :: (p' :: P').map (old _ _)) ∧
          Cyc (faces (G ⊔ edge p.fst p'.fst) τ) (f.symm :: (p :: P).map (old _ _)) ∧
          ∀ l, Cyc (faces G σ) l → p ∉ l → Cyc (faces _ τ) (l.map (old _ _))) ∧
      (∀ p P w, Cyc (faces G σ) (p :: P) → (∀ a, ¬ G.Adj w a) →
        ∃ f τ, f.toProd = (p.fst, w) ∧ FlatRotation _ τ ∧
          Cyc (faces (G ⊔ edge p.fst w) τ) (f :: f.symm :: (p :: P).map (old _ _)) ∧
          ∀ l, Cyc (faces G σ) l → p ∉ l → Cyc (faces _ τ) (l.map (old _ _)))) ∧
    -- (d)
    (∀ v, Planar G → (G.induce {v}ᶜ).Connected → 2 ≤ Nat.card ({v}ᶜ : Set V) →
      ∃ σ, FlatRotation (G.induce {v}ᶜ) σ ∧ ∃ l, Cyc (faces _ σ) l ∧
        ∀ u : ({v}ᶜ : Set V), G.Adj v u → ∃ d ∈ l, d.fst = u) ∧
    -- (e)
    (∀ G₁ G₂ : G.Subgraph, G₁ ⊔ G₂ = ⊤ → Planar G₁.coe → Planar G₂.coe →
      ((∀ a ∈ G₁.verts ∩ G₂.verts, ∀ b ∈ G₁.verts ∩ G₂.verts, a = b) ∨
        ∃ x y, G₁.verts ∩ G₂.verts = {x, y} ∧ G₁.Adj x y ∧ G₂.Adj x y) → Planar G) := by
  classical
  refine ⟨fun H h => ?_, fun two σ h l c => ?_, fun σ h => ⟨fun p P p' P' c ne na => ?_,
    fun p P w c new => ?_⟩, fun v h con two => ?_, fun G₁ G₂ top h₁ h₂ com => ?_⟩
  · exact planar_of_inj Subtype.val Subtype.val_injective (fun a b e => H.adj_sub e) h
  · have d := Draw.ofRotation h.1 h.2
    exact ⟨(face_cycle two d c).1, (face_cycle two d c).2, fun x _ => d.tail_face x⟩
  · have d := Draw.ofRotation h.1 h.2
    obtain ⟨f, τ, q, r, k⟩ := to_new (chord d c ne na)
    obtain ⟨s₁, s₂, s₃, _⟩ := second_faces c
    refine ⟨f, τ, q, r, ?_, ?_, fun l hl hp => ?_⟩
    · simpa [Function.comp_def] using k _ s₁
    · simpa [Function.comp_def] using k _ s₂
    · simpa [Function.comp_def] using k _ (s₃ l hl hp)
  · have d := Draw.ofRotation h.1 h.2
    obtain ⟨f, τ, q, r, k⟩ := to_new (pendant d p new)
    obtain ⟨s₁, s₂⟩ := first_faces (σ := σ) (α := Graphs.KFive.reversal G) p
    refine ⟨f, τ, q, r, ?_, fun l hl hp => ?_⟩
    · simpa [Function.comp_def] using k _ (s₁ P c)
    · simpa [Function.comp_def] using k _ (s₂ l hl hp)
  · have con' := (connected_iff.1 con).2
    -- every vertex except `v` has a neighbour different from `v`
    have more : ∀ u, u ≠ v → ∃ w, w ≠ v ∧ G.Adj u w := by
      intro u uv
      have : 1 < Nat.card ({v}ᶜ : Set V) := two
      have := Finite.one_lt_card_iff_nontrivial.1 this
      obtain ⟨z, hz⟩ := exists_ne (⟨u, uv⟩ : ({v}ᶜ : Set V))
      obtain ⟨_, rfl, w, _, e, _, hw⟩ := (con' u uv z z.2).exit (A := {u}) rfl
        fun k => hz (Subtype.ext k)
      exact ⟨w, hw, e⟩
    -- the face of the fourth step, for the graph in which `v` has lost its neighbours
    obtain ⟨vs, F, inn⟩ : ∃ vs, FaceOf (away G v) vs ∧ ∀ u, G.Adj v u → u ∈ vs := by
      by_cases some : ∃ u, G.Adj v u
      · exact drop_vertex h v some (fun a b ha hb _ _ => con' a ha b hb)
          fun u e => more u e.ne.symm
      · obtain ⟨σ, r, f⟩ := planar_mono (H := away G v) (fun a b e => e.1) h
        obtain ⟨⟨z, zv⟩⟩ := con.nonempty
        obtain ⟨w, wv, e⟩ := more z zv
        obtain ⟨A, hA⟩ := Cyc.exists_cons (σ * Graphs.KFive.reversal (away G v))
          ⟨(z, w), e, zv, wv⟩
        exact ⟨_, ⟨_, inferInstance, _, _, _, Draw.ofRotation r f, _, hA, rfl⟩,
          fun u e => absurd ⟨u, e⟩ some⟩
    obtain ⟨D, _, σ, α, t, d, l, hl, rfl⟩ := F
    obtain ⟨t', d', ht⟩ := d.comap (f := (Subtype.val : ({v}ᶜ : Set V) → V))
      Subtype.val_injective (H := G.induce {v}ᶜ)
      (fun a b => ⟨fun e => ⟨by simpa using e, a.2, b.2⟩, fun e => by simpa using e.1⟩)
      (fun x => ⟨⟨t x, (d.dart x).2.1⟩, rfl⟩)
    obtain ⟨e, τ, r, k, q, c⟩ := d'.toDarts
    refine ⟨τ, ⟨r, k⟩, l.map e, (c l).2 hl, fun u hu => ?_⟩
    obtain ⟨x, hx, xu⟩ := List.mem_map.1 (inn u hu)
    exact ⟨e x, List.mem_map_of_mem hx, (q x).1.trans (Subtype.ext ((ht x).trans xu))⟩
  · have p₁ : Planar G₁.spanningCoe := planar_map Subtype.val_injective (fun a b =>
      ⟨fun e => ⟨⟨a, G₁.edge_vert e⟩, ⟨b, G₁.edge_vert e.symm⟩, e, rfl, rfl⟩, by
        rintro ⟨x, y, e, rfl, rfl⟩; exact e⟩) h₁
    have p₂ : Planar G₂.spanningCoe := planar_map Subtype.val_injective (fun a b =>
      ⟨fun e => ⟨⟨a, G₂.edge_vert e⟩, ⟨b, G₂.edge_vert e.symm⟩, e, rfl, rfl⟩, by
        rintro ⟨x, y, e, rfl, rfl⟩; exact e⟩) h₂
    have un : G₁.spanningCoe ⊔ G₂.spanningCoe = G := by
      ext a b
      have : (G₁ ⊔ G₂).Adj a b ↔ G.Adj a b := by rw [top]; rfl
      rw [← this]; rfl
    rw [← un]
    rcases com with com | ⟨x, y, com, e₁, e₂⟩
    · exact glue_one p₁ p₂ fun v a b v' a' b' h k h' k' =>
        com v ⟨G₁.edge_vert h, G₂.edge_vert k⟩ v' ⟨G₁.edge_vert h', G₂.edge_vert k'⟩
    · refine glue_edge p₁ p₂ (x := x) (y := y) e₁ e₂ fun v a b h k => ?_
      have : v ∈ G₁.verts ∩ G₂.verts := ⟨G₁.edge_vert h, G₂.edge_vert k⟩
      rwa [com] at this

end Arche.Lessons.GraphMinors.Faces
