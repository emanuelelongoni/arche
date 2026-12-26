import Arche.Lessons.Astra.TreatisesHalvesZero.Shared


namespace Arche.Lessons.Astra.TreatisesHalvesZero.Steps

open Shared Finset
variable {α : Type*} [DecidableEq α]
abbrev Mesh (α : Type*) := Finset (Finset α)

/-- The empty anchor tests connectivity. A vertex anchor tests its link. -/
def hit (r : Option α) (t : Finset α) (x : α) : Prop :=
  x ∈ t ∧ match r with
    | none => True
    | some v => v ∈ t ∧ x ≠ v

def nodes (r : Option α) (A : Mesh α) (x : α) := ∃ t ∈ A, hit r t x
def localEq (r : Option α) (A : Mesh α) (p : α → Prop) :=
  ∀ t ∈ A, ∀ x, hit r t x → ∀ y, hit r t y → (p x ↔ p y)
def joined (r : Option α) (A : Mesh α) :=
  ∀ p : α → Prop, localEq r A p → ∀ x, nodes r A x → ∀ y, nodes r A y → (p x ↔ p y)

lemma joint (M : Surface α) (r : Option α) : joined r M.F := by
  rintro p h x ⟨t,ht,xt⟩ y ⟨s,hs,ys⟩
  cases r with
  | none => exact M.connected p (fun u hu i hi j hj =>
      h u hu i ⟨hi,trivial⟩ j ⟨hj,trivial⟩) t ht x xt.1 s hs y ys.1
  | some v => exact M.link v p (fun u hu hv i hi iv j hj jv =>
      h u hu i ⟨hi,hv,iv⟩ j ⟨hj,hv,jv⟩)
                  t ht xt.2.1 x xt.1 xt.2.2 s hs ys.2.1 y ys.1 ys.2.2

lemma node_union {A B : Mesh α} {r : Option α} {x : α} :
    nodes r (A ∪ B) x ↔ nodes r A x ∨ nodes r B x := by
  simp only [nodes,mem_union]
  grind

lemma transfer {A B K : Mesh α} {r : Option α}
    (old : joined r (K ∪ A)) (new : joined r B)
    (keep : ∀ x, nodes r A x → nodes r K x → nodes r B x)
    (touch : ∀ x, nodes r B x → ∀ y, nodes r K y → ∃ z, nodes r A z ∧ nodes r B z) :
    joined r (K ∪ B) := by
  classical
  intro p h
  have b := new p (fun t ht => h t (mem_union_right _ ht))
  let q := fun x => if nodes r A x then (∃ z, nodes r B z ∧ p z) else p x
  have same (x) (hx : nodes r K x) : q x ↔ p x := by
    unfold q
    split
    · rename_i ha
      have hb := keep x ha hx
      exact ⟨fun ⟨z,hz,hp⟩ => (b z hz x hb).mp hp,fun hp => ⟨x,hb,hp⟩⟩
    · rfl
  have hq : localEq r (K ∪ A) q := by
    intro t ht x hx y hy
    rcases mem_union.mp ht with k|a
    · rw [same x ⟨t,k,hx⟩,same y ⟨t,k,hy⟩]
      exact h t (mem_union_left _ k) x hx y hy
    · simp [q,show nodes r A x from ⟨t,a,hx⟩,show nodes r A y from ⟨t,a,hy⟩]
  have cross (x) (hx : nodes r B x) (y) (hy : nodes r K y) : p x ↔ p y := by
    obtain ⟨z,a,c⟩ := touch x hx y hy
    have e := old q hq z (node_union.mpr (.inr a)) y (node_union.mpr (.inl hy))
    rw [← same y hy,← e]
    unfold q
    rw [ite_eq_left a]
    exact ⟨fun hp => ⟨x,hx,hp⟩,fun ⟨w,hw,hp⟩ => (b w hw x hx).mp hp⟩
  intro x hx y hy
  rcases node_union.mp hx with k|u <;> rcases node_union.mp hy with l|v
  · rw [← same x k,← same y l]
    exact old q hq x (node_union.mpr (.inl k)) y (node_union.mpr (.inl l))
  · exact (cross y v x k).symm
  · exact cross x u y l
  · exact b x u y v

def deg (A : Mesh α) (e : Finset α) := (A.filter fun t => e ⊆ t).card
lemma deg_add {A K : Mesh α} (d : Disjoint K A) (e : Finset α) :
    deg (K ∪ A) e = deg K e + deg A e := by
  unfold deg
  rw [filter_union,card_union_of_disjoint (d.mono (filter_subset _ _) (filter_subset _ _))]

def moves (M : Surface α) (A B : Mesh α) (n : ℕ) :=
  ∃ N : Surface α, N.F = (M.F \ A) ∪ B ∧ N.V.card = M.V.card+n ∧
    N.F.card = M.F.card+2*n ∧ N.chi = M.chi

lemma surgery (M : Surface α) (A B : Mesh α) (n : ℕ)
    (ha : A ⊆ M.F) (hb : B.Nonempty) (tri : ∀ t ∈ B, t.card = 3)
    (disj : Disjoint (M.F \ A) B)
    (counts : B.card = A.card + 2*n)
    (verts : (((M.F \ A) ∪ B).biUnion id).card = M.V.card+n)
    (edges : ∀ e : Finset α, e.card = 2 →
      deg A e = deg B e ∨ (deg A e = 2 ∧ deg B e = 0) ∨ (deg B e = 2 ∧ deg M.F e = 0))
    (patch : ∀ r, joined r B)
    (keep : ∀ r x, nodes r A x → nodes r (M.F \ A) x → nodes r B x)
    (touch : ∀ r x, nodes r B x → ∀ y, nodes r (M.F \ A) y → ∃ z, nodes r A z ∧ nodes r B z) :
    moves M A B n := by
  let K := M.F \ A
  have old : K ∪ A = M.F := sdiff_union_of_subset ha
  have j (r) : joined r (K ∪ B) :=
    transfer (by rw [old]; exact joint M r) (patch r) (keep r) (touch r)
  have two (e : Finset α) (he : e.card = 2) (h : ∃ t ∈ K ∪ B, e ⊆ t) :
      deg (K ∪ B) e = 2 := by
    have nz : 0 < deg (K ∪ B) e := card_pos.mpr (by
      obtain ⟨t,ht,et⟩ := h
      exact ⟨t,mem_filter.mpr ⟨ht,et⟩⟩)
    have prev : deg M.F e = 0 ∨ deg M.F e = 2 := by
      by_cases z : deg M.F e = 0
      · exact .inl z
      obtain ⟨t,ht⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
      exact .inr (M.twice e he ⟨t,mem_filter.mp ht⟩)
    have add : deg M.F e = deg K e + deg A e := by
      exact old ▸ deg_add (show Disjoint K A from sdiff_disjoint) e
    rw [deg_add (show Disjoint K B from disj)] at nz ⊢
    have := edges e he
    unfold K at *
    omega
  let N : Surface α := {
    F := K ∪ B
    inhabited := hb.mono subset_union_right
    tri := fun t ht => (mem_union.mp ht).elim (fun k => M.tri t (mem_sdiff.mp k).1) (tri t)
    twice := two
    connected := fun p h t ht x hx s hs y hy => j none p
      (fun a ha i hi l hl => h a ha i hi.1 l hl.1) x ⟨t,ht,hx,trivial⟩ y ⟨s,hs,hy,trivial⟩
    link := fun v p h t ht vt x hx xv s hs vs y hy yv => j (some v) p
      (fun a ha i hi l hl => h a ha hi.2.1 i hi.1 hi.2.2 l hl.1 hl.2.2)
      x ⟨t,ht,hx,vt,xv⟩ y ⟨s,hs,hy,vs,yv⟩ }
  have nf : N.F.card = M.F.card+2*n := by
    change (K ∪ B).card = _
    rw [card_union_of_disjoint disj, counts,← add_assoc,← card_union_of_disjoint
      (show Disjoint K A from sdiff_disjoint),old]
  have nv : N.V.card = M.V.card+n := verts
  exact ⟨N,rfl,nv,nf,by have := M.twiceChi; have := N.twiceChi; omega⟩

end Arche.Lessons.Astra.TreatisesHalvesZero.Steps
