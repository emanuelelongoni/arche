import Mathlib

namespace Arche.Lessons.Astra.ClaimsBestSolution1.Fire

variable {m n : ℕ}
abbrev Cell (m n : ℕ) := Fin m × Fin n

def Next (x y : Fin m) : Prop := x.val + 1 = y.val ∨ y.val + 1 = x.val
def Side (p q : Cell m n) : Prop :=
  (Next p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ Next p.2 q.2)

instance (p q : Cell m n) : Decidable (Side p q) := by unfold Side Next; infer_instance

def Touch (p q : Cell m n) : Prop :=
  (p.1 = q.1 ∨ Next p.1 q.1) ∧ (p.2 = q.2 ∨ Next p.2 q.2)

def Ready (S : Finset (Cell m n)) (p : Cell m n) : Prop :=
  ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧ Side p q ∧ Side p r

def Quiet (S : Finset (Cell m n)) : Prop := ∀ p, Ready S p → p ∈ S

inductive Run (S : Finset (Cell m n)) : Finset (Cell m n) → Prop
  | start : Run S S
  | add {T : Finset (Cell m n)} {p} : Run S T → p ∉ T → Ready T p → Run S (insert p T)

def Ends (S T : Finset (Cell m n)) := Run S T ∧ Quiet T

variable {S T U : Finset (Cell m n)}

lemma finish (S : Finset (Cell m n)) : ∃ T, Ends S T := by
  suffices ∀ U, Run S U → ∃ T, Ends S T from this S .start
  intro U
  refine Finset.strongDownwardInduction (p := fun W => Run S W → ∃ T, Ends S T)
    (n := Fintype.card (Cell m n)) ?_ U (Finset.card_le_univ U)
  · intro U ih _ hU
    by_cases h : Quiet U
    · exact ⟨U,hU,h⟩
    unfold Quiet at h
    push Not at h
    obtain ⟨p,hp,hn⟩ := h
    exact ih (Finset.card_le_univ _) (Finset.ssubset_insert hn) (.add hU hn hp)

lemma inside (run : Run S T) : S ⊆ T := by
  induction run with
  | start => exact le_rfl
  | add _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

lemma minimal (run : Run S T) (quiet : Quiet U) (sub : S ⊆ U) : T ⊆ U := by
  induction run with
  | start => exact sub
  | add _ _ ready ih =>
    obtain ⟨q,hq,r,hr,rest⟩ := ready
    exact Finset.insert_subset (quiet _ ⟨q,ih hq,r,ih hr,rest⟩) ih

/-- Count both orientations of every shared side. Thus the exposed perimeter is
4 times the number of fields minus this count. -/
def links (S : Finset (Cell m n)) : ℕ :=
  ∑ p ∈ S, ∑ q ∈ S, if Side p q then 1 else 0

lemma link_add {p : Cell m n} (hn : p ∉ S) (h : Ready S p) :
    links S + 4 ≤ links (insert p S) := by
  obtain ⟨q,hq,r,hr,ne,pq,pr⟩ := h
  have two : 2 ≤ ∑ u ∈ S, if Side p u then 1 else 0 := by
    rw [← Finset.card_filter]
    have sub : ({q,r} : Finset _) ⊆ S.filter (Side p) :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨hq,pq⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hr,pr⟩))
    simpa [ne] using Finset.card_le_card sub
  have sym (x : Cell m n) : Side x p ↔ Side p x := by unfold Side Next; omega
  unfold links
  rw [Finset.sum_insert hn]
  simp_rw [Finset.sum_insert hn, sym]
  rw [Finset.sum_add_distrib]
  omega

lemma perimeter (run : Run S T) : 4*T.card ≤ links T + 4*S.card := by
  induction run with
  | start => omega
  | add _ hn h ih =>
    rw [Finset.card_insert_of_notMem hn]
    have := link_add hn h
    omega

set_option maxHeartbeats 1500000 in
lemma board : links (Finset.univ : Finset (Cell 8 8)) = 224 := by
  decide +kernel

/-- Intervals of grid coordinates, including singletons. -/
def Strip (I : Set (Fin m)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I

lemma extend {I : Set (Fin m)} (hs : Strip I) {i j : Fin m}
    (hi : i ∈ I) (hn : Next i j) : Strip (insert j I) := by
  intro u hu v hv k hu' hv'
  simp only [Set.mem_insert_iff] at hu hv ⊢
  unfold Next at hn
  by_cases kj : k = j
  · exact .inl kj
  right
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · omega
  · exact hs i hi v hv k (by omega) hv'
  · exact hs u hu i hi k hu' (by omega)
  · exact hs u hu v hv k hu' hv'

lemma propagate {I : Set (Fin m)} (hs : Strip I) (P : Fin m → Prop)
    (step : ∀ i ∈ I, ∀ j ∈ I, Next i j → P i → P j)
    (i : Fin m) (hi : i ∈ I) (hp : P i) : ∀ j ∈ I, P j := by
  intro j hj
  suffices ∀ d : ℕ, ∀ k ∈ I, i.val ≤ k.val + d → k.val ≤ i.val + d → P k from
    this m j hj (by omega) (by omega)
  intro d
  induction d with
  | zero =>
    intro k _ h g
    rwa [show k = i by omega]
  | succ d ih =>
    intro k hk h g
    rcases lt_trichotomy k i with hki | rfl | hik
    · let u : Fin m := ⟨k.val+1, by omega⟩
      have eu : u.val = k.val + 1 := rfl
      have hu := hs k hk i hi u (by omega) (by omega)
      exact step u hu k hk (.inr rfl) (ih u hu (by omega) (by omega))
    · exact hp
    · let u : Fin m := ⟨k.val-1, by omega⟩
      have eu : u.val = k.val - 1 := rfl
      have hu := hs i hi k hk u (by omega) (by omega)
      exact step u hu k hk (.inl (by omega))
        (ih u hu (by omega) (by omega))

def Rect (R : Set (Cell m n)) : Prop :=
  ∃ I : Set (Fin m), ∃ J : Set (Fin n), Strip I ∧ Strip J ∧ R = I ×ˢ J

def Block (S : Finset (Cell m n)) (R : Set (Cell m n)) : Prop :=
  Maximal (fun W => Rect W ∧ W ⊆ (S : Set _)) R ∧ R.Nonempty

lemma cover (p : Cell m n) (hp : p ∈ S) : ∃ R, Block S R ∧ p ∈ R := by
  let L := {R : Set (Cell m n) | (Rect R ∧ R ⊆ (S : Set _)) ∧ p ∈ R}
  have single {l : ℕ} (a : Fin l) : Strip {a} := by
    intro i hi j hj k hu hv
    simp only [Set.mem_singleton_iff] at *
    omega
  have ne : L.Nonempty := by
    refine ⟨{p}, ⟨⟨{p.1},{p.2},single _,single _,?_⟩,Set.singleton_subset_iff.mpr hp⟩,rfl⟩
    ext ⟨x,y⟩
    simp [Prod.ext_iff]
  obtain ⟨R,⟨hr,pr⟩,max⟩ := (Set.toFinite L).exists_maximal ne
  exact ⟨R,⟨⟨hr,fun W h sub => max (show W ∈ L from ⟨h,sub pr⟩) sub⟩,p,pr⟩,pr⟩

lemma corner (h : Quiet S) {i j : Fin m} {k l : Fin n} (x : Next i j) (y : Next k l)
    (a : (i,k) ∈ S) (b : (j,l) ∈ S) : (j,k) ∈ S ∧ (i,l) ∈ S := by
  have ne : (i,k) ≠ (j,l) := by
    intro e
    have := (Prod.mk.inj e).1
    unfold Next at x
    omega
  exact ⟨h _ ⟨_,a,_,b,ne,.inl ⟨Or.symm x,rfl⟩,.inr ⟨rfl,y⟩⟩,
    h _ ⟨_,a,_,b,ne,.inr ⟨rfl,Or.symm y⟩,.inl ⟨x,rfl⟩⟩⟩

variable {R W : Set (Cell m n)}

/-- Once the next row or column has a burning cell, propagate along the side
and insert that entire strip, contradicting maximality unless it was inside. -/
lemma along (h : Quiet S) (hr : Block S R) {p q} (hp : p ∈ R) (hq : q ∈ S)
    (hs : Side p q) : q ∈ R := by
  obtain ⟨⟨⟨⟨I,J,hi,hj,rfl⟩,sub⟩,max⟩,_⟩ := hr
  rcases p with ⟨i,k⟩
  rcases q with ⟨j,l⟩
  obtain ⟨ip,kp⟩ := hp
  change i ∈ I at ip
  change k ∈ J at kp
  simp only [Side] at hs
  rcases hs with ⟨x,rfl⟩ | ⟨rfl,y⟩
  · have row : ∀ l ∈ J, (j,l) ∈ S := by
      refine propagate hj (fun u => (j,u) ∈ S) ?_ k kp hq
      intro u _ v hv uv b
      exact (corner h x (Or.symm uv) (sub (show (i,v) ∈ I ×ˢ J from ⟨ip,hv⟩)) b).1
    have inside : (insert j I ×ˢ J) ⊆ (S : Set _) := by
      rintro ⟨a,b⟩ ⟨ha,hb⟩
      rcases ha with e|ha
      · change a = j at e
        subst a
        exact row b hb
      exact sub ⟨ha,hb⟩
    exact max ⟨⟨_,_,extend hi ip x,hj,rfl⟩,inside⟩
      (fun _ z => ⟨.inr z.1,z.2⟩) ⟨.inl rfl,kp⟩
  · have col : ∀ j ∈ I, (j,l) ∈ S := by
      refine propagate hi (fun u => (u,l) ∈ S) ?_ i ip hq
      intro u _ v hv uv b
      exact (corner h (Or.symm uv) y (sub (show (v,k) ∈ I ×ˢ J from ⟨hv,kp⟩)) b).2
    have inside : (I ×ˢ insert l J) ⊆ (S : Set _) := by
      rintro ⟨a,b⟩ ⟨ha,hb⟩
      rcases hb with e|hb
      · change b = l at e
        subst b
        exact col a ha
      exact sub ⟨ha,hb⟩
    exact max ⟨⟨_,_,hi,extend hj kp y,rfl⟩,inside⟩
      (fun _ z => ⟨z.1,.inr z.2⟩) ⟨ip,.inl rfl⟩

lemma touching (h : Quiet S) (hr : Block S R) {p q} (hp : p ∈ R) (hq : q ∈ S)
    (ht : Touch p q) : q ∈ R := by
  rcases p with ⟨i,k⟩
  rcases q with ⟨j,l⟩
  simp only [Touch] at ht
  rcases ht with ⟨rfl|x,rfl|y⟩
  · exact hp
  · exact along h hr hp hq (.inr ⟨rfl,y⟩)
  · exact along h hr hp hq (.inl ⟨x,rfl⟩)
  · have u := (corner h x y (hr.1.1.2 hp) hq).1
    exact along h hr (along h hr hp u (.inl ⟨x,rfl⟩)) hq (.inr ⟨rfl,y⟩)

/-- Side-connected component in the burning region, starting at p. -/
inductive Joined (S : Finset (Cell m n)) (p : Cell m n) : Cell m n → Prop
  | start : p ∈ S → Joined S p p
  | move {q r} : Joined S p q → Side q r → r ∈ S → Joined S p r

lemma component (h : Quiet S) (hr : Block S R) {p} (hp : p ∈ R) :
    R = {q | Joined S p q} := by
  apply Set.Subset.antisymm
  · rcases p with ⟨i,k⟩
    obtain ⟨⟨⟨⟨I,J,hi,hj,rfl⟩,sub⟩,_⟩,_⟩ := hr
    rintro ⟨j,l⟩ ⟨hj',hl⟩
    have row : ∀ a ∈ I, Joined S (i,k) (a,k) := by
      refine propagate hi (fun a => Joined S (i,k) (a,k)) ?_ i hp.1 (.start (sub hp))
      exact fun _ _ _ hy adj z => z.move (.inl ⟨adj,rfl⟩) (sub ⟨hy,hp.2⟩)
    refine propagate hj (fun b => Joined S (i,k) (j,b)) ?_ k hp.2 (row j hj') l hl
    exact fun _ _ _ hy adj z => z.move (.inr ⟨rfl,adj⟩) (sub ⟨hj',hy⟩)
  · intro q hq
    change Joined S p q at hq
    induction hq with
    | start => exact hp
    | move _ adj hr' ih => exact along h hr ih hr' adj

lemma separate (h : Quiet S) (hr : Block S R) (hw : Block S W)
    {p q} (hp : p ∈ R) (hq : q ∈ W) (ht : Touch p q) : R = W := by
  have qr := touching h hr hp (hw.1.1.2 hq) ht
  exact (component h hr qr).trans (component h hw hq).symm

def diagonal : Finset (Cell 8 8) :=
  Finset.univ.image (fun i : Fin 8 => (i,i))

lemma diagonal_fills {U : Finset (Cell 8 8)} (h : Ends diagonal U) : U = Finset.univ := by
  have lit (i : Fin 8) : (i,i) ∈ U :=
    inside h.1 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨R,hr,p⟩ := cover _ (lit 0)
  have diag : ∀ i : Fin 8, (i,i) ∈ R := by
    have e : Strip (Set.univ : Set (Fin 8)) := by intro i _ j _ k _ _; trivial
    intro i
    exact propagate e (fun j => (j,j) ∈ R)
      (fun _ _ k _ x u => touching h.2 hr u (lit k) ⟨.inr x,.inr x⟩)
      0 trivial p i trivial
  obtain ⟨⟨⟨⟨I,J,_,_,rfl⟩,sub⟩,_⟩,_⟩ := hr
  apply Finset.eq_univ_of_forall
  rintro ⟨i,j⟩
  exact sub ⟨(diag i).1,(diag j).2⟩

lemma eight : diagonal.card = 8 ∧ Ends diagonal Finset.univ ∧
    ∀ A : Finset (Cell 8 8), Run A Finset.univ → 8 ≤ A.card := by
  obtain ⟨U,h⟩ := finish diagonal
  rw [diagonal_fills h] at h
  refine ⟨?_,h,?_⟩
  · rw [diagonal, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    simp
  · intro A run
    have bound := perimeter run
    rw [board,Finset.card_univ] at bound
    norm_num [Cell] at bound
    omega

/-- All terminal runs end in the same least quiet superset. Its nonempty
maximal rectangles are precisely its side-connected components. -/
theorem certificate :
    (∀ m n, ¬ ∃ U : ℕ → Finset (Cell m n), ∀ k, U k ⊂ U (k+1)) ∧
    (∀ m n (A : Finset (Cell m n)), ∃ B, Ends A B ∧
      (∀ C, Ends A C → C = B) ∧ (A ⊆ B) ∧
      (∀ C, Quiet C → A ⊆ C → B ⊆ C) ∧
      (∀ p, p ∈ B ↔ ∀ C, Quiet C → A ⊆ C → p ∈ C) ∧
      (∀ p ∈ B, ∃ R, Block B R ∧ p ∈ R) ∧
      (∀ R, Block B R → ∀ p ∈ R, R = {q | Joined B p q}) ∧
      (∀ R W, Block B R → Block B W → ∀ p ∈ R, ∀ q ∈ W, Touch p q → R = W)) ∧
    diagonal.card = 8 ∧ Ends diagonal Finset.univ ∧
    ∀ A : Finset (Cell 8 8), Run A Finset.univ → 8 ≤ A.card := by
  constructor
  · rintro m n ⟨U,step⟩
    have larger (k : ℕ) : k ≤ (U k).card := by
      induction k with
      | zero => omega
      | succ k ih => exact ih.trans_lt (Finset.card_lt_card (step k))
    have h := (larger (Fintype.card (Cell m n) + 1)).trans (Finset.card_le_univ _)
    omega
  refine ⟨?_,eight⟩
  intro m n A
  obtain ⟨B,h⟩ := finish A
  refine ⟨B,h,?_,inside h.1,fun _ => minimal h.1,?_,cover,
    fun _ hr _ hp => component h.2 hr hp,
    fun _ _ hr hw _ hp _ hq => separate h.2 hr hw hp hq⟩
  · intro C g
    exact Finset.Subset.antisymm (minimal g.1 h.2 (inside h.1)) (minimal h.1 g.2 (inside g.1))
  · intro p
    exact ⟨fun hp _ hc sub => minimal h.1 hc sub hp, fun all => all B h.2 (inside h.1)⟩

end Arche.Lessons.Astra.ClaimsBestSolution1.Fire
