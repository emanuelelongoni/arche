import Mathlib

namespace Arche.Lessons.Astra.ClaimsForgetting1.Maze
open Finset
noncomputable section
open scoped Classical

/-- Edges have names, so loops and parallel walls survive contraction of the
outer boundary. The ordering of the ends is for taking differences only. -/
structure Net (E V : Type) where
  a : E → V
  b : E → V

namespace Net
variable {E V : Type} (G : Net E V) (S : Set E)

inductive Reach : V → V → Prop where
  | refl (x) : Reach x x
  | edge (e) : e ∈ S → Reach (G.a e) (G.b e)
  | symm {x y} : Reach x y → Reach y x
  | trans {x y z} : Reach x y → Reach y z → Reach x z

def Connected := ∀ x y, G.Reach S x y

/-- A ring is an edge together with a return route avoiding it. A shortest
such route is simple. A loop uses the empty return route. -/
def Ring := ∃ e ∈ S, G.Reach (S \ {e}) (G.a e) (G.b e)
def Tree := G.Connected S ∧ ¬ G.Ring S

def diff (u : V → ℚ) (e : E) := u (G.b e) - u (G.a e)

lemma constant (u : V → ℚ) (h : ∀ e ∈ S, G.diff u e = 0)
    {x y} (r : G.Reach S x y) : u x = u y := by
  induction r with
  | refl => rfl
  | edge e he => exact (sub_eq_zero.mp (h e he)).symm
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

def colour (x : V) (y : V) : ℚ := if G.Reach S x y then 0 else 1

lemma same (x : V) (e : E) (he : e ∈ S) : G.diff (G.colour S x) e = 0 := by
  have eq : G.Reach S x (G.b e) ↔ G.Reach S x (G.a e) :=
    ⟨fun h => h.trans (.symm (.edge e he)),fun h => h.trans (.edge e he)⟩
  simp [diff,colour,eq]

lemma cut (h : ¬ G.Ring S) (e : E) (he : e ∈ S) :
    ∃ u : V → ℚ, ∀ i ∈ S, G.diff u i = if i = e then 1 else 0 := by
  have nr : ¬ G.Reach (S \ {e}) (G.a e) (G.b e) := fun r => h ⟨e,he,r⟩
  refine ⟨G.colour (S \ {e}) (G.a e),fun i hi => ?_⟩
  split
  · subst i; simp [diff,colour,nr,Reach.refl]
  · rename_i ne; exact G.same _ _ _ ⟨hi,ne⟩

variable [Fintype E]

def pair (z : E → ℚ) (u : V → ℚ) := ∑ e, z e * G.diff u e

lemma walk {x y} (h : G.Reach S x y) :
    ∃ z : E → ℚ, (∀ e ∉ S, z e = 0) ∧ ∀ u, G.pair z u = u y - u x := by
  induction h with
  | refl => exact ⟨0,fun _ _ => rfl,by simp [pair]⟩
  | edge e he =>
    refine ⟨fun i => if i = e then 1 else 0,fun i hi => ?_,?_⟩
    · exact ite_eq_right (by rintro rfl; contradiction)
    · simp [pair,ite_mul,diff]
  | symm _ ih =>
    obtain ⟨z,hz,h⟩ := ih
    refine ⟨-z,fun e he => by simp [hz e he],fun u => ?_⟩
    simpa [pair] using congrArg Neg.neg (h u)
  | trans _ _ i j =>
    obtain ⟨z,hz,h⟩ := i
    obtain ⟨w,hw,k⟩ := j
    refine ⟨z+w,fun e he => by simp [hz e he,hw e he],fun u => ?_⟩
    simp only [pair,Pi.add_apply,add_mul,sum_add_distrib] at *
    rw [h,k]; ring

lemma ring_iff : G.Ring S ↔ ∃ z : E → ℚ, z ≠ 0 ∧ (∀ e ∉ S, z e = 0) ∧
    ∀ u, G.pair z u = 0 := by
  constructor
  · rintro ⟨e,he,r⟩
    obtain ⟨z,hz,h⟩ := G.walk _ r
    have ze : z e = 0 := hz _ (by simp)
    refine ⟨fun i => z i - if i = e then 1 else 0,?_,?_,?_⟩
    · intro eq; simpa [ze] using congrFun eq e
    · intro i hi
      dsimp only
      rw [hz i (fun k => hi k.1),ite_eq_right (by rintro rfl; contradiction),sub_zero]
    · intro u
      unfold pair at *
      simp [sub_mul,sum_sub_distrib,h,ite_mul]; exact sub_self _
  · rintro ⟨z,nz,hz,h⟩; by_contra nr
    apply nz
    funext e
    by_cases he : e ∈ S
    · obtain ⟨u,hu⟩ := G.cut S nr e he
      have eq : G.pair z u = ∑ i, z i * (if i = e then 1 else 0) := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · rw [hu i hi]
        simp [hz i hi]
      rw [h] at eq
      simpa [mul_ite] using eq.symm
    exact hz e he

/-- The vertex colours are determined by the value at a root and the edge
differences precisely for connected nets. Arbitrary differences can be realized
precisely on forests. -/
def paint (o : V) : (V → ℚ) →ₗ[ℚ] ((S → ℚ) × ℚ) where
  toFun u := (fun e => G.diff u e.val,u o)
  map_add' u v := by ext <;> simp [diff]; ring
  map_smul' c u := by ext <;> simp [diff]; ring

omit [Fintype E] in
lemma inj (o : V) : Function.Injective (G.paint S o) ↔ G.Connected S := by
  constructor
  · intro h x y
    have eq : G.colour S x = fun _ => G.colour S x o := by
      apply h
      refine Prod.ext ?_ rfl
      funext i
      exact (G.same S x i i.property).trans (sub_self _).symm
    have e := (congrFun eq x).trans (congrFun eq y).symm
    simpa [colour,Reach.refl] using e.symm
  · intro h u v e
    funext y
    have d : ∀ i ∈ S, G.diff (u-v) i = 0 := by
      intro i hi
      have l : G.diff u i = G.diff v i := congrFun (congrArg Prod.fst e) ⟨i,hi⟩
      simp only [diff,Pi.sub_apply] at *
      linarith
    have r := G.constant S _ d (h y o)
    exact sub_eq_zero.mp (r.trans (sub_eq_zero.mpr (congrArg Prod.snd e)))

lemma surj (o : V) : Function.Surjective (G.paint S o) ↔ ¬ G.Ring S := by
  constructor
  · rintro h ⟨e,he,r⟩
    obtain ⟨u,hu⟩ := h (fun i => if i.val = e then 1 else 0,0)
    have d (i : E) (hi : i ∈ S) : G.diff u i = if i = e then 1 else 0 :=
      congrFun (congrArg Prod.fst hu) ⟨i,hi⟩
    have a := G.constant (S \ {e}) u (fun i hi => (d i hi.1).trans (ite_eq_right hi.2)) r
    have b := d e he
    simp [diff,a] at b
  · intro h
    choose u hu using fun i : S => G.cut S h i.val i.property
    rintro ⟨v,q⟩
    let f := fun x => ∑ i : S, v i * u i x
    refine ⟨fun x => f x + (q - f o),Prod.ext ?_ (by change f o + _ = _; dsimp; ring)⟩
    funext e
    change f (G.b e) + _ - (f (G.a e) + _) = v e
    rw [add_sub_add_right_eq_sub]
    unfold f
    rw [← sum_sub_distrib]
    apply Eq.trans (b := ∑ i : S, v i * if e.val = i.val then 1 else 0)
    · apply sum_congr rfl
      intro i _
      rw [← mul_sub,← hu i e e.property]; rfl
    simp [mul_ite,Subtype.val_inj]

lemma count [Fintype V] (o : V) :
    G.Tree S ↔ G.Connected S ∧ Fintype.card V = Fintype.card S + 1 := by
  rw [Tree,← G.inj S o,← G.surj S o]
  refine and_congr_right (fun h => ?_)
  constructor
  · intro hs
    simpa using (LinearEquiv.ofBijective _ ⟨h,hs⟩).finrank_eq
  · intro he
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using he)).mp h

lemma count' [Fintype V] (o : V) :
    G.Tree S ↔ ¬ G.Ring S ∧ Fintype.card V = Fintype.card S + 1 := by
  rw [Tree,and_comm,← G.inj S o,← G.surj S o]
  refine and_congr_right (fun h => ?_)
  constructor
  · intro hi
    simpa using (LinearEquiv.ofBijective _ ⟨hi,h⟩).finrank_eq
  · intro he
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using he)).mpr h

end Net

/-- The dimensions are m+1 by n+1, so a single row or column is allowed.
An inner post (i,j) is bounded by the four rooms with first coordinate i,i+1
and second coordinate j,j+1. The outer wall is none. -/
abbrev Room (m n : ℕ) := Fin (m+1) × Fin (n+1)
abbrev Post (m n : ℕ) := Option (Fin m × Fin n)
abbrev Place (m n : ℕ) := (Fin m × Fin (n+1)) ⊕ (Fin n × Fin (m+1))

variable {m n : ℕ}

def rooms (m n : ℕ) : Net (Place m n) (Room m n) where
  a := Sum.elim (fun p => (p.1.castSucc,p.2)) (fun p => (p.2,p.1.castSucc))
  b := Sum.elim (fun p => (p.1.succ,p.2)) (fun p => (p.2,p.1.succ))

def lo {V : Type} (f : Fin n → V) : Fin (n+1) → Option V :=
  Fin.cases none (fun i => some (f i))

def hi {V : Type} (f : Fin n → V) : Fin (n+1) → Option V :=
  Fin.lastCases none (fun i => some (f i))

def posts (m n : ℕ) : Net (Place m n) (Post m n) where
  a := Sum.elim (fun p => lo (fun j => (p.1,j)) p.2) (fun p => hi (fun i => (i,p.1)) p.2)
  b := Sum.elim (fun p => hi (fun j => (p.1,j)) p.2) (fun p => lo (fun i => (i,p.1)) p.2)

/-- Collect contributions on one row, leaving the two boundary ends at none. -/
lemma collect {V : Type} (f : Fin n → V) (z : Fin (n+1) → ℚ) (u : Option V → ℚ) :
    (∑ j, z j * (u (hi f j) - u (lo f j))) =
    ∑ j : Fin n, (z j.castSucc - z j.succ) * (u (some (f j)) - u none) := by
  have e (j) : z j * (u (hi f j) - u (lo f j)) =
      z j * (u (hi f j) - u none) - z j * (u (lo f j) - u none) := by ring
  simp_rw [e,sub_mul,sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun j => z j * (u (hi f j) - u none)),
    Fin.sum_univ_succ (fun j => z j * (u (lo f j) - u none))]
  simp [hi,lo]

def curl (z : Place m n → ℚ) (i : Fin m) (j : Fin n) :=
  z (.inl (i,j.castSucc)) - z (.inl (i,j.succ)) -
  (z (.inr (j,i.castSucc)) - z (.inr (j,i.succ)))

lemma around (z : Place m n → ℚ) (u : Post m n → ℚ) :
    (posts m n).pair z u = ∑ i, ∑ j, curl z i j * (u (some (i,j)) - u none) := by
  unfold Net.pair
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Net.diff,posts,Sum.elim_inl,Sum.elim_inr]
  have rev (j : Fin n) (i : Fin (m+1)) :
      z (.inr (j,i)) * (u (lo (fun k => (k,j)) i) - u (hi (fun k => (k,j)) i)) =
      -(z (.inr (j,i)) * (u (hi (fun k => (k,j)) i) - u (lo (fun k => (k,j)) i))) := by ring
  simp_rw [rev,sum_neg_distrib,collect]
  rw [← sub_eq_add_neg,Finset.sum_comm (s := (univ : Finset (Fin n)))]
  simp [curl,sub_mul,sum_sub_distrib]

lemma balance (z : Place m n → ℚ) :
    (∀ u, (posts m n).pair z u = 0) ↔ ∀ i j, curl z i j = 0 := by
  constructor
  · intro h i j
    have e := h (fun p => if p = some (i,j) then 1 else 0)
    rw [around] at e
    simpa [ite_and,mul_ite] using e
  intro h u
  simp [around,h]

def integrate (v : ℚ) (z : Fin n → ℚ) : Fin (n+1) → ℚ :=
  Fin.induction v (fun i a => a + z i)

@[simp] lemma integrate_succ (v : ℚ) (z : Fin n → ℚ) (i : Fin n) :
    integrate v z i.succ = integrate v z i.castSucc + z i := by
  simp [integrate]

/-- A balanced wall flow gives a room colouring by first integrating along
the bottom row and then up each column. The four-room identity propagates
the horizontal difference to every row. -/
lemma potential (z : Place m n → ℚ) (h : ∀ i j, curl z i j = 0) :
    ∃ f : Room m n → ℚ, (rooms m n).diff f = z := by
  let bottom := integrate 0 (fun i : Fin m => z (.inl (i,0)))
  let f : Room m n → ℚ := fun p => integrate (bottom p.1) (fun j => z (.inr (j,p.1))) p.2
  have up (i : Fin (m+1)) (j : Fin n) : f (i,j.succ) = f (i,j.castSucc) + z (.inr (j,i)) :=
    integrate_succ _ _ _
  refine ⟨f,?_⟩
  funext e
  rcases e with ⟨i,j⟩|⟨j,i⟩
  · change f (i.succ,j) - f (i.castSucc,j) = _
    induction j using Fin.induction with
    | zero =>
      have base (i : Fin (m+1)) : f (i,0) = bottom i := by simp [f,integrate]
      rw [base,base]
      simp [bottom]
    | succ j ih =>
      rw [up,up]
      have he := h i j
      unfold curl at he
      linarith
  · change f (i,j.succ) - f (i,j.castSucc) = _
    rw [up,add_sub_cancel_left]

lemma full : (rooms m n).Connected Set.univ := by
  have reach (x : Room m n) : (rooms m n).Reach Set.univ (0,0) x := by
    obtain ⟨i,j⟩ := x
    induction j using Fin.induction with
    | zero =>
      induction i using Fin.induction with
      | zero => exact .refl _
      | succ i ih => exact ih.trans (.edge (.inl (i,0) : Place m n) trivial)
    | succ j ih => exact ih.trans (.edge (.inr (j,i) : Place m n) trivial)
  exact fun x y => (reach x).symm.trans (reach y)

/-- Inquiry claim ring. S marks the gaps and its complement the walls. -/
theorem ring (S : Set (Place m n)) :
    (rooms m n).Connected S ↔ ¬ (posts m n).Ring Sᶜ := by
  rw [Net.ring_iff]
  constructor
  · rintro conn ⟨z,nz,hz,h⟩
    obtain ⟨f,rfl⟩ := potential z ((balance z).mp h)
    apply nz
    funext e
    exact sub_eq_zero.mpr ((rooms m n).constant S f
      (fun i hi => hz i (fun hc => hc hi)) (conn _ _))
  intro no x y
  by_contra r
  let R := rooms m n
  let f := R.colour S x
  apply no
  refine ⟨R.diff f,?_,fun e he => R.same S x e (not_not.mp he),(balance _).mpr ?_⟩
  · intro eq
    have hh := R.constant Set.univ f (fun e _ => congrFun eq e) (full x y)
    simp [f,R,Net.colour,Net.Reach.refl,r] at hh
  intro i j
  simp only [curl,Net.diff,R,rooms,Sum.elim_inl,Sum.elim_inr]
  ring

/-- Inquiry claim maze. The two tree edge counts are complementary. -/
theorem certificate (S : Set (Place m n)) :
    (rooms m n).Tree S ↔ (posts m n).Tree Sᶜ := by
  rw [Net.count _ _ (0,0),Net.count' _ _ none,ring S]
  have e := Fintype.card_subtype_compl (fun i => i ∈ S)
  have size : Fintype.card S + Fintype.card (↥(Sᶜ)) = Fintype.card (Place m n) := by
    change Fintype.card S + Fintype.card {i // i ∉ S} = _
    rw [e,Nat.add_sub_of_le (Fintype.card_subtype_le _)]
  simp [Post,Place] at size ⊢
  have count : (m+1)*(n+1)+m*n = m*(n+1)+n*(m+1)+1 := by ring
  omega

end
end Arche.Lessons.Astra.ClaimsForgetting1.Maze
