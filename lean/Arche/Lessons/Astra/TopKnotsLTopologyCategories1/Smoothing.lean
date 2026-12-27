import Mathlib

/-! The cycle count in oriented smoothing. A traversal records the successor
of each crossing visit. Switching two continuations is right multiplication
by the swap of those visits. This is combinatorial only. It does not assert
that an embedded surface has been constructed. -/

namespace Arche.Lessons.Astra.TopKnotsLTopologyCategories1.Smoothing
open Equiv Equiv.Perm Finset
variable {D : Type*} [Fintype D] [DecidableEq D]
noncomputable section

-- Cycle splitting and merging adapted from Arche.Lessons.Graphs.Genus.
def rep (p : Perm D) (x : D) : D := (Quotient.mk (SameCycle.setoid p) x).out
def num (c : D → D) := (univ.image c).card
def z (p : Perm D) := num (rep p)

omit [Fintype D] [DecidableEq D] in
lemma same (p : Perm D) (x y : D) : rep p x = rep p y ↔ p.SameCycle x y := by
  constructor
  · intro h
    apply @Quotient.exact _ (SameCycle.setoid p)
    rw [← Quotient.out_eq (Quotient.mk (SameCycle.setoid p) x),
        ← Quotient.out_eq (Quotient.mk (SameCycle.setoid p) y)]
    exact congrArg (Quotient.mk _) h
  · exact fun h => congrArg Quotient.out (Quotient.sound h)

omit [DecidableEq D] in
lemma invariant {c : D → D} {p : Perm D} (h : ∀ x, c (p x) = c x)
    {x y : D} (e : p.SameCycle x y) : c x = c y := by
  obtain ⟨i,rfl⟩ := e.exists_nat_pow_eq
  clear e
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',Perm.mul_apply,h]; exact ih

lemma compare {c f : D → D} (h : ∀ x y, c x = c y → f x = f y) : num f ≤ num c := by
  classical
  have ex (x : D) (hx : x ∈ univ.image c) : ∃ y, c y = x := by simpa using hx
  by_cases ne : Nonempty D
  · choose! g hg using ex
    apply card_le_card_of_surjOn (fun x => f (g x))
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    have m := mem_image_of_mem c (mem_univ x)
    exact ⟨c x,m,h _ _ (hg _ m)⟩
  · have : IsEmpty D := not_nonempty_iff.mp ne
    simp [num]

lemma equal {c f : D → D} (h : ∀ x y, c x = c y ↔ f x = f y) : num c = num f :=
  le_antisymm (compare fun x y => (h x y).mpr) (compare fun x y => (h x y).mp)

def join (c : D → D) (a b x : D) := if c x = c a then c b else c x

lemma dropOne {c : D → D} {a b : D} (ne : c a ≠ c b) :
    num (join c a b) + 1 = num c := by
  have eq : univ.image (join c a b) = (univ.image c).erase (c a) := by
    ext y
    simp only [mem_image,mem_univ,true_and,mem_erase]
    constructor
    · rintro ⟨x,rfl⟩
      unfold join
      split
      · exact ⟨ne.symm,b,rfl⟩
      · exact ⟨‹_›,x,rfl⟩
    · rintro ⟨h,x,rfl⟩
      exact ⟨x,ite_eq_right h⟩
  unfold num
  rw [eq,card_erase_add_one (mem_image_of_mem c (mem_univ a))]

-- Cut the cycle immediately after a and b. The arc from p(a) through b
-- becomes a closed orbit and does not contain a.
lemma splitArc (p : Perm D) {a b : D} (ne : a ≠ b) (e : p.SameCycle a b) :
    ¬ (p * swap a b).SameCycle a b := by
  classical
  have ex := e.apply_left.exists_nat_pow_eq
  let k := Nat.find ex
  have endArc : (p^k) (p a) = b := Nat.find_spec ex
  let S := fun x => ∃ i ≤ k, (p^i) (p a) = x
  have out : ¬ S a := by
    rintro ⟨i,hi,eq⟩
    have small : i < k := by
      exact lt_of_le_of_ne hi (fun h => ne (eq.symm.trans (h ▸ endArc)))
    have old : (p^(k-(i+1))) (p a) = b := by
      have u : (p^(i+1)) (p a) = p a := by rw [pow_succ',Perm.mul_apply,eq]
      conv_rhs => rw [← endArc, ← Nat.sub_add_cancel small, pow_add,Perm.mul_apply,u]
    exact Nat.find_min ex (show k-(i+1)<k by omega) old
  have stay (x) (hx : S x) : S ((p * swap a b) x) := by
    rw [Perm.mul_apply,swap_apply_def,ite_eq_right (show x ≠ a from fun h => out (h ▸ hx))]
    split
    · exact ⟨0,Nat.zero_le _,by simp⟩
    · rename_i h
      obtain ⟨i,hi,rfl⟩ := hx
      have lt : i < k := lt_of_le_of_ne hi (fun e => h (by rw [e,endArc]))
      exact ⟨i+1,lt,by rw [pow_succ',Perm.mul_apply]⟩
  intro back
  obtain ⟨n,hn⟩ := back.symm.exists_nat_pow_eq
  apply out
  rw [← hn]
  clear hn back
  induction n with
  | zero => simpa using (show S b from ⟨k,le_rfl,endArc⟩)
  | succ n ih => rw [pow_succ',Perm.mul_apply]; exact stay _ ih

lemma merge (p : Perm D) {a b : D} (diff : ¬ p.SameCycle a b) :
    z (p * swap a b) + 1 = z p := by
  let q := p * swap a b
  have joined : q.SameCycle a b := by
    by_contra hn
    obtain ⟨k,hk⟩ := (SameCycle.refl p b).apply_left.exists_nat_pow_eq
    have step (i : ℕ) : (q^(i+1)) a = (p^i) (p b) := by
      induction i with
      | zero => simp [q]
      | succ i ih =>
        rw [pow_succ',Perm.mul_apply,ih,pow_succ' p,Perm.mul_apply]
        have na : (p^i) (p b) ≠ a := fun e => diff (by rw [← e]; simp [SameCycle.refl])
        have nb : (p^i) (p b) ≠ b := fun e => hn ⟨↑(i+1:ℕ),by rw [zpow_natCast,ih,e]⟩
        simp [swap_apply_def,na,nb]
    exact hn ⟨↑(k+1:ℕ),by rw [zpow_natCast,step,hk]⟩
  have qe := (same q a b).mpr joined
  have pe (x : D) : rep p (p x) = rep p x := by simp [same,SameCycle.refl]
  have qa (x : D) : rep q (p x) = rep q x := by
    have u : rep q (q (swap a b x)) = rep q (swap a b x) := by simp [same,SameCycle.refl]
    rw [show q (swap a b x) = p x by simp [q]] at u
    rw [u,swap_apply_def]; split_ifs <;> grind
  have ja (x : D) : join (rep p) a b (q x) = join (rep p) a b x := by
    unfold join q
    simp only [Perm.mul_apply,pe,swap_apply_def]
    split_ifs <;> grind
  suffices z q = num (join (rep p) a b) by
    rw [this]; exact dropOne (mt (same p a b).mp diff)
  apply equal
  intro x y
  rw [same]
  refine ⟨invariant ja, fun h => (same q x y).mp ?_⟩
  have map (i j) (e : rep p i = rep p j) := invariant qa ((same p i j).mp e)
  unfold join at h
  split_ifs at h <;> grind


lemma splitCount (p : Perm D) {a b : D} (ne : a ≠ b) (e : p.SameCycle a b) :
    z (p * swap a b) = z p + 1 := by
  simpa [mul_assoc] using (merge _ (splitArc p ne e)).symm


/-- The number of oriented circles, counting fixed points too. -/
def circles (p : Perm D) := Nat.card (Quotient (SameCycle.setoid p))

omit [Fintype D] [DecidableEq D] in
lemma countByLabel {T : Type*} (p : Perm D) (f : D → T)
    (h : ∀ x y, p.SameCycle x y ↔ f x = f y) :
    circles p = Nat.card (Set.range f) := by
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun x => (⟨f x,x,rfl⟩ : Set.range f))
      (fun x y e => Subtype.ext ((h x y).mp e))) ⟨?_,?_⟩)
  · rintro ⟨x⟩ ⟨y⟩ e
    exact Quotient.sound ((h _ _).mpr (congrArg Subtype.val e))
  · rintro ⟨_,x,rfl⟩
    exact ⟨⟦x⟧,rfl⟩

lemma count_eq (p : Perm D) : circles p = z p := by
  rw [countByLabel p (rep p) (fun x y => (same p x y).symm), z, num,
    ← Set.ncard_coe_finset, Nat.card_coe_set_eq]
  simp

def smooth (p : Perm D) (l : List (D × D)) :=
  l.foldl (fun q c => q * swap c.1 c.2) p

/-- Each smoothing either splits one circle, or merges two. Thus the
deficit from the largest possible count is twice a natural number. -/
lemma deficit (p : Perm D) (l : List (D × D)) (h : ∀ c ∈ l, c.1 ≠ c.2) :
    ∃ g : ℕ, circles (smooth p l) + 2*g = circles p + l.length := by
  induction l generalizing p with
  | nil => exact ⟨0,by simp [smooth]⟩
  | cons c l ih =>
    obtain ⟨g,hg⟩ := ih (p * swap c.1 c.2) (fun d hd => h d (.tail _ hd))
    change ∃ g, circles (smooth (p * swap c.1 c.2) l) + 2*g = _
    rw [List.length_cons]
    rw [count_eq (p * swap c.1 c.2)] at hg
    rw [count_eq p]
    by_cases e : p.SameCycle c.1 c.2
    · rw [splitCount p (h c (.head _)) e] at hg
      exact ⟨g,by omega⟩
    · have u := merge p e
      exact ⟨g+1,by omega⟩

theorem smoothing (p : Perm D) (l : List (D × D))
    (one : circles p = 1) (h : ∀ c ∈ l, c.1 ≠ c.2) :
    circles (smooth p l) ≤ l.length + 1 ∧
    Even (l.length + 1 - circles (smooth p l)) ∧
    let g := (l.length + 1 - circles (smooth p l)) / 2
    (1 : ℤ) - 2*g = (circles (smooth p l) : ℤ) - l.length := by
  obtain ⟨g,hg⟩ := deficit p l h
  exact ⟨by omega, ⟨g,by omega⟩, by dsimp; omega⟩

/-- Following the closed two-strand braid with three crossings visits
the crossings in order 0,1,2,0,1,2. The two visits to each crossing are
three places apart. -/
def trefoil : Perm (Fin 6) := finRotate 6
def pairs : List (Fin 6 × Fin 6) := [(0,3),(1,4),(2,5)]

lemma trefoil_one : circles trefoil = 1 := by
  have h : ∀ x y : Fin 6, ∃ i : Fin 6, (trefoil ^ i.val) x = y := by decide +kernel
  rw [countByLabel trefoil (fun _ => ()) (by
    intro x y
    obtain ⟨i,hi⟩ := h x y
    exact iff_of_true ⟨i.val,by rw [zpow_natCast,hi]⟩ rfl)]
  simp

lemma trefoil_two : circles (smooth trefoil pairs) = 2 := by
  let f := fun i : Fin 6 => (⟨i.val % 2, by omega⟩ : Fin 2)
  let q := smooth trefoil pairs
  have a : ∀ x, f (q x) = f x := by unfold f q; decide +kernel
  have b : ∀ x y, f x = f y → ∃ i : Fin 3, (q ^ i.val) x = y := by
    unfold f q; decide +kernel
  have surj : Function.Surjective f := by unfold Function.Surjective f; decide +kernel
  have lab (x y) : q.SameCycle x y ↔ f x = f y := by
    constructor
    · intro e
      obtain ⟨i,rfl⟩ := e.exists_nat_pow_eq
      clear e
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', Perm.mul_apply, a, ih]
    intro e
    obtain ⟨i,hi⟩ := b x y e
    exact ⟨i.val,by rw [zpow_natCast,hi]⟩
  rw [countByLabel q f lab,Set.range_eq_univ.mpr surj]
  simp

theorem trefoil_count : circles trefoil = 1 ∧ pairs.length = 3 ∧
    circles (smooth trefoil pairs) = 2 ∧
    (pairs.length + 1 - circles (smooth trefoil pairs)) / 2 = 1 :=
  ⟨trefoil_one, rfl, trefoil_two, by rw [trefoil_two]; rfl⟩

end
end Arche.Lessons.Astra.TopKnotsLTopologyCategories1.Smoothing
