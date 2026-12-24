import Mathlib
import Arche.Lessons.Graphs.Basic

open Equiv Equiv.Perm Finset
namespace Arche.Lessons.Graphs.Genus
variable {D : Type*} [Fintype D] [DecidableEq D]
noncomputable section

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


lemma oneCount : z (1 : Perm D) = Fintype.card D := by
  have e : z (1 : Perm D) = num (id : D → D) := equal (by simp [same])
  simpa [num] using e

lemma splitCount (p : Perm D) {a b : D} (ne : a ≠ b) (e : p.SameCycle a b) :
    z (p * swap a b) = z p + 1 := by
  simpa [mul_assoc] using (merge _ (splitArc p ne e)).symm

def Swaps (l : List (Perm D)) := ∀ t ∈ l, ∃ a b, a ≠ b ∧ t = swap a b

-- Peel off one point of a nontrivial cycle at a time.
lemma factor (p : Perm D) : ∃ l, Swaps l ∧ l.prod = p ∧ l.length + z p = Fintype.card D := by
  by_cases e : p = 1
  · subst p; exact ⟨[],by simp [Swaps],rfl,by simp [oneCount]⟩
  have ex : ∃ a, p a ≠ a := by
    by_contra! fix
    exact e (Equiv.ext fix)
  obtain ⟨a,ha⟩ := ex
  have step := splitCount p ha.symm (SameCycle.refl p a).apply_right
  have le : z (p * swap a (p a)) ≤ Fintype.card D := card_image_le.trans (le_of_eq card_univ)
  obtain ⟨l,s,w,k⟩ := factor (p * swap a (p a))
  refine ⟨l ++ [swap a (p a)],?_,by simp [w,mul_assoc],by simp; omega⟩
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact s t h
  · exact ⟨a,p a,ha.symm,List.mem_singleton.mp h⟩
termination_by Fintype.card D - z p
decreasing_by omega

def Respects (c : D → D) (l : List (Perm D)) := ∀ t ∈ l, ∀ x, c (t x) = c x

omit [Fintype D] [DecidableEq D] in
lemma product {c : D → D} {l : List (Perm D)} (h : Respects c l) (x : D) :
    c (l.prod x) = c x := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.prod_cons,Perm.mul_apply,h t (by simp)]
    exact ih fun u hu => h u (by simp [hu])

-- Component labels start distinct. A connecting edge merges two labels
-- and necessarily decreases the cycle count. g counts all other decreases.
lemma scan (l : List (Perm D)) (s : Swaps l) :
    ∃ c g, Respects c l ∧ l.length + 2*num c = Fintype.card D + z l.prod + 2*g := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨id,0,by simp [Respects],by simp [num,oneCount]; omega⟩
  | append_singleton l t ih =>
    obtain ⟨c,g,h,eq⟩ := ih (fun u hu => s u (by simp [hu]))
    obtain ⟨a,b,ne,rfl⟩ := s t (by simp)
    simp only [List.length_append,List.length_singleton,List.prod_append,List.prod_singleton]
    by_cases sep : c a = c b
    · have kept : Respects c (l ++ [swap a b]) := by
        intro u hu x
        rcases List.mem_append.mp hu with m|m
        · exact h u m x
        rw [List.mem_singleton.mp m,swap_apply_def]; split_ifs <;> grind
      by_cases orbit : l.prod.SameCycle a b
      · exact ⟨c,g,kept,by rw [splitCount _ ne orbit]; omega⟩
      · have := merge _ orbit
        exact ⟨c,g+1,kept,by omega⟩
    · have diff : ¬ l.prod.SameCycle a b := fun e => sep (invariant (product h) e)
      have := merge _ diff
      have drop := dropOne sep
      refine ⟨join c a b,g,?_,by omega⟩
      intro u hu x
      rcases List.mem_append.mp hu with m|m
      · simp only [join,h u m x]
      rw [List.mem_singleton.mp m,swap_apply_def]
      unfold join
      split_ifs <;> grind

def TransitivePair (p q : Perm D) := ∀ x y, Relation.ReflTransGen
  (fun a b => p a = b ∨ q a = b) x y

lemma inequality [Nonempty D] (p q : Perm D) (conn : TransitivePair p q) :
    ∃ g : ℕ, z p + z q + z (p*q) + 2*g = Fintype.card D + 2 := by
  obtain ⟨l,sl,pl,kl⟩ := factor p
  obtain ⟨m,sm,pm,km⟩ := factor q
  obtain ⟨r,sr,pr,kr⟩ := factor (p*q)⁻¹
  have inv : z (p*q)⁻¹ = z (p*q) := equal (by intro x y; rw [same,same,sameCycle_inv])
  have s : Swaps (l++m++r) := by
    intro t ht
    simp only [List.mem_append] at ht
    exact ht.elim (fun h => h.elim (sl t) (sm t)) (sr t)
  obtain ⟨c,g,h,eq⟩ := scan _ s
  have cp : ∀ x, c (p x) = c x := by rw [← pl]; exact product fun t ht => h t (by simp [ht])
  have cq : ∀ x, c (q x) = c x := by rw [← pm]; exact product fun t ht => h t (by simp [ht])
  have all (x y : D) : c x = c y := by
    induction conn x y with
    | refl => rfl
    | tail _ step ih =>
      rcases step with rfl|rfl
      · rw [cp,ih]
      · rw [cq,ih]
  have one : num c = 1 := by
    let x := Classical.arbitrary D
    apply card_eq_one.mpr
    use c x
    ext y
    simp only [mem_image,mem_univ,true_and,mem_singleton]
    exact ⟨fun ⟨i,e⟩ => e.symm.trans (all i x),fun e => ⟨x,e.symm⟩⟩
  simp [pl,pm,pr,one,oneCount] at eq
  exact ⟨g,by omega⟩

def orbitSet (p : Perm D) (x : D) := univ.filter fun y => rep p y = rep p x

lemma orbitSum (p : Perm D) :
    Fintype.card D = ∑ b ∈ univ.image (rep p), (univ.filter fun x => rep p x = b).card := by
  rw [← card_univ]
  exact card_eq_sum_card_fiberwise fun i _ => mem_image_of_mem _ (mem_univ i)

lemma pairs (q : Perm D) (sq : q^2 = 1) (free : ∀ x, q x ≠ x) :
    Fintype.card D = 2*z q := by
  have two (x : D) : orbitSet q x = {x,q x} := by
    ext y
    simp only [orbitSet,mem_filter,mem_univ,true_and,same,mem_insert,mem_singleton]
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := h.symm.exists_nat_pow_eq
      clear h
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ',Perm.mul_apply]
        rcases ih with a|a
        · exact Or.inr (by rw [a])
        · left; rw [a,← Perm.mul_apply,← pow_two,sq]; rfl
    · rintro (rfl|rfl)
      · exact SameCycle.refl _ _
      · exact (SameCycle.refl _ _).apply_left
  rw [orbitSum q,sum_eq_card_nsmul (b := 2) (fun b hb => by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    change (orbitSet q x).card = 2
    rw [two]; simp [(free x).symm])]
  simp [z,num,mul_comm]

/-- comb.graphs.genus.proof. The first equality gives both the bound and parity.
For a map the second gives its nonnegative integral genus. -/
theorem genus [Nonempty D] (p q : Perm D) (conn : TransitivePair p q) :
    (∃ g : ℕ, z p + z q + z (p*q) + 2*g = Fintype.card D + 2) ∧
    (q^2 = 1 → (∀ x, q x ≠ x) →
      ∃ g : ℕ, (z p : ℤ) - z q + z (p*q) = 2-2*(g:ℤ)) := by
  have bound := inequality p q conn
  refine ⟨bound,fun sq free => ?_⟩
  have edges := pairs q sq free
  obtain ⟨g,hg⟩ := bound
  exact ⟨g,by omega⟩
end
end Arche.Lessons.Graphs.Genus
