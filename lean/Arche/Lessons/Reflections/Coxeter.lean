import Mathlib
import Arche.Lessons.Reflections.SimpleRoots

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.Reflections.SimpleRoots
namespace Arche.Lessons.Reflections.Coxeter
variable {G E I : Type} [Group G] [Fintype G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Fintype I] (R : Roots G E I)
open Classical

-- Local derivation of the cited results so only SimpleRoots is required.
namespace Prerequisites
def n (g : G) := (R.P.filter fun x => R.A g x ∉ R.P).card

lemma opposite (x) (hx : x ∈ R.P) : -x ∉ R.P := by
  intro h
  have H := R.pos _ h
  rw [inner_neg_right] at H
  linarith [R.pos _ hx]

lemma step (g : G) (i : I) :
    if R.A g (R.d i) ∈ R.P then n R (g * R.s i) = n R g + 1
    else n R g = n R (g * R.s i) + 1 := by
  let T := R.P.erase (R.d i)
  let F (w : G) := T.filter fun x => R.A w x ∉ R.P
  have perm (x) (hx : x ∈ T) : R.A (R.s i) x ∈ T := by
    obtain ⟨a,b⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr (off R i x b a).symm
  have count : (F (g * R.s i)).card = (F g).card := by
    apply Finset.card_bij (fun x _ => R.A (R.s i) x)
    · intro x hx
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨perm x a,by simpa using b⟩
    · exact fun _ _ _ _ h => (R.A _).injective h
    · intro x hx
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
      have e : R.A (R.s i) (R.A (R.s i) x) = x := by rw [← R.act]; simp
      exact ⟨_,Finset.mem_filter.mpr ⟨perm x a,by rw [R.act,e]; exact b⟩,e⟩
  have splitN (w) : n R w = (F w).card + if R.A w (R.d i) ∈ R.P then 0 else 1 := by
    unfold n
    conv => lhs; arg 1; arg 2; rw [← Finset.insert_erase (R.mem i)]
    rw [Finset.filter_insert]
    have hn : R.d i ∉ F w := by simp [F,T]
    change (if R.A w (R.d i) ∉ R.P then insert (R.d i) (F w) else F w).card = _
    by_cases h : R.A w (R.d i) ∈ R.P <;> simp [h,hn]
  rw [splitN,splitN,count,R.act,R.flip,map_neg]
  split
  next h => simp [opposite R _ h]
  next h => simp [(R.signs g _ (R.mem i)).resolve_left h]

lemma crossing (l : List I) (i) (h : R.A (R.word l) (R.d i) ∉ R.P) :
    ∃ a j b, l = a ++ j :: b ∧ R.word l * R.s i = R.word (a ++ b) := by
  induction l with
  | nil => simp [R.mem] at h
  | cons j l ih =>
    by_cases hp : R.A (R.word l) (R.d i) ∈ R.P
    · have e : R.A (R.word l) (R.d i) = R.d j := by
        by_contra e
        exact h (by rw [R.cons,R.act]; exact (off R j _ hp e).1)
      have c := R.conj _ _ (R.mem i) hp
      rw [e] at c
      refine ⟨[],j,l,rfl,?_⟩
      have hj : R.s j = R.word l * R.s i * (R.word l)⁻¹ := c
      have hh : R.s j * R.word l = R.word l * R.s i := by rw [hj,inv_mul_cancel_right]
      rw [R.cons,hh,mul_assoc,R.sq,mul_one]; rfl
    obtain ⟨a,k,b,he,eq⟩ := ih hp
    exact ⟨j::a,k,b,by simp [he],by rw [R.cons,mul_assoc,eq]; simp⟩

lemma bound (l : List I) : n R (R.word l) ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [n]
  | append_singleton l i ih =>
    simp only [Roots.append, Roots.cons, Roots.nil, mul_one,List.length_append,List.length_singleton]
    have h := step R (R.word l) i
    split at h <;> omega

lemma deletion (l : List I) (h : n R (R.word l) < l.length) :
    ∃ a i b j c, l = a ++ i :: (b ++ j :: c) ∧ R.word l = R.word (a ++ b ++ c) := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l j ih =>
    by_cases p : n R (R.word l) < l.length
    · obtain ⟨a,i,b,k,c,e,eq⟩ := ih p
      exact ⟨a,i,b,k,c ++ [j],by simp [e],by rw [R.append,eq]; simp [mul_assoc]⟩
    have neg : R.A (R.word l) (R.d j) ∉ R.P := by
      intro hp
      have H := step R (R.word l) j
      rw [ite_eq_left hp] at H
      simp only [Roots.append,Roots.cons,Roots.nil,mul_one,List.length_append,List.length_singleton] at h
      omega
    obtain ⟨a,i,b,e,eq⟩ := crossing R l j neg
    exact ⟨a,i,b,j,[],by simp [e],by simpa using eq⟩

lemma reduced (g : G) : ∃ l, R.word l = g ∧ l.length = n R g := by
  have hex : ∃ k : ℕ, ∃ l, R.word l = g ∧ l.length = k := by
    obtain ⟨l,e⟩ := words R g
    exact ⟨_,l,e,rfl⟩
  obtain ⟨l,rfl,hk⟩ := Nat.find_spec hex
  refine ⟨l,rfl,le_antisymm (le_of_not_gt ?_) (bound R l)⟩
  intro h
  obtain ⟨a,i,b,j,c,e,eq⟩ := deletion R l h
  have m := Nat.find_min' hex (m := (a ++ b ++ c).length) ⟨_,eq.symm,rfl⟩
  rw [← hk,e] at m
  simp at m

lemma zero (g : G) (h : n R g = 0) : g = 1 := by
  obtain ⟨l,rfl,e⟩ := reduced R g
  rw [List.eq_nil_of_length_eq_zero (e.trans h),R.nil]

lemma inv (g : G) : n R g⁻¹ = n R g := by
  have one (w : G) : n R w⁻¹ ≤ n R w := by
    obtain ⟨l,rfl,e⟩ := reduced R w
    simpa [e] using bound R l.reverse
  exact le_antisymm (one g) (by simpa using one g⁻¹)


def pair (s t : I) (l : List I) := ∀ i ∈ l, i = s ∨ i = t
def D (s t : I) (g : G) := ∃ l, pair s t l ∧ R.word l = g

lemma shortest (s t : I) (g) (hg : D R s t g) :
    ∃ l, pair s t l ∧ R.word l = g ∧ l.length = n R g := by
  obtain ⟨l,p,rfl⟩ := hg
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    by_cases h : n R (R.word l) < l.length
    · obtain ⟨a,i,b,j,c,e,eq⟩ := deletion R l h
      rw [eq]
      apply ih (a ++ b ++ c)
      · change (a ++ b ++ c).length < l.length
        simp [e]
      intro x hx
      exact p x (by simp [e]; simp at hx; tauto)
    exact ⟨l,p,rfl,le_antisymm (le_of_not_gt h) (bound R l)⟩

lemma left (i : I) (w : G) :
    if R.A w⁻¹ (R.d i) ∈ R.P then n R (R.s i * w) = n R w + 1
    else n R w = n R (R.s i * w) + 1 := by
  have H := step R w⁻¹ i
  rw [← inv R (w⁻¹ * R.s i),mul_inv_rev,R.invS,inv_inv,inv] at H
  exact H

lemma tailRed (i : I) (l : List I) (h : (i::l).length = n R (R.word (i::l))) :
    l.length = n R (R.word l) ∧ R.A (R.word l)⁻¹ (R.d i) ∈ R.P := by
  rw [List.length_cons,R.cons] at h
  have H := left R i (R.word l)
  have B := bound R l
  split at H
  next hp => exact ⟨by omega,hp⟩
  next => omega

lemma support (s t i : I) (hi : i = s ∨ i = t) (l) (p : pair s t l) :
    ∃ f : I → ℝ, (∀ j, j ≠ s → j ≠ t → f j = 0) ∧
      ∑ j, f j • R.d j = R.A (R.word l) (R.d i) := by
  induction l with
  | nil =>
    refine ⟨bump i 1, ?_, by simp [bump,ite_smul]⟩
    intro j a b
    simp [bump,show i ≠ j by grind]
  | cons k l ih =>
    obtain ⟨f,hf,ef⟩ := ih (fun j h => p j (by simp [h]))
    have hk := p k (by simp)
    refine ⟨fun j => f j + bump k (-(2 * ⟪R.d k,R.A (R.word l) (R.d i)⟫)) j,?_,?_⟩
    · intro j a b
      simp [hf j a b,bump,show k ≠ j by grind]
    rw [shift,ef,R.cons,R.act,Roots.s,R.formula _ (R.mem k),neg_smul,sub_eq_add_neg]

lemma additive (s t : I) (w) (hw : ∀ i, i = s ∨ i = t → n R w < n R (R.s i * w))
    (u) (hu : D R s t u) : n R (u*w) = n R u + n R w := by
  obtain ⟨l,p,rfl,red⟩ := shortest R s t u hu
  clear hu
  induction l with
  | nil => simp [n]
  | cons i l ih =>
    have pl : pair s t l := fun j h => p j (by simp [h])
    obtain ⟨r,hp⟩ := tailRed R i l red
    have H := ih pl r
    obtain ⟨f,hf,ef⟩ := support R s t i (p i (by simp)) l.reverse
      (fun j h => pl j (by simpa using h))
    rw [R.rev] at ef
    obtain ⟨a,ha,ea⟩ := R.cone _ hp
    have pos : R.A (R.word l * w)⁻¹ (R.d i) ∈ R.P := by
      rw [mul_inv_rev,R.act]
      apply (R.signs _ _ hp).resolve_right
      intro neg
      have N := R.pos _ neg
      rw [inner_neg_right,← ea,map_sum,inner_sum] at N
      apply (not_lt_of_ge (neg_nonpos.mpr _)) N
      apply Finset.sum_nonneg
      intro j _
      rw [map_smul,real_inner_smul_right]
      by_cases hj : j = s ∨ j = t
      · have grow := hw j hj
        have L := left R j w
        split at L
        next h => exact mul_nonneg (ha j) (R.pos _ h).le
        next => omega
      rw [unique R a f (ea.trans ef.symm) j,hf j (by grind) (by grind),zero_mul]
    have L := left R i (R.word l * w)
    rw [ite_eq_left pos] at L
    rw [← red,List.length_cons,R.cons,mul_assoc,L,H,← r]
    omega

def alt (s t : I) : ℕ → List I
  | 0 => []
  | k+1 => s :: alt t s k

omit [Fintype I] in
@[simp] lemma size (s t : I) (k) : (alt s t k).length = k := by
  induction k generalizing s t <;> simp [alt, *]

omit [Fintype I] in
lemma braidEq {H : Type} [Group H] (f : I → H) (sq : ∀ i, f i * f i = 1)
    (s t : I) (k) :
    (List.map f (alt s t k)).prod = (List.map f (alt t s k)).prod ↔ (f s * f t)^k = 1 := by
  have aux (a b : I) (m : ℕ) :
      (List.map f (alt a b m)).prod * (List.map f (alt b a m)).prod⁻¹ = (f a * f b)^m := by
    induction m generalizing a b with
    | zero => simp [alt]
    | succ m ih =>
      simp only [alt,List.map_cons,List.prod_cons,mul_inv_rev,
        inv_eq_of_mul_eq_one_right (sq b)]
      have slide (k : ℕ) : f a * (f b * f a)^k = (f a * f b)^k * f a := by
        induction k with
        | zero => simp
        | succ k h => rw [pow_succ,← mul_assoc,h,pow_succ]; simp [mul_assoc]
      rw [← mul_assoc, mul_assoc (f a), ih, slide, pow_succ, mul_assoc]
  rw [← aux,mul_inv_eq_one]

lemma alternating (s t : I) (l : List I) (p : pair s t l)
    (r : (s::l).length = n R (R.word (s::l))) : s::l = alt s t (l.length+1) := by
  induction l generalizing s t with
  | nil => rfl
  | cons i l ih =>
    have e : i = t := by
      rcases p i (by simp) with h|h
      · subst i
        simp [← mul_assoc] at r
        have := bound R l
        omega
      exact h
    subst i
    have q : pair t s l := fun j h => (p j (by simp [h])).symm
    exact congrArg (List.cons s) (ih t s q (tailRed R _ _ r).1)

lemma cap (s t : I) (m k : ℕ) (hm : 0 < m)
    (e : R.word (alt s t m) = R.word (alt t s m))
    (red : k = n R (R.word (alt s t k))) : k ≤ m := by
  induction k generalizing s t with
  | zero => omega
  | succ k ih =>
    have h := ih t s e.symm (by simpa using
      (tailRed R s (alt t s k) (by simpa [alt] using red)).1)
    by_cases hk : k = m
    · subst k
      rw [alt,R.cons,← e] at red
      cases m with
      | zero => omega
      | succ m =>
        rw [alt,R.cons,← mul_assoc,R.sq,one_mul] at red
        have B := bound R (alt t s m)
        rw [size] at B
        omega
    omega

lemma extend (s t i : I) (hi : i = s ∨ i = t) (u) (hu : D R s t u) :
    D R s t (R.s i * u) := by
  obtain ⟨l,p,rfl⟩ := hu
  refine ⟨i::l,?_,rfl⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl|h
  · exact hi
  exact p j h

lemma starts (s t : I) (u) (hu : D R s t u) (h : n R (R.s s * u) < n R u) :
    R.word (alt s t (n R u)) = u := by
  obtain ⟨l,p,e,r⟩ := shortest R s t _ (extend R s t s (.inl rfl) u hu)
  have L := left R s u
  have eq : n R u = l.length + 1 := by split at L <;> omega
  have H : R.word (s::l) = u := by rw [R.cons,e,← mul_assoc,R.sq,one_mul]
  rw [eq,← alternating R s t l p (by rw [H,List.length_cons,eq]),H]

def m (s t : I) := orderOf (R.s s * R.s t)

lemma common (s t : I) (g : G) (hs : n R (R.s s*g) < n R g)
    (ht : n R (R.s t*g) < n R g) :
    ∃ w, n R g = m R s t + n R w ∧
      R.word (alt s t (m R s t)) * w = g ∧ R.word (alt t s (m R s t)) * w = g := by
  let C := Finset.univ.filter fun w => ∃ u, D R s t u ∧ u * w = g
  obtain ⟨w,hw,hmin⟩ := C.exists_min_image (n R)
    ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,1,⟨[],by simp [pair],rfl⟩,one_mul _⟩⟩
  obtain ⟨_,u,hu,e⟩ := Finset.mem_filter.mp hw
  have grow (i) (hi : i = s ∨ i = t) : n R w < n R (R.s i * w) := by
    obtain ⟨l,p,rfl⟩ := hu
    have H := hmin (R.s i * w) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,R.word l * R.s i,⟨l ++ [i],by simp [pair] at *; grind,by simp⟩,
        by rw [mul_assoc,← mul_assoc (R.s i),R.sq,one_mul,e]⟩)
    have L := left R i w
    split at L <;> omega
  have A := additive R s t w grow u hu
  rw [e] at A
  have down (i) (hi : i = s ∨ i = t) (h : n R (R.s i*g) < n R g) :
      n R (R.s i*u) < n R u := by
    have B := additive R s t w grow _ (extend R s t i hi u hu)
    rw [mul_assoc,e] at B
    omega
  have a := starts R s t u hu (down s (.inl rfl) hs)
  have b := starts R t s u (by
    obtain ⟨l,p,el⟩ := hu
    exact ⟨l,fun j h => (p j h).symm,el⟩) (down t (.inr rfl) ht)
  have dvd : m R s t ∣ n R u := orderOf_dvd_iff_pow_eq_one.mpr
    ((braidEq R.s R.sq s t _).mp (a.trans b.symm))
  have lo := Nat.le_of_dvd (show 0 < n R u by have := down s (.inl rfl) hs; omega) dvd
  have hi := cap R s t (m R s t) (n R u) (orderOf_pos _)
    ((braidEq R.s R.sq s t _).mpr (pow_orderOf_eq_one _)) (by rw [a])
  rw [le_antisymm hi lo] at a b A
  exact ⟨w,A,by rw [a,e],by rw [b,e]⟩

/-- A finite sequence of braid moves, with arbitrary context. -/
inductive Moves (R : Roots G E I) : List I → List I → Prop
  | refl (l) : Moves R l l
  | cons (i) {a b} : Moves R a b → Moves R (i::a) (i::b)
  | braid (s t) (h : s ≠ t) (x) :
      Moves R (alt s t (m R s t) ++ x) (alt t s (m R s t) ++ x)
  | trans {a b c} : Moves R a b → Moves R b c → Moves R a c

/-- Braid connectivity, repeated locally for the presentation argument. -/
lemma matsumoto (a b : List I) (e : R.word a = R.word b)
    (ra : a.length = n R (R.word a)) (rb : b.length = n R (R.word b)) :
    Moves R a b := by
  induction a using WellFounded.induction (measure List.length).wf generalizing b with
  | h a ih =>
    have len : a.length = b.length := by rw [ra,rb,e]
    cases a with
    | nil =>
      rw [List.eq_nil_of_length_eq_zero len.symm]
      exact .refl _
    | cons s a =>
      cases b with
      | nil => simp at len
      | cons t b =>
        let g := R.word (s::a)
        have eq : R.word (t::b) = g := e.symm
        have ag : (s::a).length = n R g := ra
        have join (i : I) (x y : List I) (ex : R.word (i::x) = g)
            (ey : R.word (i::y) = g) (lx : (i::x).length = n R g)
            (ly : (i::y).length = n R g) : Moves R (i::x) (i::y) := by
          apply Moves.cons
          apply ih x (show x.length < (s::a).length by rw [ag,← lx]; simp)
          · exact mul_left_cancel (show R.s i * R.word x = R.s i * R.word y from ex.trans ey.symm)
          · exact (tailRed R i x (lx.trans (congrArg (n R) ex.symm))).1
          exact (tailRed R i y (ly.trans (congrArg (n R) ey.symm))).1
        rw [eq] at rb
        by_cases h : s = t
        · subst t
          exact join s a b rfl eq ag rb
        have down (i) (l : List I) (el : R.word (i::l) = g)
            (hl : (i::l).length = n R g) : n R (R.s i*g) < n R g := by
          have H : R.s i*g = R.word l := by rw [← el,R.cons,← mul_assoc,R.sq,one_mul]
          rw [H,← hl]
          exact Nat.lt_succ_of_le (bound R l)
        obtain ⟨w,L,A,B⟩ := common R s t g (down s a rfl ag) (down t b eq rb)
        obtain ⟨x,rfl,hx⟩ := reduced R w
        have middle := Moves.braid (R := R) s t h x
        have pos : 0 < m R s t := orderOf_pos _
        cases hm : m R s t with
        | zero => omega
        | succ k =>
          rw [hm] at A B L middle
          refine Moves.trans (join s a (alt t s k ++ x) rfl ?_ ag ?_)
            (Moves.trans middle (join t (alt s t k ++ x) b ?_ eq ?_ rb))
          · simpa [alt,mul_assoc] using A
          · simp; omega
          · simpa [alt,mul_assoc] using B
          · simp; omega
end Prerequisites
open Prerequisites


lemma suffixMoves {a b : List I} (h : Moves R a b) (l : List I) :
    Moves R (a ++ l) (b ++ l) := by
  induction h with
  | refl => exact .refl _
  | cons i _ ih => exact .cons i ih
  | braid s t h x =>
    rw [List.append_assoc,List.append_assoc]
    exact .braid s t h _
  | trans _ _ ih jh => exact .trans ih jh

lemma neighbours (l : List I) (h : n R (R.word l) < l.length) :
    ∃ a i b, Moves R l (a ++ i::i::b) := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l i ih =>
    by_cases p : n R (R.word l) < l.length
    · obtain ⟨a,j,b,e⟩ := ih p
      exact ⟨a,j,b ++ [i],by simpa using suffixMoves R e [i]⟩
    have r := le_antisymm (le_of_not_gt p) (bound R l)
    simp only [Roots.append,Roots.cons,Roots.nil,mul_one,List.length_append,
      List.length_singleton] at h
    have drop : n R (R.word l * R.s i) + 1 = l.length := by
      have H := step R (R.word l) i
      split at H <;> omega
    obtain ⟨a,e,len⟩ := reduced R (R.word l * R.s i)
    have eq : R.word (a ++ [i]) = R.word l := by simp [e,mul_assoc]
    have M := matsumoto R l (a ++ [i]) eq.symm r
      (by rw [eq,← r]; simpa [len] using drop)
    exact ⟨a,i,[],by simpa using suffixMoves R M [i]⟩

variable {H : Type} [Group H] (f : I → H)
def val (l : List I) := (l.map f).prod
omit [Fintype I] in
@[simp] lemma appendVal (a b) : val f (a ++ b) = val f a * val f b := by simp [val]

def relations := (∀ i, f i * f i = 1) ∧ ∀ i j, i ≠ j → (f i * f j)^m R i j = 1

lemma actual : relations R R.s := ⟨R.sq,fun _ _ _ => pow_orderOf_eq_one _⟩

lemma respects (hf : relations R f) {a b} (h : Moves R a b) : val f a = val f b := by
  induction h with
  | refl => rfl
  | cons i _ ih => exact congrArg (f i * ·) ih
  | braid s t h x =>
    have e : val f (alt s t (m R s t)) = val f (alt t s (m R s t)) :=
      (braidEq f hf.1 s t _).mpr (hf.2 s t h)
    rw [appendVal,appendVal,e]
  | trans _ _ ih jh => exact ih.trans jh

omit [Fintype I] in
lemma cancelPair (hf : ∀ i, f i * f i = 1) (a i b) :
    val f (a ++ i::i::b) = val f (a ++ b) := by
  simp [val,← mul_assoc,hf]

lemma sameLength {a b} (h : Moves R a b) : a.length = b.length := by
  induction h with
  | refl => rfl
  | cons i _ ih => simp [ih]
  | braid => simp
  | trans _ _ ih jh => exact ih.trans jh

lemma trivialWord (hf : relations R f) (l : List I) (h : R.word l = 1) : val f l = 1 := by
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    by_cases e : l = []
    · subst l; rfl
    have lt : n R (R.word l) < l.length := by
      rw [h,show n R 1 = 0 by simp [n]]
      exact List.length_pos_iff.mpr e
    obtain ⟨a,i,b,M⟩ := neighbours R l lt
    rw [respects R f hf M,cancelPair f hf.1]
    apply ih (a ++ b)
    · change (a ++ b).length < l.length
      simp [sameLength R M]
    change val R.s (a ++ b) = 1
    rw [← cancelPair R.s R.sq a i b,← respects R R.s (actual R) M]
    exact h

lemma factors (hf : relations R f) {a b} (e : R.word a = R.word b) : val f a = val f b := by
  have invVal : val f b.reverse = (val f b)⁻¹ := by
    clear e
    induction b with
    | nil => simp [val]
    | cons i l ih =>
      rw [List.reverse_cons,appendVal,ih]
      change (val f l)⁻¹ * (f i * 1) = (f i * val f l)⁻¹
      rw [mul_one,mul_inv_rev,inv_eq_of_mul_eq_one_right (hf.1 i)]
  have h := trivialWord R f hf (a ++ b.reverse) (by simp [e])
  rw [appendVal,invVal,mul_inv_eq_one] at h
  exact h

/-- grp.reflections.coxeter.proof — presentation in universal-property form. -/
theorem coxeter : relations R R.s ∧ (∀ g, ∃ l, R.word l = g) ∧
    (relations R f → ∃! F : G →* H, ∀ i, F (R.s i) = f i) := by
  refine ⟨actual R,words R,?_⟩
  intro hf
  choose L hL using words R
  let F : G →* H := {
    toFun := fun g => val f (L g)
    map_one' := trivialWord R f hf _ (hL 1)
    map_mul' := fun g h => by
      rw [← appendVal]
      exact factors R f hf (by simp [hL]) }
  refine ⟨F,?_,?_⟩
  · intro i
    have e := factors R f hf (a := L (R.s i)) (b := [i]) (by simp [hL])
    change val f (L (R.s i)) = f i
    simpa [val] using e
  intro K hK
  ext g
  change K g = val f (L g)
  conv => lhs; rw [← hL g]
  simp [Roots.word,val,map_list_prod,List.map_map,Function.comp_def,hK]
end Arche.Lessons.Reflections.Coxeter
