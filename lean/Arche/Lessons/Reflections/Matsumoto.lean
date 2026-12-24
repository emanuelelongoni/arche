import Mathlib
import Arche.Lessons.Reflections.SimpleRoots
import Arche.Lessons.Reflections.Length

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.Reflections.SimpleRoots
namespace Arche.Lessons.Reflections.Matsumoto
open Length (n step bound deletion reduced inv)
variable {G E I : Type} [Group G] [Fintype G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Fintype I] (R : Roots G E I)
open Classical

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

/-- grp.reflections.matsumoto.proof — braid connectivity of any two reduced words. -/
theorem matsumoto (a b : List I) (e : R.word a = R.word b)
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
end Arche.Lessons.Reflections.Matsumoto
