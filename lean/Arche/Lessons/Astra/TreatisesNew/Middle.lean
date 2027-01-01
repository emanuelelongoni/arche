import Mathlib

namespace Arche.Lessons.Astra.TreatisesNew.Middle

def act : List ℕ → ℕ × ℕ → ℕ × ℕ
  | [], v => v
  | a::l, v => let t := act l v; (a*t.1 + t.2,t.1)

def col (l : List ℕ) := act l (1,0)

lemma app (l r : List ℕ) (v) : act (l ++ r) v = act l (act r v) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [act,ih]

lemma dot (l : List ℕ) (v w : ℕ × ℕ) :
    (act l v).1*w.1 + (act l v).2*w.2 =
    v.1*(act l.reverse w).1 + v.2*(act l.reverse w).2 := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, app, ← ih]
    simp [act]; ring

lemma det (l : List ℕ) :
    ((col l).1:ℤ) * (act l (0,1)).2 - ((col l).2:ℤ) * (act l (0,1)).1 = ((-1:ℤ)^l.length : ℤ) := by
  unfold col
  induction l with
  | nil => norm_num [act]
  | cons a l ih =>
    simp only [act,List.length_cons,pow_succ]
    push_cast
    linear_combination -ih

def Good (l : List ℕ) := (∀ a ∈ l, 0 < a) ∧ (∀ r a, l = r ++ [a] → 2 ≤ a)

lemma tail {a l} (h : Good (a::l)) : Good l :=
  ⟨fun i hi => h.1 i (by simp [hi]),fun r b e => h.2 (a::r) b (by simp [e])⟩

lemma size {l} (h : Good l) : (col l).2 < (col l).1 ∧ (l ≠ [] → 0 < (col l).2) := by
  induction l with
  | nil => simp [col,act]
  | cons a l ih =>
    obtain ⟨lt,pos⟩ := ih (tail h)
    change (col l).1 < a*(col l).1 + (col l).2 ∧ (_ → 0 < (col l).1)
    refine ⟨?_,fun _ => by omega⟩
    by_cases e : l = []
    · subst l; have := h.2 [] a rfl; simp [col,act]; omega
    have := Nat.mul_le_mul_right (col l).1 (show 1 ≤ a from h.1 a (by simp))
    have := pos e
    omega

def quotients (p n : ℕ) : List ℕ :=
  if _h : n = 0 then [] else p/n :: quotients n (p%n)
termination_by n
decreasing_by exact Nat.mod_lt _ (by omega)

lemma readBack {l} (h : Good l) : quotients (col l).1 (col l).2 = l := by
  induction l with
  | nil => simp [col,act,quotients]
  | cons a l ih =>
    have t := (size (tail h)).1
    change quotients (a*(col l).1 + (col l).2) (col l).1 = _
    rw [quotients, dite_eq_right (by omega), mul_comm a, Nat.mul_add_div (by omega : 0 < (col l).1), Nat.div_eq_of_lt t,
      add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt t, ih (tail h)]

lemma expansion (p n : ℕ) (lt : n < p) (cop : Nat.Coprime p n) :
    Good (quotients p n) ∧ col (quotients p n) = (p,n) := by
  induction n, p using Nat.gcd.induction with
  | H0 p =>
    simp [Nat.Coprime] at cop
    subst p
    simp [quotients,Good,col,act]
  | H1 n p hn ih =>
    have rem := Nat.mod_lt p hn
    have c : Nat.Coprime n (p%n) := by
      unfold Nat.Coprime at *
      rwa [Nat.gcd_comm n, ← Nat.gcd_rec, Nat.gcd_comm]
    obtain ⟨g,e⟩ := ih rem c
    rw [quotients, dite_eq_right hn.ne']
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact Nat.div_pos lt.le hn
      · exact g.1 a ha
    · rintro (_|⟨b,r⟩) a he
      · simp at he
        rw [he.2] at e
        simp [col,act] at e
        rw [← e.1] at he lt
        simp at he
        omega
      · exact g.2 r a (List.cons.inj he).2
    · change (p/n*(col (quotients n (p%n))).1 + (col (quotients n (p%n))).2,
        (col (quotients n (p%n))).1) = _
      rw [e]
      simp [mul_comm, Nat.div_add_mod]

lemma reverseData (l : List ℕ) :
    col l.reverse = ((col l).1,(act l (0,1)).1) := by
  apply Prod.ext
  · simpa [col] using (dot l (1,0) (1,0)).symm
  · simpa [col] using (dot l (0,1) (1,0)).symm

lemma symmetry (p n : ℕ) (hp : Nat.Prime p) (h : 2*n < p) (hd : p ∣ n^2+1) :
    let l := quotients p n
    Good l ∧ col l = (p,n) ∧ Even l.length ∧ l.reverse = l := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hd
    exact hp.ne_one hd
  have co : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  intro l
  obtain ⟨hl,he⟩ : Good l ∧ col l = (p,n) := expansion _ _ (by omega) co
  have head : ∃ t, l = p/n :: t := by unfold l; rw [quotients, dite_eq_right hn]; exact ⟨_,rfl⟩
  have hg : Good l.reverse := by
    refine ⟨fun i hi => hl.1 i (by simpa using hi), ?_⟩
    intro r a e
    have e' := congrArg List.reverse e
    obtain ⟨t,ht⟩ := head
    simp [ht] at e'
    rw [← e'.1]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h.le
  let m := (act l (0,1)).1
  have rev : col l.reverse = (p,m) := by rw [reverseData, he]
  have small : m < p := by simpa [rev] using (size hg).1
  have d := det l
  rw [he] at d
  change (p:ℤ)*_ - (n:ℤ)*m = _ at d
  let : Fact p.Prime := ⟨hp⟩
  have d' := congrArg (Int.castRingHom (ZMod p)) d
  simp at d'
  have root : (n : ZMod p)^2 + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (n^2+1) p).mpr hd
    push_cast at this
    exact this
  have eq : (m:ZMod p) = n * (-1)^l.length := by
    rw [← d']
    linear_combination m * root
  have even : Even l.length := by
    by_contra heven
    rw [(Nat.not_even_iff_odd.mp heven).neg_one_pow, mul_neg_one] at eq
    have sum : p ∣ m+n := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [eq]; ring)
    have mn := Nat.le_of_dvd (show 0 < m+n by omega) sum
    have upper : 2*m ≤ p := by
      obtain ⟨t, ht⟩ := head
      -- The last quotient is at least two, hence the reversed fraction is at least two.
      obtain ⟨a,t,e⟩ := List.exists_cons_of_ne_nil (show l.reverse ≠ [] by simp [ht])
      have ha := hl.2 t.reverse a (by simpa using congrArg List.reverse e)
      rw [e] at rev
      change (a*(col t).1 + (col t).2,(col t).1) = (p,m) at rev
      obtain ⟨r,s⟩ := Prod.mk.inj rev
      rw [← r, ← s]
      exact le_trans (Nat.mul_le_mul_right _ ha) (Nat.le_add_right _ _)
    omega
  rw [even.neg_one_pow,mul_one] at eq
  have mn : m = n := by
    simpa [ZMod.val_natCast_of_lt small, ZMod.val_natCast_of_lt (show n < p by omega)] using congrArg ZMod.val eq
  rw [mn] at rev
  exact ⟨hl,he,even, (readBack hg).symm.trans (by rw [rev])⟩

def after : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, p, n => (p,n)
  | k+1, p, n => after k n (p%n)

lemma remainder (l r : List ℕ) (g : Good (l++r)) :
    after l.length (col (l++r)).1 (col (l++r)).2 = col r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have t : (col (l++r)).2 < (col (l++r)).1 := (size (tail g)).1
    change after (l.length+1) (a*(col (l++r)).1 + (col (l++r)).2) (col (l++r)).1 = _
    rw [after,mul_comm a,Nat.mul_add_mod,Nat.mod_eq_of_lt t]
    exact ih (tail g)

theorem middle (p n : ℕ) (hp : Nat.Prime p) (h : 2*n < p) (hd : p ∣ n^2+1) :
    let l := quotients p n
    let xy := after (l.length/2) p n
    Even l.length ∧ l.reverse = l ∧ xy.1^2 + xy.2^2 = p := by
  intro l xy
  obtain ⟨hl,he,ev,pal⟩ := symmetry p n hp h hd
  refine ⟨ev,pal,?_⟩
  let k := l.length/2
  let u := l.take k
  have len : u.length = k := List.length_take_of_le (by unfold k; omega)
  have cut : u ++ u.reverse = l := by
    have length : l.length - k = k := by obtain ⟨v,hv⟩ := ev; unfold k l; omega
    have e : u.reverse = l.drop k := by
      unfold u
      rw [List.reverse_take, show l.reverse = l from pal, length]
    rw [e]
    exact List.take_append_drop _ _
  have mid := remainder u u.reverse (by rw [cut]; exact hl)
  rw [cut,len,show col l = (p,n) from he] at mid
  change xy = col u.reverse at mid
  have prod : act u (col u.reverse) = (p,n) := by
    unfold col
    rw [← app,cut]
    exact he
  have z := dot u (col u.reverse) (1,0)
  rw [prod] at z
  rw [mid]
  simpa [col,pow_two] using z.symm

end Arche.Lessons.Astra.TreatisesNew.Middle
