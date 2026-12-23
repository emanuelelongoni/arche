import Mathlib
namespace Arche.Lessons.TruthInStructures.DenseOrders

open scoped Classical
variable {A : Type*} {B : Type*} {R : A → A → Prop} {S : B → B → Prop}

structure Good (R : A → A → Prop) (S : B → B → Prop) (t : Set (A × B)) : Prop where
  fin : t.Finite
  eq : ∀ p ∈ t, ∀ q ∈ t, p.1 = q.1 ↔ p.2 = q.2
  rel : ∀ p ∈ t, ∀ q ∈ t, R p.1 q.1 ↔ S p.2 q.2

lemma empty : Good R S ∅ := ⟨Set.finite_empty,by simp,by simp⟩

def Across (R : A → A → Prop) (S : B → B → Prop) :=
  ∀ t, Good R S t → ∀ a, (∀ b, (a,b) ∉ t) →
    ∃ b, ∀ p ∈ t, p.2 ≠ b ∧ (R p.1 a ↔ S p.2 b) ∧ (R a p.1 ↔ S b p.2)

lemma add (r : ∀ a, ¬ R a a) (s : ∀ b, ¬ S b b)
    (ac : Across R S) (t) (h : Good R S t) (a : A) :
    ∃ u, Good R S u ∧ t ⊆ u ∧ ∃ b, (a,b) ∈ u := by
  by_cases m : ∃ b, (a,b) ∈ t
  · exact ⟨t,h,Set.Subset.rfl,m⟩
  push Not at m
  obtain ⟨b,hb⟩ := ac t h a m
  have ne (p : A × B) (hp : p ∈ t) : p.1 ≠ a := by
    rintro e
    exact m p.2 (by rw [← e]; exact hp)
  refine ⟨insert (a,b) t,⟨h.fin.insert _,?_,?_⟩,Set.subset_insert _ _,b,Set.mem_insert _ _⟩
  · rintro p (rfl|hp) q (rfl|hq)
    · simp
    · exact iff_of_false (ne q hq).symm (hb q hq).1.symm
    · exact iff_of_false (ne p hp) (hb p hp).1
    · exact h.eq p hp q hq
  · rintro p (rfl|hp) q (rfl|hq)
    · exact iff_of_false (r _) (s _)
    · exact (hb q hq).2.2
    · exact (hb p hp).2.1
    · exact h.rel p hp q hq

lemma swap {t} (h : Good R S t) : Good S R (Prod.swap '' t) := by
  refine ⟨h.fin.image _,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact (h.eq _ hp _ hq).symm
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact (h.rel _ hp _ hq).symm


lemma limitMap [Countable A] [Nonempty A] {t} (h : Good R S t)
    (r : ∀ a, ¬ R a a) (s : ∀ b, ¬ S b b) (ac : Across R S)
    (P : ℕ → B → Prop)
    (back : ∀ n u, Good R S u → ∃ v, Good R S v ∧ u ⊆ v ∧
      ∀ b, P n b → ∃ a, (a,b) ∈ v) :
    ∃ f : A → B, Function.Injective f ∧ (∀ x y, R x y ↔ S (f x) (f y)) ∧
      (∀ p ∈ t, f p.1 = p.2) ∧ ∀ n b, P n b → ∃ a, f a = b := by
  obtain ⟨e,he⟩ := exists_surjective_nat A
  let T := {u // Good R S u}
  have next (n : ℕ) (u : T) : ∃ v : T, u.val ⊆ v.val ∧
      (∃ b, (e n,b) ∈ v.val) ∧ ∀ b, P n b → ∃ a, (a,b) ∈ v.val := by
    obtain ⟨w,hw,i,b,m⟩ := add r s ac _ u.property (e n)
    obtain ⟨v,hv,j,l⟩ := back n w hw
    exact ⟨⟨v,hv⟩,i.trans j,⟨b,j m⟩,l⟩
  choose go spec using next
  let L : ℕ → T := Nat.rec ⟨t,h⟩ go
  have mono : Monotone (fun n => (L n).val) :=
    monotone_nat_of_le_succ fun n => (spec n (L n)).1
  have total (x) : ∃ b n, (x,b) ∈ (L n).val := by
    obtain ⟨n,rfl⟩ := he x
    obtain ⟨b,m⟩ := (spec n (L n)).2.1
    exact ⟨b,n+1,m⟩
  choose f k mem using total
  have agree (n) (p) (m : p ∈ (L n).val) : f p.1 = p.2 :=
    ((L (max (k p.1) n)).property.eq _ (mono (le_max_left _ n) (mem p.1))
      _ (mono (le_max_right (k p.1) _) m)).mp rfl
  refine ⟨f,?_,?_,agree 0,?_⟩
  · intro x y e'
    exact ((L (max (k x) (k y))).property.eq _ (mono (le_max_left _ _) (mem x))
      _ (mono (le_max_right _ _) (mem y))).mpr e'
  · intro x y
    exact (L (max (k x) (k y))).property.rel _ (mono (le_max_left _ _) (mem x))
      _ (mono (le_max_right _ _) (mem y))
  · intro n b m
    obtain ⟨a,l⟩ := (spec n (L n)).2.2 b m
    exact ⟨a,agree (n+1) (a,b) l⟩

lemma alternate [Countable A] [Nonempty A] [Countable B] [Nonempty B]
    {t} (h : Good R S t) (r : ∀ a, ¬ R a a) (s : ∀ b, ¬ S b b)
    (ac : Across R S) (bc : Across S R) :
    ∃ f : A ≃ B, (∀ x y, R x y ↔ S (f x) (f y)) ∧ ∀ p ∈ t, f p.1 = p.2 := by
  obtain ⟨e,he⟩ := exists_surjective_nat B
  have back (n : ℕ) (u) (hu : Good R S u) :
      ∃ v, Good R S v ∧ u ⊆ v ∧ ∀ b, b = e n → ∃ a, (a,b) ∈ v := by
    obtain ⟨w,hw,l,a,m⟩ := add s r bc _ (swap hu) (e n)
    refine ⟨_,swap hw,fun p hp => ⟨p.swap,l ⟨p,hp,rfl⟩,rfl⟩,?_⟩
    rintro _ rfl
    exact ⟨a,_,m,rfl⟩
  obtain ⟨f,i,j,k,l⟩ := limitMap h r s ac (fun n b => b = e n) back
  have sur : Function.Surjective f := by
    intro b
    obtain ⟨n,rfl⟩ := he b
    exact l n _ rfl
  exact ⟨Equiv.ofBijective f ⟨i,sur⟩,j,k⟩

variable [LinearOrder A] [LinearOrder B]
  [DenselyOrdered B] [NoMinOrder B] [NoMaxOrder B] [Nonempty B]

lemma cut : Across (A := A) (· < ·) (fun x y : B => x < y) := by
  intro t h a fresh
  let l := {p ∈ t | p.1 < a}
  let u := {p ∈ t | a < p.1}
  have fl : (Prod.snd '' l).Finite := (h.fin.sep _).image _
  have fu : (Prod.snd '' u).Finite := (h.fin.sep _).image _
  have sep : ∀ x ∈ fl.toFinset, ∀ y ∈ fu.toFinset, x < y := by
    simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨p,⟨m,r⟩,rfl⟩ _ ⟨q,⟨n,s⟩,rfl⟩
    exact (h.rel _ m _ n).mp (r.trans s)
  obtain ⟨b,left,right⟩ := Order.exists_between_finsets _ _ sep
  refine ⟨b,fun p m => ?_⟩
  rcases lt_trichotomy p.1 a with r|r|r
  · have z := left p.2 (fl.mem_toFinset.mpr ⟨p,⟨m,r⟩,rfl⟩)
    exact ⟨z.ne,iff_of_true r z,iff_of_false r.not_gt z.not_gt⟩
  · exact (fresh p.2 (by rw [← r]; exact m)).elim
  · have z := right p.2 (fu.mem_toFinset.mpr ⟨p,⟨m,r⟩,rfl⟩)
    exact ⟨z.ne',iff_of_false r.not_gt z.not_gt,iff_of_true r z⟩

variable [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Nonempty A]
    [Countable A] [Countable B]

/-- logic.models.dense-orders.proof-back-and-forth -/
theorem backAndForth : Nonempty (A ≃o B) := by
  obtain ⟨f,h,_⟩ := alternate (A := A) (B := B) empty lt_irrefl lt_irrefl cut cut
  exact ⟨⟨f,fun {x y} => by rw [← not_lt,← not_lt,← h]⟩⟩

-- A word of length n locates a midpoint at stage n+1.
noncomputable section
structure Gap (A : Type*) [LinearOrder A] where
  s : Set A
  ne : s.Nonempty
  lo : ∀ x ∈ s, ∃ y ∈ s, y < x
  hi : ∀ x ∈ s, ∃ y ∈ s, x < y
  mid : ∀ x ∈ s, ∀ y ∈ s, x < y → ∃ z ∈ s, x < z ∧ z < y

def whole : Gap A where
  s := Set.univ
  ne := Set.univ_nonempty
  lo := fun x _ => by simpa using exists_lt x
  hi := fun x _ => by simpa using exists_gt x
  mid := fun x _ y _ h => by simpa using exists_between h

variable (e : ℕ ≃ A) (g : Gap A)
section
omit [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Nonempty A] [Countable A]
lemma found : ∃ n, e n ∈ g.s := by
  obtain ⟨x,h⟩ := g.ne
  exact ⟨e.symm x,by simpa⟩

def pivot := e (Nat.find (found e g))
lemma inside : pivot e g ∈ g.s := Nat.find_spec (found e g)

def left : Gap A where
  s := {x ∈ g.s | x < pivot e g}
  ne := by
    obtain ⟨y,h,l⟩ := g.lo _ (inside e g)
    exact ⟨y,h,l⟩
  lo := by
    intro x h
    obtain ⟨y,m,l⟩ := g.lo x h.1
    exact ⟨y,⟨m,l.trans h.2⟩,l⟩
  hi := by
    intro x h
    obtain ⟨y,m,l,r⟩ := g.mid x h.1 _ (inside e g) h.2
    exact ⟨y,⟨m,r⟩,l⟩
  mid := by
    intro x h y k l
    obtain ⟨z,m,p,q⟩ := g.mid x h.1 y k.1 l
    exact ⟨z,⟨m,q.trans k.2⟩,p,q⟩

def right : Gap A where
  s := {x ∈ g.s | pivot e g < x}
  ne := by
    obtain ⟨y,h,l⟩ := g.hi _ (inside e g)
    exact ⟨y,h,l⟩
  lo := by
    intro x h
    obtain ⟨y,m,l,r⟩ := g.mid _ (inside e g) x h.1 h.2
    exact ⟨y,⟨m,l⟩,r⟩
  hi := by
    intro x h
    obtain ⟨y,m,l⟩ := g.hi x h.1
    exact ⟨y,⟨m,h.2.trans l⟩,l⟩
  mid := by
    intro x h y k l
    obtain ⟨z,m,p,q⟩ := g.mid x h.1 y k.1 l
    exact ⟨z,⟨m,h.2.trans p⟩,p,q⟩

def label (g : Gap A) : List Bool → A
  | [] => pivot e g
  | false :: t => label (left e g) t
  | true :: t => label (right e g) t

lemma within (w) : label e g w ∈ g.s := by
  induction w generalizing g with
  | nil => exact inside e g
  | cons b w ih =>
    cases b
    · exact (ih (left e g)).1
    · exact (ih (right e g)).1

def dy : List Bool → ℚ
  | [] => 1/2
  | false :: t => dy t / 2
  | true :: t => (1 + dy t) / 2

lemma bounds (w) : 0 < dy w ∧ dy w < 1 := by
  induction w with
  | nil => norm_num [dy]
  | cons b t ih => cases b <;> rw [dy] <;> constructor <;> linarith

lemma ordered (w v) : label e g w < label e g v ↔ dy w < dy v := by
  have l (t) : label e (left e g) t < pivot e g := (within e (left e g) t).2
  have r (t) : pivot e g < label e (right e g) t := (within e (right e g) t).2
  induction w generalizing g v with
  | nil =>
    cases v with
    | nil => simp
    | cons b t =>
      cases b <;> simp only [label,dy]
      · exact iff_of_false (l t).not_gt (by linarith [bounds t])
      · exact iff_of_true (r t) (by linarith [bounds t])
  | cons a t ih =>
    cases v with
    | nil =>
      cases a <;> simp only [label,dy]
      · exact iff_of_true (l t) (by linarith [bounds t])
      · exact iff_of_false (r t).not_gt (by linarith [bounds t])
    | cons b u =>
      cases a <;> cases b <;> simp only [label,dy]
      · refine Iff.trans (ih (left e g) u (fun t => (within e (left e (left e g)) t).2) (fun t => (within e (right e (left e g)) t).2)) ?_
        constructor <;> intro <;> linarith
      · exact iff_of_true ((l t).trans (r u)) (by linarith [bounds t,bounds u])
      · exact iff_of_false ((l u).trans (r t)).not_gt (by linarith [bounds t,bounds u])
      · refine Iff.trans (ih (right e g) u (fun t => (within e (left e (right e g)) t).2) (fun t => (within e (right e (right e g)) t).2)) ?_
        constructor <;> intro <;> linarith

lemma used (m n : ℕ) (h : e m ∈ g.s) (budget : m < Nat.find (found e g) + n) :
    ∃ w, w.length < n ∧ label e g w = e m := by
  have first := Nat.find_min' (found e g) h
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    have grow (u : Gap A) (sub : ∀ x ∈ u.s, x ∈ g.s ∧ x ≠ pivot e g) :
        Nat.find (found e g) < Nat.find (found e u) := by
      obtain ⟨memb,ne⟩ := sub _ (inside e u)
      exact lt_of_le_of_ne (Nat.find_min' (found e g) memb)
        (fun eq => ne (congrArg e eq.symm))
    rcases lt_trichotomy (e m) (pivot e g) with l|l|l
    · have z := grow (left e g) fun _ p => ⟨p.1,p.2.ne⟩
      have k : e m ∈ (left e g).s := ⟨h,l⟩
      obtain ⟨w,d,q⟩ := ih _ k (by omega) (Nat.find_min' _ k)
      exact ⟨false :: w,Nat.succ_lt_succ d,q⟩
    · exact ⟨[],Nat.zero_lt_succ _,l.symm⟩
    · have z := grow (right e g) fun _ p => ⟨p.1,p.2.ne'⟩
      have k : e m ∈ (right e g).s := ⟨h,l⟩
      obtain ⟨w,d,q⟩ := ih _ k (by omega) (Nat.find_min' _ k)
      exact ⟨true :: w,Nat.succ_lt_succ d,q⟩

def D := {x : ℚ | 0 < x ∧ x < 1 ∧ ∃ n k : ℕ, x * 2^n = k}

-- The reduced numerator is odd, so each path gives a new midpoint.
lemma stage (w : List Bool) :
    ∃ k : ℕ, Odd k ∧ dy w * 2^(w.length+1) = k := by
  induction w with
  | nil => exact ⟨1,by decide,by norm_num [dy]⟩
  | cons b t ih =>
    obtain ⟨k,hk,h⟩ := ih
    cases b
    · exact ⟨k,hk,by rw [dy,List.length_cons,pow_succ _ (t.length+1)]; linarith⟩
    · refine ⟨2^(t.length+1)+k,?_,?_⟩
      · exact (Even.pow_of_ne_zero (by decide : Even (2 : ℕ)) (by omega)).add_odd hk
      · rw [dy,List.length_cons,pow_succ _ (t.length+1)]
        push_cast
        linarith

lemma fraction (w) : dy w ∈ D := by
  refine ⟨(bounds w).1,(bounds w).2,?_⟩
  obtain ⟨k,_,h⟩ := stage w
  exact ⟨_,k,h⟩

lemma allFractions (x : ℚ) (hx : x ∈ D) : ∃ w, dy w = x := by
  obtain ⟨l,r,n,k,h⟩ := hx
  induction n generalizing x k with
  | zero =>
    rw [pow_zero,mul_one] at h
    rw [h] at l r
    norm_cast at l r
    omega
  | succ n ih =>
    rw [pow_succ] at h
    rcases lt_trichotomy x (1/2) with m|m|m
    · obtain ⟨w,e⟩ := ih (2*x) (by linarith) (by linarith) k (by linarith)
      exact ⟨false :: w,by rw [dy,e]; ring⟩
    · exact ⟨[],m.symm⟩
    · have a : (2:ℕ)^n ≤ k := by
        have z : (2:ℚ)^n ≤ k := by nlinarith [show 0 < (2:ℚ)^n by positivity]
        exact_mod_cast z
      obtain ⟨w,e⟩ := ih (2*x-1) (by linarith) (by linarith) (k-2^n)
        (by rw [Nat.cast_sub a]; push_cast; linarith)
      exact ⟨true :: w,by rw [dy,e]; ring⟩

end
lemma toDyadic : Nonempty (A ≃o ↥D) := by
  obtain ⟨enum⟩ : Nonempty (ℕ ≃ A) := nonempty_equiv_of_countable
  have covers (x : A) : ∃ w, label enum whole w = x := by
    obtain ⟨m,rfl⟩ := enum.surjective x
    obtain ⟨w,_,q⟩ := used enum whole m (m+1) (Set.mem_univ _) (by omega)
    exact ⟨w,q⟩
  choose path spec using covers
  let f : A → ↥D := fun x => ⟨dy (path x),fraction _⟩
  have cmp (x y) : f x < f y ↔ x < y := by
    change dy (path x) < dy (path y) ↔ _
    rw [← ordered enum (whole (A := A)),spec,spec]
  have strict : StrictMono f := fun _ _ h => (cmp _ _).mpr h
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨w,q⟩ := allFractions x.val x.property
    let a := label enum whole w
    refine ⟨a,Subtype.ext ?_⟩
    change dy (path a) = x.val
    rw [← q]
    apply le_antisymm
    · rw [← not_lt,← ordered enum (whole (A := A)),spec]
      exact lt_irrefl a
    · rw [← not_lt,← ordered enum (whole (A := A)),spec]
      exact lt_irrefl a
  exact ⟨⟨Equiv.ofBijective f ⟨strict.injective,sur⟩,fun {_ _} => strict.le_iff_le⟩⟩

/-- logic.models.dense-orders.proof-by-halving -/
theorem halving : Nonempty (A ≃o B) := by
  obtain ⟨l⟩ := toDyadic (A := A)
  obtain ⟨r⟩ := toDyadic (A := B)
  exact ⟨l.trans r.symm⟩
end

end Arche.Lessons.TruthInStructures.DenseOrders
