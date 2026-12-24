import Mathlib

namespace Arche.Lessons.Simplicial.SpernerChains
variable {A R : Type} [AddCommGroup R]

-- A sign bit records a negative orientation. Entries enumerate flags, with
-- the largest face first. The empty flag is the augmented simplex.
abbrev Cells (A : Type) := List (Bool × List A)
def one (l : List A) : Cells A := [(false,l)]
def flipC (c : Cells A) : Cells A := c.map fun p => (!p.1,p.2)
def bindC (c : Cells A) (g : List A → Cells A) : Cells A :=
  c.flatMap fun p => if p.1 then flipC (g p.2) else g p.2
def ev (c : Cells A) (f : List A → R) : R :=
  (c.map fun p => if p.1 then -f p.2 else f p.2).sum

@[simp] lemma ev_one (l : List A) (f : List A → R) : ev (one l) f = f l := by
  simp [ev, one]
@[simp] lemma ev_flip (c : Cells A) (f : List A → R) : ev (flipC c) f = -ev c f := by
  induction c with
  | nil => simp [ev, flipC]
  | cons p c ih =>
    unfold flipC ev at *
    cases p with | mk b l => cases b <;> simp [ih, add_comm, -List.map_map]
@[simp] lemma ev_bind (c : Cells A) (g : List A → Cells A) (f : List A → R) :
    ev (bindC c g) f = ev c (fun l => ev (g l) f) := by
  induction c with
  | nil => simp [bindC,ev]
  | cons p c ih =>
    have app (x y : Cells A) : ev (x ++ y) f = ev x f + ev y f := by simp [ev]
    rw [bindC, List.flatMap_cons, app, ← bindC, ih]
    cases p with | mk b l => cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, ev_flip] <;> rfl
lemma ev_sub (c : Cells A) (f g : List A → R) :
    ev c (fun l => f l - g l) = ev c f - ev c g := by
  induction c with
  | nil => simp [ev]
  | cons p c ih =>
    unfold ev at *
    simp only [List.map_cons,List.sum_cons,ih]
    split <;> simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_left_comm, add_comm]

def faces : List A → Cells A
  | [] => []
  | a :: l => (false,l) :: flipC (bindC (faces l) (fun u => one (a :: u)))
def D (l : List A) (f : List A → R) := ev (faces l) f
@[simp] lemma D_nil (f : List A → R) : D [] f = 0 := rfl
lemma cone (a : A) (l : List A) (f : List A → R) :
    D (a::l) f = f l - D l (fun u => f (a::u)) := by
  rw [D, faces, show ∀ c : Cells A, ev ((false,l)::c) f = f l + ev c f from fun _ => rfl,
    ev_flip, ev_bind, sub_eq_add_neg]
  simp [D]

-- The two orders of filling a missing rank cancel.
lemma twice (l : List A) (f : List A → R) : D l (fun u => D u f) = 0 := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [cone]
    simp only [cone a]
    unfold D at *
    rw [ev_sub, ih, sub_zero, sub_self]

def sd (b : List A → A) : ℕ → List A → Cells A
  | 0, l => one l
  | n+1, l => bindC (faces l) fun u =>
      bindC (sd b n u) fun v => one (b l :: v)

lemma bind_mem {c : Cells A} {g : List A → Cells A} {p : Bool × List A}
    (h : p ∈ bindC c g) : ∃ q ∈ c, ∃ t ∈ g q.2, p.2 = t.2 := by
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp h
  refine ⟨q,hq,?_⟩
  split at hp
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact ⟨t,ht,rfl⟩
  exact ⟨p,hp,rfl⟩

lemma facet {l : List A} {p : Bool × List A} (h : p ∈ faces l) :
    p.2.Sublist l ∧ p.2.length + 1 = l.length := by
  induction l generalizing p with
  | nil => simp [faces] at h
  | cons a l ih =>
    rw [faces,List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.sublist_cons_self _ _,rfl⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨t,ht,v,hv,e⟩ := bind_mem hq
    simp [one] at hv
    subst v
    obtain ⟨hs,he⟩ := ih ht
    change q.2.Sublist _ ∧ q.2.length + 1 = _
    rw [e]
    exact ⟨hs.cons_cons _,congrArg Nat.succ he⟩

lemma localize (c : Cells A) {f g : List A → R}
    (h : ∀ p ∈ c, f p.2 = g p.2) : ev c f = ev c g := by
  unfold ev
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [h p hp]

lemma commute (b : List A → A) (n : ℕ) (l : List A) (hl : l.length = n)
    (f : List A → R) :
    ev (sd b n l) (fun u => D u f) = D l (fun u => ev (sd b (n-1) u) f) := by
  induction n generalizing l f with
  | zero => simp [List.eq_nil_of_length_eq_zero hl,sd]
  | succ n ih =>
    simp only [sd,ev_bind,ev_one,cone,Nat.add_sub_cancel]
    have aux (p) (hp : p ∈ faces l) :=
      ih p.2 (by have := (facet hp).2; omega) (fun u => f (b l :: u))
    have z := twice l (fun u => ev (sd b (n-1) u) (fun v => f (b l :: v)))
    unfold D at *
    simp only [ev_sub]
    rw [localize (faces l) (f := fun u => ev (sd b n u) (fun v => ev (faces v) (fun w => f (b l :: w))))
      (g := fun u => ev (faces u) (fun v => ev (sd b (n-1) v) (fun w => f (b l :: w)))) aux, z, sub_zero]

def rooms (b : List A → A) : ℕ → List A → Cells A
  | 0, l => one l
  | r+1, l => bindC (rooms b r l) fun u => sd b u.length u

lemma sd_len (b : List A → A) (n : ℕ) {l : List A} (hl : l.length = n)
    {p} (hp : p ∈ sd b n l) : p.2.length = n := by
  induction n generalizing l p with
  | zero => simp [sd,one] at hp; subst p; exact hl
  | succ n ih =>
    rw [sd] at hp
    obtain ⟨q,hq,t,ht,e⟩ := bind_mem hp
    obtain ⟨v,hv,w,hw,d⟩ := bind_mem ht
    simp [one] at hw
    subst w
    have := (facet hq).2
    rw [e,d]
    exact congrArg Nat.succ (ih (by omega) hv)

lemma length_room {b : List A → A} {r : ℕ} {l : List A} {p}
    (hp : p ∈ rooms b r l) : p.2.length = l.length := by
  induction r generalizing p with
  | zero => simp [rooms,one] at hp; subst p; rfl
  | succ r ih =>
    rw [rooms] at hp
    obtain ⟨q,hq,t,ht,e⟩ := bind_mem hp
    rw [e,sd_len b _ rfl ht,ih hq]

lemma incidence (b : List A → A) (r : ℕ) (l : List A) (f : List A → R) :
    ev (rooms b r l) (fun u => D u f) = D l (fun u => ev (rooms b r u) f) := by
  induction r generalizing f with
  | zero => simp [rooms]
  | succ r ih =>
    simp only [rooms,ev_bind]
    let g := fun u : List A => ev (sd b u.length u) f
    rw [← ih g]
    apply localize
    intro p _
    rw [commute b _ _ rfl]
    apply localize
    intro q hq
    unfold g
    rw [show p.2.length - 1 = q.2.length by have := (facet hq).2; omega]

variable {I : Type}
def Legal (b : List A → A) (r : ℕ) (v : I → A) (lab : A → I) (s : List I) :=
  ∀ t : List I, t.Sublist s → ∀ p ∈ rooms b r (t.map v), p.2.map lab ⊆ t

lemma D_map (l : List A) (v : A → I) (f : List I → R) :
    D (l.map v) f = D l (fun u => f (u.map v)) := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,cone,ih]

lemma D_zero (l : List A) (f : List A → R)
    (h : ∀ p ∈ faces l, f p.2 = 0) : D l f = 0 := by
  rw [D,localize _ (g := fun _ => 0) h]
  simp [ev]

abbrev Bit2 := ZMod 2
lemma neg2 (x : Bit2) : -x = x := by revert x; decide

lemma pick (a : I) (s : List I) (f : List I → R) (hf : ∀ l, a ∈ l → f l = 0) :
    D (a::s) f = f s := by
  rw [cone,D_zero s (fun u => f (a::u)) (fun _ _ => hf _ List.mem_cons_self),sub_zero]

lemma fsub [DecidableEq I] {s t : List I} (h : s ⊆ t) : s.toFinset ⊆ t.toFinset :=
  fun _ hx => List.mem_toFinset.mpr (h (List.mem_toFinset.mp hx))

lemma empty_room (b : List A → A) (r : ℕ) : rooms b r [] = one [] := by
  induction r with
  | zero => rfl
  | succ r ih => rw [rooms,ih]; rfl

open Classical in
noncomputable def full (s : List I) (c : Cells A) (label : A → I) :=
  c.filter fun p => decide ((p.2.map label).Perm s)

open Classical
noncomputable section

-- Read the oriented top coefficient by taking the boundary coordinate
-- opposite the first vertex. Outside the face the coordinate vanishes.
def coeff : List I → List I → ℤ
  | [], l => if l = [] then 1 else 0
  | a::s, l => if l ⊆ a::s then D l (coeff s) else 0

lemma outside {l s : List I} (h : ¬ l ⊆ s) : coeff s l = 0 := by
  cases s with
  | nil => simp [coeff,show l ≠ [] from fun e => h (by simp [e])]
  | cons => simp [coeff,h]

lemma missing {l s : List I} (h : l ⊆ s) : D l (coeff s) = 0 := by
  cases s with
  | nil =>
    cases l with
    | nil => rfl
    | cons a t => exact False.elim (List.not_mem_nil (h List.mem_cons_self))
  | cons a t =>
    refine Eq.trans ?_ (twice l (coeff t))
    apply localize
    intro p hp
    simp [coeff,List.Subset.trans (facet hp).1.subset h]

lemma extract (x y : List I) (a : I) (f : List I → ℤ)
    (hf : ∀ t, a ∈ t → f t = 0) :
    |D (x ++ a::y) f| = |f (x ++ y)| := by
  induction x generalizing f with
  | nil => simp [pick a y f hf]
  | cons b x ih =>
    rw [List.cons_append,cone,hf _ (by simp),zero_sub,abs_neg]
    exact ih _ (fun t ht => hf _ (List.mem_cons_of_mem _ ht))

lemma orientation (s l : List I) (hs : s.Nodup) :
    |coeff s l| = if l.Perm s then 1 else 0 := by
  induction s generalizing l with
  | nil => simp [coeff]; split <;> norm_num
  | cons a s ih =>
    by_cases sub : l ⊆ a::s
    · rw [coeff,ite_eq_left sub]
      by_cases ha : a ∈ l
      · obtain ⟨x,y,rfl⟩ := List.append_of_mem ha
        rw [extract x y a _ (fun t ht => outside fun h => (List.nodup_cons.mp hs).1 (h ht)),
          ih _ (List.nodup_cons.mp hs).2]
        have e : (x ++ a::y).Perm (a::(x ++ y)) := List.perm_middle
        simp only [show (x ++ a::y).Perm (a::s) ↔ (x ++ y).Perm s from
          ⟨fun h => (e.symm.trans h).cons_inv,fun h => e.trans (h.cons _)⟩]
      have h : l ⊆ s := fun x hx => (List.mem_cons.mp (sub hx)).resolve_left
        (fun e => ha (e ▸ hx))
      have ne : ¬ l.Perm (a::s) := fun e => ha (e.symm.subset List.mem_cons_self)
      simp [missing h,ne]
    have ne : ¬ l.Perm (a::s) := fun e => sub e.subset
    simp [outside sub,ne]

lemma identityCoeff (b : List A → A) (r : ℕ) (v : I → A) (lab : A → I)
    (s : List I) (hs : s.Nodup) (h : Legal b r v lab s) :
    ev (rooms b r (s.map v)) (fun l => coeff s (l.map lab)) = 1 := by
  induction s with
  | nil => simp [empty_room,coeff]
  | cons a s ih =>
    let f := fun l : List A => coeff s (l.map lab)
    have e : ev (rooms b r ((a::s).map v)) (fun l => D l f) =
        ev (rooms b r ((a::s).map v)) (fun l => coeff (a::s) (l.map lab)) := by
      apply localize
      intro p hp
      unfold f
      rw [← D_map,coeff,ite_eq_left (h _ (.refl _) _ hp)]
    rw [← e,incidence,D_map,cone]
    have z : D s (fun u => ev (rooms b r ((a::u).map v)) f) = 0 := by
      apply D_zero
      intro p hp
      have sub := (facet hp).1
      have ne : ¬ s ⊆ p.2 := fun inc => by
        have he := Finset.card_le_card (fsub inc)
        rw [List.toFinset_card_of_nodup (List.nodup_cons.mp hs).2,
          List.toFinset_card_of_nodup ((List.nodup_cons.mp hs).2.sublist sub)] at he
        have := (facet hp).2
        omega
      rw [localize _ (g := fun _ => 0) (by
        intro q hq
        have bad : ¬ (q.2.map lab).Perm s := by
          intro eq
          apply ne
          intro x hx
          have := h _ (sub.cons_cons a) q hq (eq.symm.subset hx)
          exact (List.mem_cons.mp this).resolve_left (by
            rintro rfl; exact (List.nodup_cons.mp hs).1 hx)
        exact abs_eq_zero.mp (by rw [orientation s _ (List.nodup_cons.mp hs).2,ite_eq_right bad]))]
      simp [ev]
    rw [z,sub_zero]
    exact ih (List.nodup_cons.mp hs).2 (fun t ht => h t (ht.cons a))

/-- top.simplicial.sperner.proof-by-chains, with integer degree and unsigned count. -/
theorem signedSperner (b : List A → A) (r : ℕ) (v : I → A) (lab : A → I)
    (s : List I) (hs : s.Nodup) (h : Legal b r v lab s) :
    ev (rooms b r (s.map v)) (fun l => coeff s (l.map lab)) = 1 ∧
    Odd (full s (rooms b r (s.map v)) lab).length ∧
    ∃ p ∈ rooms b r (s.map v), (p.2.map lab).Perm s := by
  have e := identityCoeff b r v lab s hs h
  have count (c : Cells A) : ((full s c lab).length : Bit2) =
      (ev c (fun l => coeff s (l.map lab)) : ℤ) := by
    induction c with
    | nil => simp [full,ev]
    | cons p c ih =>
      have cast (x : ℤ) : (↑|x| : Bit2) = ↑x := by
        rcases le_total 0 x with hx|hx
        · rw [abs_of_nonneg hx]
        rw [abs_of_nonpos hx,Int.cast_neg,neg2]
      have d := cast (coeff s (p.2.map lab))
      rw [orientation _ _ hs] at d
      unfold full ev at *
      cases p with
      | mk t u =>
        cases t <;> by_cases hp : (u.map lab).Perm s <;>
          simp [hp,ih,← d,add_comm] at d ⊢
  have eq := count (rooms b r (s.map v))
  rw [e,Int.cast_one] at eq
  have odd := Nat.odd_iff.mpr (show (full s (rooms b r (s.map v)) lab).length % 2 = 1 by
    rw [← ZMod.val_natCast,eq]; rfl)
  refine ⟨e,odd,?_⟩
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (show full s (rooms b r (s.map v)) lab ≠ [] by
    intro he; simp [he] at odd)
  simpa [full] using (show ∃ p, p ∈ full s (rooms b r (s.map v)) lab from ⟨p,hp⟩)


end
end Arche.Lessons.Simplicial.SpernerChains
