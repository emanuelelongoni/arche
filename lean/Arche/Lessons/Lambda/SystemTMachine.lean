import Mathlib
import Arche.Lessons.Lambda.SystemTTerms

/-! The machine for Gödel's system T: terms are numbered, one complete parallel step and the
type of a term are primitive recursive, and so the search for the numeral that a term reaches is
a computable partial function. -/

namespace Arche.Lessons.Lambda.SystemTMachine
open SystemTTerms SystemTTerms.Ty SystemTTerms.T
open Primrec hiding succ ite cond

/-! ### Numbers for types and terms -/

def tyCode : Ty → ℕ
  | N => 0
  | arr A B => Nat.pair (tyCode A) (tyCode B) + 1

def tyDec : ℕ → Ty
  | 0 => N
  | k+1 =>
    have : k.unpair.1 < k+1 := Nat.lt_succ_of_le (Nat.unpair_left_le k)
    have : k.unpair.2 < k+1 := Nat.lt_succ_of_le (Nat.unpair_right_le k)
    arr (tyDec k.unpair.1) (tyDec k.unpair.2)

lemma tyLeft (A) : tyDec (tyCode A) = A := by
  induction A with
  | N => simp [tyCode,tyDec]
  | arr A B i j => rw [tyCode,tyDec]; simp [i,j]

lemma tyRight (n) : tyCode (tyDec n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n i =>
    cases n with
    | zero => simp [tyCode,tyDec]
    | succ k =>
      rw [tyDec,tyCode,i _ (Nat.lt_succ_of_le (Nat.unpair_left_le k)),
        i _ (Nat.lt_succ_of_le (Nat.unpair_right_le k)),Nat.pair_unpair]

def tyEquiv : Ty ≃ ℕ := ⟨tyCode,tyDec,tyLeft,tyRight⟩
instance : Primcodable Ty := Primcodable.ofEquiv ℕ tyEquiv

lemma tyCodeP : Primrec tyCode := Primrec.of_equiv (e := tyEquiv)
lemma tyDecP : Primrec tyDec := Primrec.of_equiv_symm (e := tyEquiv)

def code : T → ℕ
  | zero => 0
  | succ => 1
  | recu A => 4 * tyCode A + 2
  | v i => 4 * i + 3
  | lam A p => 4 * Nat.pair (tyCode A) (code p) + 4
  | ap p q => 4 * Nat.pair (code p) (code q) + 5

def dec : ℕ → T
  | 0 => zero
  | 1 => succ
  | k+2 =>
    have h : k/4 < k+2 := by omega
    have : (k/4).unpair.1 < k+2 := (Nat.unpair_left_le _).trans_lt h
    have : (k/4).unpair.2 < k+2 := (Nat.unpair_right_le _).trans_lt h
    if k%4 = 0 then recu (tyDec (k/4))
    else if k%4 = 1 then v (k/4)
    else if k%4 = 2 then lam (tyDec (k/4).unpair.1) (dec (k/4).unpair.2)
    else ap (dec (k/4).unpair.1) (dec (k/4).unpair.2)

lemma left (x) : dec (code x) = x := by
  induction x with
  | zero => rw [code,dec]
  | succ => rw [code,dec]
  | recu A => rw [code,dec]; simp [tyLeft]
  | v i =>
    rw [code,show 4*i+3 = (4*i+1)+2 by ring,dec]
    simp [show (4*i+1)%4 = 1 by omega,show (4*i+1)/4 = i by omega]
  | lam A p i =>
    rw [code,show 4*Nat.pair (tyCode A) (code p)+4 = (4*Nat.pair (tyCode A) (code p)+2)+2 by ring,
      dec]
    generalize hm : Nat.pair (tyCode A) (code p) = m
    rw [show (4*m+2)%4 = 2 by omega,show (4*m+2)/4 = m by omega,← hm]
    simp [tyLeft,i]
  | ap p q i j =>
    rw [code,show 4*Nat.pair (code p) (code q)+5 = (4*Nat.pair (code p) (code q)+3)+2 by ring,dec]
    generalize hm : Nat.pair (code p) (code q) = m
    rw [show (4*m+3)%4 = 3 by omega,show (4*m+3)/4 = m by omega,← hm]
    simp [i,j]

lemma right (n) : code (dec n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n i =>
    match n with
    | 0 => rw [dec,code]
    | 1 => rw [dec,code]
    | k+2 =>
      have h : k/4 < k+2 := by omega
      have a := i _ ((Nat.unpair_left_le _).trans_lt h)
      have b := i _ ((Nat.unpair_right_le _).trans_lt h)
      rw [dec]
      split_ifs <;> simp only [code,tyRight,a,b,Nat.pair_unpair] <;> omega

def equiv : T ≃ ℕ := ⟨code,dec,left,right⟩
instance : Primcodable T := Primcodable.ofEquiv ℕ equiv

lemma codeP : Primrec code := Primrec.of_equiv (e := equiv)
lemma decP : Primrec dec := Primrec.of_equiv_symm (e := equiv)

/-! ### The parts of a term -/

/-- 0, 1, 2, 3, 4, 5 for the six kinds of terms. -/
def tag : T → ℕ
  | zero => 0 | succ => 1 | recu _ => 2 | v _ => 3 | lam _ _ => 4 | ap _ _ => 5
def index : T → ℕ
  | v i => i | _ => 0
def tyOf : T → Ty
  | recu A => A | lam A _ => A | _ => N
def fst' : T → T
  | ap p _ => p | _ => zero
def snd' : T → T
  | lam _ p => p | ap _ q => q | _ => zero

lemma addP (n : ℕ) : Primrec (· + n) := nat_add.comp .id (.const n)
lemma payP : Primrec fun x : T => (code x - 2)/4 :=
  nat_div.comp (nat_sub.comp codeP (.const 2)) (.const 4)

lemma tagP : Primrec tag := by
  refine (Primrec.ite (nat_lt.comp codeP (.const 2)) codeP
    ((addP 2).comp (nat_mod.comp (nat_sub.comp codeP (.const 2)) (.const 4)))).of_eq fun x => ?_
  cases x <;> simp [tag,code]

lemma indexP : Primrec index := by
  refine (Primrec.ite (Primrec.eq.comp tagP (.const 3)) payP (.const 0)).of_eq fun x => ?_
  cases x <;> simp [tag,index,code]
  omega

lemma tyOfP : Primrec tyOf := by
  refine (Primrec.ite (Primrec.eq.comp tagP (.const 2)) (tyDecP.comp payP)
    (Primrec.ite (Primrec.eq.comp tagP (.const 4))
      (tyDecP.comp (fst.comp (unpair.comp payP))) (.const N))).of_eq fun x => ?_
  cases x with
  | recu A => simp [tag,tyOf,code,tyLeft]
  | lam A p =>
    simp only [tag,tyOf,code]
    generalize hm : Nat.pair (tyCode A) (code p) = m
    rw [show (4*m+4-2)/4 = m by omega,← hm]
    simp [tyLeft]
  | _ => simp [tag,tyOf]

lemma fstP : Primrec fst' := by
  refine (Primrec.ite (Primrec.eq.comp tagP (.const 5))
    (decP.comp (fst.comp (unpair.comp payP))) (.const zero)).of_eq fun x => ?_
  cases x with
  | ap p q =>
    simp only [tag,fst',code]
    generalize hm : Nat.pair (code p) (code q) = m
    rw [show (4*m+5-2)/4 = m by omega,← hm]
    simp [left]
  | _ => simp [tag,fst']

lemma sndP : Primrec snd' := by
  refine (Primrec.ite (nat_le.comp (.const 4) tagP)
    (decP.comp (snd.comp (unpair.comp payP))) (.const zero)).of_eq fun x => ?_
  cases x with
  | ap p q =>
    simp only [tag,snd',code]
    generalize hm : Nat.pair (code p) (code q) = m
    rw [show (4*m+5-2)/4 = m by omega,← hm]
    simp [left]
  | lam p q =>
    simp only [tag,snd',code]
    generalize hm : Nat.pair (tyCode p) (code q) = m
    rw [show (4*m+4-2)/4 = m by omega,← hm]
    simp [left]
  | _ => simp [tag,snd']

lemma vP : Primrec v :=
  (decP.comp ((addP 3).comp (nat_mul.comp (.const 4) .id))).of_eq fun i => left (v i)
lemma lamP : Primrec₂ lam :=
  (decP.comp ((addP 4).comp (nat_mul.comp (.const 4) (Primrec₂.natPair.comp (tyCodeP.comp fst)
    (codeP.comp snd))))).of_eq fun x => left (lam x.1 x.2)
lemma apP : Primrec₂ ap :=
  (decP.comp ((addP 5).comp (nat_mul.comp (.const 4) (Primrec₂.natPair.comp (codeP.comp fst)
    (codeP.comp snd))))).of_eq fun x => left (ap x.1 x.2)
lemma arrP : Primrec₂ arr :=
  (tyDecP.comp ((addP 1).comp (Primrec₂.natPair.comp (tyCodeP.comp fst)
    (tyCodeP.comp snd)))).of_eq fun x => tyLeft (arr x.1 x.2)

/-! ### Recursion on terms -/

/-- A function that is defined by recursion on a term, with a parameter that may change under λ,
is primitive recursive if the rules for the single steps are. -/
theorem recursion {P σ : Type} [Primcodable P] [Primcodable σ] (F : P → T → σ)
    {down : P → Ty → P} (hd : Primrec₂ down)
    {b : P → T → σ} (hb : Primrec₂ b)
    {l : P × T → σ → σ} (hl : Primrec₂ l)
    {a : P × T → σ × σ → σ} (ha : Primrec₂ a)
    (e0 : ∀ p x, tag x < 4 → F p x = b p x)
    (e1 : ∀ p A x, F p (lam A x) = l (p,lam A x) (F (down p A) x))
    (e2 : ∀ p x y, F p (ap x y) = a (p,ap x y) (F p x,F p y)) : Primrec₂ F := by
  have tg : Primrec fun q : P × T => tag q.2 := tagP.comp snd
  have tg' : Primrec fun q : (P × T) × List σ => tag q.1.2 := tg.comp fst
  let subs (q : P × T) : List (P × T) :=
    if tag q.2 = 4 then [(down q.1 (tyOf q.2),snd' q.2)]
    else if tag q.2 = 5 then [(q.1,fst' q.2),(q.1,snd' q.2)] else []
  have hs : Primrec subs :=
    Primrec.ite (Primrec.eq.comp tg (.const 4))
      (list_cons.comp ((hd.comp fst (tyOfP.comp snd)).pair (sndP.comp snd)) (.const []))
      (Primrec.ite (Primrec.eq.comp tg (.const 5))
        (list_cons.comp (fst.pair (fstP.comp snd))
          (list_cons.comp (fst.pair (sndP.comp snd)) (.const []))) (.const []))
  let g (q : P × T) (r : List σ) : Option σ :=
    if tag q.2 = 4 then r[0]?.map (l q)
    else if tag q.2 = 5 then r[0]?.bind fun x => r[1]?.map fun y => a q (x,y)
    else some (b q.1 q.2)
  have hg : Primrec₂ g := by
    have nth (i : ℕ) : Primrec fun q : (P × T) × List σ => q.2[i]? :=
      list_getElem?.comp snd (.const i)
    refine Primrec.ite (Primrec.eq.comp tg' (.const 4))
      (option_map (nth 0) (hl.comp (fst.comp fst) snd).to₂)
      (Primrec.ite (Primrec.eq.comp tg' (.const 5)) ?_
        (option_some.comp (hb.comp (fst.comp fst) (snd.comp fst))))
    have pair : Primrec₂ fun (r : ((P × T) × List σ) × σ) (y : σ) => a r.1.1 (r.2,y) :=
      ha.comp (fst.comp (fst.comp fst)) ((snd.comp fst).pair snd)
    have second : Primrec₂ fun (r : (P × T) × List σ) (x : σ) =>
        r.2[1]?.map fun y => a r.1 (x,y) := option_map ((nth 1).comp fst) pair
    exact option_bind (nth 0) second
  refine nat_omega_rec' (fun q : P × T => F q.1 q.2) (m := fun q => code q.2) (l := subs) (g := g)
    (codeP.comp snd) hs hg ?_ ?_
  · rintro ⟨p,x⟩ q hq
    cases x with
    | lam A x =>
      simp only [subs,tag,ite_true,List.mem_singleton] at hq
      subst hq
      have := Nat.right_le_pair (tyCode A) (code x)
      simp only [snd',code]
      omega
    | ap x y =>
      have h1 := Nat.left_le_pair (code x) (code y)
      have h2 := Nat.right_le_pair (code x) (code y)
      simp [subs,tag] at hq
      rcases hq with rfl|rfl <;> simp only [fst',snd',code] <;> omega
    | _ => simp [subs,tag] at hq
  · rintro ⟨p,x⟩
    cases x with
    | lam A x => simp [subs,g,tag,tyOf,snd',e1]
    | ap x y => simp [subs,g,tag,fst',snd',e2]
    | _ => simpa [subs,g,tag] using (e0 p _ (by simp [tag])).symm

/-! ### Substitution -/

/-- Raise the indices from c on by one. -/
def raise (c : ℕ) := ren (up^[c] Nat.succ)

lemma upAt (c i : ℕ) : up^[c] Nat.succ i = if i < c then i else i+1 := by
  induction c generalizing i with
  | zero => simp
  | succ c h =>
    rw [Function.iterate_succ_apply',up]
    cases i with
    | zero => simp [cons]
    | succ i => simp only [cons,Function.comp_apply,h,add_lt_add_iff_right]; split_ifs <;> rfl

lemma raiseP : Primrec₂ raise := by
  have vi : Primrec fun q : ℕ × T => index q.2 := indexP.comp snd
  have hb : Primrec₂ fun (c : ℕ) (x : T) =>
      if tag x = 3 then v (if index x < c then index x else index x + 1) else x :=
    Primrec.ite (Primrec.eq.comp (tagP.comp snd) (.const 3))
      (vP.comp (Primrec.ite (nat_lt.comp vi fst) vi ((addP 1).comp vi))) snd
  refine recursion raise (down := fun c _ => c+1) ((addP 1).comp fst) hb
    (l := fun q r => lam (tyOf q.2) r) (lamP.comp (tyOfP.comp (snd.comp fst)) snd)
    (a := fun _ r => ap r.1 r.2) (apP.comp (fst.comp snd) (snd.comp snd)) ?_ ?_ ?_
  · intro c x h
    clear hb vi; cases x <;> simp_all [tag,raise,ren,index,upAt]; congr
  · intro c A x
    simp only [raise,ren,tyOf,Function.iterate_succ_apply']
  · intro c x y; rfl

/-- The substitution of q for the variable k. -/
def at' (k : ℕ) (q : T) (i : ℕ) : T := if i < k then v i else if i = k then q else v (i-1)

lemma liftAt (k q) : liftS (at' k q) = at' (k+1) (raise 0 q) := by
  funext i
  cases i with
  | zero => simp [liftS,cons,at']
  | succ i =>
    simp only [liftS,cons,Function.comp_apply,at',add_lt_add_iff_right,add_left_inj]
    split_ifs with h g
    · rfl
    · rfl
    · simp only [ren,T.v.injEq]; omega

def replace (s : ℕ × T) := sub (at' s.1 s.2)

lemma replaceP : Primrec₂ replace := by
  have vi : Primrec fun q : (ℕ × T) × T => index q.2 := indexP.comp snd
  have hb : Primrec₂ fun (s : ℕ × T) (x : T) => if tag x = 3 then
      (if index x < s.1 then v (index x) else if index x = s.1 then s.2 else v (index x - 1))
      else x :=
    Primrec.ite (Primrec.eq.comp (tagP.comp snd) (.const 3))
      (Primrec.ite (nat_lt.comp vi (fst.comp fst)) (vP.comp vi)
        (Primrec.ite (Primrec.eq.comp vi (fst.comp fst)) (snd.comp fst)
          (vP.comp (nat_sub.comp vi (.const 1))))) snd
  refine recursion replace (down := fun s _ => (s.1+1,raise 0 s.2))
    (((addP 1).comp (fst.comp fst)).pair (raiseP.comp (.const 0) (snd.comp fst))) hb
    (l := fun q r => lam (tyOf q.2) r) (lamP.comp (tyOfP.comp (snd.comp fst)) snd)
    (a := fun _ r => ap r.1 r.2) (apP.comp (fst.comp snd) (snd.comp snd)) ?_ ?_ ?_
  · intro c x h
    clear hb vi; cases x <;> simp_all [tag,replace,sub,index,at']; congr
  · intro c A x
    simp only [replace,sub,tyOf,liftAt]
  · intro c x y; rfl

lemma instP : Primrec₂ inst := by
  refine (replaceP.comp ((Primrec.const 0).pair snd) fst).of_eq fun x => ?_
  change sub (at' 0 x.2) x.1 = sub (cons x.2 v) x.1
  congr 1
  funext i
  cases i <;> simp [at',cons]

/-! ### One complete step, numerals and types -/

/-- The rule of `dev` for an application, from the parts x, y and their complete steps. -/
def devAp (x y dx dy : T) : T :=
  if tag x = 4 then inst (snd' dx) dy else
  if tag x = 5 ∧ tag (fst' x) = 5 ∧ tag (fst' (fst' x)) = 2 ∧ tag y = 0 then snd' (fst' dx) else
  if tag x = 5 ∧ tag (fst' x) = 5 ∧ tag (fst' (fst' x)) = 2 ∧ tag y = 5 ∧ tag (fst' y) = 1 then
    ap (ap (snd' dx) (snd' dy)) (ap dx (snd' dy))
  else ap dx dy

lemma devRule (x y) : dev (ap x y) = devAp x y (dev x) (dev y) := by
  cases x with
  | lam A x => simp [devAp,tag,dev,snd']
  | ap x f =>
    cases x with
    | ap r m =>
      cases r with
      | recu A =>
        cases y with
        | zero => simp [devAp,tag,dev,fst',snd']
        | ap s n => cases s <;> simp [devAp,tag,dev,fst',snd']
        | _ => simp [devAp,tag,dev,fst']
      | _ => simp [devAp,tag,dev,fst']
    | _ => simp [devAp,tag,dev,fst']
  | _ => simp [devAp,tag,dev]

lemma devP : Primrec dev := by
  have x : Primrec fun q : (Unit × T) × (T × T) => fst' q.1.2 := fstP.comp (snd.comp fst)
  have y : Primrec fun q : (Unit × T) × (T × T) => snd' q.1.2 := sndP.comp (snd.comp fst)
  have dx : Primrec fun q : (Unit × T) × (T × T) => q.2.1 := fst.comp snd
  have dy : Primrec fun q : (Unit × T) × (T × T) => q.2.2 := snd.comp snd
  have is {f : (Unit × T) × (T × T) → T} (hf : Primrec f) (n : ℕ) :
      PrimrecPred fun q => tag (f q) = n := Primrec.eq.comp (tagP.comp hf) (.const n)
  have ha : Primrec₂ fun (q : Unit × T) (r : T × T) => devAp (fst' q.2) (snd' q.2) r.1 r.2 :=
    Primrec.ite (is x 4) (instP.comp (sndP.comp dx) dy)
      (Primrec.ite ((is x 5).and ((is (fstP.comp x) 5).and
        ((is (fstP.comp (fstP.comp x)) 2).and (is y 0)))) (sndP.comp (fstP.comp dx))
        (Primrec.ite ((is x 5).and ((is (fstP.comp x) 5).and
          ((is (fstP.comp (fstP.comp x)) 2).and ((is y 5).and (is (fstP.comp y) 1)))))
          (apP.comp (apP.comp (sndP.comp dx) (sndP.comp dy)) (apP.comp dx (sndP.comp dy)))
          (apP.comp dx dy)))
  have h := recursion (fun (_ : Unit) x => dev x) (down := fun _ _ => ()) (.const ())
    (b := fun _ x => x) snd (l := fun q r => lam (tyOf q.2) r)
    (lamP.comp (tyOfP.comp (snd.comp fst)) snd) ha
    (fun _ x h => by cases x <;> simp_all [tag,dev])
    (fun _ A x => by simp [dev,tyOf]) (fun _ x y => devRule x y)
  exact h.comp (.const ()) .id

/-- The number n if the term is the numeral of n. -/
def toNum : T → Option ℕ
  | zero => some 0
  | ap succ y => (toNum y).map Nat.succ
  | _ => none

lemma toNumP : Primrec toNum := by
  have hb : Primrec₂ fun (_ : Unit) (x : T) => if tag x = 0 then some 0 else (none : Option ℕ) :=
    Primrec.ite (Primrec.eq.comp (tagP.comp snd) (.const 0)) (.const _) (.const _)
  have ha : Primrec₂ fun (q : Unit × T) (r : Option ℕ × Option ℕ) =>
      if tag (fst' q.2) = 1 then r.2.map Nat.succ else none :=
    Primrec.ite (Primrec.eq.comp (tagP.comp (fstP.comp (snd.comp fst))) (.const 1))
      (option_map (snd.comp snd) (Primrec.succ.comp snd).to₂) (.const _)
  have h := recursion (fun (_ : Unit) x => toNum x) (down := fun _ _ => ()) (.const ())
    hb (l := fun _ _ => none) (.const _) ha
    (fun _ x h => by cases x <;> simp_all [tag,toNum])
    (fun _ A x => by simp [toNum])
    (fun _ x y => by cases x <;> simp [toNum,tag,fst'])
  exact h.comp (.const ()) .id

lemma toNumNum (n) : toNum (num n) = some n := by
  induction n with
  | zero => rfl
  | succ n i => simp [num,S,toNum,i]

lemma ofToNum {x n} (h : toNum x = some n) : x = num n := by
  induction x generalizing n with
  | zero => cases h; rfl
  | ap x y _ i =>
    cases x with
    | succ =>
      simp only [toNum,Option.map_eq_some_iff] at h
      obtain ⟨m,e,rfl⟩ := h
      rw [i e]; rfl
    | _ => simp [toNum] at h
  | _ => simp [toNum] at h

lemma numP : Primrec num := by
  refine (nat_iterate .id (.const zero) (h := fun _ x => S x)
    (apP.comp (.const succ) snd)).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n i => rw [id,Function.iterate_succ_apply']; exact congrArg S i

/-- The type A → B is taken apart. -/
def result (F A : Option Ty) : Option Ty :=
  match F, A with
  | some (arr A B), some C => if A = C then some B else none
  | _, _ => none

lemma resultP : Primrec₂ result := by
  let g (n c : ℕ) : Option Ty :=
    if n = 0 then none else if (n-1).unpair.1 = c then some (tyDec (n-1).unpair.2) else none
  have hu : Primrec fun q : (Option Ty × Option Ty) × Ty × Ty => (tyCode q.2.1 - 1).unpair :=
    unpair.comp (nat_sub.comp (tyCodeP.comp (fst.comp snd)) (.const 1))
  have hg : Primrec₂ fun (_ : Option Ty × Option Ty) (r : Ty × Ty) => g (tyCode r.1) (tyCode r.2) :=
    Primrec.ite (Primrec.eq.comp (tyCodeP.comp (fst.comp snd)) (.const 0)) (.const _)
      (Primrec.ite (Primrec.eq.comp (fst.comp hu) (tyCodeP.comp (snd.comp snd)))
        (option_some.comp (tyDecP.comp (snd.comp hu))) (.const _))
  have hp : Primrec fun q : Option Ty × Option Ty => q.1.bind fun F => q.2.map fun A => (F,A) :=
    option_bind fst (option_map (snd.comp fst) (Primrec.pair (snd.comp fst) snd).to₂).to₂
  refine (option_bind hp hg).of_eq ?_
  rintro ⟨_|F,_|C⟩
  · rfl
  · rfl
  · cases F <;> rfl
  · cases F with
    | N => simp [result,g,tyCode]
    | arr A B =>
      have inj : tyCode A = tyCode C ↔ A = C := tyEquiv.injective.eq_iff
      simp [result,g,tyCode,tyLeft,inj]

/-- The type of a term, if it has one. -/
def infer (g : List Ty) : T → Option Ty
  | zero => some N
  | succ => some (N ⟹ N)
  | recu A => some (A ⟹ (N ⟹ A ⟹ A) ⟹ N ⟹ A)
  | v i => g[i]?
  | lam A x => (infer (A :: g) x).map (arr A)
  | ap x y => result (infer g x) (infer g y)

lemma inferP : Primrec₂ infer := by
  have ty : Primrec fun q : List Ty × T => tyOf q.2 := tyOfP.comp snd
  have tg (n : ℕ) : PrimrecPred fun q : List Ty × T => tag q.2 = n :=
    Primrec.eq.comp (tagP.comp snd) (.const n)
  have hb : Primrec₂ fun (g : List Ty) (x : T) =>
      if tag x = 0 then some N else if tag x = 1 then some (N ⟹ N) else
      if tag x = 2 then some (tyOf x ⟹ (N ⟹ tyOf x ⟹ tyOf x) ⟹ N ⟹ tyOf x) else g[index x]? :=
    Primrec.ite (tg 0) (.const _) (Primrec.ite (tg 1) (.const _) (Primrec.ite (tg 2)
      (option_some.comp (arrP.comp ty (arrP.comp (arrP.comp (.const N) (arrP.comp ty ty))
        (arrP.comp (.const N) ty)))) (list_getElem?.comp fst (indexP.comp snd))))
  refine recursion infer (down := fun g A => A :: g) (list_cons.comp snd fst) hb
    (l := fun q r => r.map (arr (tyOf q.2)))
    (option_map snd (arrP.comp (tyOfP.comp (snd.comp (fst.comp fst))) snd).to₂)
    (a := fun _ r => result r.1 r.2) (resultP.comp (fst.comp snd) (snd.comp snd)) ?_ ?_ ?_
  · intro g x h
    clear hb tg ty; cases x <;> simp_all [tag,infer,tyOf,index]
  · intro g A x; rfl
  · intro g x y; rfl

/-! ### The search -/

/-- Repeat complete steps until the term is a numeral. -/
def eval (x : T) : Part ℕ := Nat.rfindOpt fun k => toNum (dev^[k] x)

lemma evalP : Partrec eval := by
  apply Partrec.rfindOpt
  exact (toNumP.comp (nat_iterate (f := fun q : T × ℕ => q.2) (g := fun q => q.1)
    (h := fun _ x => dev x) snd fst (devP.comp snd))).to_comp

/-- The machine finds n exactly if the term can be reduced to the numeral of n. -/
theorem evalIff {x n} : n ∈ eval x ↔ Red x (num n) := by
  have sound {m} (h : m ∈ eval x) : Red x (num m) := by
    obtain ⟨k,e⟩ := Nat.rfindOpt_spec h
    rw [← ofToNum e]
    exact devRed x k
  refine ⟨sound,fun h => ?_⟩
  obtain ⟨j,l⟩ := overtake (sequences.mp h)
  have e := fixedNum n (sequences.mpr l)
  have d : (eval x).Dom := Nat.rfindOpt_dom.mpr ⟨j,n,by rw [← e,toNumNum]; rfl⟩
  have g := Part.get_mem d
  rwa [oneNum (sound g) h] at g

end Arche.Lessons.Lambda.SystemTMachine
