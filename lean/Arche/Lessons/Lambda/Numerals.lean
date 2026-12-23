import Mathlib
import Arche.Lessons.Lambda.Terms
import Arche.Lessons.Lambda.FixedPoint

namespace Arche.Lessons.Lambda.Numerals
open Terms Terms.T FixedPoint

theorem succNum (n) : EqB (ap S (num n)) (num (n+1)) := by
  have e : EqB (ap S (num n))
      (lam (lam (ap (v 1) (ap (ap (ren Nat.succ (ren Nat.succ (num n))) (v 1)) (v 0))))) :=
    beta _ _
  simp only [renNum] at e
  exact .trans _ _ _ e (absB (absB (appB (.refl _) (runNum n _ _))))

theorem selectPair (a b) (t) :
    EqB (ap (pair a b) t) (ap (ap t a) b) := by
  have e := beta (ap (ap (v 0) (ren Nat.succ a)) (ren Nat.succ b)) t
  simp only [inst,sub,sr,show cons t v ∘ Nat.succ = v from rfl,sid] at e
  exact e

theorem renClosed {x} (h : Closed x) (r) : ren r x = x := by
  have e := rs x r v
  rw [sid,h _] at e
  exact e

theorem chooseF (a b) : EqB (ap (ap fstT a) b) a := by
  have e := beta (ren Nat.succ a) b
  rw [cancel] at e
  exact .trans _ _ _ (appB (beta _ _) (.refl b)) e
theorem chooseS (a b) : EqB (ap (ap sndT a) b) b :=
  .trans _ _ _ (appB (beta _ _) (.refl b)) (beta _ _)

theorem test (n a b) : EqB (ap (ap (ap Z (num n)) a) b) (if n = 0 then a else b) := by
  have e : EqB (ap Z (num n)) (lam (lam
      (ap (ap (ren Nat.succ (ren Nat.succ (num n))) (lam (v 1))) (v 1)))) := beta _ _
  simp only [renNum] at e
  have g := beta (lam (ap (ap (num n) (lam (v 1))) (v 1))) a
  simp only [inst,sub,closedNum] at g
  have k := beta (ap (ap (num n) (lam (v 1))) (ren Nat.succ a)) b
  simp only [inst,sub,closedNum,sr,show cons b v ∘ Nat.succ = v from rfl,sid] at k
  refine .trans _ _ _ (appB (.trans _ _ _ (appB e (.refl a)) g) (.refl b))
    (.trans _ _ _ k (.trans _ _ _ (runNum n (lam (ren Nat.succ b)) a) ?_))
  cases n with
  | zero => exact .refl _
  | succ n =>
    have l := beta (ren Nat.succ b) (it (lam (ren Nat.succ b)) a n)
    rw [cancel] at l
    exact l
-- Arity-indexed graphs. Each constructor requires all intermediate values.
abbrev Graph := List ℕ → ℕ → Prop

inductive RecVal (g h : Graph) (xs : List ℕ) : ℕ → ℕ → Prop
  | base {a} : g xs a → RecVal g h xs 0 a
  | next {n a b} : RecVal g h xs n a → h (xs ++ [n,a]) b → RecVal g h xs (n+1) b

inductive Comp : ℕ → Graph → Prop
  | zero (k) : Comp k (fun _ a => a = 0)
  | succ : Comp 1 (fun xs a => ∃ n, xs = [n] ∧ a = n+1)
  | proj (k i : ℕ) (hi : i < k) : Comp k (fun xs a => xs[i]? = some a)
  | comp {k m f} (g : Fin m → Graph) : Comp m f → (∀ i, Comp k (g i)) →
      Comp k (fun xs a => ∃ ys : Fin m → ℕ, (∀ i, g i xs (ys i)) ∧ f (List.ofFn ys) a)
  | recu {k g h} : Comp k g → Comp (k+2) h →
      Comp (k+1) (fun zs a => ∃ xs n, zs = xs ++ [n] ∧ RecVal g h xs n a)
  | search {k g} : Comp (k+1) g →
      Comp k (fun xs m => g (xs ++ [m]) 0 ∧
        ∀ n, n < m → ∃ b, g (xs ++ [n]) (b+1))

def apps (t : T) (xs : List T) := xs.foldl ap t
def call (t : T) (xs : List ℕ) := apps t (xs.map num)
def Represents (k : ℕ) (g : Graph) (t : T) :=
  Closed t ∧ ∀ xs : List ℕ, xs.length = k → ∀ a, g xs a → EqB (call t xs) (num a)

def env (s : ℕ → T) (xs : List ℕ) := xs.foldl (fun u n => cons (num n) u) s
def binders : ℕ → T → T
  | 0, p => p
  | k+1, p => lam (binders k p)

theorem applyMany {a b} (e : EqB a b) (xs) : EqB (apps a xs) (apps b xs) := by
  induction xs generalizing a b with
  | nil => exact e
  | cons _ _ i => exact i (appB e (.refl _))

theorem openMany (p s xs) :
    EqB (call (sub s (binders xs.length p)) xs) (sub (env s xs) p) := by
  induction xs generalizing s with
  | nil => exact .refl _
  | cons n xs i =>
    have e := beta (sub (liftS s) (binders xs.length p)) (num n)
    rw [plug] at e
    exact .trans _ _ _ (applyMany e (xs.map num)) (i (cons (num n) s))

theorem abstractMany {k g} (p)
    (h : ∀ xs : List ℕ, xs.length = k → ∀ a, g xs a → ∀ s,
      EqB (sub (env s xs) p) (num a)) : ∃ t, Represents k g t := by
  refine ⟨sub (fun _ => num 0) (binders k p),?_,?_⟩
  · intro s
    rw [ss,show sub s ∘ (fun _ => num 0) = (fun _ : ℕ => num 0) by
      funext i; exact closedNum _ _]
  · intro xs l a d
    subst k
    exact .trans _ _ _ (openMany _ _ _) (h xs rfl a d _)

theorem lookup (xs : List ℕ) (s i a) (e : xs[i]? = some a) :
    env s xs (xs.length - 1 - i) = num a := by
  induction xs using List.reverseRecOn with
  | nil => simp at e
  | append_singleton xs n ih =>
    simp only [env,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,Nat.add_sub_cancel]
    by_cases h : i < xs.length
    · rw [List.getElem?_append_left h] at e
      rw [show xs.length - i = (xs.length - 1 - i)+1 by omega]
      exact ih e
    · rw [List.getElem?_append_right (by omega)] at e
      have l := List.getElem?_eq_some_iff.mp e
      have : i = xs.length := by simp at l; omega
      subst i
      simp at e
      simp [cons,e]

theorem subApps (s t xs) : sub s (apps t xs) = apps (sub s t) (xs.map (sub s)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs i => exact i (ap t x)

theorem listCong {a b} (e : EqB a b) {m} (u w : Fin m → T) (h : ∀ i, EqB (u i) (w i)) :
    EqB (apps a (List.ofFn u)) (apps b (List.ofFn w)) := by
  induction m generalizing a b with
  | zero => simp only [List.ofFn_zero]; exact e
  | succ m i =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact i (appB e (h 0)) _ _ (fun j => h j.succ)

def args (k : ℕ) := List.ofFn (fun i : Fin k => v (k - 1 - i.val))
theorem feed {t} (h : Closed t) (s) (xs : List ℕ) :
    sub (env s xs) (apps t (args xs.length)) = call t xs := by
  rw [subApps,h _,args,List.map_ofFn]
  have e : (sub (env s xs) ∘ fun i : Fin xs.length => v (xs.length - 1 - i.val)) =
      num ∘ xs.get := by
    funext i
    exact lookup xs s i.val (xs.get i) (by simp)
  rw [e,← List.map_ofFn,List.ofFn_get]; rfl

@[simp] theorem pairSub (s a b) : sub s (pair a b) = pair (sub s a) (sub s b) := by
  simp only [pair,sub,sr,rs]; rfl
@[simp] theorem constS (s) : sub s S = S := rfl
@[simp] theorem constF (s) : sub s fstT = fstT := rfl
@[simp] theorem constU (s) : sub s sndT = sndT := rfl
@[simp] theorem constZ (s) : sub s Z = Z := rfl
@[simp] theorem constY (s) : sub s Y = Y := rfl
theorem liftSub (s x) : sub (liftS s) (ren Nat.succ x) = ren Nat.succ (sub s x) := by
  rw [sr,rs]; rfl

def J (h : T) := lam (pair (ap S (ap (v 0) fstT))
    (ap (ap (ren Nat.succ h) (ap (v 0) fstT)) (ap (v 0) sndT)))

theorem subJ (s h) : sub s (J h) = J (sub s h) := by
  simp only [J,sub,pairSub,constS,constF,constU,liftSub]; rfl

theorem pairB {a b c d} (e : EqB a b) (g : EqB c d) : EqB (pair a c) (pair b d) := by
  have shift : ∀ {x y}, EqB x y → EqB (ren Nat.succ x) (ren Nat.succ y) := by
    intro x y g
    apply mapB _ _ g
    intro x y k
    have d := substStep (v ∘ Nat.succ) k
    simpa only [← sr, sid] using d
  exact absB (appB (appB (.refl _) (shift e)) (shift g))

theorem nextPair (h n a b) (e : EqB (ap (ap h (num n)) (num a)) (num b)) :
    EqB (ap (J h) (pair (num n) (num a))) (pair (num (n+1)) (num b)) := by
  let p := pair (num n) (num a)
  have f := Relation.EqvGen.trans _ _ _ (selectPair (num n) (num a) fstT) (chooseF _ _)
  have u := Relation.EqvGen.trans _ _ _ (selectPair (num n) (num a) sndT) (chooseS _ _)
  have l := beta (pair (ap S (ap (v 0) fstT))
    (ap (ap (ren Nat.succ h) (ap (v 0) fstT)) (ap (v 0) sndT))) p
  simp only [inst,pairSub,sub,constS,constF,constU,sr,show cons p v ∘ Nat.succ = v from rfl,sid] at l
  exact .trans _ _ _ l (pairB (.trans _ _ _ (appB (.refl S) f) (succNum n))
    (.trans _ _ _ (appB (appB (.refl h) f) u) e))
theorem recurse {k g h G H} (rg : Represents k g G) (rh : Represents (k+2) h H)
    {xs : List ℕ} (l : xs.length = k) {n a} (d : RecVal g h xs n a) :
    EqB (it (J (call H xs)) (pair (num 0) (call G xs)) n) (pair (num n) (num a)) := by
  induction d with
  | base e => exact pairB (.refl _) (rg.2 xs l _ e)
  | @next n a b _ e i =>
    have z := rh.2 (xs ++ [n,a]) (by simp [l]) b e
    simp only [call,apps,List.map_append,List.foldl_append,List.map_cons,List.map_nil,
      List.foldl_cons,List.foldl_nil] at z
    exact .trans _ _ _ (appB (.refl _) i) (nextPair _ _ _ _ z)


-- v sits behind k parameters. The innermost binder supplies the search index.
def query (k : ℕ) (g : T) := ap (ap (ap Z
    (ap (ren Nat.succ (apps g (args k))) (v 0))) (v 0))
    (ap (ren Nat.succ (apps (v k) (args k))) (ap S (v 0)))
def filler : ℕ → T := fun _ => num 0
def bodyV (k g) := sub filler (lam (binders (k+1) (query k g)))
def V (k g) := ap Y (bodyV k g)
theorem closedV (k g) : Closed (V k g) := by
  intro s
  rw [V,sub,constY,bodyV,ss,show sub s ∘ filler = filler by
    funext i; exact closedNum _ _]

theorem behind (s xs) : env s xs xs.length = s 0 := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs n i =>
    simp [env,cons] at *
    exact i

theorem recursiveCall (s xs) :
    sub (env s xs) (apps (v xs.length) (args xs.length)) = call (s 0) xs := by
  rw [subApps,sub,behind,args,List.map_ofFn]
  have e : (sub (env s xs) ∘ fun i : Fin xs.length => v (xs.length - 1 - i.val)) =
      num ∘ xs.get := by
    funext i
    exact lookup xs s i.val (xs.get i) (by simp)
  rw [e,← List.map_ofFn,List.ofFn_get]; rfl

theorem unfoldV {g} (h : Closed g) (xs : List ℕ) (n) :
    EqB (ap (call (V xs.length g) xs) (num n))
    (ap (ap (ap Z (ap (call g xs) (num n))) (num n))
      (ap (call (V xs.length g) xs) (ap S (num n)))) := by
  let k := xs.length
  let p := binders (k+1) (query k g)
  let t := V k g
  have a := beta (sub (liftS filler) p) t
  rw [plug] at a
  have b : EqB t (sub (cons t filler) p) := .trans _ _ _ (fixed (bodyV k g)) a
  have c := openMany (query k g) (cons t filler) (xs ++ [n])
  rw [show (xs ++ [n]).length = k+1 by simp [k]] at c
  have e := Relation.EqvGen.trans _ _ _ (applyMany b ((xs ++ [n]).map num)) c
  change EqB (call t (xs ++ [n])) _ at e
  rw [show call t (xs ++ [n]) = ap (call t xs) (num n) by simp [call,apps],
    show env (cons t filler) (xs ++ [n]) = cons (num n) (env (cons t filler) xs) by
      simp [env]] at e
  simp only [query,k,sub,constZ,constS,sr,
    show cons (num n) (env (cons t filler) xs) ∘ Nat.succ = env (cons t filler) xs from rfl,
    feed h,recursiveCall] at e
  exact e

theorem searchRun {g m} (h : Closed g) (xs : List ℕ) (endAt : EqB (ap (call g xs) (num m)) (num 0))
    (before : ∀ n, n < m → ∃ b, EqB (ap (call g xs) (num n)) (num (b+1))) :
    EqB (ap (call (V xs.length g) xs) (num 0)) (num m) := by
  suffices ∀ n, n ≤ m → EqB (ap (call (V xs.length g) xs) (num n)) (num m) from this 0 (Nat.zero_le _)
  intro n l
  induction l using Nat.decreasingInduction with
  | self =>
    exact .trans _ _ _ (unfoldV h xs m) (.trans _ _ _
      (appB (appB (appB (.refl Z) endAt) (.refl _)) (.refl _)) (test 0 _ _))
  | of_succ n l i =>
    obtain ⟨b,e⟩ := before n l
    refine .trans _ _ _ (unfoldV h xs n) (.trans _ _ _
      (appB (appB (appB (.refl Z) e) (.refl _)) (.refl _)) (.trans _ _ _ (test (b+1) _ _) ?_))
    exact .trans _ _ _ (appB (.refl _) (succNum n)) i

theorem lastCall (g xs n) : call g (xs ++ [n]) = ap (call g xs) (num n) := by
  simp [call,apps]

/-- logic.lambda.numerals.proof, defined values for every arity in the inductive
    class generated by zero, successor, projections, composition, recursion and search. -/
theorem numerals {k g} (c : Comp k g) : ∃ t, Represents k g t := by
  induction c with
  | zero k =>
    apply abstractMany (num 0)
    intro xs l a d s
    subst a; rw [closedNum]; exact .refl _
  | succ =>
    refine ⟨S,fun _ => rfl,?_⟩
    rintro xs _ a ⟨n,rfl,rfl⟩
    exact succNum n
  | proj k i _ =>
    apply abstractMany (v (k-1-i))
    intro xs l a e s
    subst k
    rw [sub,lookup xs s i a e]; exact .refl _
  | @comp k m f g _ _ ih ig =>
    obtain ⟨F,r⟩ := ih
    choose G hr using ig
    apply abstractMany (apps F (List.ofFn (fun i => apps (G i) (args k))))
    rintro xs l a ⟨ys,e,d⟩ s
    subst k
    rw [subApps,r.1 _,List.map_ofFn]
    refine .trans _ _ _ ?_ (r.2 _ (by simp) _ d)
    rw [call,List.map_ofFn]
    apply listCong (.refl F)
    intro i
    simp only [Function.comp_apply,feed (hr i).1]
    exact (hr i).2 xs rfl _ (e i)
  | @recu k g h _ _ ig ih =>
    obtain ⟨G,rg⟩ := ig
    obtain ⟨H,rh⟩ := ih
    apply abstractMany (ap (ap (ap (v 0) (ren Nat.succ (J (apps H (args k)))))
      (pair (num 0) (ren Nat.succ (apps G (args k))))) sndT)
    rintro zs l a ⟨xs,n,rfl,d⟩ s
    simp at l
    subst k
    have envEnd : env s (xs ++ [n]) = cons (num n) (env s xs) := by simp [env]
    rw [envEnd]
    simp only [sub,pairSub,closedNum,constU,sr,
      show cons (num n) (env s xs) ∘ Nat.succ = env s xs from rfl,subJ,feed rh.1,feed rg.1]
    have r := recurse rg rh rfl d
    exact .trans _ _ _ (appB (.trans _ _ _ (runNum n _ _) r) (.refl _))
      (.trans _ _ _ (selectPair _ _ _) (chooseS _ _))
  | @search k g _ ig =>
    obtain ⟨G,rg⟩ := ig
    apply abstractMany (ap (apps (V k G) (args k)) (num 0))
    rintro xs l m ⟨e,d⟩ s
    subst k
    rw [sub,feed (closedV _ _),closedNum]
    apply searchRun rg.1 xs
    · rw [← lastCall]; exact rg.2 _ (by simp) _ e
    · intro n hn
      obtain ⟨b,z⟩ := d n hn
      rw [← lastCall]
      exact ⟨b,rg.2 _ (by simp) _ z⟩
end Arche.Lessons.Lambda.Numerals
