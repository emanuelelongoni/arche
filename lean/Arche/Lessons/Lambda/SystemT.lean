import Mathlib
import Arche.Lessons.Lambda.SystemTTerms
import Arche.Lessons.Lambda.SystemTMachine
import Arche.Lessons.Undecidable.Ackermann

/-! logic.lambda.system-t.proof. Good closed terms, recursion and Ackermann's function in
Gödel's system T, and the diagonal. The terms, their reduction and the uniqueness of the result
are in SystemTTerms, the machine that reduces them is in SystemTMachine. -/

namespace Arche.Lessons.Lambda.SystemT
open SystemTTerms SystemTTerms.Ty SystemTTerms.T SystemTMachine
open Undecidable.Ackermann (Args PR loop)

/-! ### Typed terms -/

/-- `Has g x A`: the term x has the type A if the variables have the types in the list g. -/
inductive Has : List Ty → T → Ty → Prop
  | var {g : List Ty} {i : ℕ} {A} : g[i]? = some A → Has g (v i) A
  | app {g x y A B} : Has g x (A ⟹ B) → Has g y A → Has g (ap x y) B
  | abs {g x A B} : Has (A :: g) x B → Has g (lam A x) (A ⟹ B)
  | z {g} : Has g zero N
  | sc {g} : Has g succ (N ⟹ N)
  | recursor {g} (A) : Has g (recu A) (A ⟹ (N ⟹ A ⟹ A) ⟹ N ⟹ A)

lemma hasInfer {g x A} : Has g x A ↔ infer g x = some A := by
  constructor
  · intro h
    induction h with
    | var e => exact e
    | app _ _ i j => simp [infer,i,j,result]
    | abs _ i => simp [infer,i]
    | _ => rfl
  · intro h
    induction x generalizing g A with
    | v i => exact .var h
    | zero => cases h; exact .z
    | succ => cases h; exact .sc
    | recu A => cases h; exact .recursor A
    | lam B x i =>
      simp only [infer,Option.map_eq_some_iff] at h
      obtain ⟨C,e,rfl⟩ := h
      exact .abs (i e)
    | ap x y i j =>
      rw [infer] at h
      cases hx : infer g x with
      | none => simp [hx,result] at h
      | some F =>
        cases F with
        | N => simp [hx,result] at h
        | arr B C =>
          cases hy : infer g y with
          | none => simp [hx,hy,result] at h
          | some D =>
            simp only [hx,hy,result,Option.ite_none_right_eq_some,Option.some.injEq] at h
            obtain ⟨rfl,rfl⟩ := h
            exact .app (i hx) (j hy)

lemma numTyped (n) : Has [] (num n) N := by
  induction n with
  | zero => exact .z
  | succ _ i => exact .app .sc i

/-! ### Step 1: good terms -/

/-- A term of type N is good if it can be reduced to a numeral, a term of type A → B if it sends
good terms to good ones. It is used for closed terms. -/
def Good : Ty → T → Prop
  | N, x => ∃ n, Red x (num n)
  | arr A B, x => ∀ y, Good A y → Good B (ap x y)

/-- If x can be reduced to a good term, x is good, by induction on the type. -/
lemma backwards (A) {a b} (h : Red a b) (g : Good A b) : Good A a := by
  induction A generalizing a b with
  | N => obtain ⟨n,k⟩ := g; exact ⟨n,h.trans k⟩
  | arr _ _ _ j => exact fun y q => j (liftRed (ap · y) Step.left h) (g y q)

/-- R_A is good, by induction on the number. -/
lemma recGood (A) : Good (A ⟹ (N ⟹ A ⟹ A) ⟹ N ⟹ A) (recu A) := by
  intro m hm f hf x hx
  obtain ⟨n,r⟩ := hx
  apply backwards A (liftRed (ap (ap (ap (recu A) m) f)) Step.right r)
  clear r
  induction n with
  | zero => exact backwards A (.single (.rz ..)) hm
  | succ n i => exact backwards A (.single (.rsu ..)) (hf (num n) ⟨n,.refl⟩ _ i)

/-- Good terms inserted for the free variables give a good term, by induction on the term. -/
lemma goodSub {g x A} (h : Has g x A) (σ : ℕ → T)
    (ok : ∀ (i : ℕ) B, g[i]? = some B → Good B (σ i)) : Good A (sub σ x) := by
  induction h generalizing σ with
  | var e => exact ok _ _ e
  | app _ _ i j => exact i σ ok _ (j σ ok)
  | abs _ i =>
    intro y k
    rw [sub]
    apply backwards _ (.single (.beta ..))
    rw [plug]
    apply i
    intro n X e
    cases n with
    | zero => simp at e; subst X; exact k
    | succ => exact ok _ _ e
  | z => exact ⟨0,.refl⟩
  | sc =>
    intro x hx
    obtain ⟨n,r⟩ := hx
    exact ⟨n+1,liftRed S Step.right r⟩
  | recursor => exact recGood _

/-- logic.lambda.system-t.proof (a): a closed term of type N goes to exactly one numeral. -/
theorem numeral {x} (d : Has [] x N) : ∃! n, Red x (num n) := by
  have g := goodSub d v (by simp)
  rw [sid] at g
  obtain ⟨n,r⟩ := g
  exact ⟨n,r,fun m q => oneNum q r⟩

/-- The machine stops, and finds this numeral. -/
lemma stops {x} (d : Has [] x N) : (eval x).Dom := by
  obtain ⟨n,r,_⟩ := numeral d
  exact Part.dom_iff_mem.mpr ⟨n,evalIff.mpr r⟩

/-- logic.lambda.system-t.proof (a): a computable family of closed terms F_i of type N → N
defines a total computable function (i, n) ↦ F_i(n). -/
theorem family {F : ℕ → T} (cF : Computable F) (d : ∀ i, Has [] (F i) (N ⟹ N)) :
    ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ i n, Red (ap (F i) (num n)) (num (f i n)) := by
  have h (q : ℕ × ℕ) : (eval (ap (F q.1) (num q.2))).Dom := stops (.app (d q.1) (numTyped q.2))
  have c : Partrec fun q : ℕ × ℕ => eval (ap (F q.1) (num q.2)) :=
    evalP.comp (apP.to_comp.comp (cF.comp .fst) (numP.to_comp.comp .snd))
  refine ⟨fun i n => (eval (ap (F i) (num n))).get (h (i,n)),?_,
    fun i n => evalIff.mp (Part.get_mem _)⟩
  exact c.of_eq fun q => (Part.some_get (h q)).symm

/-! ### Step 2: Ackermann's function -/

/-- I = λg n. R (g 1) (λx y. g y) n. -/
def iter := lam (N ⟹ N) (lam N
  (R N (ap (v 1) (num 1)) (lam N (lam N (ap (v 3) (v 0)))) (v 0)))
/-- R s (λx. I) m, for the function a(m, ·). -/
def G (m : T) := R (N ⟹ N) succ (lam N iter) m
/-- The term λm. R s (λx. I) m of the text. -/
def program := lam N (G (v 0))

lemma typed : Has [] program (N ⟹ N ⟹ N) := by
  apply Has.abs
  refine .app (.app (.app (.recursor (N ⟹ N)) .sc) (.abs ?_)) (.var rfl)
  refine .abs (.abs (.app (.app (.app (.recursor N) ?_) ?_) (.var rfl)))
  · exact .app (.var (A := N ⟹ N) rfl) (.app .sc .z)
  · exact .abs (.abs (.app (.var (A := N ⟹ N) rfl) (.var rfl)))

@[simp] lemma renNum (r n) : ren r (num n) = num n := by
  induction n <;> simp_all [num,S,ren]
@[simp] lemma subNum (σ n) : sub σ (num n) = num n := by
  induction n <;> simp_all [num,S,sub]
@[simp] lemma renG (r n) : ren r (G (num n)) = G (num n) := by
  change G (ren r (num n)) = _
  rw [renNum]
@[simp] lemma subG (σ n) : sub σ (G (num n)) = G (num n) := by
  change G (sub σ (num n)) = _
  rw [subNum]

/-- n + 1 applications of a(m, ·) to 1, as a recursion. -/
def row (m n : ℕ) := R N (ap (G (num m)) (num 1))
  (lam N (lam N (ap (G (num m)) (v 0)))) (num n)

lemma unfoldRow (m n) : Red (ap (G (num (m+1))) (num n)) (row m n) := by
  refine .head (.left (.rsu ..)) (.head (.left (.left (.beta ..))) ?_)
  change Red (ap (ap iter (G (num m))) (num n)) _
  refine .head (.left (.beta ..)) (.head (.beta ..) ?_)
  simp only [inst,sub,liftS,cons,Function.comp_apply,renG,subG,subNum]
  exact .refl

lemma rows (m n) : Red (ap (G (num m)) (num n)) (num (ack m n)) := by
  induction m generalizing n with
  | zero => rw [ack_zero]; exact .single (.left (.rz ..))
  | succ m ih =>
    apply (unfoldRow m n).trans
    induction n with
    | zero => rw [ack_succ_zero]; exact .head (.rz ..) (ih 1)
    | succ n j =>
      rw [ack_succ_succ]
      refine .head (.rsu ..) (.head (.left (.beta ..)) (.head (.beta ..) ?_))
      change Red (ap (sub (cons (row m n) v) (sub (liftS (cons (num n) v)) (G (num m))))
        (row m n)) _
      simp only [subG]
      exact (liftRed (ap _) Step.right j).trans (ih _)

/-! ### Step 2: primitive recursive functions -/

lemma renTyped {G H : List Ty} {u U} (h : Has G u U) (r : ℕ → ℕ)
    (l : ∀ (i : ℕ) B, G[i]? = some B → H[r i]? = some B) : Has H (ren r u) U := by
  induction h generalizing H r with
  | z => exact .z
  | sc => exact .sc
  | recursor => exact .recursor _
  | var m => exact .var (l _ _ m)
  | app _ _ j k => exact .app (j _ l) (k _ l)
  | abs _ j =>
    apply Has.abs
    apply j
    intro a B m
    cases a with
    | zero => exact m
    | succ => exact l _ _ m

lemma substTyped {Γ Δ : List Ty} {x A} (d : Has Γ x A) (σ : ℕ → T)
    (ok : ∀ (i : ℕ) B, Γ[i]? = some B → Has Δ (σ i) B) : Has Δ (sub σ x) A := by
  induction d generalizing Δ σ with
  | z => exact .z
  | sc => exact .sc
  | recursor => exact .recursor _
  | var e => exact ok _ _ e
  | app _ _ i j => exact .app (i _ ok) (j _ ok)
  | abs _ i =>
    apply Has.abs
    apply i
    intro k X e
    cases k with
    | zero => exact .var e
    | succ k => exact renTyped (ok k X e) Nat.succ (fun _ _ m => m)

abbrev ctx (k) := List.replicate k N

/-- The term u of type N with the free variables 0, …, k-1 of type N computes f. -/
def Rep {k} (f : Args k → ℕ) (u : T) := Has (ctx k) u N ∧
  ∀ (x : Args k) (σ : ℕ → T), (∀ i : Fin k, Red (σ i) (num (x i))) →
    Red (sub σ u) (num (f x))

lemma getCtx {k i : ℕ} {B} (e : (ctx k)[i]? = some B) : i < k ∧ N = B := by
  simpa [ctx,List.getElem?_eq_some_iff] using e

/-- Primitive recursion is the case A = N of R_A. -/
lemma compile {k} {f : Args k → ℕ} (d : PR f) : ∃ u, Rep f u := by
  induction d with
  | zero => exact ⟨zero,.z,fun _ _ _ => .refl⟩
  | succ => exact ⟨S (v 0),.app .sc (.var rfl),fun _ _ e => liftRed S Step.right (e 0)⟩
  | proj i => exact ⟨v i,.var (by simp [ctx]),fun _ _ e => e i⟩
  | @comp k l f g _ _ i j =>
    obtain ⟨u,h,r⟩ := i
    choose w hw using j
    let τ := fun n => if m : n < l then w ⟨n,m⟩ else zero
    refine ⟨sub τ u,substTyped h τ ?_,?_⟩
    · intro n B e
      obtain ⟨m,rfl⟩ := getCtx e
      simp only [τ,dite_eq_left m]
      exact (hw _).1
    · intro x σ e
      rw [ss]
      apply r
      intro n
      simpa [τ] using (hw n).2 x σ e
  | @recn k g h _ _ i j =>
    obtain ⟨u,hu,ru⟩ := i
    obtain ⟨w,hw,rw'⟩ := j
    let τ := cons (v 0) (cons (v 1) (fun n => v (n+3)))
    let b := sub τ w
    let m := ren Nat.succ u
    have hm : Has (ctx (k+1)) m N := by
      apply renTyped hu
      intro n B q
      obtain ⟨l,rfl⟩ := getCtx q
      simp [ctx,l]
    have hb : Has (N :: N :: ctx (k+1)) b N := by
      apply substTyped hw
      intro n B q
      obtain ⟨l,rfl⟩ := getCtx q
      match n with
      | 0 => exact .var rfl
      | 1 => exact .var rfl
      | n+2 =>
        apply Has.var
        change (ctx (k+1))[n+1]? = some N
        simp [ctx,List.getElem?_eq_some_iff]; omega
    refine ⟨R N m (lam N (lam N b)) (v 0),.app (.app (.app (.recursor N) hm)
      (.abs (.abs hb))) (.var (by simp [ctx])),?_⟩
    intro x σ e
    let F := sub σ (lam N (lam N b))
    apply (liftRed (ap (ap (ap (recu N) (sub σ m)) F)) Step.right (e 0)).trans
    dsimp only
    generalize x 0 = n
    induction n with
    | zero =>
      apply Relation.ReflTransGen.head (.rz ..)
      unfold m
      rw [sr]
      exact ru (Fin.tail x) (σ ∘ Nat.succ) (fun i => e i.succ)
    | succ n ih =>
      let y := R N (sub σ m) F (num n)
      apply Relation.ReflTransGen.head (.rsu ..)
      change Red (ap (ap (lam N (sub (liftS σ) (lam N b))) (num n)) y) _
      apply Relation.ReflTransGen.head (.left (.beta ..))
      rw [plug,sub]
      apply Relation.ReflTransGen.head (.beta ..)
      rw [plug]
      unfold b
      rw [ss]
      apply rw'
      intro a
      refine Fin.cases ih (fun i => ?_) a
      refine Fin.cases (.refl) (fun z => ?_) i
      exact e z.succ

/-- The type N → … → N → A with k arguments. -/
def arrows : ℕ → Ty → Ty
  | 0, A => A
  | k+1, A => arrows k (N ⟹ A)
def bindAll : ℕ → T → T
  | 0, x => x
  | k+1, x => bindAll k (lam N x)
def env : (k : ℕ) → Args k → ℕ → T
  | 0, _ => v
  | k+1, x => cons (num (x 0)) (env k (Fin.tail x))
/-- F x₁ x₂ … for the numerals of the numbers in a list. -/
def apply (F : T) (xs : List ℕ) : T := xs.foldl (fun t n => ap t (num n)) F

lemma envAt {k} (x : Args k) (i : Fin k) : env k x i = num (x i) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih => exact Fin.cases rfl (fun j => ih (Fin.tail x) j) i

lemma closeTyped {k u A} (h : Has (ctx k) u A) : Has [] (bindAll k u) (arrows k A) := by
  induction k generalizing u A with
  | zero => exact h
  | succ k i => exact i (Has.abs h)

lemma supplyRed (k u) (x : Args k) :
    Red (apply (bindAll k u) (List.ofFn x).reverse) (sub (env k x) u) := by
  induction k generalizing u with
  | zero => simp [apply,bindAll,env,Relation.ReflTransGen.refl]
  | succ k ih =>
    rw [List.ofFn_succ,List.reverse_cons,apply,List.foldl_append]
    apply (liftRed (ap · (num (x 0))) Step.left (ih (lam N u) (Fin.tail x))).trans
    rw [sub]
    apply Relation.ReflTransGen.head (.beta ..)
    rw [plug]
    exact .refl

/-- logic.lambda.system-t.proof (b): primitive recursive functions of any number of variables. -/
theorem primitive {k} {f : Args k → ℕ} (d : PR f) :
    ∃ F, Has [] F (arrows k N) ∧ ∀ x, Red (apply F (List.ofFn x)) (num (f x)) := by
  have d' : PR fun x : Args k => f fun j => x j.rev := PR.comp d fun j => PR.proj j.rev
  obtain ⟨u,h,r⟩ := compile d'
  refine ⟨_,closeTyped h,fun x => ?_⟩
  have s := supplyRed k u fun j => x j.rev
  have e : (List.ofFn fun j => x j.rev).reverse = List.ofFn x := by
    apply List.ext_getElem (by simp)
    intro i a b
    simp only [List.getElem_reverse,List.getElem_ofFn]
    congr 1
    ext
    simp at a ⊢
    omega
  rw [e] at s
  have t := s.trans (r _ _ fun i => by rw [envAt])
  simpa using t

/-! ### Step 3: the diagonal -/

/-- A computable list of all closed terms of type N → N. -/
def enumerate (n : ℕ) : T := if infer [] (dec n) = some (N ⟹ N) then dec n else succ

lemma enumerateP : Primrec enumerate :=
  Primrec.ite (Primrec.eq.comp (inferP.comp (.const []) decP) (.const _)) decP (.const _)

lemma enumerateTyped (n) : Has [] (enumerate n) (N ⟹ N) := by
  unfold enumerate
  split_ifs with h
  · exact hasInfer.mpr h
  · exact .sc

lemma covers {F} (h : Has [] F (N ⟹ N)) : ∃ k, enumerate k = F :=
  ⟨code F,by rw [enumerate,left,ite_eq_left (hasInfer.mp h)]⟩

/-- logic.lambda.system-t.proof (c): f(n) + 1 with F_n n ↠ f(n) is computable and is not
defined by any term. -/
theorem escapes : ∃ g : ℕ → ℕ, Computable g ∧
    ∀ F, Has [] F (N ⟹ N) → ¬ ∀ n, Red (ap F (num n)) (num (g n)) := by
  obtain ⟨f,c,h⟩ := family enumerateP.to_comp enumerateTyped
  refine ⟨fun n => f n n + 1,Computable.succ.comp (c.comp .id .id),?_⟩
  intro F d r
  obtain ⟨k,rfl⟩ := covers d
  exact Nat.succ_ne_self _ (oneNum (r k) (h k k))

/-- logic.lambda.system-t.proof. (a) A closed term of type N can be reduced to exactly one
numeral, and a closed term F of type N → N defines a total computable function. (b) Closed terms
define all primitive recursive functions of any number of variables, and Ackermann's function,
which is not primitive recursive. (c) Some total computable function is defined by no term. -/
theorem systemT :
    ((∀ x, Has [] x N → ∃! n, Red x (num n)) ∧
      ∀ F, Has [] F (N ⟹ N) → ∃ f : ℕ → ℕ, Computable f ∧
        ∀ n m, Red (ap F (num n)) (num m) ↔ m = f n) ∧
    ((∀ k (f : Args k → ℕ), PR f →
        ∃ F, Has [] F (arrows k N) ∧ ∀ x, Red (apply F (List.ofFn x)) (num (f x))) ∧
      (Has [] program (N ⟹ N ⟹ N) ∧
        ∀ m n, Red (ap (ap program (num m)) (num n)) (num (ack m n))) ∧
      ¬ PR (k := 2) (fun x => ack (x 0) (x 1))) ∧
    ∃ g : ℕ → ℕ, Computable g ∧
      ∀ F, Has [] F (N ⟹ N) → ¬ ∀ n, Red (ap F (num n)) (num (g n)) := by
  refine ⟨⟨fun _ => numeral,fun F d => ?_⟩,⟨fun _ _ => primitive,⟨typed,fun m n =>
    .head (.left (.beta ..)) (rows m n)⟩,Undecidable.Ackermann.certificate.2.2⟩,escapes⟩
  obtain ⟨f,c,h⟩ := family (F := fun _ => F) (.const F) fun _ => d
  refine ⟨f 0,c.comp (.const 0) .id,fun n m => ⟨fun r => oneNum r (h 0 n),?_⟩⟩
  rintro rfl
  exact h 0 n

end Arche.Lessons.Lambda.SystemT
