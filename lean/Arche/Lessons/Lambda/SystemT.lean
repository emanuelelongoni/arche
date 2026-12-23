import Mathlib

namespace Arche.Lessons.Lambda.SystemT


inductive T where
  | v (i : ℕ)
  | ap (p q : T)
  | lam (p : T)
  | zero | succ | recu
  deriving DecidableEq
open T

def cons {α : Type} (x : α) (s : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => s i

def up (r : ℕ → ℕ) := cons 0 (Nat.succ ∘ r)
def ren (r : ℕ → ℕ) : T → T
  | zero => zero
  | succ => succ
  | recu => recu
  | v i => v (r i)
  | ap p q => ap (ren r p) (ren r q)
  | lam p => lam (ren (up r) p)

def liftS (s : ℕ → T) := cons (v 0) (ren Nat.succ ∘ s)
def sub (s : ℕ → T) : T → T
  | zero => zero
  | succ => succ
  | recu => recu
  | v i => s i
  | ap p q => ap (sub s p) (sub s q)
  | lam p => lam (sub (liftS s) p)

abbrev inst (p q : T) := sub (cons q v) p

variable (p q : T) (r t : ℕ → ℕ) (s u : ℕ → T)
theorem rr : ren r (ren t p) = ren (r ∘ t) p := by
  induction p generalizing r t with
  | zero | succ | recu | v => rfl
  | ap _ _ a b => simp [ren,a,b]
  | lam _ a =>
    have e : up r ∘ up t = up (r ∘ t) := by funext i; cases i <;> rfl
    simp [ren,a,e]

theorem sr : sub s (ren r p) = sub (s ∘ r) p := by
  induction p generalizing r s with
  | zero | succ | recu | v => rfl
  | ap _ _ a b => simp [ren,sub,a,b]
  | lam _ a =>
    have e : liftS s ∘ up r = liftS (s ∘ r) := by funext i; cases i <;> rfl
    simp [ren,sub,a,e]

theorem rs : ren r (sub s p) = sub (ren r ∘ s) p := by
  induction p generalizing r s with
  | zero | succ | recu | v => rfl
  | ap _ _ a b => simp [ren,sub,a,b]
  | lam _ a =>
    have e : ren (up r) ∘ liftS s = liftS (ren r ∘ s) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change ren _ (ren _ (s i)) = ren _ (ren r (s i))
        rw [rr,rr]; rfl
    simp [ren,sub,a,e]

theorem ss : sub s (sub u p) = sub (sub s ∘ u) p := by
  induction p generalizing s u with
  | zero | succ | recu | v => rfl
  | ap _ _ a b => simp [sub,a,b]
  | lam _ a =>
    have e : sub (liftS s) ∘ liftS u = liftS (sub s ∘ u) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change sub _ (ren _ (u i)) = ren _ (sub s (u i))
        rw [sr,rs]; rfl
    simp [sub,a,e]

@[simp] theorem sid : sub v p = p := by
  have e : liftS v = v := by funext i; cases i <;> rfl
  induction p <;> simp_all [sub]

@[simp] theorem cancel : inst (ren Nat.succ p) q = p := by
  rw [inst,sr]; exact sid p

theorem plug : inst (sub (liftS s) p) q = sub (cons q s) p := by
  rw [inst,ss]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact cancel (s i) q

theorem si : sub s (inst p q) = inst (sub (liftS s) p) (sub s q) := by
  rw [plug,inst,ss]
  congr 1
  funext i; cases i <;> rfl

theorem ri : ren r (inst p q) = inst (ren (up r) p) (ren r q) := by
  unfold inst
  rw [rs,sr]
  congr 1
  funext i; cases i <;> rfl

abbrev R (m f n : T) := ap (ap (ap recu m) f) n
abbrev S := ap succ
def num : ℕ → T
 | 0 => zero
 | n+1 => S (num n)

inductive Step : T → T → Prop
  | rz (m f) : Step (R m f zero) m
  | rsu (m f n) : Step (R m f (S n)) (ap (ap f n) (R m f n))
  | beta (p q : T) : Step (ap (lam p) q) (inst p q)
  | left {a b c} : Step a b → Step (ap a c) (ap b c)
  | right {a b c} : Step a b → Step (ap c a) (ap c b)
  | abs {a b} : Step a b → Step (lam a) (lam b)

abbrev Red := Relation.ReflTransGen Step
 

inductive Par : T → T → Prop
  | z : Par zero zero
  | s : Par succ succ
  | rc : Par recu recu
  | rz {a b c d} : Par a b → Par c d → Par (R a c zero) b
  | rsu {a b c d e f} : Par a b → Par c d → Par e f →
      Par (R a c (S e)) (ap (ap d f) (R b d f))
  | var (i) : Par (v i) (v i)
  | abs {a b} : Par a b → Par (lam a) (lam b)
  | app {a b c d} : Par a b → Par c d → Par (ap a c) (ap b d)
  | root {a b c d} : Par a b → Par c d → Par (ap (lam a) c) (inst b d)

variable {a b c d : T}
theorem same (x : T) : Par x x := by
  induction x with
  | zero => exact .z
  | succ => exact .s
  | recu => exact .rc
  | v i => exact .var i
  | lam _ i => exact .abs i
  | ap _ _ i j => exact .app i j

theorem renameP (h : Par a b) (r : ℕ → ℕ) : Par (ren r a) (ren r b) := by
  induction h generalizing r with
  | var => exact .var _
  | z => exact .z
  | s => exact .s
  | rc => exact .rc
  | rz _ _ i j => exact .rz (i _) (j _)
  | rsu _ _ _ i j k => exact .rsu (i _) (j _) (k _)
  | abs _ i => exact .abs (i _)
  | app _ _ i j => exact .app (i _) (j _)
  | root _ _ i j => rw [ri]; exact .root (i _) (j _)

theorem subP (h : Par a b) {s t : ℕ → T} (g : ∀ i, Par (s i) (t i)) :
    Par (sub s a) (sub t b) := by
  have lift : ∀ {u w : ℕ → T}, (∀ i, Par (u i) (w i)) → ∀ i, Par (liftS u i) (liftS w i) := by
    intro u w l i
    cases i with
    | zero => exact .var _
    | succ i => exact renameP (l i) Nat.succ
  induction h generalizing s t with
  | var i => exact g i
  | z => exact .z
  | s => exact .s
  | rc => exact .rc
  | rz _ _ i j => exact .rz (i g) (j g)
  | rsu _ _ _ i j k => exact .rsu (i g) (j g) (k g)
  | abs _ i => exact .abs (i (lift g))
  | app _ _ i j => exact .app (i g) (j g)
  | root _ _ i j => rw [si]; exact .root (i (lift g)) (j g)

def dev : T → T
  | zero => zero
  | succ => succ
  | recu => recu
  | ap (ap (ap recu m) _) zero => dev m
  | ap (ap (ap recu m) f) (ap succ n) =>
    ap (ap (dev f) (dev n)) (R (dev m) (dev f) (dev n))
  | v i => v i
  | lam x => lam (dev x)
  | ap (lam x) y => inst (dev x) (dev y)
  | ap x y => ap (dev x) (dev y)

theorem triangle (h : Par a b) : Par b (dev a) := by
  induction a generalizing b with
  | zero => cases h; exact .z
  | succ => cases h; exact .s
  | recu => cases h; exact .rc
  | v => cases h; exact .var _
  | lam _ i => cases h with | abs g => exact .abs (i g)
  | ap x y i j =>
    cases h with
    | app g k =>
      cases x with
      | v | zero | succ | recu => exact .app (i g) (j k)
      | ap l f =>
        cases l with
        | ap r m =>
          cases r with
          | recu =>
            have u := i g
            change Par _ (ap (ap recu (dev m)) (dev f)) at u
            cases g with
            | app g1 g2 =>
              cases g1 with
              | app g0 gm =>
                cases g0
                cases u with
                | app u1 uf =>
                  cases u1 with
                  | app _ um =>
                    cases y with
                    | zero => cases k; exact .rz um uf
                    | ap r n =>
                      cases r with
                      | succ =>
                        have l := j k
                        cases k with
                        | app k1 _ =>
                          cases k1
                          change Par _ (S (dev n)) at l
                          cases l with | app _ un => exact .rsu um uf un
                      | _ => exact .app (.app (.app .rc um) uf) (j k)
                    | _ => exact .app (.app (.app .rc um) uf) (j k)
          | _ => exact .app (i g) (j k)
        | _ => exact .app (i g) (j k)
      | lam =>
        cases g with
        | abs g =>
          have l := i (.abs g)
          rw [dev] at l
          cases l with | abs hz => exact .root hz (j k)
    | rz g k =>
      have u := i (.app (.app .rc g) k)
      cases u with | app l _ => cases l with | app _ um => exact um
    | rsu g k e =>
      have u := i (.app (.app .rc g) k)
      have v' := j (.app .s e)
      cases u with
      | app l uf =>
        cases l with
        | app _ um =>
          cases v' with
          | app _ un => exact .app (.app uf un) (.app (.app (.app .rc um) uf) un)
    | root g k =>
      have l := i (.abs g)
      rw [dev] at l
      cases l with
      | abs hz =>
        rw [dev]
        apply subP hz
        intro n
        cases n with
        | zero => exact j k
        | succ => exact .var _

abbrev Many := Relation.ReflTransGen Par
theorem single (h : Step a b) : Par a b := by
  induction h with
  | rz => exact .rz (same _) (same _)
  | rsu => exact .rsu (same _) (same _) (same _)
  | beta => exact .root (same _) (same _)
  | left _ i => exact .app i (same _)
  | right _ i => exact .app (same _) i
  | abs _ i => exact .abs i

theorem liftRed (f : T → T) (g : ∀ {x y}, Step x y → Step (f x) (f y))
    (h : Red a b) : Red (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ e i => exact .tail i (g e)

theorem expandP (h : Par a b) : Red a b := by
  induction h with
  | z | s | rc | var => exact .refl
  | rz _ _ i j =>
    exact .tail (liftRed (ap · _) Step.left ((liftRed (ap · _) Step.left
      (liftRed (ap recu) Step.right i)).trans (liftRed (ap _) Step.right j))) (.rz ..)
  | rsu _ _ _ i j k =>
    exact .tail ((liftRed (ap · _) Step.left ((liftRed (ap · _) Step.left
      (liftRed (ap recu) Step.right i)).trans (liftRed (ap _) Step.right j))).trans
      (liftRed (ap _) Step.right (liftRed S Step.right k))) (.rsu ..)
  | abs _ i => exact liftRed lam Step.abs i
  | app _ _ i j => exact (liftRed (ap · _) Step.left i).trans (liftRed (ap _) Step.right j)
  | root _ _ i j =>
    exact .tail ((liftRed (ap · _) Step.left (liftRed lam Step.abs i)).trans
      (liftRed (ap _) Step.right j)) (.beta _ _)

theorem sequences : Red a b ↔ Many a b := by
  constructor <;> intro h <;> induction h with
  | refl => exact .refl
  | tail _ g i => first | exact .tail i (single g) | exact i.trans (expandP g)

theorem strip (h : Many a b) (g : Par a c) : ∃ z, Par b z ∧ Many c z := by
  induction h with
  | refl => exact ⟨_,g,.refl⟩
  | tail _ k i =>
    obtain ⟨_,l,r⟩ := i
    exact ⟨_,triangle k,.tail r (triangle l)⟩

theorem rectangle (h : Many a b) (g : Many a c) : ∃ z, Many b z ∧ Many c z := by
  induction g with
  | refl => exact ⟨_,.refl,h⟩
  | tail _ k i =>
    obtain ⟨_,l,r⟩ := i
    obtain ⟨_,u,w⟩ := strip r k
    exact ⟨_,.tail l u,w⟩

theorem confluent (h : Red a b) (g : Red a c) : ∃ z, Red b z ∧ Red c z := by
  simp only [sequences] at *
  exact rectangle h g



inductive Ty where
 | N
 | arr : Ty → Ty → Ty
 deriving DecidableEq
open Ty
infixr:60 " ⟹ " => Ty.arr
inductive Has : List Ty → T → Ty → Prop
 | var {g : List Ty} {i : ℕ} {A} : g[i]? = some A → Has g (v i) A
 | app {g x y A B} : Has g x (A ⟹ B) → Has g y A → Has g (ap x y) B
 | abs {g x A B} : Has (A :: g) x B → Has g (lam x) (A ⟹ B)
 | z {g} : Has g zero N
 | sc {g} : Has g succ (N ⟹ N)
 | recursor {g A} : Has g recu (A ⟹ (N ⟹ A ⟹ A) ⟹ N ⟹ A)

-- The logical predicate is extended to raw terms. Typing is required at entry.
def Good : Ty → T → Prop
 | N, x => ∃ n, Red x (num n)
 | arr A B, x => ∀ y, Good A y → Good B (ap x y)

lemma backwards (A) (h : Red a b) (g : Good A b) : Good A a := by
 induction A generalizing a b with
 | N => obtain ⟨n,k⟩ := g; exact ⟨n,h.trans k⟩
 | arr _ _ _ j => exact fun y q => j (liftRed (ap · y) Step.left h) (g y q)

lemma recGood (A) : Good (A ⟹ (N ⟹ A ⟹ A) ⟹ N ⟹ A) recu := by
 intro m hm f hf x hx
 obtain ⟨n,r⟩ := hx
 apply backwards A (liftRed (R m f) Step.right r)
 clear r
 induction n with
 | zero => exact backwards A (.single (.rz ..)) hm
 | succ n i => exact backwards A (.single (.rsu ..)) (hf (num n) ⟨n,.refl⟩ _ i)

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

lemma stopNum (n) {x} (e : Step (num n) x) : False := by
 induction n generalizing x with
 | zero => cases e
 | succ n i =>
   cases e with
   | left h => cases h
   | right h => exact i h

lemma fixedNum (n) {x} (h : Red (num n) x) : num n = x := by
 induction h with
 | refl => rfl
 | tail _ e i => subst_vars; exact (stopNum n e).elim

lemma numInj : Function.Injective num := by
 intro n m h
 induction n generalizing m with
 | zero => cases m <;> simp_all [num,S]
 | succ n i =>
   cases m with
   | zero => cases h
   | succ m => exact congrArg Nat.succ (i (T.ap.inj h).2)

/-- logic.lambda.system-t.proof (a), reducibility and uniqueness by parallel steps. -/
theorem numeral {x} (d : Has [] x N) : ∃! n, Red x (num n) := by
 have g := goodSub d v (by simp)
 rw [sid] at g
 obtain ⟨n,r⟩ := g
 refine ⟨n,r,?_⟩
 intro m q
 obtain ⟨_,u,w⟩ := confluent q r
 exact numInj ((fixedNum m u).trans (fixedNum n w).symm)

def body (g n : T) := R (ap g (num 1)) (lam (lam (ap (ren Nat.succ (ren Nat.succ g)) (v 0)))) n
def iter := lam (lam (body (v 1) (v 0)))
def G (n : T) := R succ (lam iter) n
def program := lam (G (v 0))

lemma typed : Has [] program (N ⟹ N ⟹ N) := by
 apply Has.abs
 refine .app (.app (.app (.recursor (A := N ⟹ N)) .sc) (.abs ?_)) (.var rfl)
 refine .abs (.abs (.app (.app (.app (.recursor (A := N)) ?_) ?_) (.var rfl)))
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

def row (m n : ℕ) := R (ap (G (num m)) (num 1))
 (lam (lam (ap (G (num m)) (v 0)))) (num n)

lemma unfoldRow (m n) : Red (ap (G (num (m+1))) (num n)) (row m n) := by
 refine .head (.left (.rsu ..)) (.head (.left (.left (.beta ..))) ?_)
 change Red (ap (ap iter (G (num m))) (num n)) _
 refine .head (.left (.beta ..)) (.head (.beta ..) ?_)
 change Red (R (ap (inst (ren Nat.succ (G (num m))) (num n)) (num 1))
   (lam (lam (ap (sub (liftS (liftS (cons (num n) v)))
     (ren Nat.succ (ren Nat.succ (ren Nat.succ (G (num m)))))) (v 0)))) (num n)) _
 simp only [renG,subG,inst]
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

/-- logic.lambda.system-t.proof (b), the displayed higher-type recursor computes
Ackermann. Non-primitive-recursiveness is the cited external fact. -/
theorem ackProgram : Has [] program (N ⟹ N ⟹ N) ∧
 (∀ m n, Red (ap (ap program (num m)) (num n)) (num (ack m n))) ∧ ¬ Primrec₂ ack :=
 ⟨typed,fun m n => .head (.left (.beta ..)) (rows m n),not_primrec₂_ack⟩

-- Arguments are stored newest first, so recursion adds the counter at index 0.
abbrev Vec (k : ℕ) := Fin k → ℕ
inductive PR : {k : ℕ} → (Vec k → ℕ) → Prop
 | z (k) : PR (k := k) (fun _ => 0)
 | sc : PR (k := 1) (fun x => x 0 + 1)
 | proj {k} (i : Fin k) : PR (fun x => x i)
 | comp {k l} {f : Vec l → ℕ} (g : Fin l → Vec k → ℕ) :
    PR f → (∀ i, PR (g i)) → PR (fun x => f (fun i => g i x))
 | recN {k} {g : Vec k → ℕ} {h : Vec (k+2) → ℕ} : PR g → PR h →
    PR (k := k+1) (fun x => Nat.rec (g (Fin.tail x))
      (fun i y => h (Fin.cons y (Fin.cons i (Fin.tail x)))) (x 0))

lemma substTyped {Γ Δ : List Ty} {x A} (d : Has Γ x A) (σ : ℕ → T)
 (ok : ∀ (i : ℕ) B, Γ[i]? = some B → Has Δ (σ i) B) : Has Δ (sub σ x) A := by
 induction d generalizing Δ σ with
 | z => exact .z
 | sc => exact .sc
 | recursor => exact .recursor
 | var e => exact ok _ _ e
 | app _ _ i j => exact .app (i _ ok) (j _ ok)
 | abs _ i =>
   apply Has.abs
   apply i
   intro k X e
   cases k with
   | zero => exact .var e
   | succ k =>
     have shift {G H : List Ty} {u U} (h : Has G u U) (r : ℕ → ℕ)
         (l : ∀ (i : ℕ) B, G[i]? = some B → H[r i]? = some B) : Has H (ren r u) U := by
       induction h generalizing H r with
       | z => exact .z
       | sc => exact .sc
       | recursor => exact .recursor
       | var m => exact .var (l _ _ m)
       | app _ _ j k => exact .app (j _ l) (k _ l)
       | abs _ j =>
         apply Has.abs
         apply j
         intro a B m
         cases a with
         | zero => exact m
         | succ => exact l _ _ m
     exact shift (ok k X e) Nat.succ (fun _ _ m => m)

abbrev ctx (k) := List.replicate k N
def rep {k} (f : Vec k → ℕ) (u : T) := Has (ctx k) u N ∧
 ∀ (x : Vec k) (σ : ℕ → T), (∀ i : Fin k, Red (σ i) (num (x i))) →
 Red (sub σ u) (num (f x))

lemma getCtx {k i : ℕ} {B} (e : (ctx k)[i]? = some B) : i < k ∧ N = B := by
 simpa [ctx,List.getElem?_eq_some_iff] using e

/-- logic.lambda.system-t.proof (b), simultaneous representation with parameters. -/
theorem compilePR {k} {f : Vec k → ℕ} (d : PR f) : ∃ u, rep f u := by
 induction d with
 | z => exact ⟨zero,.z,fun _ _ _ => .refl⟩
 | sc => exact ⟨S (v 0),.app .sc (.var rfl),fun _ _ e => liftRed S Step.right (e 0)⟩
 | proj i =>
   exact ⟨v i,.var (by simp [ctx]),fun _ _ e => e i⟩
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
 | @recN k g h _ _ i j =>
   obtain ⟨u,hu,ru⟩ := i
   obtain ⟨w,hw,rw'⟩ := j
   let τ := cons (v 0) (cons (v 1) (fun n => v (n+3)))
   let b := sub τ w
   let m := ren Nat.succ u
   have hm : Has (ctx (k+1)) m N := by
     have e : sub (v ∘ Nat.succ) u = m := by rw [← sr,sid]
     rw [← e]
     apply substTyped hu
     intro n B q
     obtain ⟨l,rfl⟩ := getCtx q
     exact .var (by simp [ctx,l])
   have hb : Has (N :: N :: ctx (k+1)) b N := by
     apply substTyped hw
     intro n B q
     obtain ⟨l,rfl⟩ := getCtx q
     cases n with
     | zero => exact .var rfl
     | succ n =>
       cases n with
       | zero => exact .var rfl
       | succ n =>
         change Has _ (v (n+3)) _
         apply Has.var
         change (ctx (k+1))[n+1]? = some N
         simp [ctx,List.getElem?_eq_some_iff]; omega
   refine ⟨R m (lam (lam b)) (v 0),.app (.app (.app (.recursor (A := N)) hm)
     (.abs (.abs hb))) (.var (by simp [ctx])),?_⟩
   intro x σ e
   let F := sub σ (lam (lam b))
   apply (liftRed (R (sub σ m) F) Step.right (e 0)).trans
   dsimp only
   generalize x 0 = n
   induction n with
   | zero =>
     apply Relation.ReflTransGen.head (.rz ..)
     unfold m
     rw [sr]
     exact ru (Fin.tail x) (σ ∘ Nat.succ) (fun i => e i.succ)
   | succ n ih =>
     let y := R (sub σ m) F (num n)
     apply Relation.ReflTransGen.head (.rsu ..)
     change Red (ap (ap (lam (sub (liftS σ) (lam b))) (num n)) y) _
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

-- One natural number selects a redex. Invalid paths are identity moves.
def root : T → T
 | ap (lam x) y => inst x y
 | ap (ap (ap recu m) _) zero => m
 | ap (ap (ap recu m) f) (ap succ n) => ap (ap f n) (R m f n)
 | x => x

lemma rootRed (x) : Red x (root x) := by
 unfold root
 split
 · exact .single (.beta ..)
 · exact .single (.rz ..)
 · exact .single (.rsu ..)
 · exact .refl

def move : T → ℕ → T
 | x, 0 => root x
 | ap x y, k+1 =>
   if k.unpair.1 = 0 then ap (move x k.unpair.2) y else ap x (move y k.unpair.2)
 | lam x, k+1 => lam (move x k)
 | x, _+1 => x
termination_by structural x _ => x

lemma moveRed (x k) : Red x (move x k) := by
 induction x generalizing k with
 | ap x y i j =>
   cases k with
   | zero => exact rootRed _
   | succ k =>
     rw [move]; split
     · exact liftRed (ap · _) Step.left (i _)
     · exact liftRed (ap _) Step.right (j _)
 | lam x i =>
   cases k with
   | zero => exact rootRed _
   | succ k => exact liftRed lam Step.abs (i k)
 | _ => cases k <;> exact rootRed _

lemma selectStep (h : Step a b) : ∃ k, move a k = b := by
 induction h with
 | beta | rz | rsu => exact ⟨0,rfl⟩
 | abs _ i => obtain ⟨k,rfl⟩ := i; exact ⟨k+1,rfl⟩
 | left _ i =>
   obtain ⟨k,rfl⟩ := i
   exact ⟨Nat.pair 0 k + 1,by simp [move]⟩
 | right _ i =>
   obtain ⟨k,rfl⟩ := i
   exact ⟨Nat.pair 1 k + 1,by simp [move]⟩

lemma traceRed (x) (l : List ℕ) : Red x (l.foldl move x) := by
 induction l generalizing x with
 | nil => exact .refl
 | cons k _ i => exact (moveRed x k).trans (i _)

lemma traceExists (r : Red a b) : ∃ l : List ℕ, l.foldl move a = b := by
 induction r with
 | refl => exact ⟨[],rfl⟩
 | tail _ e i =>
   obtain ⟨l,rfl⟩ := i
   obtain ⟨k,rfl⟩ := selectStep e
   exact ⟨l ++ [k],by simp⟩

def traceAt (k : ℕ) := (Encodable.decode k.unpair.1 : Option (List ℕ)).getD []
def hit (x : T) (k : ℕ) := (traceAt k).foldl move x = num k.unpair.2
instance (x k) : Decidable (hit x k) := by unfold hit; infer_instance

lemma terminates {x} (d : Has [] x N) : ∃ k, hit x k := by
 obtain ⟨n,r,_⟩ := numeral d
 obtain ⟨l,e⟩ := traceExists r
 exact ⟨Nat.pair (Encodable.encode l) n,by simp [hit,traceAt,e]⟩

def value {x} (d : Has [] x N) := (Nat.find (terminates d)).unpair.2
lemma valueRed {x} (d : Has [] x N) : Red x (num (value d)) := by
 have e := Nat.find_spec (terminates d)
 unfold hit at e
 unfold value
 exact (congrArg (Red x) e).mp (traceRed _ _)

lemma numTyped (n) : Has [] (num n) N := by
 induction n with
 | zero => exact .z
 | succ _ i => exact .app .sc i
abbrev Unary := {x // Has [] x (N ⟹ N)}
def run (f : Unary) (n) := value (Has.app f.property (numTyped n))

/-- logic.lambda.system-t.proof (a), executable search over finite traces. -/
theorem runCorrect (f : Unary) (n) : Red (ap f.val (num n)) (num (run f n)) :=
 valueRed (Has.app f.property (numTyped n))

-- An annotated derivation tree is decoded from a natural number.
inductive Tree where
 | leaf
 | node (tag : ℕ) (l r : Tree)
open Arche.Lessons.Lambda.SystemT.Tree
def decodeTree : ℕ → Tree
 | 0 => leaf
 | k+1 => node k.unpair.1 (decodeTree k.unpair.2.unpair.1) (decodeTree k.unpair.2.unpair.2)
termination_by k => k
decreasing_by
 all_goals
   have a := Nat.unpair_right_le k
   have b := Nat.unpair_left_le k.unpair.2
   have c := Nat.unpair_right_le k.unpair.2
   omega

def code : Tree → ℕ
 | leaf => 0
 | node n l r => Nat.pair n (Nat.pair (code l) (code r)) + 1
lemma decodeCode (x) : decodeTree (code x) = x := by
 induction x with
 | leaf => rw [code,decodeTree]
 | node _ _ _ i j => rw [code,decodeTree]; simp [i,j]

def ty : Tree → Ty
 | leaf => N
 | node _ l r => arr (ty l) (ty r)
def ann : Ty → Tree
 | N => leaf
 | arr A B => node 0 (ann A) (ann B)
@[simp] lemma typeAnn (A) : ty (ann A) = A := by induction A <;> simp_all [ty,ann]

abbrev Checked (Γ : List Ty) (A : Ty) := {x // Has Γ x A}
def parse (Γ : List Ty) (A : Ty) : Tree → Option (Checked Γ A)
 | leaf => if e : N = A then some ⟨zero,e ▸ Has.z⟩ else none
 | node 0 _ _ => if e : (N ⟹ N) = A then some ⟨succ,e ▸ Has.sc⟩ else none
 | node 1 l _ =>
    let B := ty l
    if e : (B ⟹ (N ⟹ B ⟹ B) ⟹ N ⟹ B) = A then
      some ⟨recu,e ▸ (Has.recursor (A := B))⟩ else none
 | node 2 leaf _ => none
 | node 2 (node _ l x') r => do
    let x ← parse Γ (ty l ⟹ A) x'
    let y ← parse Γ (ty l) r
    return ⟨ap x.val y.val,.app x.property y.property⟩
 | node 3 l _ =>
    match A with
    | N => none
    | arr B C => (parse (B :: Γ) C l).map fun x => ⟨lam x.val,.abs x.property⟩
 | node (n+4) _ _ => if e : Γ[n]? = some A then some ⟨v n,.var e⟩ else none

lemma completeParse {Γ A x} (d : Has Γ x A) :
 ∃ z, parse Γ A z = some ⟨x,d⟩ := by
 induction d with
 | @var _ i _ e => exact ⟨node (i+4) leaf leaf,by simp [parse,e]⟩
 | z => exact ⟨leaf,by simp [parse]⟩
 | sc => exact ⟨node 0 leaf leaf,by simp [parse]⟩
 | @recursor _ B => exact ⟨node 1 (ann B) leaf,by simp [parse]⟩
 | abs _ i =>
   obtain ⟨l,e⟩ := i
   exact ⟨node 3 l leaf,by simp [parse,e]⟩
 | @app _ _ _ B _ _ _ i j =>
   obtain ⟨l,e⟩ := i
   obtain ⟨r,h⟩ := j
   exact ⟨node 2 (node 0 (ann B) l) r,by
     have et := typeAnn B
     rw [parse]
     generalize ann B = t at *
     subst B
     simp [e,h]⟩

def enumerate (n : ℕ) : Unary := (parse [] (N ⟹ N) (decodeTree n)).getD ⟨succ,.sc⟩
lemma covers : Function.Surjective enumerate := by
 rintro ⟨x,d⟩
 obtain ⟨z,e⟩ := completeParse d
 exact ⟨code z,by simp [enumerate,decodeCode,e]⟩

def diagonal (n : ℕ) := run (enumerate n) n + 1

/-- logic.lambda.system-t.proof (c), the executable diagonal escapes every term. -/
theorem escapes (f : Unary) :
 ¬ ∀ n, Red (ap f.val (num n)) (num (diagonal n)) := by
 intro h
 obtain ⟨k,rfl⟩ := covers f
 have e := (numeral (Has.app (enumerate k).property (numTyped k))).unique
   (h k) (runCorrect (enumerate k) k)
 exact Nat.succ_ne_self _ e

def arrows : ℕ → Ty → Ty
 | 0, A => A
 | k+1, A => arrows k (N ⟹ A)
def bindAll : ℕ → T → T
 | 0, x => x
 | k+1, x => bindAll k (lam x)
def supply : (k : ℕ) → T → Vec k → T
 | 0, t, _ => t
 | k+1, t, x => ap (supply k t (Fin.tail x)) (num (x 0))
def env : (k : ℕ) → Vec k → ℕ → T
 | 0, _ => v
 | k+1, x => cons (num (x 0)) (env k (Fin.tail x))

lemma envAt {k} (x : Vec k) (i : Fin k) : env k x i = num (x i) := by
 induction k with
 | zero => exact Fin.elim0 i
 | succ k ih => exact Fin.cases rfl (fun j => ih (Fin.tail x) j) i

lemma closeTyped {k u A} (h : Has (ctx k) u A) : Has [] (bindAll k u) (arrows k A) := by
 induction k generalizing u A with
 | zero => exact h
 | succ k i => exact i (Has.abs h)

lemma supplyRed (k u x) : Red (supply k (bindAll k u) x) (sub (env k x) u) := by
 induction k generalizing u with
 | zero => simp [supply,bindAll,env,Relation.ReflTransGen.refl]
 | succ k ih =>
   apply (liftRed (ap · (num (x 0))) Step.left (ih (lam u) (Fin.tail x))).trans
   rw [sub]
   apply Relation.ReflTransGen.head (.beta ..)
   rw [plug]
   exact .refl

/-- logic.lambda.system-t.proof (b), closed terms for every arity. -/
theorem primitive {k} {f : Vec k → ℕ} (d : PR f) :
 ∃ u, Has [] u (arrows k N) ∧ ∀ x, Red (supply k u x) (num (f x)) := by
 obtain ⟨u,h,r⟩ := compilePR d
 exact ⟨_,closeTyped h,fun x => (supplyRed k u x).trans
   (r x _ (fun i => by rw [envAt]))⟩

/-- logic.lambda.system-t.proof. Computation is witnessed by executable functions
run and diagonal, without a separate Partrec encoding theorem. -/
theorem systemT :
 (∀ x, Has [] x N → ∃! n, Red x (num n)) ∧
 (∀ f n, Red (ap (f : Unary).val (num n)) (num (run f n))) ∧
 (∀ k (f : Vec k → ℕ), PR f →
   ∃ u, Has [] u (arrows k N) ∧ ∀ x, Red (supply k u x) (num (f x))) ∧
 (Has [] program (N ⟹ N ⟹ N) ∧
 (∀ m n, Red (ap (ap program (num m)) (num n)) (num (ack m n))) ∧ ¬ Primrec₂ ack) ∧
 (∀ f : Unary, ¬ ∀ n, Red (ap f.val (num n)) (num (diagonal n))) :=
 ⟨fun _ => numeral,runCorrect,fun _ _ => primitive,ackProgram,escapes⟩
end Arche.Lessons.Lambda.SystemT
