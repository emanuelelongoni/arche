import Mathlib

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace Arche.Lessons.Monads.Varieties

universe u
variable {S : Type u} {n : S → ℕ}
inductive Term (n : S → ℕ) (X : Type u)
  | leaf (x : X)
  | node (s : S) (args : Fin (n s) → Term n X)

abbrev Ops (n : S → ℕ) (X : Type u) := ∀ s, (Fin (n s) → X) → X
variable {X Y V : Type u}

def eval (o : Ops n Y) (f : X → Y) : Term n X → Y
  | .leaf x => f x
  | .node s a => o s fun i => eval o f (a i)

def Respects (o : Ops n X) (p : Ops n Y) (f : X → Y) :=
  ∀ s a, f (o s a) = p s (f ∘ a)

lemma transport {o : Ops n X} {p : Ops n Y} {f : X → Y} (h : Respects o p f)
    (a : V → X) (t : Term n V) : f (eval o a t) = eval p (f ∘ a) t := by
  induction t with
  | leaf => rfl
  | node s args ih =>
    rw [eval, eval, h]
    exact congrArg (p s) (funext ih)

structure Model (E : Set (Σ W : Type u, Term n W × Term n W)) where
  carrier : Type u
  op : Ops n carrier
  law : ∀ e ∈ E, ∀ a, eval op a e.2.1 = eval op a e.2.2

variable {E : Set (Σ W : Type u, Term n W × Term n W)}
instance : Category (Model E) where
  Hom A B := {f : A.carrier → B.carrier // Respects A.op B.op f}
  id A := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨g.val ∘ f.val, fun s a => by
    rw [Function.comp_apply, f.property s, g.property s]; rfl⟩

def U (E : Set (Σ W : Type u, Term n W × Term n W)) : Model E ⥤ Type u where
  obj A := A.carrier
  map f := TypeCat.ofHom f.val

def semantics (E : Set (Σ W : Type u, Term n W × Term n W)) (X : Type u) : Setoid (Term n X) where
  r t t' := ∀ (M : Model E) (f : X → M.carrier), eval M.op f t = eval M.op f t'
  iseqv := ⟨fun _ _ _ => rfl, fun h M f => (h M f).symm,
    fun h k M f => (h M f).trans (k M f)⟩

abbrev Q (E : Set (Σ W : Type u, Term n W × Term n W)) (X : Type u) := Quotient (semantics E X)

def opsQ (E : Set (Σ W : Type u, Term n W × Term n W)) (X : Type u) : Ops n (Q E X) :=
  fun s a => Quotient.mk _ (.node s (Quotient.out ∘ a))

def extend (M : Model E) (f : X → M.carrier) : Q E X → M.carrier :=
  Quotient.lift (eval M.op f) (fun _ _ h => h M f)

lemma respectsExtend (M : Model E) (f : X → M.carrier) :
    Respects (opsQ E X) M.op (extend M f) := by
  intro s a
  change M.op s (fun i => extend M f (Quotient.mk _ (a i).out)) = _
  simp [Function.comp_def]

def free (E : Set (Σ W : Type u, Term n W × Term n W)) (X : Type u) : Model E where
  carrier := Q E X
  op := opsQ E X
  law e he a := by
    suffices sep : ∀ x y : Q E X, (∀ (M : Model E) f, extend M f x = extend M f y) → x = y by
      apply sep
      intro M f
      rw [transport (respectsExtend M f), transport (respectsExtend M f), M.law e he]
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact fun h => Quotient.sound h

def bij (E : Set (Σ W : Type u, Term n W × Term n W)) (X : Type u) (M : Model E) :
    (free E X ⟶ M) ≃ (X ⟶ (U E).obj M) where
  toFun k := TypeCat.ofHom fun x => k.val (Quotient.mk _ (.leaf x))
  invFun f := ⟨extend M f, respectsExtend M f⟩
  left_inv k := by
    apply Subtype.ext
    funext q
    change Q E X at q
    induction q using Quotient.inductionOn with
    | _ t =>
      let f : X → M.carrier := fun x => k.val (Quotient.mk _ (.leaf x))
      change eval M.op f t = k.val (Quotient.mk _ t)
      induction t with
      | leaf => rfl
      | node s a ih =>
        let b : Fin (n s) → Q E X := fun i => Quotient.mk _ (a i)
        have eq : Quotient.mk (semantics E X) (.node s a) = opsQ E X s b := by
          apply Quotient.sound
          intro N g
          exact congrArg (N.op s) (funext fun i =>
            congrArg (extend N g) (Quotient.out_eq (b i)).symm)
        rw [eq, eval, ← show (free E X).op = opsQ E X from rfl, k.property]
        exact congrArg (M.op s) (funext ih)
  right_inv _ := rfl

def adj (E : Set (Σ W : Type u, Term n W × Term n W)) :=
  Adjunction.adjunctionOfEquivLeft (G := U E) (F_obj := free E) (bij E)
    (by intros; rfl)

/-- cat.monads.varieties.proof. Semantic free terms, reflection by
injectivity and operations descended using the two sections. -/
theorem monadic (E : Set (Σ W : Type u, Term n W × Term n W)) : Nonempty (MonadicRightAdjoint (U E)) := by
  let G := U E
  let ad := adj E
  have reflect : G.ReflectsIsomorphisms := by
    constructor
    intro A B k hk
    let e := Equiv.ofBijective k.val ((isIso_iff_bijective (G.map k)).mp hk)
    have h : Respects B.op A.op e.symm := by
      intro s b
      apply e.injective
      rw [e.apply_symm_apply]
      change _ = k.val _
      rw [k.property s]
      exact congrArg (B.op s) (funext fun i => (e.apply_symm_apply (b i)).symm)
    exact ⟨⟨⟨e.symm,h⟩, Subtype.ext (funext e.symm_apply_apply),
      Subtype.ext (funext e.apply_symm_apply)⟩⟩
  have pair : ∀ {A B : Model E} (g f : A ⟶ B), G.IsSplitPair g f →
      HasCoequalizer g f ∧ Nonempty (PreservesColimit (parallelPair g f) G) := by
    intro A B g f d
    obtain ⟨Z,h,⟨r⟩⟩ := d.splittable
    let s : Z → B.carrier := r.rightSection
    let t : B.carrier → A.carrier := r.leftSection
    have hs (z : Z) : h (s z) = z := ConcreteCategory.congr_hom r.rightSection_π z
    have ft (b : B.carrier) : f.val (t b) = b := ConcreteCategory.congr_hom r.leftSection_bottom b
    have gt (b : B.carrier) : g.val (t b) = s (h b) := ConcreteCategory.congr_hom r.leftSection_top b
    have eq (x : A.carrier) : h (g.val x) = h (f.val x) := ConcreteCategory.congr_hom r.condition x
    let o : Ops n Z := fun w z => h (B.op w (s ∘ z))
    have hh : Respects B.op o h := by
      intro w b
      let x := A.op w (t ∘ b)
      have fx : f.val x = B.op w b := (f.property w _).trans
        (congrArg (B.op w) (funext fun i => ft (b i)))
      have gx : g.val x = B.op w (s ∘ h ∘ b) := (g.property w _).trans
        (congrArg (B.op w) (funext fun i => gt (b i)))
      rw [← fx, ← eq, gx]
    let M : Model E := ⟨Z,o,by
      intro e he a
      have l := congrArg h (B.law e he (s ∘ a))
      rw [transport hh, transport hh, show (⇑h ∘ s ∘ a) = a from funext fun i => hs (a i)] at l
      exact l⟩
    let q : B ⟶ M := ⟨h,hh⟩
    have cond : g ≫ q = f ≫ q := Subtype.ext (funext eq)
    let col : IsColimit (Cofork.ofπ q cond) := Cofork.IsColimit.mk' _ fun c => by
      let k := c.π
      let l := k.val ∘ s
      have fac (b : B.carrier) : l (h b) = k.val b := by
        have a : k.val (g.val (t b)) = k.val (f.val (t b)) :=
          congrFun (congrArg Subtype.val c.condition) (t b)
        rwa [gt, ft] at a
      have hl : Respects M.op c.pt.op l := by
        intro w z
        exact (fac (B.op w (s ∘ z))).trans (k.property w _)
      refine ⟨⟨l,hl⟩, Subtype.ext (funext fac), ?_⟩
      intro m hm
      apply Subtype.ext
      funext z
      have a : m.val (h (s z)) = k.val (s z) :=
        congrFun (congrArg Subtype.val hm) (s z)
      rwa [hs] at a
    refine ⟨⟨⟨_,col⟩⟩, ⟨preservesColimit_of_preserves_colimit_cocone col ?_⟩⟩
    exact (isColimitMapCoconeCoforkEquiv G cond).symm r.isCoequalizer

  have existsQ : CategoryTheory.Monad.HasCoequalizerOfIsSplitPair G :=
    ⟨fun f g d => (pair f g d).1⟩
  let preserves : CategoryTheory.Monad.PreservesColimitOfIsSplitPair G :=
    ⟨fun f g d => Classical.choice (pair f g d).2⟩
  exact ⟨CategoryTheory.Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms ad⟩

