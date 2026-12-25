import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Common

/-!
# What univalence gives and what it forbids

Certificate for `logic.typed.univalence.proof`.

In Lean two proofs of an equation are equal. A type of equations with a rule J for *all* families of
Lean types would be Lean's own equality, and a universe with it could not be univalent. So the rule J
is a hypothesis here for a class of *admissible* families only, as in the reading by groupoids
(`logic.typed.groupoids`). `SmallSets.reading` shows that all hypotheses hold together.
-/

namespace Arche.Lessons.First.W1Types.Univalence

universe u v w t

/-! ### The definitions of `logic.typed.equivalence` -/

/-- `f` is an equivalence: there are `g` and `h` with `g (f a) = a` and `f (h b) = b`. -/
def IsEqv {A : Type u} {B : Type v} (f : A → B) : Prop :=
  (∃ g : B → A, ∀ a, g (f a) = a) ∧ ∃ h : B → A, ∀ b, f (h b) = b

/-- `A ≃ B`, the type of all equivalences with their data -/
@[ext] structure Eqv (A : Type u) (B : Type v) where
  f : A → B
  g : B → A
  h : B → A
  gf : ∀ a, g (f a) = a
  fh : ∀ b, f (h b) = b

/-- The identity is an equivalence. -/
def Eqv.id (A : Type u) : Eqv A A := ⟨fun a => a, fun a => a, fun a => a, fun _ => rfl, fun _ => rfl⟩

/-- `g` and `h` are the same function. -/
lemma Eqv.g_eq_h {A : Type u} {B : Type v} (e : Eqv A B) : e.g = e.h :=
  funext fun b => by rw [← e.gf (e.h b), e.fh]

/-- Equivalences with the same function are equal. -/
lemma Eqv.ext_f {A : Type u} {B : Type v} {e e' : Eqv A B} (h : e.f = e'.f) : e = e' := by
  have k : e.g = e'.g := funext fun b => by
    rw [← e'.fh b, ← h, e.gf, h, e'.g_eq_h, e'.fh]
  exact Eqv.ext h k (by rw [← e.g_eq_h, ← e'.g_eq_h, k])

/-- The operations `X × X → X` -/
abbrev Op (X : Type v) : Type v := X × X → X

/-! ### A universe with a rule J for admissible families -/

/-- A universe `U` of names of types, with a type `Id A B` of equations between names. `Adm C d`
is the type of the ways in which `C` is an admissible family over the triples `(A, B, p)` and `d` an
admissible element over the triples `(A, A, refl)`. `Fam F` is the same for families over `U`, and
`Inv P` says that the statement `P` about triples is admissible. -/
structure Reading where
  U : Type u
  El : U → Type v
  Id : U → U → Type w
  refl : ∀ A, Id A A
  /-- the admissible families of types over the triples -/
  Adm : (C : ∀ A B, Id A B → Type v) → (∀ A, C A A (refl A)) → Type t
  /-- the rule J -/
  J : ∀ {C d}, Adm C d → ∀ {A B} (p : Id A B), C A B p
  /-- and what it computes -/
  J_refl : ∀ {C d} (c : Adm C d) A, J c (refl A) = d A
  /-- the admissible statements about triples -/
  Inv : (∀ A B, Id A B → Prop) → Prop
  /-- the rule J for statements -/
  J_stat : ∀ {P : ∀ A B, Id A B → Prop}, Inv P → (∀ A, P A A (refl A)) → ∀ {A B} p, P A B p
  /-- the admissible families of types over `U` -/
  Fam : (U → Type v) → Type t
  /-- The family of all types in `U` is admissible. -/
  elFam : Fam El
  /-- With `F` the family of the operations on `F` is admissible. -/
  opFam : ∀ {F}, Fam F → Fam fun X => Op (F X)
  /-- With `F` the family `F A → F B` is admissible, and the identity is an element. -/
  admTr : ∀ {F}, Fam F → Adm (fun A B _ => F A → F B) fun _ a => a
  /-- The family `El A ≃ El B` is admissible, and the identity is an element. -/
  admEqv : Adm (fun A B _ => Eqv (El A) (El B)) fun A => Eqv.id (El A)
  /-- "The function of `eqv p` is the transport" is an admissible statement. -/
  invEqv : Inv fun _ _ p => (J admEqv p).f = J (admTr elFam) p
  /-- "The operation carried over fits the transport" is an admissible statement. -/
  invOp : Inv fun A _ p => ∀ (m : Op (El A)) a a',
    J (admTr (opFam elFam)) p m (J (admTr elFam) p a, J (admTr elFam) p a') =
      J (admTr elFam) p (m (a, a'))

namespace Reading
variable (R : Reading.{u, v, w, t})

/-- The transport `F(A) → F(B)` along `p` for the family `F` -/
def tr {F : R.U → Type v} (c : R.Fam F) {A B : R.U} (p : R.Id A B) : F A → F B := R.J (R.admTr c) p

lemma tr_refl {F : R.U → Type v} (c : R.Fam F) (A : R.U) (a : F A) : R.tr c (R.refl A) a = a :=
  congrFun (R.J_refl (R.admTr c) A) a

/-- The function `eqv : (A = B) → (A ≃ B)`, given by J and `eqv refl = id` -/
def eqv {A B : R.U} (p : R.Id A B) : Eqv (R.El A) (R.El B) := R.J R.admEqv p

/-- `logic.typed.equivalence`: as a function, `eqv p` is the transport. -/
lemma eqv_f {A B : R.U} (p : R.Id A B) : (R.eqv p).f = R.tr R.elFam p :=
  R.J_stat R.invEqv (fun A => by rw [R.J_refl, R.J_refl]; rfl) p

/-- The universe is univalent: `eqv` is itself an equivalence for all `A` and `B`. -/
def Univalent : Prop := ∀ A B : R.U, IsEqv (R.eqv (A := A) (B := B))

variable {R}

/-- Step 1. -/
theorem step1 (ua : R.Univalent) {A B : R.U} (e : Eqv (R.El A) (R.El B)) :
    ∃ p : R.Id A B, ∀ a, R.tr R.elFam p a = e.f a := by
  obtain ⟨_, k, hk⟩ := ua A B
  refine ⟨k e, fun a => ?_⟩
  rw [← R.eqv_f, hk e]

/-- Step 2, for every `p`: J reduces it to `refl`. -/
theorem step2 {A B : R.U} (p : R.Id A B) (m : Op (R.El A)) (a a' : R.El A) :
    R.tr (R.opFam R.elFam) p m (R.tr R.elFam p a, R.tr R.elFam p a') = R.tr R.elFam p (m (a, a')) := by
  refine R.J_stat R.invOp (fun A m a a' => ?_) p m a a'
  change R.tr (R.opFam R.elFam) (R.refl A) m (R.tr R.elFam _ a, R.tr R.elFam _ a') = R.tr R.elFam _ _
  rw [R.tr_refl (R.opFam R.elFam), R.tr_refl, R.tr_refl, R.tr_refl]

/-- Step 2, the equation of (b) -/
theorem step2_eq {A B : R.U} (m : Op (R.El A)) (e : Eqv (R.El A) (R.El B)) (p : R.Id A B)
    (hp : ∀ a, R.tr R.elFam p a = e.f a) (a a' : R.El A) :
    R.tr (R.opFam R.elFam) p m (e.f a, e.f a') = e.f (m (a, a')) := by
  rw [← hp, ← hp, ← hp]
  exact step2 p m a a'

/-- Step 2, the commutative law: every element of `B` is some `f a`. -/
theorem step2_comm {A B : R.U} (m : Op (R.El A)) (e : Eqv (R.El A) (R.El B)) (p : R.Id A B)
    (hp : ∀ a, R.tr R.elFam p a = e.f a) (hm : ∀ a a', m (a, a') = m (a', a)) (b b' : R.El B) :
    R.tr (R.opFam R.elFam) p m (b, b') = R.tr (R.opFam R.elFam) p m (b', b) := by
  rw [← e.fh b, ← e.fh b', step2_eq m e p hp, hm, ← step2_eq m e p hp]

/-- Step 2, the associative law -/
theorem step2_assoc {A B : R.U} (m : Op (R.El A)) (e : Eqv (R.El A) (R.El B)) (p : R.Id A B)
    (hp : ∀ a, R.tr R.elFam p a = e.f a)
    (hm : ∀ a a' a'', m (m (a, a'), a'') = m (a, m (a', a''))) (b b' b'' : R.El B) :
    R.tr (R.opFam R.elFam) p m (R.tr (R.opFam R.elFam) p m (b, b'), b'') =
      R.tr (R.opFam R.elFam) p m (b, R.tr (R.opFam R.elFam) p m (b', b'')) := by
  rw [← e.fh b, ← e.fh b', ← e.fh b'']
  simp only [step2_eq m e p hp, hm]

/-- The exchange of the two truth values, carried to a type with exactly the elements `tt`, `ff` -/
def swap {T : Type v} (b : Bool ≃ T) : Eqv T T where
  f x := b (!b.symm x)
  g x := b (!b.symm x)
  h x := b (!b.symm x)
  gf x := by simp
  fh x := by simp

/-- Step 3. -/
theorem step3 (ua : R.Univalent) (two : R.U) (b : Bool ≃ R.El two) :
    ∃ p : R.Id two two, R.tr R.elFam p (b true) = b false ∧ (p = R.refl two → False) := by
  obtain ⟨p, hp⟩ := step1 ua (swap b)
  have h : R.tr R.elFam p (b true) = b false := by rw [hp]; simp [swap]
  refine ⟨p, h, fun e => ?_⟩
  rw [e, R.tr_refl] at h
  exact Bool.noConfusion (b.injective h)

end Reading

/-! ### An instance: the subsets of `ℕ` with the bijections between them -/

namespace SmallSets

/-- A family of sets over the groupoid of the triples `(A, B, q)`, where `q : A ≃ B` is a bijection,
with an element `d` over the triples `(A, A, id)`. An arrow from `(A, B, q)` to `(A', B', q')` is a
pair `(r, s)` of bijections with `s ∘ q = q' ∘ r`. -/
structure Functorial (C : ∀ A B : Set ℕ, (A ≃ B) → Type) (d : ∀ A, C A A (Equiv.refl A)) where
  act : ∀ {A B A' B' : Set ℕ} {q : A ≃ B} {q' : A' ≃ B'} (r : A ≃ A') (s : B ≃ B'),
    q.trans s = r.trans q' → C A B q → C A' B' q'
  act_id : ∀ {A B : Set ℕ} (q : A ≃ B) (x : C A B q),
    act (Equiv.refl A) (Equiv.refl B) rfl x = x
  act_comp : ∀ {A B A' B' A'' B'' : Set ℕ} {q : A ≃ B} {q' : A' ≃ B'} {q'' : A'' ≃ B''}
    (r : A ≃ A') (s : B ≃ B') (r' : A' ≃ A'') (s' : B' ≃ B'') (h : q.trans s = r.trans q')
    (h' : q'.trans s' = r'.trans q'') (h'' : q.trans (s.trans s') = (r.trans r').trans q'')
    (x : C A B q), act (r.trans r') (s.trans s') h'' x = act r' s' h' (act r s h x)
  elt : ∀ {A A' : Set ℕ} (r : A ≃ A'), act r r rfl (d A) = d A'

/-- A family of sets over the groupoid of the subsets of `ℕ` -/
structure Functor (F : Set ℕ → Type) where
  map : ∀ {A B : Set ℕ}, (A ≃ B) → F A → F B
  map_id : ∀ {A : Set ℕ} (x : F A), map (Equiv.refl A) x = x
  map_comp : ∀ {A B C : Set ℕ} (q : A ≃ B) (r : B ≃ C) (x : F A), map (q.trans r) x = map r (map q x)

/-- `logic.typed.groupoids` (a): the rule J. The element at `(A, B, q)` is `d(A)`, moved along the
arrow `(id, q)` from `(A, A, id)`. -/
def J {C : ∀ A B : Set ℕ, (A ≃ B) → Type} {d} (c : Functorial C d) {A B : Set ℕ} (q : A ≃ B) :
    C A B q := c.act (Equiv.refl A) q rfl (d A)

/-- The sets themselves -/
def elF : Functor fun A => A where
  map q := q
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The operations on the sets of a family -/
def opF {F : Set ℕ → Type} (c : Functor F) : Functor fun A => Op (F A) where
  map q m x := c.map q (m (c.map q.symm x.1, c.map q.symm x.2))
  map_id m := by funext x; simp [c.map_id]
  map_comp q r m := by funext x; simp [c.map_comp]

/-- The maps between the sets of a family -/
def trF {F : Set ℕ → Type} (c : Functor F) : Functorial (fun A B _ => F A → F B) fun _ a => a where
  act r s _ f x := c.map s (f (c.map r.symm x))
  act_id _ f := by funext x; simp [c.map_id]
  act_comp r s r' s' _ _ _ f := by funext x; simp [c.map_comp]
  elt r := by
    funext x
    rw [← c.map_comp, Equiv.symm_trans_self, c.map_id]

/-- The equivalences between the sets -/
def eqvF : Functorial (fun A B _ => Eqv A B) fun A => Eqv.id A where
  act r s _ e :=
    ⟨fun x => s (e.f (r.symm x)), fun y => r (e.g (s.symm y)), fun y => r (e.h (s.symm y)),
      fun x => by simp [e.gf], fun y => by simp [e.fh]⟩
  act_id _ _ := rfl
  act_comp _ _ _ _ _ _ _ _ := rfl
  elt r := Eqv.ext_f (by funext x; simp [Eqv.id])

/-- A statement about the triples is admissible if the arrows keep it true. -/
def Invariant (P : ∀ A B : Set ℕ, (A ≃ B) → Prop) : Prop :=
  ∀ (A B A' B' : Set ℕ) (q : A ≃ B) (q' : A' ≃ B') (r : A ≃ A') (s : B ≃ B'),
    q.trans s = r.trans q' → P A B q → P A' B' q'

lemma J_tr {F : Set ℕ → Type} (c : Functor F) {A B : Set ℕ} (q : A ≃ B) : J (trF c) q = c.map q := by
  funext x
  change c.map q (c.map (Equiv.refl A).symm x) = c.map q x
  rw [Equiv.refl_symm, c.map_id]

/-- The universe of the subsets of `ℕ`: a proof of `A = B` is a bijection from `A` to `B`. -/
def reading : Reading.{0, 0, 0, 0} where
  U := Set ℕ
  El A := A
  Id A B := A ≃ B
  refl A := Equiv.refl A
  Adm := Functorial
  J c _ _ q := J c q
  J_refl c A := c.elt (Equiv.refl A)
  Inv := Invariant
  J_stat h k _ _ q := h _ _ _ _ _ _ (Equiv.refl _) q rfl (k _)
  Fam := Functor
  elFam := elF
  opFam := opF
  admTr := trF
  admEqv := eqvF
  invEqv _ _ _ _ _ q' _ _ _ _ := (J_tr elF q').symm
  invOp _ _ _ _ _ q' _ _ _ _ m a a' := by
    rw [J_tr, J_tr]
    change q' (m (q'.symm (q' a), q'.symm (q' a'))) = q' (m (a, a'))
    rw [q'.symm_apply_apply, q'.symm_apply_apply]

/-- In this universe the transport along a bijection, for the sets themselves, is this bijection. -/
theorem tr_eq {A B : Set ℕ} (q : A ≃ B) : reading.tr reading.elFam (A := A) (B := B) q = q :=
  J_tr elF q

/-- This universe is univalent. -/
theorem univalent : reading.Univalent := by
  intro (A : Set ℕ) (B : Set ℕ)
  -- the bijection that belongs to an equivalence
  let k (e : Eqv A B) : A ≃ B := ⟨e.f, e.g, e.gf, fun b => by rw [e.g_eq_h, e.fh]⟩
  have hf (q : A ≃ B) : (reading.eqv (A := A) (B := B) q).f = q :=
    (reading.eqv_f (A := A) (B := B) q).trans (tr_eq q)
  exact ⟨⟨k, fun q => Equiv.ext fun a => congrFun (hf q) a⟩, ⟨k, fun e => Eqv.ext_f (hf (k e))⟩⟩

/-- The set `{0, 1}` has exactly two elements. -/
def two : Bool ≃ ({0, 1} : Set ℕ) where
  toFun b := if b then ⟨0, .inl rfl⟩ else ⟨1, .inr rfl⟩
  invFun x := decide (x.1 = 0)
  left_inv b := by cases b <;> rfl
  right_inv x := by
    obtain ⟨x, rfl | rfl⟩ := x <;> simp

end SmallSets

/-! ### The theorem -/

/-- `logic.typed.univalence.proof`. Let `R` be a univalent universe.
(a) For each equivalence `e` from `A` to `B` there is `p : A = B` whose transport is `e`.
(b) If the transport along `p` is `e`, it carries each operation `m` on `A` to an operation `m'` on `B`
with `m' (e a, e a') = e (m (a, a'))`. If `m` is associative or commutative, so is `m'`.
(c) If `two` is in the universe, there is `p : two = two` that is different from `refl`, and so there
are two different proofs of an equation.
The last part says that there is a univalent universe that contains a type with two elements. -/
theorem univalence :
    (∀ R : Reading.{u, v, w, t}, R.Univalent →
      (∀ (A B : R.U) (e : Eqv (R.El A) (R.El B)),
        ∃ p : R.Id A B, ∀ a, R.tr R.elFam p a = e.f a) ∧
      (∀ (A B : R.U) (m : Op (R.El A)) (e : Eqv (R.El A) (R.El B)) (p : R.Id A B),
        (∀ a, R.tr R.elFam p a = e.f a) →
        ∃ m' : Op (R.El B), m' = R.tr (R.opFam R.elFam) p m ∧
          (∀ a a', m' (e.f a, e.f a') = e.f (m (a, a'))) ∧
          ((∀ a a' a'', m (m (a, a'), a'') = m (a, m (a', a''))) →
            ∀ b b' b'', m' (m' (b, b'), b'') = m' (b, m' (b', b''))) ∧
          ((∀ a a', m (a, a') = m (a', a)) → ∀ b b', m' (b, b') = m' (b', b))) ∧
      (∀ two : R.U, Nonempty (Bool ≃ R.El two) →
        (∃ p : R.Id two two, p = R.refl two → False) ∧
        ¬ ∀ (A B : R.U) (p q : R.Id A B), p = q)) ∧
    ∃ R : Reading.{0, 0, 0, 0}, R.Univalent ∧ ∃ two : R.U, Nonempty (Bool ≃ R.El two) := by
  refine ⟨fun R ua => ⟨fun A B e => Reading.step1 ua e, ?_, ?_⟩,
    SmallSets.reading, SmallSets.univalent, ({0, 1} : Set ℕ), ⟨SmallSets.two⟩⟩
  · intro A B m e p hp
    exact ⟨_, rfl, Reading.step2_eq m e p hp, Reading.step2_assoc m e p hp,
      Reading.step2_comm m e p hp⟩
  · rintro two ⟨b⟩
    obtain ⟨p, _, hp⟩ := Reading.step3 ua two b
    exact ⟨⟨p, hp⟩, fun h => hp (h _ _ _ _)⟩

end Arche.Lessons.First.W1Types.Univalence
