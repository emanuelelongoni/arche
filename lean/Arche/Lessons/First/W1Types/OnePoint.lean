import Arche.Lessons.TypesAndTruth.DependentTypes

/-!
# Every type is empty or a point

Certificate for `logic.typed.one-point.proof`, for the rules of `logic.lambda.dependent-types` as
they are formalised in `Arche.Lessons.TypesAndTruth.DependentTypes`. `Der False` is the system
without the type `U`: each rule about `U` in that file has the premise `u`, here `False`.
-/

namespace Arche.Lessons.First.W1Types.OnePoint
open Arche.Lessons.TypesAndTruth.DependentTypes
open Tm Judg

/-! ### Step 1: the reading -/

/-- The value of a type is one of the sets `∅` and `{∗}`. `Full A` says that it is `{∗}`. The value
of every term is `∗`, so it need not be recorded, and no values of variables occur. On expressions
that are not types the definition has no meaning; `IsTy` excludes them. -/
def Full : Tm → Prop
  | .bot => False
  | .sig A B => Full A ∧ Full B
  | .pi A B => Full A → Full B
  | _ => True

/-- The expression is formed like a type of the system without `U`. -/
def IsTy : Tm → Prop
  | .pi A B => IsTy A ∧ IsTy B
  | .sig A B => IsTy A ∧ IsTy B
  | .eq A _ _ => IsTy A
  | .nat => True
  | .bot => True
  | _ => False

/-- The value of `B(x)` does not depend on the terms inserted for the variables. -/
theorem sub_value {B : Tm} (h : IsTy B) :
    ∀ σ : ℕ → Tm, IsTy (B.sub σ) ∧ (Full (B.sub σ) ↔ Full B) := by
  induction B with
  | pi A B hA hB =>
    exact fun σ => ⟨⟨(hA h.1 σ).1, (hB h.2 _).1⟩, imp_congr (hA h.1 σ).2 (hB h.2 _).2⟩
  | sig A B hA hB =>
    exact fun σ => ⟨⟨(hA h.1 σ).1, (hB h.2 _).1⟩, and_congr (hA h.1 σ).2 (hB h.2 _).2⟩
  | eq A a b hA _ _ => exact fun σ => ⟨(hA h σ).1, Iff.rfl⟩
  | nat => exact fun _ => ⟨trivial, Iff.rfl⟩
  | bot => exact fun _ => ⟨trivial, Iff.rfl⟩
  | _ => exact h.elim

/-- The same for a change of the names of the variables. -/
theorem ren_value {B : Tm} (h : IsTy B) :
    ∀ r : ℕ → ℕ, IsTy (B.ren r) ∧ (Full (B.ren r) ↔ Full B) := by
  induction B with
  | pi A B hA hB =>
    exact fun σ => ⟨⟨(hA h.1 σ).1, (hB h.2 _).1⟩, imp_congr (hA h.1 σ).2 (hB h.2 _).2⟩
  | sig A B hA hB =>
    exact fun σ => ⟨⟨(hA h.1 σ).1, (hB h.2 _).1⟩, and_congr (hA h.1 σ).2 (hB h.2 _).2⟩
  | eq A a b hA _ _ => exact fun σ => ⟨(hA h σ).1, Iff.rfl⟩
  | nat => exact fun _ => ⟨trivial, Iff.rfl⟩
  | bot => exact fun _ => ⟨trivial, Iff.rfl⟩
  | _ => exact h.elim

/-! ### Step 2: the rules are correct -/

/-- The types of all variables have the value `{∗}`. -/
def FullCtx (Γ : Ctx) : Prop := ∀ B ∈ Γ, Full B

lemma FullCtx.cons {Γ A} (h : FullCtx Γ) (hA : Full A) : FullCtx (A :: Γ) :=
  List.forall_mem_cons.2 ⟨hA, h⟩

/-- What a judgement says in the reading. A judgement `a ≡ a' : A` says nothing about values,
because all terms have the value `∗`. -/
def Holds : Judg → Prop
  | ctx Γ => ∀ B ∈ Γ, IsTy B
  | ty _ A => IsTy A
  | tm Γ _ A => IsTy A ∧ (FullCtx Γ → Full A)
  | tyEq _ A A' => IsTy A ∧ IsTy A' ∧ (Full A ↔ Full A')
  | tmEq _ _ _ A => IsTy A

lemma var_mem {Γ i A} (h : HasVar Γ i A) : (∀ B ∈ Γ, IsTy B) →
    IsTy A ∧ (FullCtx Γ → Full A) := by
  induction h with
  | zero =>
    intro hΓ
    have hA := ren_value (hΓ _ List.mem_cons_self) Nat.succ
    exact ⟨hA.1, fun h => hA.2.2 (h _ List.mem_cons_self)⟩
  | succ _ ih =>
    intro hΓ
    have k := ih fun B hB => hΓ B (List.mem_cons_of_mem _ hB)
    have hA := ren_value k.1 Nat.succ
    exact ⟨hA.1, fun h => hA.2.2 (k.2 fun B hB => h B (List.mem_cons_of_mem _ hB))⟩

/-- Each rule of the system without `U` is correct in the reading. -/
theorem sound {j} (h : Der False j) : Holds j := by
  induction h with
  -- contexts and variables
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons _ _ h k => exact List.forall_mem_cons.2 ⟨k, h⟩
  | var _ hv h => exact var_mem hv h
  -- equality by computation does not change the value of a type
  | tyRefl _ h => exact ⟨h, h, Iff.rfl⟩
  | tySymm _ h => exact ⟨h.2.1, h.1, h.2.2.symm⟩
  | tyTrans _ _ h k => exact ⟨h.1, k.2.1, h.2.2.trans k.2.2⟩
  | piEq _ _ _ _ h k => exact ⟨⟨h.1, k.1⟩, ⟨h.2.1, k.2.1⟩, imp_congr h.2.2 k.2.2⟩
  | sigEq _ _ _ _ h k => exact ⟨⟨h.1, k.1⟩, ⟨h.2.1, k.2.1⟩, and_congr h.2.2 k.2.2⟩
  | eqEq _ _ _ h _ _ => exact ⟨h.1, h.2.1, Iff.rfl⟩
  | conv _ _ h k => exact ⟨k.2.1, fun hΓ => k.2.2.1 (h.2 hΓ)⟩
  -- functions
  | pi _ _ h k => exact ⟨h, k⟩
  | lam _ _ h k => exact ⟨⟨h, k.1⟩, fun hΓ hA => k.2 (hΓ.cons hA)⟩
  | app _ _ h k =>
    exact ⟨(sub_value h.1.2 _).1, fun hΓ => (sub_value h.1.2 _).2.2 (h.2 hΓ (k.2 hΓ))⟩
  -- pairs
  | sig _ _ h k => exact ⟨h, k⟩
  | pair _ _ _ _ h k l m =>
    exact ⟨⟨h, k⟩, fun hΓ => ⟨l.2 hΓ, (sub_value k _).2.1 (m.2 hΓ)⟩⟩
  | fst _ h => exact ⟨h.1.1, fun hΓ => (h.2 hΓ).1⟩
  | snd _ h => exact ⟨(sub_value h.1.2 _).1, fun hΓ => (sub_value h.1.2 _).2.2 (h.2 hΓ).2⟩
  -- equations
  | eq _ _ _ h _ _ => exact h
  | refl _ h => exact ⟨h.1, fun _ => trivial⟩
  | J _ _ _ _ _ _ _ k l _ n _ =>
    -- `C(x, x, refl_x)` has the value `{∗}` if `A` has, and `C(a, a', q)` has the same value
    refine ⟨(sub_value k _).1, fun hΓ => (sub_value k _).2.2 ?_⟩
    exact (sub_value k _).2.1 (n.2 (hΓ.cons (l.2 hΓ)))
  -- numbers
  | nat => trivial
  | zero => exact ⟨trivial, fun _ => trivial⟩
  | succ => exact ⟨trivial, fun _ => trivial⟩
  | recN _ _ _ _ h k _ _ =>
    -- `C(0)` has the value `{∗}`, and `C(n)` has the same value
    exact ⟨(sub_value h _).1, fun hΓ => (sub_value h _).2.2 ((sub_value h _).2.1 (k.2 hΓ))⟩
  -- the empty type
  | bot => trivial
  | abort _ _ h k => exact ⟨h, fun hΓ => (k.2 hΓ).elim⟩
  -- equality by computation between terms: only the type has to be a type
  | tmRefl _ h => exact h.1
  | tmSymm _ h => exact h
  | tmTrans _ _ h _ => exact h
  | convEq _ _ _ k => exact k.2.1
  | beta _ _ _ _ k _ => exact (sub_value k.1 _).1
  | lamEq _ _ _ h _ l => exact ⟨h, l⟩
  | appEq _ _ h _ => exact (sub_value h.2 _).1
  | fstPair _ _ _ _ h _ _ _ => exact h
  | sndPair _ _ _ _ _ k _ _ => exact (sub_value k _).1
  | pairEq _ _ _ _ h k _ _ => exact ⟨h, k⟩
  | fstEq _ h => exact h.1
  | sndEq _ h => exact (sub_value h.2 _).1
  | JRefl _ _ _ _ _ k _ _ => exact (sub_value k _).1
  | reflEq _ h => exact h
  | JEq _ _ _ _ _ _ _ k _ _ _ _ => exact (sub_value k _).1
  | recZero _ _ _ h _ _ => exact (sub_value h _).1
  | recSucc _ _ _ _ h _ _ _ => exact (sub_value h _).1
  | succEq => trivial
  | recEq _ _ _ _ h _ _ _ => exact (sub_value h _).1
  | abortEq _ _ _ h _ _ => exact h
  -- the rules for `U` are not there
  | U hu | code hu | codeEq hu | botU hu | natU hu | piU hu | sigU hu | eqU hu | piUEq hu
  | sigUEq hu | eqUEq hu => exact hu.elim

/-! ### Step 3: the type in question is empty -/

/-- `0 = s 0` -/
abbrev zeroOne : Tm := .eq .nat .zero (.succ .zero)

/-- The first part has the value `{∗}` and the second the value `∅`. -/
theorem value_of_the_type : ¬ Full (arr zeroOne .bot) := fun h => h trivial

/-- **logic.typed.one-point.proof.** With the rules for functions, pairs, equations, numbers and
`⊥`, without `U`, there is no term of the type `(0 = s 0) → ⊥` in the empty context. More generally,
a type with an element has the value `{∗}` in every context whose types have this value. In
particular there is no term that gives two numbers and a proof that they are different. -/
theorem one_point :
    (¬ ∃ t, Der False (tm [] t (arr zeroOne .bot))) ∧
    (∀ Γ a A, Der False (tm Γ a A) → (∀ B ∈ Γ, Full B) → Full A) ∧
    (¬ ∃ t, Der False (tm [] t
      (.sig .nat (.sig .nat (arr (.eq .nat (.var 1) (.var 0)) .bot))))) := by
  have key : ∀ Γ a A, Der False (tm Γ a A) → FullCtx Γ → Full A := fun _ _ _ h => (sound h).2
  have nil : FullCtx [] := fun _ h => absurd h List.not_mem_nil
  refine ⟨?_, key, ?_⟩
  · rintro ⟨t, h⟩
    exact value_of_the_type (key _ _ _ h nil)
  · rintro ⟨t, h⟩
    exact (key _ _ _ h nil).2.2 trivial

end Arche.Lessons.First.W1Types.OnePoint
