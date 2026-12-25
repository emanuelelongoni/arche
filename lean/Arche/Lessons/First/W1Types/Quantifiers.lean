import Arche.Lessons.TypesAndTruth.EgDependentTypes

/-!
# Every and some, as functions and pairs

Certificate for `logic.typed.quantifiers.proof`. The terms of the proof are written down in the
system of `logic.lambda.dependent-types` (`DependentTypes.lean`), and their types are derived with its
rules, in an arbitrary context. Variables are numbers and `var 0` is the last one: `B` stands in the
context `x : A`, and `C` in the context `x : A, y : B(x)`.
-/

namespace Arche.Lessons.First.W1Types.Quantifiers
open TypesAndTruth.DependentTypes TypesAndTruth.DependentTypes.Tm TypesAndTruth.DependentTypes.Judg
open TypesAndTruth.EgDependentTypes

variable {u : Prop} {Γ Δ : Ctx} {A B C D R X Y : Tm}

/-! ### Tools -/

/-- The variables of `Γ` in the context with one more variable -/
abbrev one : ℕ → Tm := fun i => .var (i + 1)
/-- The variables of `Γ` in the context with two more variables -/
abbrev two : ℕ → Tm := fun i => .var (i + 2)

lemma sub_one (t : Tm) : t.sub one = t.wk := sub_ren_eq t Nat.succ
lemma sub_two (t : Tm) : t.sub two = t.wk.wk := by
  rw [wk, wk, ren_ren]; exact sub_ren_eq t _

lemma sub_id (h : Der u (ctx Γ)) : Sub u .var Γ Γ := fun i T hT => by
  rw [sub_var]; exact .var h hT

lemma sub_one_ok (h : Der u (ctx (X :: Γ))) : Sub u one Γ (X :: Γ) := fun i T hT => by
  rw [sub_one]; exact .var h (.succ hT)

lemma sub_two_ok (h : Der u (ctx (Y :: X :: Γ))) : Sub u two Γ (Y :: X :: Γ) := fun i T hT => by
  rw [sub_two]; exact .var h (.succ (.succ hT))

/-- One more term for one more variable -/
lemma sub_cons {σ : ℕ → Tm} {a : Tm} (h : Sub u σ Γ Δ) (ha : Der u (tm Δ a (A.sub σ))) :
    Sub u (cons a σ) (A :: Γ) Δ := fun i T hT => by
  cases hT with
  | zero => rw [wk, ren_sub]; exact ha
  | succ hT => rw [wk, ren_sub]; exact h _ _ hT

/-- `B(a)` for a type in a larger context -/
lemma ren_at1 (T a : Tm) : (T.ren (up Nat.succ)).at1 a = T.sub (cons a one) := by
  rw [at1, ren_sub]; congr 1; funext i; cases i <;> rfl

/-- A term with a free variable gives a function. -/
lemma function {t : Tm} (hX : Der u (ty Γ X)) (ht : Der u (tm (X :: Γ) t Y.wk)) :
    Der u (tm Γ (.lam X t) (arr X Y)) := .lam hX ht

/-- The type `B(x)` in a context with one more variable before `x` -/
lemma wkUp (hA : Der u (ty Γ A)) (hB : Der u (ty (A :: Γ) B)) (hX : Der u (ty Γ X)) :
    Der u (ty (A.wk :: X :: Γ) (B.ren (up Nat.succ))) :=
  have h := hA.wkTy hX
  moves hB _ _ ((ren_succ Γ X).up A) (.cons (ofCtx h) h)

lemma wkUpUp (hA : Der u (ty Γ A)) (hB : Der u (ty (A :: Γ) B)) (hC : Der u (ty (B :: A :: Γ) C))
    (hX : Der u (ty Γ X)) :
    Der u (ty (B.ren (up Nat.succ) :: A.wk :: X :: Γ) (C.ren (up (up Nat.succ)))) :=
  have h := wkUp hA hB hX
  moves hC _ _ (((ren_succ Γ X).up A).up B) (.cons (ofCtx h) h)

/-! ### Step 1: pairs and two arguments -/

/-- `∏ p : (∑ x : A, B(x)), C(π₁ p, π₂ p)` -/
abbrev onPairs (A B C : Tm) : Tm :=
  .pi (.sig A B) (C.sub (cons (.snd (.var 0)) (cons (.fst (.var 0)) one)))

/-- `∏ x : A, ∏ y : B(x), C(x, y)` -/
abbrev onTwo (A B C : Tm) : Tm := .pi A (.pi B C)

/-- `λ x. λ y. f (x, y)` -/
abbrev curry (A B f : Tm) : Tm := .lam A (.lam B (.app f.wk.wk (.pair (.var 1) (.var 0))))

/-- `λ p. g (π₁ p) (π₂ p)` -/
abbrev uncurry (A B g : Tm) : Tm :=
  .lam (.sig A B) (.app (.app g.wk (.fst (.var 0))) (.snd (.var 0)))

lemma onPairs_ren (A B C : Tm) (r : ℕ → ℕ) :
    (onPairs A B C).ren r = onPairs (A.ren r) (B.ren (up r)) (C.ren (up (up r))) := by
  change Tm.pi _ _ = Tm.pi _ _
  rw [sub_ren, ren_sub]; congr 2; funext i; rcases i with _ | _ | i <;> rfl

/-- The two projections of a variable `p : ∑ x : A, B(x)` -/
lemma projections (hA : Der u (ty Γ A)) (hB : Der u (ty (A :: Γ) B)) :
    Der u (tm (.sig A B :: Γ) (.fst (.var 0)) A.wk) ∧
      Der u (tm (.sig A B :: Γ) (.snd (.var 0)) (B.sub (cons (.fst (.var 0)) one))) := by
  have c := Der.cons (ofCtx hA) (.sig hA hB)
  have p : Der u (tm (.sig A B :: Γ) (.var 0) (.sig A.wk (B.ren (up Nat.succ)))) := .var c .zero
  have h := Der.snd p
  rw [ren_at1] at h
  exact ⟨.fst p, h⟩

lemma onPairs_ty (hA : Der u (ty Γ A)) (hB : Der u (ty (A :: Γ) B))
    (hC : Der u (ty (B :: A :: Γ) C)) : Der u (ty Γ (onPairs A B C)) := by
  have hS := Der.sig hA hB
  have c := Der.cons (ofCtx hA) hS
  obtain ⟨p1, p2⟩ := projections hA hB
  exact .pi hS (subst hC _ _ (sub_cons (sub_cons (sub_one_ok c) (sub_one A ▸ p1)) p2) c)

/-- Step 1, the first function. `f (x, y)` has the type `C(π₁(x, y), π₂(x, y))`, which is `C(x, y)` by
computation. -/
theorem curry_type {f : Tm} (hA : Der u (ty Γ A)) (hB : Der u (ty (A :: Γ) B))
    (hC : Der u (ty (B :: A :: Γ) C)) (hf : Der u (tm Γ f (onPairs A B C))) :
    Der u (tm Γ (curry A B f) (onTwo A B C)) := by
  have c1 := Der.cons (ofCtx hA) hA
  have c2 := Der.cons c1 hB
  have x : Der u (tm (B :: A :: Γ) (.var 1) A.wk.wk) := .var c2 (.succ .zero)
  have y : Der u (tm (B :: A :: Γ) (.var 0) B.wk) := .var c2 .zero
  -- the types `A` and `B(x)` in the context `x, y`
  have hA2 := (hA.wkTy hA).wkTy hB
  have hB2 : Der u (ty (A.wk.wk :: B :: A :: Γ) ((B.ren (up Nat.succ)).ren (up Nat.succ))) :=
    wkUp (hA.wkTy hA) (wkUp hA hB hA) hB
  have eB : ((B.ren (up Nat.succ)).ren (up Nat.succ)).at1 (.var 1) = B.wk := by
    rw [ren_at1, ren_sub, ← sub_one]; congr 1; funext i; cases i <;> rfl
  have y' := eB.symm ▸ y
  have hp := Der.pair hA2 hB2 x y'
  -- `f (x, y) : C(π₁(x, y), π₂(x, y))`
  have h := Der.app ((hf.wkTm hA).wkTm hB) hp
  have e : (((C.sub (cons (.snd (.var 0)) (cons (.fst (.var 0)) one))).ren
        (up Nat.succ)).ren (up Nat.succ)).at1 (.pair (.var 1) (.var 0)) =
      C.sub (cons (.snd (.pair (.var 1) (.var 0))) (cons (.fst (.pair (.var 1) (.var 0))) two)) := by
    rw [ren_at1, ren_sub, sub_sub]; congr 1; funext i; rcases i with _ | _ | i <;> rfl
  rw [e] at h
  -- the computation
  have e1 := Der.fstPair hA2 hB2 x y'
  have e2 := Der.sndPair hA2 hB2 x y'
  have eq : Der u (tyEq (B :: A :: Γ)
      (C.sub (cons (.snd (.pair (.var 1) (.var 0))) (cons (.fst (.pair (.var 1) (.var 0))) two)))
      C) := by
    have ev : (cons (.var 0) (cons (.var 1) two) : ℕ → Tm) = .var := by
      funext i; rcases i with _ | _ | i <;> rfl
    have s : Two u (cons (.var 0) (cons (.var 1) two))
        (cons (.snd (.pair (.var 1) (.var 0))) (cons (.fst (.pair (.var 1) (.var 0))) two))
        (B :: A :: Γ) (B :: A :: Γ) := by
      rw [ev]
      refine ⟨sub_id c2, fun i T hT => ?_, c2⟩
      rw [sub_var]
      cases hT with
      | zero => exact eB ▸ .tmSymm e2
      | succ hT => cases hT with
        | zero => exact .tmSymm e1
        | succ hT => exact .tmRefl (.var c2 (.succ (.succ hT)))
    have := same hC _ _ _ s
    rw [ev, sub_var] at this
    exact .tySymm this
  exact .lam hA (.lam hB (.conv h eq))

/-- Step 1, the second function. `g (π₁ p) (π₂ p)` has the type `C(π₁ p, π₂ p)`. -/
theorem uncurry_type {g : Tm} (hA : Der u (ty Γ A)) (hB : Der u (ty (A :: Γ) B))
    (hg : Der u (tm Γ g (onTwo A B C))) :
    Der u (tm Γ (uncurry A B g) (onPairs A B C)) := by
  have hS := Der.sig hA hB
  obtain ⟨p1, p2⟩ := projections hA hB
  have h1 := Der.app (hg.wkTm hS) p1
  change Der u (tm _ _ (.pi ((B.ren (up Nat.succ)).at1 _)
    ((C.ren (up (up Nat.succ))).sub (lift (cons (.fst (.var 0)) .var))))) at h1
  rw [ren_at1] at h1
  have h2 := Der.app h1 p2
  have e : ((C.ren (up (up Nat.succ))).sub (lift (cons (.fst (.var 0)) .var))).at1 (.snd (.var 0)) =
      C.sub (cons (.snd (.var 0)) (cons (.fst (.var 0)) one)) := by
    rw [ren_sub, at1, sub_sub]; congr 1; funext i; rcases i with _ | _ | i <;> rfl
  rw [e] at h2
  exact .lam hS h2

/-! ### Step 2: choice -/

/-- `∏ x : A, ∑ y : D, R(x, y)` -/
abbrev someY (A D R : Tm) : Tm := .pi A (.sig D.wk R)

/-- `∑ f : A → D, ∏ x : A, R(x, f x)` -/
abbrev someF (A D R : Tm) : Tm := .sig (arr A D) (total A R)

/-- `λ x. ((π₁ k) x, (π₂ k) x)` -/
abbrev unchoice (A k : Tm) : Tm :=
  .lam A (.pair (.app (.fst k.wk) (.var 0)) (.app (.snd k.wk) (.var 0)))

lemma someY_ren (A D R : Tm) (r : ℕ → ℕ) :
    (someY A D R).ren r = someY (A.ren r) (D.ren r) (R.ren (up (up r))) := by
  change Tm.pi _ (.sig _ _) = _
  rw [← wk_ren]

lemma someF_ren (A D R : Tm) (r : ℕ → ℕ) :
    (someF A D R).ren r = someF (A.ren r) (D.ren r) (R.ren (up (up r))) := by
  change Tm.sig (.pi _ _) (.pi _ _) = _
  rw [← wk_ren, ← wk_ren, sub_ren, someF, total, ren_sub]
  congr 3; funext i; rcases i with _ | _ | i <;> rfl

lemma someF_ty (hA : Der u (ty Γ A)) (hD : Der u (ty Γ D)) (hR : Der u (ty (D.wk :: A :: Γ) R)) :
    Der u (ty Γ (someF A D R)) := by
  have hAD : Der u (ty Γ (arr A D)) := .pi hA (hD.wkTy hA)
  have hA' := hA.wkTy hAD
  have c := Der.cons (ofCtx hA') hA'
  have x : Der u (tm (A.wk :: arr A D :: Γ) (.var 0) (A.sub two)) := by
    rw [sub_two]; exact .var c .zero
  have f : Der u (tm (A.wk :: arr A D :: Γ) (.var 1) (arr A.wk.wk D.wk.wk)) := by
    rw [← arr_wk, ← arr_wk]; exact .var c (.succ .zero)
  refine .sig hAD (.pi hA' (subst hR _ _ (sub_cons (sub_cons (sub_two_ok c) x) ?_) c))
  rw [wk, ren_sub]
  change Der u (tm _ _ (D.sub two))
  rw [sub_two]; exact app_arr f (.var c .zero)

/-- Step 2, the second function. `(π₂ k) x` has the type `R(x, (π₁ k) x)`. The first function is
`choice_type`, from `logic.lambda.eg-dependent-types`. -/
theorem unchoice_type {k : Tm} (hA : Der u (ty Γ A)) (hD : Der u (ty Γ D))
    (hR : Der u (ty (D.wk :: A :: Γ) R)) (hk : Der u (tm Γ k (someF A D R))) :
    Der u (tm Γ (unchoice A k) (someY A D R)) := by
  have x : Der u (tm (A :: Γ) (.var 0) A.wk) := .var (.cons (ofCtx hA) hA) .zero
  have hk1 := hk.wkTm hA
  have h1 : Der u (tm (A :: Γ) (.fst k.wk) (arr A.wk D.wk)) := by
    rw [← arr_wk]; exact .fst hk1
  have h2 := Der.app (B := ((R.sub (cons (.app (.var 1) (.var 0)) (cons (.var 0) two))).ren
      (up (up Nat.succ))).sub (lift (cons (.fst k.wk) .var))) (A := A.wk) (by
    have h := Der.snd hk1
    change Der u (tm _ _ (.pi ((A.wk.ren (up Nat.succ)).at1 _) _)) at h
    rw [ren_at1, wk, ren_sub] at h
    change Der u (tm _ _ (.pi (A.sub one) _)) at h
    rw [sub_one] at h; exact h) x
  have e : (((R.sub (cons (.app (.var 1) (.var 0)) (cons (.var 0) two))).ren
      (up (up Nat.succ))).sub (lift (cons (.fst k.wk) .var))).at1 (.var 0) =
      R.at1 (.app (.fst k.wk) (.var 0)) := by
    rw [ren_sub, at1, sub_sub, sub_sub]; congr 1; funext i
    rcases i with _ | _ | i
    · change Tm.app ((Tm.wk (.fst k.wk)).sub _) _ = _
      rw [wk_cons]; rfl
    · rfl
    · rfl
  rw [e] at h2
  exact .lam hA (.pair (hD.wkTy hA) hR (app_arr h1 x) h2)

/-! ### Step 4: a counterexample -/

/-- `λ f. (π₂ q) (f (π₁ q))` -/
abbrev against (A B q : Tm) : Tm :=
  .lam (.pi A B) (.app (.snd q.wk) (.app (.var 0) (.fst q.wk)))

/-- Step 4. `f (π₁ q) : B(π₁ q)` and `π₂ q : B(π₁ q) → ⊥`. -/
theorem against_type {q : Tm} (hA : Der u (ty Γ A)) (hB : Der u (ty (A :: Γ) B))
    (hq : Der u (tm Γ q (.sig A (arr B .bot)))) :
    Der u (tm Γ (against A B q) (arr (.pi A B) .bot)) := by
  have hP := Der.pi hA hB
  have f : Der u (tm (.pi A B :: Γ) (.var 0) (.pi A.wk (B.ren (up Nat.succ)))) :=
    .var (.cons (ofCtx hA) hP) .zero
  have q1 := hq.wkTm hP
  have h1 : Der u (tm (.pi A B :: Γ) (.fst q.wk) A.wk) := .fst q1
  have h2 : Der u (tm (.pi A B :: Γ) (.snd q.wk)
    (arr ((B.ren (up Nat.succ)).at1 (.fst q.wk)) .bot)) := .snd q1
  exact .lam hP (app_arr h2 (.app f h1))

/-! ### The statement -/

/-- The four parts for terms: each term of the proof has the type that the text gives it. Step 3 is
part (a) with `⊥` for every `C(x, y)`. -/
theorem terms (hA : Der u (ty Γ A)) (hB : Der u (ty (A :: Γ) B)) :
    -- (a)
    (∀ C, Der u (ty (B :: A :: Γ) C) →
      (∀ f, Der u (tm Γ f (onPairs A B C)) → Der u (tm Γ (curry A B f) (onTwo A B C))) ∧
      (∀ g, Der u (tm Γ g (onTwo A B C)) → Der u (tm Γ (uncurry A B g) (onPairs A B C)))) ∧
    -- (b)
    (∀ D R, Der u (ty Γ D) → Der u (ty (D.wk :: A :: Γ) R) →
      (∀ h, Der u (tm Γ h (someY A D R)) → Der u (tm Γ (choice A h) (someF A D R))) ∧
      (∀ k, Der u (tm Γ k (someF A D R)) → Der u (tm Γ (unchoice A k) (someY A D R)))) ∧
    -- (c)
    ((∀ f, Der u (tm Γ f (arr (.sig A B) .bot)) →
        Der u (tm Γ (curry A B f) (.pi A (arr B .bot)))) ∧
      (∀ g, Der u (tm Γ g (.pi A (arr B .bot))) →
        Der u (tm Γ (uncurry A B g) (arr (.sig A B) .bot)))) ∧
    -- (d)
    (∀ q, Der u (tm Γ q (.sig A (arr B .bot))) →
      Der u (tm Γ (against A B q) (arr (.pi A B) .bot))) :=
  have a := fun C (hC : Der u (ty (B :: A :: Γ) C)) =>
    And.intro (fun f => curry_type (f := f) hA hB hC) (fun g => uncurry_type (C := C) (g := g) hA hB)
  ⟨a, fun _ _ hD hR => ⟨fun _ => choice_type hA hD hR, fun _ => unchoice_type hA hD hR⟩,
    a .bot (.bot (.cons (ofCtx hB) hB)), fun _ => against_type hA hB⟩

/-- **logic.typed.quantifiers.proof.** Let `A` be a type and `B(x)` a type for `x : A`, in any
context `Γ`. The functions of the proof, written as closed `λ`-terms over `Γ`, have the types that the
statement claims, by the rules of `logic.lambda.dependent-types`. The type of small types may be
present or not (`u`). A type `X` in the context with one more variable is written `X.wk`, and the types
`B` and `C` there are `B.ren (up succ)` and `C.ren (up (up succ))`. -/
theorem quantifiers (hA : Der u (ty Γ A)) (hB : Der u (ty (A :: Γ) B)) :
    -- (a) `f ↦ λ x. λ y. f (x, y)` and `g ↦ λ p. g (π₁ p) (π₂ p)`
    (∀ C, Der u (ty (B :: A :: Γ) C) →
      Der u (tm Γ (.lam (onPairs A B C) (curry A.wk (B.ren (up Nat.succ)) (.var 0)))
        (arr (onPairs A B C) (onTwo A B C))) ∧
      Der u (tm Γ (.lam (onTwo A B C) (uncurry A.wk (B.ren (up Nat.succ)) (.var 0)))
        (arr (onTwo A B C) (onPairs A B C)))) ∧
    -- (b) `h ↦ (λ x. π₁ (h x), λ x. π₂ (h x))` and `k ↦ λ x. ((π₁ k) x, (π₂ k) x)`
    (∀ D R, Der u (ty Γ D) → Der u (ty (D.wk :: A :: Γ) R) →
      Der u (tm Γ (.lam (someY A D R) (choice A.wk (.var 0)))
        (arr (someY A D R) (someF A D R))) ∧
      Der u (tm Γ (.lam (someF A D R) (unchoice A.wk (.var 0)))
        (arr (someF A D R) (someY A D R)))) ∧
    -- (c) the functions of (a)
    (Der u (tm Γ (.lam (arr (.sig A B) .bot) (curry A.wk (B.ren (up Nat.succ)) (.var 0)))
        (arr (arr (.sig A B) .bot) (.pi A (arr B .bot)))) ∧
      Der u (tm Γ (.lam (.pi A (arr B .bot)) (uncurry A.wk (B.ren (up Nat.succ)) (.var 0)))
        (arr (.pi A (arr B .bot)) (arr (.sig A B) .bot)))) ∧
    -- (d) `q ↦ λ f. (π₂ q) (f (π₁ q))`
    Der u (tm Γ (.lam (.sig A (arr B .bot)) (against A.wk (B.ren (up Nat.succ)) (.var 0)))
      (arr (.sig A (arr B .bot)) (arr (.pi A B) .bot))) := by
  have a : ∀ C, Der u (ty (B :: A :: Γ) C) →
      Der u (tm Γ (.lam (onPairs A B C) (curry A.wk (B.ren (up Nat.succ)) (.var 0)))
        (arr (onPairs A B C) (onTwo A B C))) ∧
      Der u (tm Γ (.lam (onTwo A B C) (uncurry A.wk (B.ren (up Nat.succ)) (.var 0)))
        (arr (onTwo A B C) (onPairs A B C))) := by
    intro C hC
    have t1 := onPairs_ty hA hB hC
    have t2 : Der u (ty Γ (onTwo A B C)) := .pi hA (.pi hB hC)
    refine ⟨function t1 ?_, function t2 ?_⟩
    · refine curry_type (hA.wkTy t1) (wkUp hA hB t1) (wkUpUp hA hB hC t1) ?_
      rw [← onPairs_ren]; exact .var (.cons (ofCtx hA) t1) .zero
    · rw [show (onPairs A B C).wk = _ from onPairs_ren A B C _]
      exact uncurry_type (hA.wkTy t2) (wkUp hA hB t2) (.var (.cons (ofCtx hA) t2) .zero)
  have cB := Der.cons (ofCtx hB) hB
  refine ⟨a, fun D R hD hR => ?_, a .bot (.bot cB), ?_⟩
  · have t1 : Der u (ty Γ (someY A D R)) := .pi hA (.sig (hD.wkTy hA) hR)
    have t2 := someF_ty hA hD hR
    have hR' : ∀ {X}, Der u (ty Γ X) →
        Der u (ty (D.wk.wk :: A.wk :: X :: Γ) (R.ren (up (up Nat.succ)))) := fun {X} hX => by
      have := wkUpUp hA (hD.wkTy hA) hR hX
      rwa [← wk_ren] at this
    refine ⟨function t1 ?_, function t2 ?_⟩
    · rw [show (someF A D R).wk = _ from someF_ren A D R _]
      refine choice_type (hA.wkTy t1) (hD.wkTy t1) (hR' t1) ?_
      have := Der.var (.cons (ofCtx hA) t1) (.zero (Γ := Γ) (A := someY A D R))
      rwa [show (someY A D R).wk = _ from someY_ren A D R _] at this
    · rw [show (someY A D R).wk = _ from someY_ren A D R _]
      refine unchoice_type (hA.wkTy t2) (hD.wkTy t2) (hR' t2) ?_
      have := Der.var (.cons (ofCtx hA) t2) (.zero (Γ := Γ) (A := someF A D R))
      rwa [show (someF A D R).wk = _ from someF_ren A D R _] at this
  · have t : Der u (ty Γ (.sig A (arr B .bot))) := .sig hA (.pi hB (.bot cB))
    exact function t (against_type (hA.wkTy t) (wkUp hA hB t) (.var (.cons (ofCtx hA) t) .zero))

end Arche.Lessons.First.W1Types.Quantifiers
