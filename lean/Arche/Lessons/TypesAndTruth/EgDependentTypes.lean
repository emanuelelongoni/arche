import Arche.Lessons.TypesAndTruth.LeftZero
import Arche.Lessons.TypesAndTruth.Substitution

/-!
# Three small proofs that are programs

`logic.lambda.eg-dependent-types`. Each term of the text is written down and its type is derived
with the rules of `logic.lambda.dependent-types`, in an arbitrary context. The type of small types
is not used, so it may be present or not.
-/

namespace Arche.Lessons.TypesAndTruth.EgDependentTypes
open DependentTypes DependentTypes.Tm DependentTypes.Judg

variable {u : Prop} {Γ : Ctx} {A B : Tm}

/-! ### Equality is symmetric and is respected by functions -/

/-- `J(d, q)` with `C(x, y, q) = (y = x)` and `d(x) = refl_x` -/
theorem symmetry {a a' q : Tm} (hA : Der u (ty Γ A)) (ha : Der u (tm Γ a A))
    (ha' : Der u (tm Γ a' A)) (hq : Der u (tm Γ q (.eq A a a'))) :
    Der u (tm Γ (.J a (.refl (.var 0)) q) (.eq A a' a)) := by
  let C : Tm := .eq A.wk.wk.wk (.var 1) (.var 2)
  have c := ctx_eq hA
  have h1 := hA.wkTy hA
  have hC : Der u (ty (eqCtx Γ A) C) := by
    cases c with
    | cons c' h =>
      exact .eq ((h1.wkTy h1).wkTy h) (.var (.cons c' h) (.succ .zero))
        (.var (.cons c' h) (.succ (.succ .zero)))
  have e : C.diag = .eq A.wk (.var 0) (.var 0) := by
    change Tm.eq _ _ _ = _
    rw [wk3_sub, sub_ren_eq]; rfl
  have hd : Der u (tm (A :: Γ) (.refl (.var 0)) C.diag) := by
    rw [e]; exact .refl (.var (.cons (ofCtx hA) hA) .zero)
  have e' : C.at3 a a' q = .eq A a' a := by
    change Tm.eq _ _ _ = _
    rw [wk3_sub, sub_var]; rfl
  exact e' ▸ .J hA hC ha ha' hd hq

/-- `ap_f(q) = J(d, q)` with `C(x, y, q) = (f x = f y)` and `d(x) = refl_{f x}` -/
def ap (f a q : Tm) : Tm := .J a (.refl (.app f.wk (.var 0))) q

/-- `f x : B` for a function `f : A → B` -/
lemma app_arr {f a : Tm} (hf : Der u (tm Γ f (arr A B))) (ha : Der u (tm Γ a A)) :
    Der u (tm Γ (.app f a) B) := by
  have := Der.app hf ha
  rwa [wk_at1] at this

lemma arr_wk : (arr A B).wk = arr A.wk B.wk := by
  change Tm.pi _ _ = _
  rw [← wk_ren]

theorem ap_type {f a a' q : Tm} (hA : Der u (ty Γ A)) (hB : Der u (ty Γ B))
    (hf : Der u (tm Γ f (arr A B))) (ha : Der u (tm Γ a A))
    (ha' : Der u (tm Γ a' A)) (hq : Der u (tm Γ q (.eq A a a'))) :
    Der u (tm Γ (ap f a q) (.eq B (.app f a) (.app f a'))) := by
  let C : Tm := .eq B.wk.wk.wk (.app f.wk.wk.wk (.var 2)) (.app f.wk.wk.wk (.var 1))
  have c := ctx_eq hA
  have h1 := hA.wkTy hA
  have f1 := hf.wkTm hA
  rw [arr_wk] at f1
  have hC : Der u (ty (eqCtx Γ A) C) := by
    cases c with
    | cons c' h =>
      have f2 := f1.wkTm h1
      rw [arr_wk] at f2
      have f3 := f2.wkTm h
      rw [arr_wk] at f3
      exact .eq (((hB.wkTy hA).wkTy h1).wkTy h)
        (app_arr f3 (.var (.cons c' h) (.succ (.succ .zero))))
        (app_arr f3 (.var (.cons c' h) (.succ .zero)))
  have e : C.diag = .eq B.wk (.app f.wk (.var 0)) (.app f.wk (.var 0)) := by
    change Tm.eq _ (.app _ _) (.app _ _) = _
    rw [wk3_sub, wk3_sub, sub_ren_eq, sub_ren_eq]; rfl
  have hd : Der u (tm (A :: Γ) (.refl (.app f.wk (.var 0))) C.diag) := by
    rw [e]; exact .refl (app_arr f1 (.var (.cons (ofCtx hA) hA) .zero))
  have e' : C.at3 a a' q = .eq B (.app f a) (.app f a') := by
    change Tm.eq _ (.app _ _) (.app _ _) = _
    rw [wk3_sub, wk3_sub, sub_var, sub_var]; rfl
  exact e' ▸ .J hA hC ha ha' hd hq

/-! ### Adding zero on the left -/

/-- `m + n = rec(m, (k, u) ↦ s u, n)` -/
abbrev add (m n : Tm) : Tm := .recN m (.succ (.var 0)) n

lemma ctxN {n : Tm} (hn : Der u (tm Γ n .nat)) :
    Der u (ty (.nat :: Γ) .nat) ∧ Der u (tm (.nat :: .nat :: Γ) (.succ (.var 0)) .nat) := by
  have c := Der.cons (ofCtx hn) (.nat (ofCtx hn))
  exact ⟨.nat c, .succ (.var (.cons c (.nat c)) .zero)⟩

lemma add_type {m n : Tm} (hm : Der u (tm Γ m .nat)) (hn : Der u (tm Γ n .nat)) :
    Der u (tm Γ (add m n) .nat) := .recN (C := .nat) (ctxN hm).1 hm (ctxN hm).2 hn

/-- `m + 0 ≡ m` -/
theorem add_zero {m : Tm} (hm : Der u (tm Γ m .nat)) : Der u (tmEq Γ (add m .zero) m .nat) :=
  .recZero (C := .nat) (ctxN hm).1 hm (ctxN hm).2

/-- `m + s n ≡ s (m + n)` -/
theorem add_succ {m n : Tm} (hm : Der u (tm Γ m .nat)) (hn : Der u (tm Γ n .nat)) :
    Der u (tmEq Γ (add m (.succ n)) (.succ (add m n)) .nat) :=
  .recSucc (C := .nat) (ctxN hm).1 hm (ctxN hm).2 hn

/-- `refl_n : n + 0 = n` -/
theorem right_zero {n : Tm} (hn : Der u (tm Γ n .nat)) :
    Der u (tm Γ (.refl n) (.eq .nat (add n .zero) n)) :=
  .conv (.refl hn) (.eqEq (.tyRefl (.nat (ofCtx hn))) (.tmSymm (add_zero hn)) (.tmRefl hn))

/-- The successor as a function -/
abbrev S : Tm := .lam .nat (.succ (.var 0))

/-- `λ n. rec(refl_0, (n, u) ↦ ap_s(u), n)` -/
abbrev leftZero : Tm :=
  .lam .nat (.recN (.refl .zero) (ap S (add .zero (.var 1)) (.var 0)) (.var 0))

theorem leftZero_type (h : Der u (ctx Γ)) :
    Der u (tm Γ leftZero (.pi .nat (.eq .nat (add .zero (.var 0)) (.var 0)))) := by
  have c1 := Der.cons h (.nat h)
  have c2 := Der.cons c1 (.nat c1)
  -- `C(n) = (0 + n = n)`
  let C : Tm := .eq .nat (add .zero (.var 0)) (.var 0)
  have v : ∀ {Γ}, Der u (ctx (.nat :: Γ)) → Der u (tm (.nat :: Γ) (.var 0) .nat) :=
    fun c => .var c .zero
  have hC : Der u (ty (.nat :: .nat :: Γ) C) :=
    .eq (.nat c2) (add_type (.zero c2) (v c2)) (v c2)
  -- the case `n = 0`
  have h0 : Der u (tm (.nat :: Γ) (.refl .zero) (C.at1 .zero)) :=
    .conv (.refl (.zero c1)) (.eqEq (.tyRefl (.nat c1)) (.tmSymm (add_zero (.zero c1)))
      (.tmRefl (.zero c1)))
  -- the step
  have hs : Der u (tm (C :: .nat :: .nat :: Γ) (ap S (add .zero (.var 1)) (.var 0)) C.next) := by
    have c3 := Der.cons c2 hC
    have n : Der u (tm (C :: .nat :: .nat :: Γ) (.var 1) .nat) := .var c3 (.succ .zero)
    have z := add_type (.zero c3) n
    have hS : Der u (tm (C :: .nat :: .nat :: Γ) S (arr .nat .nat)) :=
      .lam (.nat c3) (.succ (v (.cons c3 (.nat c3))))
    have hu : Der u (tm (C :: .nat :: .nat :: Γ) (.var 0) (.eq .nat (add .zero (.var 1)) (.var 1))) :=
      .var c3 .zero
    have beta : ∀ {k}, Der u (tm (C :: .nat :: .nat :: Γ) k .nat) →
        Der u (tmEq (C :: .nat :: .nat :: Γ) (.app S k) (.succ k) .nat) := fun hk =>
      .beta (B := .nat) (.nat c3) (.succ (v (.cons c3 (.nat c3)))) hk
    refine .conv (ap_type (.nat c3) (.nat c3) hS z n hu) ?_
    exact .eqEq (.tyRefl (.nat c3)) (.tmTrans (beta z) (.tmSymm (add_succ (.zero c3) n))) (beta n)
  exact .lam (.nat h) (.recN (C := C) hC h0 hs (v c1))

/-! ### Choice -/

/-- `R(x, t)` for a term `t` in the context `x : A` -/
abbrev inst (R t : Tm) : Tm := R.sub (cons t var)

/-- `(λ x. π₁(h x), λ x. π₂(h x))` -/
abbrev choice (A h : Tm) : Tm :=
  .pair (.lam A (.fst (.app h.wk (.var 0)))) (.lam A (.snd (.app h.wk (.var 0))))

/-- `∏ x : A, R(x, f x)` in the context `f : A → B` -/
abbrev total (A R : Tm) : Tm :=
  .pi A.wk (R.sub (cons (.app (.var 1) (.var 0)) (cons (.var 0) fun i => .var (i + 2))))

lemma wk_cons (t a : Tm) : t.wk.sub (cons a var) = t := wk_at1 t a

/-- `t(x)` is `t` again. -/
lemma back (t : Tm) : (t.ren (up Nat.succ)).at1 (.var 0) = t := by
  rw [at1, ren_sub]
  refine (congrArg (fun σ => t.sub σ) ?_).trans (sub_var _)
  funext i; cases i <;> rfl

theorem choice_type {R h : Tm} (hA : Der u (ty Γ A)) (hB : Der u (ty Γ B))
    (hR : Der u (ty (B.wk :: A :: Γ) R)) (hh : Der u (tm Γ h (.pi A (.sig B.wk R)))) :
    Der u (tm Γ (choice A h) (.sig (arr A B) (total A R))) := by
  have c := ofCtx hA
  have c1 := Der.cons c hA
  have hB1 := hB.wkTy hA
  -- `h x : ∑ y, R(x, y)`
  have hx : Der u (tm (A :: Γ) (.app h.wk (.var 0)) (.sig B.wk R)) := by
    have := Der.app (hh.wkTm hA) (.var c1 .zero)
    have e := back (.sig B.wk R)
    exact e ▸ this
  -- the function `f = λ x. π₁(h x)`
  have hf : Der u (tm Γ (.lam A (.fst (.app h.wk (.var 0)))) (arr A B)) := .lam hA (.fst hx)
  have hAB : Der u (ty Γ (arr A B)) := .pi hA hB1
  have cf := Der.cons c hAB
  have hA' := hA.wkTy hAB
  have cx := Der.cons cf hA'
  -- `R(x, f x)` is a type in the context `f, x`
  have hT : Der u (ty (arr A B :: Γ) (total A R)) := by
    refine .pi hA' (subst hR _ _ ?_ cx)
    have sh : ∀ t : Tm, t.wk.wk = t.sub fun i => .var (i + 2) := fun t => by
      rw [wk, wk, ren_ren]; exact (sub_ren_eq _ _).symm
    intro i D hD
    cases hD with
    | zero =>
      rw [wk2_sub, ← sh]
      have hv : Der u (tm (A.wk :: arr A B :: Γ) (.var 1) (arr A.wk.wk B.wk.wk)) := by
        rw [← arr_wk, ← arr_wk]; exact .var cx (.succ .zero)
      exact app_arr hv (.var cx .zero)
    | succ hD =>
      rw [wk, ren_sub]
      cases hD with
      | zero =>
        rw [wk, ren_sub]
        change Der u (tm _ _ (A.sub fun i => .var (i + 2)))
        rw [← sh]; exact .var cx .zero
      | succ hD =>
        rw [wk, ren_sub]
        change Der u (tm _ _ (Tm.sub (fun i => .var (i + 2)) _))
        rw [← sh]; exact .var cx (.succ (.succ hD))
  -- the type of the second member, computed for `f = λ x. π₁(h x)`
  let f := Tm.lam A (.fst (.app h.wk (.var 0)))
  have e : (total A R).at1 f = .pi A (inst R (.app f.wk (.var 0))) := by
    change Tm.pi _ _ = _
    rw [wk_cons A f, sub_sub]
    congr 2
    funext i; rcases i with _ | _ | i <;> rfl
  -- `f x ≡ π₁(h x)`
  have hfx : Der u (tmEq (A :: Γ) (.app f.wk (.var 0)) (.fst (.app h.wk (.var 0))) B.wk) := by
    have hA1 := hA.wkTy hA
    have := Der.beta hA1 (moves (Der.fst hx) _ _ ((ren_succ Γ A).up A) (.cons c1 hA1))
      (.var c1 .zero)
    rw [back, back] at this; exact this
  have hEq : Der u (tyEq (A :: Γ) (inst R (.fst (.app h.wk (.var 0))))
      (inst R (.app f.wk (.var 0)))) := by
    refine .tySymm (same hR _ _ _ ⟨?_, ?_, c1⟩)
    · intro i D hD
      cases hD with
      | zero =>
        rw [wk_cons]
        have := hf.wkTm hA
        rw [arr_wk] at this; exact app_arr this (.var c1 .zero)
      | succ hD => rw [wk_cons]; exact .var c1 hD
    · intro i D hD
      cases hD with
      | zero => rw [wk_cons]; exact hfx
      | succ hD => rw [wk_cons]; exact .tmRefl (.var c1 hD)
  refine .pair hAB hT hf ?_
  rw [e]
  exact .lam hA (.conv (.snd hx) hEq)

/-- `logic.lambda.eg-dependent-types`: symmetry, `ap_f`, the computation of `m + 0`, `m + s n`, the
proofs of `n + 0 = n` and `0 + n = n`, the principle of choice, and the fact that `0 + n ≡ n` cannot
be derived for a variable `n` (`LeftZero.lean`). -/
theorem egDependentTypes :
    (∀ Γ A a a' q, Der u (ty Γ A) → Der u (tm Γ a A) → Der u (tm Γ a' A) →
      Der u (tm Γ q (.eq A a a')) → Der u (tm Γ (.J a (.refl (.var 0)) q) (.eq A a' a))) ∧
    (∀ Γ A B f a a' q, Der u (ty Γ A) → Der u (ty Γ B) → Der u (tm Γ f (arr A B)) →
      Der u (tm Γ a A) → Der u (tm Γ a' A) → Der u (tm Γ q (.eq A a a')) →
        Der u (tm Γ (ap f a q) (.eq B (.app f a) (.app f a')))) ∧
    (∀ Γ m n, Der u (tm Γ m .nat) → Der u (tm Γ n .nat) →
      Der u (tmEq Γ (add m .zero) m .nat) ∧
      Der u (tmEq Γ (add m (.succ n)) (.succ (add m n)) .nat) ∧
      Der u (tm Γ (.refl n) (.eq .nat (add n .zero) n))) ∧
    (∀ Γ, Der u (ctx Γ) →
      Der u (tm Γ leftZero (.pi .nat (.eq .nat (add .zero (.var 0)) (.var 0))))) ∧
    (∀ Γ A B R h, Der u (ty Γ A) → Der u (ty Γ B) → Der u (ty (B.wk :: A :: Γ) R) →
      Der u (tm Γ h (.pi A (.sig B.wk R))) →
        Der u (tm Γ (choice A h) (.sig (arr A B) (total A R)))) ∧
    ¬ Der True (tmEq [.nat] (add .zero (.var 0)) (.var 0) .nat) :=
  ⟨fun _ _ _ _ _ => symmetry, fun _ _ _ _ _ _ _ => ap_type,
    fun _ _ _ hm hn => ⟨add_zero hm, add_succ hm hn, right_zero hn⟩, fun _ => leftZero_type,
    fun _ _ _ _ _ => choice_type, LeftZero.leftZero_not_computed⟩

end Arche.Lessons.TypesAndTruth.EgDependentTypes
