import Arche.Lessons.TypesAndTruth.Proofs

/-!
# Arithmetic proves that its own computations are provable

Step 3 of `logic.diagonal.second-incompleteness.proof`, in an arbitrary model of `PA`.
-/

noncomputable section
namespace Arche.Lessons.TypesAndTruth.Computations
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Codes
open Arche.Lessons.TypesAndTruth.Recognise
open Arche.Lessons.TypesAndTruth.Schemes
open Arche.Lessons.TypesAndTruth.Completeness
open Arche.Lessons.TypesAndTruth.FixedPoint
open Arche.Lessons.TypesAndTruth.Proofs

attribute [local irreducible] rec2 nd hd tl neg sbt logS G3 G4 G6 G8
variable {n : ℕ} {I : Mod}

/-! ### A formula into which numerals of the model are inserted is recognised as a formula -/

lemma num_ev2 (f : Sym 2) (p q : ℕ) : I.fn f ![I.num p, I.num q] = I.num (f.ev ![p, q]) := by
  rw [← fn_num]; congr 1; funext i; fin_cases i <;> rfl

lemma srt_num (c : ℕ) : I.fn srt ![I.num c] = I.num (sr c) := num_ev1 _ _

lemma srt_nod (t : ℕ) (a b : I.M) : I.fn srt ![nodI I (I.num t) a b] =
    I.fn Gk ![I.num t, a, b, I.fn srt ![a], I.fn srt ![b], I.z] := by
  have h : ∀ c, I.fn srt ![c] = I.fn (rec2 Gk) ![c, I.z] := fun c => by simp [srt, fn_lam]
  rw [h, h, h, nodI, rec2_nod]

section
variable (a b : I.M)
lemma srt3 : I.fn srt ![nodI I (I.num 3) a b] = I.fn G3 ![I.fn srt ![a], I.fn srt ![b]] := by
  rw [srt_nod, Gk, fn_lam]; simp [eqn]
lemma srt4 : I.fn srt ![nodI I (I.num 4) a b] = I.fn G4 ![I.fn srt ![a], I.fn srt ![b]] := by
  rw [srt_nod, Gk, fn_lam]; simp [eqn]
lemma srt5 : I.fn srt ![nodI I (I.num 5) a b] = I.fn G4 ![I.fn srt ![a], I.fn srt ![b]] := by
  rw [srt_nod, Gk, fn_lam]; simp [eqn]
lemma srt6 : I.fn srt ![nodI I (I.num 6) a b] = I.fn G6 ![I.fn srt ![a], I.fn srt ![b]] := by
  rw [srt_nod, Gk, fn_lam]; simp [eqn]
lemma srt7 : I.fn srt ![nodI I (I.num 7) a b] = I.fn G6 ![I.fn srt ![a], I.fn srt ![b]] := by
  rw [srt_nod, Gk, fn_lam]; simp [eqn]
lemma srt8 : I.fn srt ![nodI I (I.num 8) a I.z] = I.fn G8 ![I.fn srt ![a]] := by
  rw [srt_nod, Gk, fn_lam]; simp [eqn, when]
lemma srt9 : I.fn srt ![nodI I (I.num 9) a I.z] = I.fn G8 ![I.fn srt ![a]] := by
  rw [srt_nod, Gk, fn_lam]; simp [eqn, when]
end

/-- The kind `(k, u, v)` in the model. -/
def KI (I : Mod) (k u v : ℕ) : I.M := I.num (K k u v)

lemma srt_sym {k : ℕ} (f : Sym k) :
    I.fn srt ![nodI I (I.num 2) (I.num (symN f)) I.z] = KI I 3 0 k := by
  rw [← num0, ← num_node, srt_num, sr_node, sr_sym]
  simp [KI]

lemma srt_args (s : I.M) (m : ℕ) : ∀ (k : ℕ) (a : Fin k → I.M) (j : ℕ),
    I.fn srt ![s] = KI I 3 0 (k + j) → (∀ i, ∃ u ≤ m, I.fn srt ![a i] = KI I 3 u 0) →
    ∃ u ≤ m, I.fn srt ![args (nodI I) (I.num 3) s k a] = KI I 3 u j
  | 0, a, j, hs, _ => ⟨0, Nat.zero_le _, by simpa [args] using hs⟩
  | k + 1, a, j, hs, h => by
    obtain ⟨u, hu, e⟩ := srt_args s m k (fun i => a i.castSucc) (j + 1)
      (by rw [hs]; congr 1; omega) fun i => h _
    obtain ⟨v, hv, e'⟩ := h (Fin.last k)
    refine ⟨max u v, max_le hu hv, ?_⟩
    rw [args, srt3, e, e', KI, KI, num_ev2, ev_G3]
    simp [KI]

/-- The numerals of the model are terms without variables. -/
lemma srt_numS (x : I.M) : I.fn srt ![I.fn numS ![x]] = KI I 3 0 0 := by
  refine Mod.ind_eq (f := fun x => I.fn srt ![I.fn numS ![x]]) (g := fun _ => KI I 3 0 0)
    (by tm) (by tm) ?_ (fun x ih => ?_) x
  · simp only [numS_z, tmN_zero, num_node, num0]; exact srt_sym .zero
  · simp only [numS_S, srt3, ih, num_node, num0, srt_sym]
    rw [KI, KI, num_ev2, ev_G3]; simp

lemma num_symN {k : ℕ} (f : Sym k) : I.num (symN f) = symT I.num (nodI I) f :=
  map_sym (nu := id) (nu' := I.num) (c := node) (c' := nodI I) I.num (fun _ => rfl) num_node f

section
variable {ρ : ℕ → I.M}
lemma srt_tm {n m : ℕ} (hρ : ∀ i < n, ∃ u ≤ m, I.fn srt ![ρ i] = KI I 3 u 0)
    (t : Tm (Empty ⊕ Fin n)) : ∃ u ≤ m, I.fn srt ![tmI I ρ t] = KI I 3 u 0 := by
  induction t with
  | var x =>
    rcases x with x | i
    · exact x.elim
    · exact hρ i i.2
  | @app k f a ih =>
    refine srt_args _ m k _ 0 ?_ ih
    have := srt_sym (I := I) f
    rw [num_symN] at this; rw [Nat.add_zero]; exact this

lemma srt_fm (A : Fm Empty n) (j : ℕ) (hρ : ∀ i, ∃ u ≤ i + 1 - j, I.fn srt ![ρ i] = KI I 3 u 0) :
    ∃ u ≤ n - j, I.fn srt ![fmI I ρ A] = KI I 4 u 0 := by
  have tm : ∀ {n} (t : Tm (Empty ⊕ Fin n)), ∃ u ≤ n - j, I.fn srt ![tmI I ρ t] = KI I 3 u 0 :=
    fun t => srt_tm (fun i hi => by
      obtain ⟨u, hu, e⟩ := hρ i; exact ⟨u, by omega, e⟩) t
  induction A with
  | eq s t =>
    obtain ⟨u, hu, e⟩ := tm s; obtain ⟨v, hv, e'⟩ := tm t
    refine ⟨max u v, max_le hu hv, (srt4 _ _).trans ?_⟩
    simp only [tmI] at e e'
    rw [e, e', KI, KI, num_ev2, ev_G4]; simp [KI]
  | ne s t =>
    obtain ⟨u, hu, e⟩ := tm s; obtain ⟨v, hv, e'⟩ := tm t
    refine ⟨max u v, max_le hu hv, (srt5 _ _).trans ?_⟩
    simp only [tmI] at e e'
    rw [e, e', KI, KI, num_ev2, ev_G4]; simp [KI]
  | and A B ia ib =>
    obtain ⟨u, hu, e⟩ := ia; obtain ⟨v, hv, e'⟩ := ib
    refine ⟨max u v, max_le hu hv, (srt6 _ _).trans ?_⟩
    simp only [fmI] at e e'
    rw [e, e', KI, KI, num_ev2, ev_G6]; simp [KI]
  | or A B ia ib =>
    obtain ⟨u, hu, e⟩ := ia; obtain ⟨v, hv, e'⟩ := ib
    refine ⟨max u v, max_le hu hv, (srt7 _ _).trans ?_⟩
    simp only [fmI] at e e'
    rw [e, e', KI, KI, num_ev2, ev_G6]; simp [KI]
  | all A ih =>
    obtain ⟨u, hu, e⟩ := ih
    refine ⟨u - 1, by omega, (srt8 _).trans ?_⟩
    simp only [fmI] at e
    rw [e, KI, num_ev1, ev_G8]; simp [KI]
  | ex A ih =>
    obtain ⟨u, hu, e⟩ := ih
    refine ⟨u - 1, by omega, (srt9 _).trans ?_⟩
    simp only [fmI] at e
    rw [e, KI, num_ev1, ev_G8]; simp [KI]
end

lemma srt_ins (e : ℕ → I.M) (j i : ℕ) :
    ∃ u ≤ i + 1 - j, I.fn srt ![ins I e j i] = KI I 3 u 0 := by
  unfold ins
  split_ifs with h
  · exact ⟨0, Nat.zero_le _, srt_numS _⟩
  · refine ⟨i - j + 1, by omega, ?_⟩
    rw [← num0, ← num_node, srt_num, sr_node]; simp [KI]

section
variable {T : Fm Empty 0 → Prop} {t : Sym 1} (hT : Theory T t)

/-- The third form of a proof: from `∀z A(z)` follows `A(x)`, also if numerals of the model have
been inserted into `A`. -/
lemma Pr.inst {A : Fm Empty (n + 1)} {e : ℕ → I.M} (h : Pr I t (fmI I (ins I e n) (.all A))) :
    Pr I t (fmI I (ins I e (n + 1)) A) := by
  obtain ⟨u, hu, hs⟩ := srt_fm (ρ := ins I e n) A n (srt_ins e n)
  have o : I.fn one ![I.fn srt ![fmI I (ins I e n) A]] = I.z := by
    rw [hs, KI, num_ev1, (ev_one _).2 ⟨kk_K _ _ _, by rw [kv_K]; omega⟩]; rfl
  have := th2 t (numb triv) (e n) o
  rw [sbt_fmI] at this
  exact .mp ⟨_, this⟩ h

/-- The first remark in Step 3: if `∀x₁⋯∀xₙ A` is provable, then the instance of `A` for the
elements `e` is provable in the sense of the model. -/
lemma Pr.close : ∀ (n : ℕ) (A : Fm Empty n) (e : ℕ → I.M), Pr I t (I.num (numb A.close)) →
    Pr I t (fmI I (ins I e n) A)
  | 0, A, e, h => by rw [← num_code']; exact h
  | n + 1, A, e, h => Pr.inst (Pr.close n (.all A) e h)

/-! ### Instances of implications between equations -/

variable (I) in
/-- The tree of a term, where numerals are inserted for the variables. -/
def tr {V : Type} (e : V → I.M) : Tm V → I.M
  | .var x => I.fn numS ![e x]
  | .app (k := k) f a =>
      args (nodI I) (I.num 3) (nodI I (I.num 2) (I.num (symN f)) I.z) k fun i => tr e (a i)

variable (I) in
/-- The tree of an equation. -/
def eqT (u v : I.M) : I.M := nodI I (I.num 4) u v

lemma tr_ren {V : Type} (g : V → Fin n) (e : ℕ → I.M) (s : Tm V) :
    tmI I (ins I e n) (s.bind fun x => x_ (g x)) = tr I (fun x => e (g x)) s := by
  induction s with
  | var x =>
    change ins I e n (g x) = _
    rw [ins, ite_eq_left (g x).2]; rfl
  | app f a ih =>
    simp only [Tm.bind, tr, ← ih, num_symN]; rfl

/-- `H₁ → ⋯ → Hₗ → C` -/
def imps : (l : ℕ) → (Fin l → Fm Empty n) → Fm Empty n → Fm Empty n
  | 0, _, C => C
  | l + 1, H, C => .imp (H 0) (imps l (fun i => H i.succ) C)

lemma sat_imps (J : Interp) (e : Empty ⊕ Fin n → J.M) : ∀ (l : ℕ) (H : Fin l → Fm Empty n) (C),
    J.Sat e (imps l H C) ↔ ((∀ i, J.Sat e (H i)) → J.Sat e C)
  | 0, H, C => by simp [imps]
  | l + 1, H, C => by rw [imps, J.sat_imp, sat_imps J e l, Fin.forall_fin_succ]; tauto

lemma fmI_imp (ρ : ℕ → I.M) (A B : Fm Empty n) :
    fmI I ρ (.imp A B) = imI I (fmI I ρ A) (fmI I ρ B) := by
  rw [imI, ← fmI_neg]; rfl

lemma Pr.imps {ρ : ℕ → I.M} : ∀ (l : ℕ) (H : Fin l → Fm Empty n) (C : Fm Empty n),
    Pr I t (fmI I ρ (imps l H C)) → (∀ i, Pr I t (fmI I ρ (H i))) → Pr I t (fmI I ρ C)
  | 0, _, _, h, _ => h
  | l + 1, H, C, h, h' => by
    rw [Computations.imps, fmI_imp] at h
    exact Pr.imps l _ C (h.mp (h' 0)) fun i => h' _

include hT in
/-- If in each model of `PA` certain equations imply an equation, then the same holds for the
provability of the instances. -/
lemma Pr.eqs {V : Type} [Fintype V] {l : ℕ} (H : Fin l → Tm V × Tm V) (c d : Tm V)
    (h : ∀ (J : Mod) (e : V → J.M), (∀ i, J.tm e (H i).1 = J.tm e (H i).2) → J.tm e c = J.tm e d)
    (e : V → I.M) (hp : ∀ i, Pr I t (eqT I (tr I e (H i).1) (tr I e (H i).2))) :
    Pr I t (eqT I (tr I e c) (tr I e d)) := by
  classical
  let g : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let r : Tm V → Tm (Empty ⊕ Fin (Fintype.card V)) := fun s => s.bind fun x => x_ (g x)
  let e' : ℕ → I.M := fun i => if h : i < Fintype.card V then e (g.symm ⟨i, h⟩) else I.z
  have he : (fun x => e' (g x)) = e := by funext x; simp [e']
  have key : ∀ s s', fmI I (ins I e' (Fintype.card V)) (.eq (r s) (r s')) =
      eqT I (tr I e s) (tr I e s') := by
    intro s s'
    have := tr_ren (I := I) (fun x => g x) e'
    rw [he] at this
    rw [← this s, ← this s']; rfl
  let A := Computations.imps l (fun i => .eq (r (H i).1) (r (H i).2)) (.eq (r c) (r d))
  have hA : Pr I t (fmI I (ins I e' (Fintype.card V)) A) := by
    refine Pr.close _ A e' (Pr.intro hT (complete hT.pa fun J _ => ?_))
    rw [J.holds_close]
    intro v
    have q : ∀ s, J.tm (J.env v) (r s) = J.tm (fun x => v (g x)) s := fun s => J.tm_bind _ _ s
    rw [sat_imps]
    simp only [Interp.Sat, q]
    exact h J _
  rw [← key]
  exact Pr.imps l _ _ hA fun i => by rw [key]; exact hp i

/-! ### All computations are provable -/

variable (I) in
/-- The tree of the equation `f(v) = y`. -/
def comp (t : Sym 1) {k : ℕ} (f : Sym k) (v : Fin k → I.M) (y : I.M) : Prop :=
  Pr I t (eqT I (args (nodI I) (I.num 3) (nodI I (I.num 2) (I.num (symN f)) I.z) k
    fun i => I.fn numS ![v i]) (I.fn numS ![y]))

lemma T_args (s : I.M) : ∀ (k : ℕ) (a : Fin k → I.M → I.M), (∀ i, Mod.T (a i)) →
    Mod.T fun x => args (nodI I) (I.num 3) s k fun i => a i x
  | 0, a, _ => .const _
  | k + 1, a, h => by
    have := T_args s k (fun i => a i.castSucc) fun i => h _
    exact Mod.T.f3 nod (.const _) this (h _)

include hT in
/-- `PA` proves for `y = f(x)` that the sentence `f(x) = y` with the numerals of `x` and `y` is
provable. Induction on the way in which `f` is built, and for a primitive recursion induction in
the model. -/
theorem computations {k : ℕ} (f : Sym k) : ∀ v : Fin k → I.M, comp I t f v (I.fn f v) := by
  induction f with
  | zero =>
    intro v
    have := Pr.eqs (I := I) hT (V := Empty) (l := 0) Fin.elim0 .zero .zero (fun _ _ _ => rfl)
      Empty.elim (fun i => i.elim0)
    rw [comp, Mod.fn_zero, numS_z, tmN_zero, num_node, num0]
    exact this
  | succ =>
    intro v
    have := Pr.eqs (I := I) hT (V := Unit) (l := 0) Fin.elim0 (.var ()) (.var ()) (fun _ _ _ => rfl)
      (fun _ => I.S (v 0)) (fun i => i.elim0)
    have e : I.fn .succ v = I.S (v 0) := by
      rw [Mod.S]; congr 1; funext i; fin_cases i; rfl
    rw [comp, e]
    have q : (fun i => I.fn numS ![v i]) = fun _ : Fin 1 => I.fn numS ![v 0] := by
      funext i; fin_cases i; rfl
    rw [q, numS_S]
    simp only [tr, numS_S] at this
    convert this using 2
    simp only [num_node, num0]; rfl
  | @proj k i =>
    intro v
    have := Pr.eqs (I := I) hT (V := Fin k) (l := 0) Fin.elim0 (.app (.proj i) .var) (.var i)
      (fun J e _ => by simp only [Interp.tm, Mod.fn_proj]) v (fun i => i.elim0)
    rw [comp, Mod.fn_proj]; exact this
  | @comp k r f u hf hu =>
    intro v
    -- the variables are the arguments, the values of the inner functions, and the value
    let V := Fin k ⊕ Fin r ⊕ Unit
    let H : Fin (r + 1) → Tm V × Tm V := Fin.snoc
      (fun j => (.app (u j) fun i => .var (.inl i), .var (.inr (.inl j))))
      (.app f fun j => .var (.inr (.inl j)), .var (.inr (.inr ())))
    have := Pr.eqs (I := I) hT H (.app (.comp f u) fun i => .var (.inl i)) (.var (.inr (.inr ())))
      (fun J e h => by
        have h1 := h (Fin.last r)
        have h2 : ∀ j, _ := fun j => h (Fin.castSucc j)
        simp only [H, Fin.snoc_last, Fin.snoc_castSucc, Interp.tm] at h1 h2
        simp only [Interp.tm, Mod.fn_comp, h2]; exact h1)
      (Sum.elim v (Sum.elim (fun j => I.fn (u j) v) fun _ => I.fn (.comp f u) v))
      (fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [H, Fin.snoc_last]
          rw [Mod.fn_comp]; exact hf fun j => I.fn (u j) v
        · simp only [H, Fin.snoc_castSucc]; exact hu j v)
    exact this
  | @prec k g h hg hh =>
    intro v
    -- induction on the first argument `z`
    have key : ∀ (w : Fin k → I.M) (z : I.M),
        comp I t (.prec g h) (Fin.cons z w) (I.fn (.prec g h) (Fin.cons z w)) := by
      intro w z
      have tf : ∀ i : Fin (k + 1), Mod.T (I := I) fun z => (Fin.cons z w : Fin (k + 1) → I.M) i :=
        fun i => Fin.cases .id (fun j => .const (w j)) i
      refine Mod.ind_ex (s := th t) (f := fun z => eqT I (args (nodI I) (I.num 3)
        (nodI I (I.num 2) (I.num (symN (.prec g h))) I.z) (k + 1)
          fun i => I.fn numS ![(Fin.cons z w : Fin (k + 1) → I.M) i])
          (I.fn numS ![I.fn (.prec g h) (Fin.cons z w)])) ?_ ?_ (fun z ih => ?_) z
      · exact Mod.T.f3 nod (.const _) (T_args _ _ _ fun i => .f1 numS (tf i))
          (.f1 numS (.fn _ tf))
      · let V := Fin k ⊕ Unit
        have := Pr.eqs (I := I) hT (V := V) (l := 1)
          (fun _ => (.app g fun i => .var (.inl i), .var (.inr ())))
          (.app (.prec g h) (Fin.cons .zero fun i => .var (.inl i))) (.var (.inr ()))
          (fun J e h => by
            have := h 0
            rw [← this]
            simp only [Interp.tm]
            rw [← Mod.fn_prec0 g]
            congr 1; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Interp.tm])
          (Sum.elim w fun _ => I.fn g w) (fun _ => hg w)
        have e : I.fn (.prec g h) (Fin.cons I.z w) = I.fn g w := Mod.fn_prec0 g h w
        rw [e]
        have q : (fun i => I.fn numS ![(Fin.cons I.z w : Fin (k + 1) → I.M) i]) = fun i =>
            tr I (Sum.elim w fun _ : Unit => I.fn g w)
              ((Fin.cons .zero fun i => .var (.inl i) : Fin (k + 1) → Tm V) i) := by
          funext i; refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero, numS_z, tmN_zero, num_node, num0]; rfl
          · simp only [Fin.cons_succ]; rfl
        change Pr I t _
        rw [q]; exact this
      · -- the variables are `x`, `z`, `y = f(z, x)` and `w = h(y, z, x)`
        let V := Fin k ⊕ Fin 3
        let zz : Tm V := .var (.inr 0)
        let yy : Tm V := .var (.inr 1)
        let ww : Tm V := .var (.inr 2)
        let xx : Fin k → Tm V := fun i => .var (.inl i)
        let y := I.fn (.prec g h) (Fin.cons z w)
        have := Pr.eqs (I := I) hT (V := V) (l := 2)
          ![(.app (.prec g h) (Fin.cons zz xx), yy), (.app h (Fin.cons yy (Fin.cons zz xx)), ww)]
          (.app (.prec g h) (Fin.cons zz.succ xx)) ww
          (fun J e q => by
            have q1 := q 0; have q2 := q 1
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Interp.tm] at q1 q2
            have c : ∀ {m} (s : Tm V) (r : Fin m → Tm V),
                (fun i => J.tm e ((Fin.cons s r : Fin (m + 1) → Tm V) i)) =
                  Fin.cons (J.tm e s) fun i => J.tm e (r i) := by
              intro m s r; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
            rw [c] at q1 q2
            rw [c] at q2
            simp only [Interp.tm]
            rw [c, tm_S, Mod.fn_precS, q1, ← q2])
          (Sum.elim w ![z, y, I.fn h (Fin.cons y (Fin.cons z w))])
          (fun i => by
            have c : ∀ {m} (s : Tm V) (r : Fin m → Tm V) (e : V → I.M),
                (fun i => tr I e ((Fin.cons s r : Fin (m + 1) → Tm V) i)) =
                  Fin.cons (tr I e s) fun i => tr I e (r i) := by
              intro m s r e; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
            have c' : ∀ {m} (s : I.M) (r : Fin m → I.M),
                (fun i => I.fn numS ![(Fin.cons s r : Fin (m + 1) → I.M) i]) =
                  Fin.cons (I.fn numS ![s]) fun i => I.fn numS ![r i] := by
              intro m s r; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
            refine Fin.cases ?_ (fun i => ?_) i
            · simp only [Matrix.cons_val_zero, tr]
              rw [c]
              have := ih
              rw [c'] at this; exact this
            · obtain rfl : i = 0 := Subsingleton.elim _ _
              have := hh (Fin.cons y (Fin.cons z w))
              rw [comp, c', c'] at this
              change Pr I t (eqT I (args (nodI I) (I.num 3) (nodI I (I.num 2) (I.num (symN h)) I.z)
                (k + 2) fun i => tr I (Sum.elim w ![z, y, I.fn h (Fin.cons y (Fin.cons z w))])
                  ((Fin.cons yy (Fin.cons zz xx) : Fin (k + 2) → Tm V) i)) _)
              rw [c, c]; exact this)
        have e : I.fn (.prec g h) (Fin.cons (I.S z) w) = I.fn h (Fin.cons y (Fin.cons z w)) :=
          Mod.fn_precS g h z w
        rw [e]
        have q : (fun i => I.fn numS ![(Fin.cons (I.S z) w : Fin (k + 1) → I.M) i]) = fun i =>
            tr I (Sum.elim w ![z, y, I.fn h (Fin.cons y (Fin.cons z w))])
              ((Fin.cons zz.succ xx : Fin (k + 1) → Tm V) i) := by
          funext i; refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero, numS_S, num_node, num0]; rfl
          · simp only [Fin.cons_succ]; rfl
        change Pr I t _
        rw [q]; exact this
    have := key (Fin.tail v) (v 0)
    rwa [Fin.cons_self_tail] at this
end
end Arche.Lessons.TypesAndTruth.Computations
