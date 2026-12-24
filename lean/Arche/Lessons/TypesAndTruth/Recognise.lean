import Arche.Lessons.TypesAndTruth.Codes

/-!
# The numbers of formulas can be recognised

The symbol `srt` belongs to a function that tells for a number whether it is the number of a
symbol, a term or a formula, and how many free variables are needed.
-/

noncomputable section
namespace Arche.Lessons.TypesAndTruth.Recognise
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Codes

attribute [local irreducible] rec2 nd hd tl

/-! ### The symbols in `ℕ` -/

@[simp] lemma ev_lam {k : ℕ} (t : Tm (Empty ⊕ Fin k)) (v : Fin k → ℕ) :
    (lam t).ev v = t.ev (Sum.elim Empty.elim v) := by
  induction t with
  | var x =>
    rcases x with x | i
    · exact x.elim
    · rfl
  | app f a ih => simp only [lam, Sym.ev, Tm.ev, ih]

section
variable {X : Type} (e : X → ℕ)
@[simp] lemma ev_a1 (f) (s : Tm X) : (a1 f s).ev e = f.ev ![s.ev e] := by
  simp only [a1, Tm.ev]; congr 1; funext i; fin_cases i; rfl
@[simp] lemma ev_a2 (f) (s t : Tm X) : (a2 f s t).ev e = f.ev ![s.ev e, t.ev e] := by
  simp only [a2, Tm.ev]; congr 1; funext i; fin_cases i <;> rfl
@[simp] lemma ev_a3 (f) (s t u : Tm X) : (a3 f s t u).ev e = f.ev ![s.ev e, t.ev e, u.ev e] := by
  simp only [a3, Tm.ev]; congr 1; funext i; fin_cases i <;> rfl
@[simp] lemma ev_x {k : ℕ} (v : Fin k → ℕ) (i : Fin k) :
    (x_ i : Tm (Empty ⊕ Fin k)).ev (Sum.elim Empty.elim v) = v i := rfl
@[simp] lemma ev_z : (Tm.zero : Tm X).ev e = 0 := rfl
@[simp] lemma ev_S (t : Tm X) : t.succ.ev e = t.ev e + 1 := rfl
end

@[simp] lemma ev_cond (c a b : ℕ) : cond.ev ![c, a, b] = if c = 0 then a else b := by
  cases c with
  | zero => exact cond_z (I := N) a b
  | succ c => rw [ite_eq_right (Nat.succ_ne_zero c)]; exact cond_S (I := N) a b c
@[simp] lemma ev_add (x y : ℕ) : add.ev ![y, x] = x + y := by
  induction y with
  | zero => exact add_z (I := N) x
  | succ y ih => exact (add_S (I := N) x y).trans (congrArg Nat.succ ih)
@[simp] lemma ev_pred (x : ℕ) : pred.ev ![x] = x - 1 := by
  cases x with
  | zero => exact pred_z (I := N)
  | succ c => exact pred_S (I := N) c
@[simp] lemma ev_sub (x y : ℕ) : sub.ev ![y, x] = x - y := by
  induction y with
  | zero => exact sub_z (I := N) x
  | succ y ih =>
    refine (sub_S (I := N) x y).trans ?_
    change pred.ev ![sub.ev ![y, x]] = _
    rw [ih, ev_pred]; omega
@[simp] lemma ev_eqt (x y : ℕ) : eqt.ev ![x, y] = 0 ↔ x = y := by
  simp [eqt]; omega
@[simp] lemma ev_nd (x y : ℕ) : nd.ev ![x, y] = tri.ev ![x + y] + y + 1 := by simp [nd]

/-- The two members of a pair. -/
def H (c : ℕ) : ℕ := hd.ev ![c]
def L (c : ℕ) : ℕ := tl.ev ![c]
/-- The number of a pair. -/
def D (x y : ℕ) : ℕ := nd.ev ![x, y]

@[simp] lemma H_D (x y : ℕ) : H (D x y) = x := hd_nd (I := N) x y
@[simp] lemma L_D (x y : ℕ) : L (D x y) = y := tl_nd (I := N) x y
@[simp] lemma H_0 : H 0 = 0 := hd_z (I := N)
@[simp] lemma L_0 : L 0 = 0 := tl_z (I := N)
lemma D_inj {x y u v : ℕ} (h : D x y = D u v) : x = u ∧ y = v :=
  ⟨by simpa using congrArg H h, by simpa using congrArg L h⟩
lemma tri_succ (n : ℕ) : tri.ev ![n + 1] = tri.ev ![n] + n + 1 := by
  refine (tri_S (I := N) n).trans ?_
  change add.ev ![n, tri.ev ![n]] + 1 = _
  simp
lemma tri_zero : tri.ev ![0] = 0 := tri_z (I := N)

/-- Every number other than `0` is a pair. -/
lemma D_surj {c : ℕ} (h : c ≠ 0) : D (H c) (L c) = c := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  have : ∀ n, ∃ w b, b ≤ w ∧ n = tri.ev ![w] + b := by
    intro n
    induction n with
    | zero => exact ⟨0, 0, le_rfl, by simp [tri_zero]⟩
    | succ n ih =>
      obtain ⟨w, b, hb, rfl⟩ := ih
      rcases hb.lt_or_eq with hb | rfl
      · exact ⟨w, b + 1, hb, by omega⟩
      · exact ⟨b + 1, 0, by omega, by rw [tri_succ]⟩
  obtain ⟨w, b, hb, rfl⟩ := this n
  have : (tri.ev ![w] + b).succ = D (w - b) b := by
    rw [D, ev_nd, Nat.sub_add_cancel hb]
  rw [this, H_D, L_D]

lemma D_pos (x y : ℕ) : D x y ≠ 0 := by simp [D]
lemma lt_D (x y : ℕ) : x < D x y ∧ y < D x y := by
  obtain ⟨⟨d, h⟩, ⟨d', h'⟩⟩ := lt_nd (I := N) x y
  change ℕ at d d'
  replace h : D x y = x + 1 + d := h.trans (ev_add (x + 1) d)
  replace h' : D x y = y + 1 + d' := h'.trans (ev_add (y + 1) d')
  omega

@[simp] lemma ev_hd (c : ℕ) : hd.ev ![c] = H c := rfl
@[simp] lemma ev_tl (c : ℕ) : tl.ev ![c] = L c := rfl
lemma node_eq (t a b : ℕ) : node t a b = D t (D a b) := by
  rw [node_def]; exact fn_nod (I := N) t a b
@[simp] lemma ev_nod (t a b : ℕ) : nod.ev ![t, a, b] = node t a b := (node_def t a b).symm
lemma node_inj {t a b t' a' b' : ℕ} (h : node t a b = node t' a' b') :
    t = t' ∧ a = a' ∧ b = b' := by
  rw [node_eq, node_eq] at h
  obtain ⟨h1, h2⟩ := D_inj h
  exact ⟨h1, D_inj h2⟩
lemma node_lt (t a b : ℕ) : a < node t a b ∧ b < node t a b := by
  rw [node_eq]
  have := lt_D t (D a b); have := lt_D a b; omega
@[simp] lemma H_node (t a b : ℕ) : H (node t a b) = t := by rw [node_eq, H_D]
@[simp] lemma HL_node (t a b : ℕ) : H (L (node t a b)) = a := by rw [node_eq, L_D, H_D]
@[simp] lemma LL_node (t a b : ℕ) : L (L (node t a b)) = b := by rw [node_eq, L_D, L_D]

lemma rec2_zero (g : Sym 6) (e : ℕ) : (rec2 g).ev ![0, e] = 0 := rec2_z (I := N) g e
lemma rec2_nil' (g : Sym 6) (t e : ℕ) : (rec2 g).ev ![D t 0, e] = 0 := rec2_nil (I := N) g t e
lemma rec2_node (g : Sym 6) (t a b e : ℕ) : (rec2 g).ev ![node t a b, e] =
    g.ev ![t, a, b, (rec2 g).ev ![a, e], (rec2 g).ev ![b, e], e] := by
  rw [node_def]; exact rec2_nod (I := N) g t a b e

/-- A number is a node, or a recursion over trees has the value `0` at it. -/
lemma node_or (c : ℕ) : (∃ t a b, c = node t a b) ∨ ∀ (g : Sym 6) e, (rec2 g).ev ![c, e] = 0 := by
  by_cases h : c = 0
  · right; intro g e; rw [h, rec2_zero]
  by_cases h' : L c = 0
  · right; intro g e
    have hc : c = D (H c) 0 := by rw [← h', D_surj h]
    generalize H c = t at hc
    subst hc; exact rec2_nil' g t e
  · left; exact ⟨H c, H (L c), L (L c), by rw [node_eq, D_surj h', D_surj h]⟩

/-! ### The kind of a tree -/

section
variable {X : Type}
/-- `(k, u, v)`: the kind `k`, the number `u` of variables, and the number `v` of the arguments
that are still missing. The kinds are `1` symbol, `2` composition, `3` term, `4` formula. -/
def mk (k : ℕ) (u v : Tm X) : Tm X := a2 nd (.num k) (a2 nd u v)
def kd (s : Tm X) : Tm X := a1 hd s
def vr (s : Tm X) : Tm X := a1 hd (a1 tl s)
def ms (s : Tm X) : Tm X := a1 tl (a1 tl s)
def pl (s t : Tm X) : Tm X := a2 add t s
def mx (s t : Tm X) : Tm X := pl s (a2 sub s t)
def eqn (s : Tm X) (k : ℕ) : Tm X := a2 eqt s (.num k)
/-- `t` if all conditions `s` are `0`, and otherwise `0`. -/
def when (s t : Tm X) : Tm X := a3 cond s t .zero
end

def G3 : Sym 2 := lam (when (pl (eqn (kd (x_ 0)) 3) (pl (eqn (kd (x_ 1)) 3)
  (pl (a2 sub (ms (x_ 0)) (.num 1)) (ms (x_ 1)))))
  (mk 3 (mx (vr (x_ 0)) (vr (x_ 1))) (a1 pred (ms (x_ 0)))))
def G4 : Sym 2 := lam (when (pl (eqn (kd (x_ 0)) 3) (pl (eqn (kd (x_ 1)) 3)
  (pl (ms (x_ 0)) (ms (x_ 1))))) (mk 4 (mx (vr (x_ 0)) (vr (x_ 1))) .zero))
def G6 : Sym 2 := lam (when (pl (eqn (kd (x_ 0)) 4) (eqn (kd (x_ 1)) 4))
  (mk 4 (mx (vr (x_ 0)) (vr (x_ 1))) .zero))
def G8 : Sym 1 := lam (when (eqn (kd (x_ 0)) 4) (mk 4 (a1 pred (vr (x_ 0))) .zero))

/-- The nodes for symbols. -/
def Gs : Sym 6 := lam
  (a3 cond (eqn (x_ 0) 10) (when (pl (x_ 1) (x_ 2)) (mk 1 (.num 0) .zero))
  (a3 cond (eqn (x_ 0) 11) (when (pl (x_ 1) (x_ 2)) (mk 1 (.num 1) .zero))
  (a3 cond (eqn (x_ 0) 12) (when (a2 sub (x_ 1) (x_ 2).succ) (mk 1 (x_ 1) .zero))
  (a3 cond (eqn (x_ 0) 13) (when (eqn (kd (x_ 4)) 1) (mk 2 (x_ 1) (vr (x_ 4))))
  (a3 cond (eqn (x_ 0) 14) (when (pl (eqn (kd (x_ 3)) 2) (pl (eqn (kd (x_ 4)) 1)
    (pl (a2 sub (ms (x_ 3)) (.num 1)) (a2 eqt (vr (x_ 4)) (vr (x_ 3))))))
      (mk 2 (vr (x_ 3)) (a1 pred (ms (x_ 3)))))
  (a3 cond (eqn (x_ 0) 15) (when (pl (eqn (kd (x_ 3)) 2) (pl (ms (x_ 3)) (x_ 2)))
    (mk 1 (vr (x_ 3)) .zero))
  (a3 cond (eqn (x_ 0) 16) (when (pl (eqn (kd (x_ 3)) 1) (pl (eqn (kd (x_ 4)) 1)
    (a2 eqt (vr (x_ 4)) (vr (x_ 3)).succ.succ))) (mk 1 (vr (x_ 3)).succ .zero))
  .zero)))))))

/-- The kind of a node from the kinds of its parts. -/
def Gk : Sym 6 := lam
  (a3 cond (eqn (x_ 0) 1) (when (x_ 2) (mk 3 (x_ 1).succ .zero))
  (a3 cond (eqn (x_ 0) 2) (when (pl (eqn (kd (x_ 3)) 1) (x_ 2)) (mk 3 .zero (vr (x_ 3))))
  (a3 cond (eqn (x_ 0) 3) (a2 G3 (x_ 3) (x_ 4))
  (a3 cond (eqn (x_ 0) 4) (a2 G4 (x_ 3) (x_ 4))
  (a3 cond (eqn (x_ 0) 5) (a2 G4 (x_ 3) (x_ 4))
  (a3 cond (eqn (x_ 0) 6) (a2 G6 (x_ 3) (x_ 4))
  (a3 cond (eqn (x_ 0) 7) (a2 G6 (x_ 3) (x_ 4))
  (a3 cond (eqn (x_ 0) 8) (when (x_ 2) (a1 G8 (x_ 3)))
  (a3 cond (eqn (x_ 0) 9) (when (x_ 2) (a1 G8 (x_ 3)))
  (.app Gs x_))))))))))

/-- The kind of a tree. -/
def srt : Sym 1 := lam (a2 (rec2 Gk) (x_ 0) .zero)

def K (k u v : ℕ) : ℕ := D k (D u v)
lemma K_inj {k u v k' u' v' : ℕ} (h : K k u v = K k' u' v') : k = k' ∧ u = u' ∧ v = v' :=
  ⟨(D_inj h).1, D_inj (D_inj h).2⟩
def sr (c : ℕ) : ℕ := srt.ev ![c]
/-- The parts of the kind. -/
def kk (s : ℕ) : ℕ := H s
def kv (s : ℕ) : ℕ := H (L s)
def km (s : ℕ) : ℕ := L (L s)
@[simp] lemma kk_K (k u v) : kk (K k u v) = k := H_D _ _
@[simp] lemma kv_K (k u v) : kv (K k u v) = u := by simp [kv, K]
@[simp] lemma km_K (k u v) : km (K k u v) = v := by simp [km, K]
@[simp] lemma kk_0 : kk 0 = 0 := H_0

section
variable {X : Type} (e : X → ℕ) (s t : Tm X)
@[simp] lemma ev_mk (k) : (mk k s t).ev e = K k (s.ev e) (t.ev e) := by simp [mk, K, D]
@[simp] lemma ev_kd : (kd s).ev e = kk (s.ev e) := by simp [kd, kk]
@[simp] lemma ev_vr : (vr s).ev e = kv (s.ev e) := by simp [vr, kv]
@[simp] lemma ev_ms : (ms s).ev e = km (s.ev e) := by simp [ms, km]
@[simp] lemma ev_pl : (pl s t).ev e = s.ev e + t.ev e := by simp [pl]
@[simp] lemma ev_mx : (mx s t).ev e = max (s.ev e) (t.ev e) := by simp [mx]; omega
@[simp] lemma ev_eqn (k) : (eqn s k).ev e = 0 ↔ s.ev e = k := by simp [eqn]
@[simp] lemma ev_when : (when s t).ev e = if s.ev e = 0 then t.ev e else 0 := by simp [when]
end

lemma ev_G3 (a b : ℕ) : G3.ev ![a, b] = if kk a = 3 ∧ kk b = 3 ∧ km a ≠ 0 ∧ km b = 0 then
    K 3 (max (kv a) (kv b)) (km a - 1) else 0 := by
  simp [G3, Nat.one_le_iff_ne_zero, Nat.sub_eq_zero_iff_le]
lemma ev_G4 (a b : ℕ) : G4.ev ![a, b] = if kk a = 3 ∧ kk b = 3 ∧ km a = 0 ∧ km b = 0 then
    K 4 (max (kv a) (kv b)) 0 else 0 := by simp [G4]
lemma ev_G6 (a b : ℕ) : G6.ev ![a, b] = if kk a = 4 ∧ kk b = 4 then
    K 4 (max (kv a) (kv b)) 0 else 0 := by simp [G6]
lemma ev_G8 (a : ℕ) : G8.ev ![a] = if kk a = 4 then K 4 (kv a - 1) 0 else 0 := by simp [G8]

lemma ev_Gs (t a b x y z : ℕ) : Gs.ev ![t, a, b, x, y, z] =
    if t = 10 then if a = 0 ∧ b = 0 then K 1 0 0 else 0 else
    if t = 11 then if a = 0 ∧ b = 0 then K 1 1 0 else 0 else
    if t = 12 then if b < a then K 1 a 0 else 0 else
    if t = 13 then if kk y = 1 then K 2 a (kv y) else 0 else
    if t = 14 then if kk x = 2 ∧ kk y = 1 ∧ km x ≠ 0 ∧ kv y = kv x then
      K 2 (kv x) (km x - 1) else 0 else
    if t = 15 then if kk x = 2 ∧ km x = 0 ∧ b = 0 then K 1 (kv x) 0 else 0 else
    if t = 16 then if kk x = 1 ∧ kk y = 1 ∧ kv y = kv x + 1 + 1 then
      K 1 (kv x + 1) 0 else 0 else 0 := by
  simp only [Gs, ev_lam, ev_a3, ev_cond, ev_eqn, ev_x, ev_when, ev_mk, ev_pl, ev_kd, ev_vr,
    ev_ms, ev_S, ev_z, ev_a2, ev_a1, ev_sub, ev_pred, ev_eqt, Nat.add_eq_zero_iff, Tm.ev_num]
  simp [Nat.sub_eq_zero_iff_le, Nat.pos_iff_ne_zero, Nat.succ_le_iff]
  congr!

lemma sr_node (t a b : ℕ) : sr (node t a b) =
    if t = 1 then if b = 0 then K 3 (a + 1) 0 else 0 else
    if t = 2 then if kk (sr a) = 1 ∧ b = 0 then K 3 0 (kv (sr a)) else 0 else
    if t = 3 then G3.ev ![sr a, sr b] else
    if t = 4 then G4.ev ![sr a, sr b] else if t = 5 then G4.ev ![sr a, sr b] else
    if t = 6 then G6.ev ![sr a, sr b] else if t = 7 then G6.ev ![sr a, sr b] else
    if t = 8 then if b = 0 then G8.ev ![sr a] else 0 else
    if t = 9 then if b = 0 then G8.ev ![sr a] else 0 else
    if t = 10 then if a = 0 ∧ b = 0 then K 1 0 0 else 0 else
    if t = 11 then if a = 0 ∧ b = 0 then K 1 1 0 else 0 else
    if t = 12 then if b < a then K 1 a 0 else 0 else
    if t = 13 then if kk (sr b) = 1 then K 2 a (kv (sr b)) else 0 else
    if t = 14 then if kk (sr a) = 2 ∧ kk (sr b) = 1 ∧ km (sr a) ≠ 0 ∧ kv (sr b) = kv (sr a) then
      K 2 (kv (sr a)) (km (sr a) - 1) else 0 else
    if t = 15 then if kk (sr a) = 2 ∧ km (sr a) = 0 ∧ b = 0 then K 1 (kv (sr a)) 0 else 0 else
    if t = 16 then if kk (sr a) = 1 ∧ kk (sr b) = 1 ∧ kv (sr b) = kv (sr a) + 1 + 1 then
      K 1 (kv (sr a) + 1) 0 else 0 else 0 := by
  have e : ∀ c, sr c = (rec2 Gk).ev ![c, 0] := fun c => by simp [sr, srt]
  rw [e, rec2_node, ← e, ← e]
  have x : ∀ v : Fin 6 → ℕ, (Tm.app Gs x_ : Tm (Empty ⊕ Fin 6)).ev (Sum.elim Empty.elim v) =
      Gs.ev v := fun v => rfl
  simp only [Gk, ev_lam, ev_a3, ev_cond, ev_eqn, ev_x, ev_when, ev_mk, ev_pl, ev_kd, ev_vr,
    ev_S, ev_z, ev_a2, ev_a1, Nat.add_eq_zero_iff]
  rw [x, ev_Gs]; rfl

/-! ### Trees of symbols, terms and formulas -/

variable {n : ℕ}
lemma sr_0 : sr 0 = 0 := by
  have : sr 0 = (rec2 Gk).ev ![0, 0] := by simp [sr, srt]
  rw [this, rec2_zero]

lemma sr_args3 (s : ℕ) : ∀ (k : ℕ) (a : Fin k → ℕ) (j : ℕ), sr s = K 3 0 (k + j) →
    (∀ i, kk (sr (a i)) = 3 ∧ km (sr (a i)) = 0 ∧ kv (sr (a i)) ≤ n) →
    ∃ u ≤ n, sr (args node 3 s k a) = K 3 u j
  | 0, a, j, hs, _ => ⟨0, Nat.zero_le _, by simpa [args] using hs⟩
  | k + 1, a, j, hs, h => by
    obtain ⟨u, hu, e⟩ := sr_args3 s k (fun i => a i.castSucc) (j + 1)
      (by rw [hs]; congr 1; omega) fun i => h _
    obtain ⟨h1, h2, h3⟩ := h (Fin.last k)
    refine ⟨max u (kv (sr (a (Fin.last k)))), max_le hu h3, ?_⟩
    rw [args, sr_node]
    simp [e, ev_G3, h1, h2]

lemma sr_args14 (s : ℕ) {m : ℕ} : ∀ (k : ℕ) (a : Fin k → ℕ) (j : ℕ), sr s = K 2 m (k + j) →
    (∀ i, sr (a i) = K 1 m 0) → sr (args node 14 s k a) = K 2 m j
  | 0, a, j, hs, _ => by simpa [args] using hs
  | k + 1, a, j, hs, h => by
    have e := sr_args14 s k (fun i => a i.castSucc) (j + 1) (by rw [hs]; congr 1; omega) fun i => h _
    rw [args, sr_node]
    simp [e, h]

lemma sr_sym {k : ℕ} (f : Sym k) : sr (symN f) = K 1 k 0 := by
  unfold symN
  induction f with
  | zero => simp only [symT, id]; rw [sr_node]; simp
  | succ => simp only [symT, id]; rw [sr_node]; simp
  | proj i => simp only [symT, id]; rw [sr_node]; simp
  | @comp k r f u hf hu =>
    simp only [symT, id]
    rw [sr_node, sr_args14 (m := k) _ r _ 0 ?_ hu]
    · simp
    · rw [sr_node]; simp [hf]
  | prec g h hg hh => simp only [symT, id]; rw [sr_node]; simp [hg, hh]

lemma sr_tm (t : Tm (Empty ⊕ Fin n)) : ∃ u ≤ n, sr (tmN t) = K 3 u 0 := by
  induction t with
  | var x =>
    rcases x with x | i
    · exact x.elim
    · refine ⟨i + 1, i.2, ?_⟩
      change sr (node 1 i 0) = _
      rw [sr_node]; simp
  | @app k f a ih =>
    refine sr_args3 _ k _ 0 ?_ fun i => ?_
    · have := sr_sym f
      simp only [id, symN] at this ⊢; rw [sr_node]; simp [this]
    · obtain ⟨u, hu, e⟩ := ih i
      simp only [tmN] at e; rw [e]; simpa using hu

lemma sr_code (A : Fm Empty n) : ∃ u ≤ n, sr (numb A) = K 4 u 0 := by
  have M : ∀ {u v n : ℕ}, u ≤ n → v ≤ n → max u v ≤ n := fun h h' => max_le h h'
  unfold numb
  induction A with
  | eq s t =>
    obtain ⟨u, hu, e⟩ := sr_tm s; obtain ⟨v, hv, e'⟩ := sr_tm t
    simp only [tmN] at e e'
    exact ⟨_, M hu hv, by simp only [fmT, id]; rw [sr_node]; simp [ev_G4, e, e']⟩
  | ne s t =>
    obtain ⟨u, hu, e⟩ := sr_tm s; obtain ⟨v, hv, e'⟩ := sr_tm t
    simp only [tmN] at e e'
    exact ⟨_, M hu hv, by simp only [fmT, id]; rw [sr_node]; simp [ev_G4, e, e']⟩
  | and A B ia ib =>
    obtain ⟨u, hu, e⟩ := ia; obtain ⟨v, hv, e'⟩ := ib
    exact ⟨_, M hu hv, by simp only [fmT, id]; rw [sr_node]; simp [ev_G6, e, e']⟩
  | or A B ia ib =>
    obtain ⟨u, hu, e⟩ := ia; obtain ⟨v, hv, e'⟩ := ib
    exact ⟨_, M hu hv, by simp only [fmT, id]; rw [sr_node]; simp [ev_G6, e, e']⟩
  | all A ih =>
    obtain ⟨u, hu, e⟩ := ih
    exact ⟨u - 1, by omega, by simp only [fmT, id]; rw [sr_node]; simp [ev_G8, e]⟩
  | ex A ih =>
    obtain ⟨u, hu, e⟩ := ih
    exact ⟨u - 1, by omega, by simp only [fmT, id]; rw [sr_node]; simp [ev_G8, e]⟩

/-- What the kind `(k, u, v)` says about the number `c`. -/
def Good' (k u v c : ℕ) : Prop :=
  (k = 1 → ∃ f : Sym u, symN f = c) ∧
  (k = 2 → ∃ (r : ℕ) (f : Sym (r + v)) (w : Fin r → Sym u),
    c = args node 14 (node 13 u (symN f)) r fun j => symN (w j)) ∧
  (k = 3 → ∀ n, u ≤ n → (v = 0 ∧ ∃ i : Fin n, c = tmN (x_ i)) ∨
    ∃ (r : ℕ) (f : Sym (r + v)) (a : Fin r → Tm (Empty ⊕ Fin n)),
      c = args node 3 (node 2 (symN f) 0) r fun j => tmN (a j)) ∧
  (k = 4 → ∀ n, u ≤ n → ∃ A : Fm Empty n, numb A = c)

def Good (c : ℕ) : Prop := Good' (kk (sr c)) (kv (sr c)) (km (sr c)) c

lemma Good.term {c : ℕ} (h : Good c) (h3 : kk (sr c) = 3) (h0 : km (sr c) = 0) {n : ℕ}
    (hn : kv (sr c) ≤ n) : ∃ t : Tm (Empty ⊕ Fin n), tmN t = c := by
  rcases h.2.2.1 h3 n hn with ⟨_, i, e⟩ | ⟨r, f, a, e⟩
  · exact ⟨_, e.symm⟩
  · have : ∃ f' : Sym r, symN f' = symN f := by
      revert f; rw [h0]; exact fun f _ => ⟨f, rfl⟩
    obtain ⟨f', hf⟩ := this
    refine ⟨.app f' a, ?_⟩
    rw [e, ← hf]; rfl

lemma good_of_zero {c : ℕ} (h : sr c = 0) : Good c := by
  simp only [Good, h, kk_0, Good']
  exact ⟨nofun, nofun, nofun, nofun⟩

lemma symN_comp {k r a : ℕ} {f : Sym r} {u : Fin r → Sym k}
    (h : a = args node 14 (node 13 k (symN f)) r fun j => symN (u j)) :
    symN (.comp f u) = node 15 a 0 := by subst h; rfl

set_option maxHeartbeats 400000 in
/-- A number with a kind is the number of an object of this kind. -/
lemma good (c : ℕ) : Good c := by
  induction c using Nat.strong_induction_on with | _ c ih =>
  rcases node_or c with ⟨t, a, b, rfl⟩ | h
  swap
  · have : sr c = (rec2 Gk).ev ![c, 0] := by simp [sr, srt]
    exact good_of_zero (this.trans (h _ _))
  have ga := ih a (node_lt t a b).1
  have gb := ih b (node_lt t a b).2
  by_cases h0 : sr (node t a b) = 0
  · exact good_of_zero h0
  have e := sr_node t a b
  rw [ev_G3, ev_G4, ev_G6, ev_G8] at e
  have J3 : ∀ {t}, t = 4 ∨ t = 5 → (kk (sr a) = 3 ∧ kk (sr b) = 3 ∧ km (sr a) = 0 ∧ km (sr b) = 0) →
      sr (node t a b) = K 4 (max (kv (sr a)) (kv (sr b))) 0 → Good (node t a b) := by
    rintro t ht ⟨h1, h2, h3, h4⟩ e
    simp only [Good, e, kk_K, kv_K, km_K]; unfold Good'
    refine ⟨nofun, nofun, nofun, fun _ n hn => ?_⟩
    obtain ⟨s, rfl⟩ := ga.term h1 h3 ((le_max_left _ _).trans hn)
    obtain ⟨s', rfl⟩ := gb.term h2 h4 ((le_max_right _ _).trans hn)
    rcases ht with rfl | rfl
    · exact ⟨.eq s s', rfl⟩
    · exact ⟨.ne s s', rfl⟩
  have J4 : ∀ {t}, t = 6 ∨ t = 7 → (kk (sr a) = 4 ∧ kk (sr b) = 4) →
      sr (node t a b) = K 4 (max (kv (sr a)) (kv (sr b))) 0 → Good (node t a b) := by
    rintro t ht ⟨h1, h2⟩ e
    simp only [Good, e, kk_K, kv_K, km_K]; unfold Good'
    refine ⟨nofun, nofun, nofun, fun _ n hn => ?_⟩
    obtain ⟨s, rfl⟩ := ga.2.2.2 h1 n ((le_max_left _ _).trans hn)
    obtain ⟨s', rfl⟩ := gb.2.2.2 h2 n ((le_max_right _ _).trans hn)
    rcases ht with rfl | rfl
    · exact ⟨.and s s', rfl⟩
    · exact ⟨.or s s', rfl⟩
  have J8 : ∀ {t}, t = 8 ∨ t = 9 → b = 0 → kk (sr a) = 4 →
      sr (node t a b) = K 4 (kv (sr a) - 1) 0 → Good (node t a b) := by
    rintro t ht rfl h1 e
    simp only [Good, e, kk_K, kv_K, km_K]; unfold Good'
    refine ⟨nofun, nofun, nofun, fun _ n hn => ?_⟩
    obtain ⟨s, rfl⟩ := ga.2.2.2 h1 (n + 1) (by omega)
    rcases ht with rfl | rfl
    · exact ⟨.all s, rfl⟩
    · exact ⟨.ex s, rfl⟩
  have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨
      t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 := by
    by_contra H
    simp only [not_or] at H
    simp only [H, ite_false] at e
    exact h0 e
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals
    simp only [Nat.reduceEqDiff, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, ite_true, ite_false] at e
    split_ifs at e with h h'
  all_goals try exact absurd e h0
  · -- a variable
    subst h
    simp only [Good, e, kk_K, kv_K, km_K]; unfold Good'
    exact ⟨nofun, nofun, fun _ n hn => .inl ⟨rfl, ⟨a, hn⟩, rfl⟩, nofun⟩
  · -- a symbol without its arguments
    obtain ⟨h, rfl⟩ := h
    obtain ⟨f, hf⟩ := ga.1 h
    simp only [Good, e, kk_K, kv_K, km_K]; unfold Good'
    refine ⟨nofun, nofun, fun _ n hn => .inr ⟨0, ?_⟩, nofun⟩
    rw [Nat.zero_add]
    exact ⟨f, Fin.elim0, by rw [hf]; rfl⟩
  · -- a further argument
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [Good, e, kk_K, kv_K, km_K]; unfold Good'
    refine ⟨nofun, nofun, fun _ n hn => .inr ?_, nofun⟩
    obtain ⟨s, rfl⟩ := gb.term h2 h4 ((le_max_right _ _).trans hn)
    rcases ga.2.2.1 h1 n ((le_max_left _ _).trans hn) with ⟨h, _⟩ | ⟨r, f, u, hu⟩
    · omega
    · refine ⟨r + 1, ?_⟩
      have : ∃ f' : Sym (r + 1 + (km (sr a) - 1)), symN f' = symN f := by
        have : r + 1 + (km (sr a) - 1) = r + km (sr a) := by omega
        rw [this]; exact ⟨f, rfl⟩
      obtain ⟨f', hf⟩ := this
      refine ⟨f', Fin.snoc u s, ?_⟩
      rw [hf, args]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [← hu]
  · exact J3 (.inl rfl) h e
  · exact J3 (.inr rfl) h e
  · exact J4 (.inl rfl) h e
  · exact J4 (.inr rfl) h e
  · exact J8 (.inl rfl) h h' e
  · exact J8 (.inr rfl) h h' e
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Good, e, kk_K, kv_K, km_K]; unfold Good'
    exact ⟨fun _ => ⟨.zero, rfl⟩, nofun, nofun, nofun⟩
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Good, e, kk_K, kv_K, km_K]; unfold Good'
    exact ⟨fun _ => ⟨.succ, rfl⟩, nofun, nofun, nofun⟩
  · simp only [Good, e, kk_K, kv_K, km_K]; unfold Good'
    exact ⟨fun _ => ⟨.proj ⟨b, h⟩, rfl⟩, nofun, nofun, nofun⟩
  · obtain ⟨f, hf⟩ := gb.1 h
    simp only [Good, e, kk_K, kv_K, km_K]; unfold Good'
    refine ⟨nofun, fun _ => ⟨0, ?_⟩, nofun, nofun⟩
    rw [Nat.zero_add]
    exact ⟨f, Fin.elim0, by rw [hf]; rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [Good, e, kk_K, kv_K, km_K]; unfold Good'
    refine ⟨nofun, fun _ => ?_, nofun, nofun⟩
    obtain ⟨s, hs⟩ := gb.1 h2
    obtain ⟨r, f, u, hu⟩ := ga.2.1 h1
    refine ⟨r + 1, ?_⟩
    have : ∃ f' : Sym (r + 1 + (km (sr a) - 1)), symN f' = symN f := by
      have : r + 1 + (km (sr a) - 1) = r + km (sr a) := by omega
      rw [this]; exact ⟨f, rfl⟩
    obtain ⟨f', hf⟩ := this
    have : ∃ s' : Sym (kv (sr a)), symN s' = b := by rw [← h4]; exact ⟨s, hs⟩
    obtain ⟨s', hs'⟩ := this
    refine ⟨f', Fin.snoc u s', ?_⟩
    rw [hf, args]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [← hu, hs']
  · obtain ⟨h1, h2, rfl⟩ := h
    simp only [Good, e, kk_K, kv_K, km_K]; unfold Good'
    refine ⟨fun _ => ?_, nofun, nofun, nofun⟩
    obtain ⟨r, f, u, hu⟩ := ga.2.1 h1
    have : ∃ f' : Sym r, symN f' = symN f := by
      revert f; rw [h2]; exact fun f _ => ⟨f, rfl⟩
    obtain ⟨f', hf⟩ := this
    exact ⟨.comp f' u, symN_comp (by rw [hf]; exact hu)⟩
  · obtain ⟨h1, h2, h3⟩ := h
    simp only [Good, e, kk_K, kv_K, km_K]; unfold Good'
    refine ⟨fun _ => ?_, nofun, nofun, nofun⟩
    obtain ⟨g, hg⟩ := ga.1 h1
    obtain ⟨s, hs⟩ := gb.1 h2
    have : ∃ s' : Sym (kv (sr a) + 1 + 1), symN s' = b := by rw [← h3]; exact ⟨s, hs⟩
    obtain ⟨s', hs'⟩ := this
    refine ⟨.prec g s', ?_⟩
    have : symN (.prec g s') = node 16 (symN g) (symN s') := rfl
    rw [this, hg, hs']

/-- A number is the number of a formula with `n` free variables exactly if its kind says so. -/
theorem is_code (c n : ℕ) : (kk (sr c) = 4 ∧ kv (sr c) ≤ n) ↔ ∃ A : Fm Empty n, numb A = c := by
  refine ⟨fun h => (good c).2.2.2 h.1 n h.2, ?_⟩
  rintro ⟨A, rfl⟩
  obtain ⟨u, hu, e⟩ := sr_code A
  rw [e]; simpa using hu

end Arche.Lessons.TypesAndTruth.Recognise
