import Arche.Lessons.TypesAndTruth.Models

/-!
# Pairs and recursion over binary trees in a model of `PA`

`nd x y` is one more than the usual number of the pair `(x, y)`, which is
`(0 + 1 + ⋯ + (x + y)) + y`. For a symbol `g` the symbol `trec g` belongs to the function with
the value `0` at `0` and the value `g(x, y, f x, f y, e)` at `nd x y`.
-/

namespace Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability

/-! ### Sums and differences -/

/-- `add (y, x) = x + y` -/
def add : Sym 2 := .prec (.proj 0) (lam (x_ 0).succ)
def pred : Sym 1 := .prec .zero (.proj 1)
/-- `sub (y, x) = x - y`, and `0` if `y > x`. -/
def sub : Sym 2 := .prec (.proj 0) (lam (a1 pred (x_ 0)))
/-- `0 + 1 + ⋯ + n` -/
def tri : Sym 1 := .prec .zero (lam (a2 add (x_ 1) (x_ 0)).succ)
/-- The second member if the first is `0`, and otherwise the third. -/
def cond : Sym 3 := .prec (.proj 0) (.proj 3)
/-- `0` exactly for equal members. -/
def eqt : Sym 2 := lam (a2 add (a2 sub (x_ 0) (x_ 1)) (a2 sub (x_ 1) (x_ 0)))
/-- The largest `w` with `tri w ≤ n`. -/
def root : Sym 1 := .prec .zero
  (lam (a3 cond (a2 eqt (x_ 1).succ (a1 tri (x_ 0).succ)) (x_ 0).succ (x_ 0)))
def snd' : Sym 1 := lam (a2 sub (a1 tri (a1 root (x_ 0))) (x_ 0))
def fst' : Sym 1 := lam (a2 sub (a1 snd' (x_ 0)) (a1 root (x_ 0)))
def nd : Sym 2 := lam (a2 add (x_ 1) (a1 tri (a2 add (x_ 1) (x_ 0)))).succ
/-- The first and the second member of a pair. -/
def hd : Sym 1 := lam (a1 fst' (a1 pred (x_ 0)))
def tl : Sym 1 := lam (a1 snd' (a1 pred (x_ 0)))

variable {I : Mod}
local notation:65 x:65 " ⊹ " y:66 => Interp.fn (Mod.toInterp _) add ![y, x]
local notation:65 x:65 " ∸ " y:66 => Interp.fn (Mod.toInterp _) sub ![y, x]

section
variable (a b c d x y : I.M)

lemma prec0 {k} (g : Sym k) (h : Sym (k + 2)) (v : Fin k → I.M) :
    I.fn (.prec g h) (Matrix.vecCons I.z v) = I.fn g v := Mod.fn_prec0 g h v
lemma precS {k} (g : Sym k) (h : Sym (k + 2)) (a : I.M) (v : Fin k → I.M) :
    I.fn (.prec g h) (Matrix.vecCons (I.S a) v) = I.fn h
      (Matrix.vecCons (I.fn (.prec g h) (Matrix.vecCons a v)) (Matrix.vecCons a v)) :=
  Mod.fn_precS g h a v

@[simp] lemma add_z : x ⊹ I.z = x := by simp [add, prec0]
@[simp] lemma add_S : x ⊹ I.S y = I.S (x ⊹ y) := by
  simp only [add]; rw [precS]; simp [fn_lam]
@[simp] lemma pred_z : I.fn pred ![I.z] = I.z := by simp [pred, prec0]
@[simp] lemma pred_S : I.fn pred ![I.S x] = x := by simp [pred, precS]
@[simp] lemma sub_z : x ∸ I.z = x := by simp [sub, prec0]
@[simp] lemma sub_S : x ∸ I.S y = I.fn pred ![x ∸ y] := by
  simp only [sub]; rw [precS]; simp [fn_lam]
@[simp] lemma tri_z : I.fn tri ![I.z] = I.z := by simp [tri, prec0]
@[simp] lemma tri_S : I.fn tri ![I.S x] = I.S (I.fn tri ![x] ⊹ x) := by
  simp only [tri]; rw [precS]; simp [fn_lam]
@[simp] lemma cond_z : I.fn cond ![I.z, a, b] = a := by simp [cond, prec0]
@[simp] lemma cond_S : I.fn cond ![I.S x, a, b] = b := by simp [cond, precS]

@[simp] lemma z_add : I.z ⊹ x = x :=
  Mod.ind_eq (f := fun x => I.z ⊹ x) (g := fun x => x) (by tm) (by tm) (by simp)
    (fun x h => by simp only [add_S, h]) x
@[simp] lemma S_add : I.S x ⊹ y = I.S (x ⊹ y) :=
  Mod.ind_eq (f := fun y => I.S x ⊹ y) (g := fun y => I.S (x ⊹ y)) (by tm) (by tm) (by simp)
    (fun y h => by simp only [add_S, h]) y
lemma add_comm : x ⊹ y = y ⊹ x :=
  Mod.ind_eq (f := fun y => x ⊹ y) (g := fun y => y ⊹ x) (by tm) (by tm) (by simp)
    (fun y h => by simp only [add_S, S_add, h]) y
lemma add_assoc : (x ⊹ y) ⊹ a = x ⊹ (y ⊹ a) :=
  Mod.ind_eq (f := fun a => (x ⊹ y) ⊹ a) (g := fun a => x ⊹ (y ⊹ a)) (by tm) (by tm) (by simp)
    (fun y h => by simp only [add_S, h]) a
lemma S_sub_S : I.S x ∸ I.S y = x ∸ y :=
  Mod.ind_eq (f := fun y => I.S x ∸ I.S y) (g := fun y => x ∸ y) (by tm) (by tm) (by simp)
    (fun y h => by rw [sub_S, h, sub_S]) y
@[simp] lemma add_sub : (d ⊹ x) ∸ x = d :=
  Mod.ind_eq (f := fun x => (d ⊹ x) ∸ x) (g := fun _ => d) (by tm) (by tm) (by simp)
    (fun y h => by simp only [add_S]; rw [S_sub_S]; exact h) x
@[simp] lemma add_sub' : (x ⊹ d) ∸ x = d := by rw [add_comm]; exact add_sub _ _
@[simp] lemma sub_self : x ∸ x = I.z := by simpa using add_sub I.z x
lemma sub_add : x ∸ (x ⊹ d) = I.z :=
  Mod.ind_eq (f := fun d => x ∸ (x ⊹ d)) (g := fun _ => I.z) (by tm) (by tm) (by simp)
    (fun y h => by simp only [add_S, sub_S, h, pred_z]) d
@[simp] lemma eqt_self : I.fn eqt ![x, x] = I.z := by simp [eqt, fn_lam]
lemma eqt_ne : ∃ y, I.fn eqt ![x, I.S (x ⊹ d)] = I.S y := by
  refine ⟨d, ?_⟩
  have h : x ∸ I.S (x ⊹ d) = I.z := by rw [← add_S]; exact sub_add _ _
  have h' : I.S (x ⊹ d) ∸ x = I.S d := by rw [← add_S]; exact add_sub' _ _
  simp only [eqt, fn_lam, tm_a2, tm_x, Matrix.cons_val_zero, Matrix.cons_val_one, h, h', z_add]

/-- Of two elements one is at most the other. -/
lemma total (w x : I.M) : ∃ c, w = x ⊹ c ∨ x = w ⊹ c := by
  have key : ∀ x, I.Sat (Mod.cenv ![x]) (.ex (.or (.eq (.var (.inl w)) (a2 add (x_ 1) (x_ 0)))
      (.eq (x_ 0) (a2 add (x_ 1) (.var (.inl w)))))) ↔ ∃ c, w = x ⊹ c ∨ x = w ⊹ c := by
    intro x
    simp only [Interp.Sat, tm_a2]
    refine exists_congr fun c => ?_
    have e : I.tm (snoc (Mod.cenv ![x]) c) (x_ 1) = c := snoc_last (n := 1) (Mod.cenv ![x]) c
    rw [e]; rfl
  refine (key x).1 (Mod.ind _ ((key _).2 ⟨w, .inl (by simp)⟩) (fun x hx => (key _).2 ?_) x)
  obtain ⟨c, h | h⟩ := (key _).1 hx
  · rcases Mod.cases c with rfl | ⟨c, rfl⟩
    · exact ⟨I.S I.z, .inr (by rw [h]; simp)⟩
    · exact ⟨c, .inl (by rw [h]; simp)⟩
  · exact ⟨I.S c, .inr (by rw [h]; simp)⟩

lemma le_of_sub {w x : I.M} (h : x ∸ w = I.z) : ∃ c, w = x ⊹ c := by
  obtain ⟨c, e | e⟩ := total w x
  · exact ⟨c, e⟩
  · rw [e, add_sub'] at h; subst h; exact ⟨I.z, by rw [e]; simp⟩

/-! ### Pairs -/

lemma root_S : I.fn root ![I.S x] = I.fn cond ![I.fn eqt ![I.S x, I.fn tri ![I.S (I.fn root ![x])]],
    I.S (I.fn root ![x]), I.fn root ![x]] := by
  simp only [root]; rw [precS]; simp [fn_lam]

/-- If `b ≤ w`, the root of `tri w + b` is `w`. -/
lemma root_low (w : I.M) (h : I.fn root ![I.fn tri ![w]] = w) (b : I.M) :
    b ∸ w = I.z → I.fn root ![I.fn tri ![w] ⊹ b] = w := by
  refine Mod.ind_imp (f := fun b => b ∸ w) (g := fun b => I.fn root ![I.fn tri ![w] ⊹ b])
    (h := fun _ => w) (by tm) (by tm) (by tm) (by simpa using fun _ => h) (fun b ih hb => ?_) b
  obtain ⟨c, hc⟩ := le_of_sub hb
  rw [S_add] at hc
  have hb' : b ∸ w = I.z := by rw [hc, ← add_S]; exact sub_add _ _
  have hr := ih hb'
  simp only [add_S] at hr ⊢
  rw [root_S, hr]
  obtain ⟨y, hy⟩ := eqt_ne c (I.S (I.fn tri ![w] ⊹ b))
  have : I.fn tri ![I.S w] = I.S (I.S (I.fn tri ![w] ⊹ b) ⊹ c) := by
    rw [tri_S, S_add, add_assoc]; congr 1
    exact (congrArg (fun u => I.fn tri ![w] ⊹ u) hc).trans (add_S _ _)
  rw [this, hy, cond_S]

lemma root_tri (w : I.M) : I.fn root ![I.fn tri ![w]] = w := by
  refine Mod.ind_eq (f := fun w => I.fn root ![I.fn tri ![w]]) (g := fun w => w) (by tm) (by tm)
    (by simp [root, prec0]) (fun w h => ?_) w
  simp only [tri_S]
  rw [root_S, root_low w h w (sub_self w), tri_S]; simp

@[simp] lemma root_add (b c : I.M) : I.fn root ![I.fn tri ![b ⊹ c] ⊹ c] = b ⊹ c :=
  root_low _ (root_tri _) c (by rw [add_comm]; exact sub_add _ _)

lemma nd_S (x y : I.M) : I.fn nd ![x, y] = I.S (I.fn tri ![x ⊹ y] ⊹ y) := by simp [nd, fn_lam]
@[simp] lemma hd_nd (x y : I.M) : I.fn hd ![I.fn nd ![x, y]] = x := by
  simp [hd, fst', snd', nd_S, fn_lam]
@[simp] lemma tl_nd (x y : I.M) : I.fn tl ![I.fn nd ![x, y]] = y := by
  simp [tl, snd', nd_S, fn_lam]

lemma tri_ge (w : I.M) : ∃ d, I.fn tri ![w] = w ⊹ d := by
  rcases Mod.cases w with rfl | ⟨w, rfl⟩
  · exact ⟨I.z, by simp⟩
  · exact ⟨I.fn tri ![w], by rw [tri_S, S_add, add_comm]⟩

/-- A pair is larger than its members. -/
lemma lt_nd (x y : I.M) : (∃ d, I.fn nd ![x, y] = I.S x ⊹ d) ∧ ∃ d, I.fn nd ![x, y] = I.S y ⊹ d := by
  obtain ⟨d, h⟩ := tri_ge (x ⊹ y)
  refine ⟨⟨y ⊹ (d ⊹ y), ?_⟩, ⟨I.fn tri ![x ⊹ y], ?_⟩⟩
  · rw [nd_S, h, S_add, add_assoc, add_assoc]
  · rw [nd_S, S_add, add_comm]

/-! ### Recursion over binary trees -/

/-- `tl` applied `d` times to `h`, with the arguments `(d, h)`. -/
def drop : Sym 2 := .prec (.proj 0) (lam (a1 tl (x_ 0)))
/-- The value at `p` in the list `h` of the values below `n`, with the arguments `(n, h, p)`. -/
def look : Sym 3 := lam (a1 hd (a2 drop (a2 sub (x_ 2).succ (x_ 0)) (x_ 1)))
/-- The value at `n` from the list of the values below `n`, with the arguments `(n, h, e)`. -/
def next (g : Sym 5) : Sym 3 := lam (a3 cond (x_ 0) .zero (.app g ![a1 hd (x_ 0), a1 tl (x_ 0),
  a3 look (x_ 0) (x_ 1) (a1 hd (x_ 0)), a3 look (x_ 0) (x_ 1) (a1 tl (x_ 0)), x_ 2]))
/-- The list of the values below `n`, the last one first, with the arguments `(n, e)`. -/
def list (g : Sym 5) : Sym 2 := .prec (lam .zero) (lam (a2 nd (a3 (next g) (x_ 1) (x_ 0) (x_ 2)) (x_ 0)))
/-- Recursion over binary trees, with the arguments `(n, e)`. -/
def trec (g : Sym 5) : Sym 2 := lam (a1 hd (a2 (list g) (x_ 0).succ (x_ 1)))

variable (g : Sym 5) (x y e h : I.M)

@[simp] lemma drop_z : I.fn drop ![I.z, h] = h := by simp [drop, prec0]
lemma drop_S : I.fn drop ![I.S x, h] = I.fn tl ![I.fn drop ![x, h]] := by
  simp only [drop]; rw [precS]; simp [fn_lam]
lemma drop_tl : I.fn drop ![x, I.fn tl ![h]] = I.fn tl ![I.fn drop ![x, h]] :=
  Mod.ind_eq (f := fun x => I.fn drop ![x, I.fn tl ![h]])
    (g := fun x => I.fn tl ![I.fn drop ![x, h]]) (by tm) (by tm) (by simp)
    (fun x ih => by simp only [drop_S, ih]) x
lemma list_S : I.fn (list g) ![I.S x, e] =
    I.fn nd ![I.fn (next g) ![x, I.fn (list g) ![x, e], e], I.fn (list g) ![x, e]] := by
  simp only [list]; rw [precS]; simp [fn_lam]
lemma drop_list (d : I.M) : I.fn drop ![d, I.fn (list g) ![x ⊹ d, e]] = I.fn (list g) ![x, e] := by
  refine Mod.ind_eq (f := fun d => I.fn drop ![d, I.fn (list g) ![x ⊹ d, e]])
    (g := fun _ => I.fn (list g) ![x, e]) (by tm) (by tm) (by simp) (fun d ih => ?_) d
  simp only [add_S]
  rw [drop_S, ← drop_tl, list_S, tl_nd]; exact ih

lemma trec_next : I.fn (trec g) ![x, e] = I.fn (next g) ![x, I.fn (list g) ![x, e], e] := by
  simp [trec, fn_lam, list_S]

lemma look_list (d : I.M) :
    I.fn look ![I.S x ⊹ d, I.fn (list g) ![I.S x ⊹ d, e], x] = I.fn (trec g) ![x, e] := by
  have : I.fn look ![I.S x ⊹ d, I.fn (list g) ![I.S x ⊹ d, e], x] =
      I.fn hd ![I.fn drop ![(I.S x ⊹ d) ∸ I.S x, I.fn (list g) ![I.S x ⊹ d, e]]] := by
    simp only [look, fn_lam, tm_a1, tm_a2, tm_x, tm_S]; rfl
  rw [this, add_sub', drop_list]; simp [trec, fn_lam]

lemma fn_next (n h e : I.M) : I.fn (next g) ![n, h, e] = I.fn cond ![n, I.z,
    I.fn g ![I.fn hd ![n], I.fn tl ![n], I.fn look ![n, h, I.fn hd ![n]],
      I.fn look ![n, h, I.fn tl ![n]], e]] := by
  simp only [next, fn_lam, tm_a3, tm_z, tm_x, Interp.tm]
  have : ∀ {a b : I.M}, a = b → I.fn cond ![n, I.z, a] = I.fn cond ![n, I.z, b] := fun h => h ▸ rfl
  refine this (congrArg (I.fn g) ?_); funext i; fin_cases i <;> simp

lemma trec_z : I.fn (trec g) ![I.z, e] = I.z := by simp [trec_next, fn_next]
lemma trec_nd : I.fn (trec g) ![I.fn nd ![x, y], e] =
    I.fn g ![x, y, I.fn (trec g) ![x, e], I.fn (trec g) ![y, e], e] := by
  obtain ⟨⟨d, h⟩, ⟨d', h'⟩⟩ := lt_nd x y
  have hx := look_list g x e d
  have hy := look_list g y e d'
  rw [← h] at hx; rw [← h'] at hy
  rw [trec_next, fn_next, hd_nd, tl_nd, hx, hy]
  nth_rw 1 [nd_S]; rw [cond_S]
end
end Arche.Lessons.TypesAndTruth.Models
