import Mathlib
import Arche.Lessons.Next.N12Walks.GraphWalk

namespace Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
noncomputable section

open Arche.Lessons.Next.N12Walks.GraphWalk
open Finset Filter Topology
open scoped Classical

/-- Evaluation of a finite path tree by the first step. We also use this for
the directed chain consisting of the height and the gate crossing count. -/
structure Rule (α : Type) where
  out : α → Finset α
  pos : ∀ x, (out x).Nonempty

namespace Rule
variable {α β : Type} (R : Rule α)

def P : ℕ → (α → ℝ) → α → ℝ
  | 0, f, x => f x
  | n+1, f, x => (∑ y ∈ R.out x, P n f y) / (R.out x).card

@[simp] lemma zero (f : α → ℝ) (x : α) : R.P 0 f x = f x := rfl
lemma step (n : ℕ) (f : α → ℝ) (x : α) :
    R.P (n+1) f x = (∑ y ∈ R.out x, R.P n f y) / (R.out x).card := by rw [P]

lemma den (x : α) : (0:ℝ) < (R.out x).card := by exact_mod_cast card_pos.mpr (R.pos x)

lemma cn (n : ℕ) (c : ℝ) (x : α) : R.P n (fun _ => c) x = c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [step]
    simp only [ih, sum_const, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (R.den x).ne'

lemma add (n : ℕ) (f g : α → ℝ) (x : α) :
    R.P n (fun y => f y + g y) x = R.P n f x + R.P n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [step, ih, sum_add_distrib, add_div]

lemma mul (n : ℕ) (c : ℝ) (f : α → ℝ) (x : α) :
    R.P n (fun y => c * f y) x = c * R.P n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [step, ih, ← mul_sum, mul_div_assoc]

lemma div (n : ℕ) (c : ℝ) (f : α → ℝ) (x : α) :
    R.P n (fun y => f y / c) x = R.P n f x / c := by
  simpa only [div_eq_inv_mul] using R.mul n c⁻¹ f x

lemma sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → α → ℝ) (x : α) :
    R.P n (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, R.P n (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,cn]
  | @insert i s hi ih => simp only [sum_insert hi,add,ih]

lemma mono (n : ℕ) {f g : α → ℝ} (h : ∀ y, f y ≤ g y) (x : α) :
    R.P n f x ≤ R.P n g x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [step, step]
    exact div_le_div_of_nonneg_right (sum_le_sum fun y _ => ih y) (R.den x).le

lemma bound (n : ℕ) {f : α → ℝ} {c : ℝ} (h : ∀ y, f y ≤ c) (x : α) :
    R.P n f x ≤ c := (R.mono n (g := fun _ => c) h x).trans_eq (R.cn n c x)

lemma nn (n : ℕ) {f : α → ℝ} (h : ∀ y, 0 ≤ f y) (x : α) :
    0 ≤ R.P n f x := (R.cn n 0 x).symm.trans_le (R.mono n h x)

lemma plus (n m : ℕ) (f : α → ℝ) (x : α) : R.P (n+m) f x = R.P n (R.P m f) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => simp only [Nat.succ_add, step, ih]

lemma swap (T : Rule β) (n m : ℕ) (f : α → β → ℝ) (x : α) (y : β) :
    R.P n (fun a => T.P m (f a) y) x = T.P m (fun b => R.P n (fun a => f a b) x) y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [step, ih]
    rw [T.div m _ (fun b => ∑ a ∈ R.out x, R.P n (fun u => f u b) a),
      T.sum m _ (fun a b => R.P n (fun u => f u b) a)]

lemma lim (n : ℕ) {f : ℕ → α → ℝ} {g : α → ℝ}
    (h : ∀ y, Tendsto (fun m => f m y) atTop (𝓝 (g y))) (x : α) :
    Tendsto (fun m => R.P n (f m) x) atTop (𝓝 (R.P n g x)) := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    simp only [step]
    exact (tendsto_finsetSum _ (fun y _ => ih y)).div_const _

/-- Finitely many outgoing edges let an eventual comparison propagate backwards. -/
lemma eventual (n : ℕ) {f : α → ℝ} {g : ℕ → α → ℝ}
    (h : ∀ y, ∀ᶠ t in atTop, f y ≤ g t y) (x : α) :
    ∀ᶠ t in atTop, R.P n f x ≤ R.P n (g t) x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    filter_upwards [(Finset.eventually_all (R.out x)).mpr (fun y _ => ih y)] with t ht
    rw [step,step]
    exact div_le_div_of_nonneg_right (sum_le_sum ht) (R.den x).le

end Rule

abbrev V := ℤ × ℤ
def ht (v : V) := v.2.natAbs

/-- Vertical edges in every column and horizontal edges only at zero. -/
def comb : SimpleGraph V where
  Adj p q := (p.1 = q.1 ∧ (q.2 = p.2+1 ∨ q.2 = p.2-1)) ∨
    (p.2 = 0 ∧ q.2 = 0 ∧ (q.1 = p.1+1 ∨ q.1 = p.1-1))
  symm := ⟨by intros; omega⟩
  loopless := ⟨by intros; omega⟩

def around (p : V) : Finset V :=
  if p.2 = 0 then {(p.1+1,0),(p.1-1,0),(p.1,p.2+1),(p.1,p.2-1)}
  else {(p.1,p.2+1),(p.1,p.2-1)}

lemma mem_around (p q : V) : q ∈ around p ↔ comb.Adj p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨z,t⟩
  unfold around
  split <;> simp only [comb, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> omega

instance : LF comb := ⟨fun p => (around p).finite_toSet.subset fun q h => (mem_around p q).mpr h⟩
lemma nb_eq (v : V) : nb comb v = around v := by ext; rw [mem_nb, mem_around]
lemma degree (v : V) : deg comb v = if v.2 = 0 then 4 else 2 := by
  rw [deg, nb_eq, around]
  split <;> simp (disch := simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)
    [Finset.card_insert_of_notMem]
lemma dpos (v : V) : 0 < deg comb v := by rw [degree]; split <;> decide

def pair : SimpleGraph (V × V) where
  Adj a b := comb.Adj a.1 b.1 ∧ comb.Adj a.2 b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance : LF pair := ⟨fun a => ((nb comb a.1) ×ˢ (nb comb a.2)).finite_toSet.subset
  fun _ h => Finset.mem_product.mpr ⟨mem_nb.mpr h.1,mem_nb.mpr h.2⟩⟩
lemma nb_pair (a : V × V) : nb pair a = nb comb a.1 ×ˢ nb comb a.2 := by
  ext
  simp only [mem_nb, Finset.mem_product]
  rfl
lemma deg_pair (a : V × V) : deg pair a = deg comb a.1 * deg comb a.2 := by
  simp only [deg, nb_pair, Finset.card_product]
lemma ppos (a : V × V) : 0 < deg pair a := by rw [deg_pair]; exact Nat.mul_pos (dpos _) (dpos _)

def graph {α : Type} (G : SimpleGraph α) [LF G] (d : ∀ v, 0 < deg G v) : Rule α :=
  ⟨nb G, fun v => Finset.card_pos.mp (d v)⟩
abbrev C := graph comb dpos
abbrev D := graph pair ppos

lemma Cstep (n : ℕ) (f : V → ℝ) (x y : ℤ) :
    C.P (n+1) f (x,y) = if y = 0 then
    (C.P n f (x+1,0) + C.P n f (x-1,0) + C.P n f (x,y+1) + C.P n f (x,y-1))/4
    else (C.P n f (x,y+1) + C.P n f (x,y-1))/2 := by
  rw [Rule.step]
  change (∑ p ∈ nb comb (x,y), _) / (deg comb (x,y) : ℝ) = _
  rw [degree,nb_eq,around]
  split <;> simp (disch := simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)
    [Finset.sum_insert]
  ring

lemma product (n : ℕ) (f : V × V → ℝ) (v w : V) :
    D.P n f (v,w) = C.P n (fun x => C.P n (fun y => f (x,y)) w) v := by
  induction n generalizing v w with
  | zero => rfl
  | succ n ih =>
    rw [Rule.step]
    change (∑ z ∈ nb pair (v,w), _) / (deg pair (v,w) : ℝ) = _
    rw [deg_pair,nb_pair,Finset.sum_product]
    simp only [ih, Nat.cast_mul, Rule.step]
    change _ = (∑ x ∈ nb comb v, C.P n
      (fun a => (∑ y ∈ nb comb w, C.P n (fun b => f (a,b)) y) / (deg comb w:ℝ)) x) / (deg comb v:ℝ)
    simp_rw [C.div n _ (fun a => ∑ y ∈ nb comb w, C.P n (fun b => f (a,b)) y),
      C.sum n _ (fun y a => C.P n (fun b => f (a,b)) y)]
    rw [← sum_div]
    ring

def δ {α : Type} [DecidableEq α] (a b : α) : ℝ := if b = a then 1 else 0
lemma δ_nn {α : Type} [DecidableEq α] (a b : α) : 0 ≤ δ a b := by unfold δ; split <;> norm_num

def diag : Set (V × V) := {z | z.1 = z.2}
def met (z : V × V) : ℝ := if z.1 = z.2 then 1 else 0
def weight (h : ℕ) : ℝ := if h = 0 then 1 else 1 / (h:ℝ)
lemma weight_nn (h : ℕ) : 0 ≤ weight h := by unfold weight; split <;> positivity

def reward (z : V × V) : ℝ := if z.1 = z.2 then weight (ht z.1) else 0
lemma reward_nn (z : V × V) : 0 ≤ reward z := by unfold reward; split; exact weight_nn _; exact le_rfl

def total (t : ℕ) (z : V × V) := ∑ m ∈ range t, D.P m reward z
lemma total_mono (z : V × V) : Monotone fun t => total t z :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun m _ _ => D.nn m reward_nn z

/-- A useful scale for point probabilities on the line. -/
def cap (n : ℕ) : ℝ := 1 / Real.sqrt ((n:ℝ)+1)
lemma cap_pos (n : ℕ) : 0 < cap n := by unfold cap; positivity
lemma cap_mono : Antitone cap := by
  intro i j h
  unfold cap
  gcongr

end
end Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
