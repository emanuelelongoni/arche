import Arche.Lessons.Astra.LinearBorelAndBruhat1.Cells
import Arche.Lessons.Astra.LinearBorelAndBruhat2.Normal
import Arche.Lessons.Astra.LinearBorelAndBruhat2.Corner

/-!
# Solutions of the exercises on the Borel subgroup and the Bruhat decomposition
-/

namespace Arche.Lessons.Sol.L4.B15

open Matrix Equiv Module
open Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.Cosets.DoubleCosetFibres
open Arche.Lessons.CertFour.PermSign.Shared
open Arche.Lessons.Astra.LinearBorelAndBruhat1
open Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat
open scoped Pointwise

section General
variable {F : Type*} [Field F] {n : ℕ}

lemma P_mem_cell (w : Perm (Fin n)) : P F w ∈ cell F w :=
  ⟨1, (B F n).one_mem, 1, (B F n).one_mem, by simp⟩

lemma cell_disjoint {v w : Perm (Fin n)} {g : GL (Fin n) F} (hv : g ∈ cell F v)
    (hw : g ∈ cell F w) : v = w :=
  (Arche.Lessons.Astra.LinearBorelAndBruhat2.Corner.cover g).unique hv hw

lemma cell_one : cell F (1 : Perm (Fin n)) = (B F n : Set (GL (Fin n) F)) := by
  ext g
  constructor
  · rintro ⟨b, hb, c, hc, rfl⟩
    rw [P_one, mul_one]
    exact (B F n).mul_mem hb hc
  · intro hg
    exact ⟨g, hg, 1, (B F n).one_mem, by simp⟩

lemma inv_mem_cell {w : Perm (Fin n)} {g : GL (Fin n) F} (hg : g ∈ cell F w) :
    g⁻¹ ∈ cell F w⁻¹ := by
  obtain ⟨b, hb, c, hc, rfl⟩ := hg
  refine ⟨c⁻¹, (B F n).inv_mem hc, b⁻¹, (B F n).inv_mem hb, ?_⟩
  rw [P_inv]; group

lemma inv_mem_cell_iff (w : Perm (Fin n)) (g : GL (Fin n) F) :
    g⁻¹ ∈ cell F w ↔ g ∈ cell F w⁻¹ := by
  constructor
  · intro h; simpa using inv_mem_cell h
  · intro h; simpa using inv_mem_cell h

lemma cell_eq_doubleCoset (w : Perm (Fin n)) :
    cell F w = DoubleCoset.doubleCoset (P F w) (B F n : Set (GL (Fin n) F)) (B F n) := by
  ext g
  rw [DoubleCoset.mem_doubleCoset]
  exact Iff.rfl

lemma card_cell [Finite F] (w : Perm (Fin n)) :
    Nat.card (cell F w) = Nat.card F ^ CertFour.PermSign.Shared.inv w *
      ((Nat.card F - 1) ^ n * Nat.card F ^ (n * (n - 1) / 2)) := by
  rw [Cells.size, card_B]

end General

/-! ### Exercise 1 -/

section Ex1

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

abbrev K := ZMod 5
abbrev G5 := GL (Fin 2) (ZMod 5)

def mk (a b c d : ZMod 5) (h : a * d - b * c ≠ 0) : G5 :=
  GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rwa [det_fin_two_of])

@[simp] lemma mk_val (a b c d : ZMod 5) (h) : (mk a b c d h).val = !![a, b; c, d] := rfl

def wm : G5 := mk 0 1 1 0 (by decide)
def g1 : G5 := mk 2 3 1 3 (by decide)
def g2 : G5 := mk 3 1 0 2 (by decide)
def g3 : G5 := mk 0 2 3 1 (by decide)

def InB (g : G5) : Prop := g.val 1 0 = 0
def InBwB (g : G5) : Prop := ∃ b c : G5, InB b ∧ InB c ∧ g = b * wm * c

lemma glext {g h : G5} (e : g.val = h.val) : g = h := Units.ext e

lemma not_both (g : G5) (hg : InB g) : ¬ InBwB g := by
  rintro ⟨b, c, hb, hc, rfl⟩
  unfold InB at hg hb hc
  have db := (GeneralLinearGroup.det_ne_zero b)
  have dc := (GeneralLinearGroup.det_ne_zero c)
  rw [det_fin_two, hb, mul_zero, sub_zero] at db
  rw [det_fin_two, hc, mul_zero, sub_zero] at dc
  have : (b * wm * c).val 1 0 = b.val 1 1 * c.val 0 0 := by
    simp [wm, Matrix.mul_apply, Fin.sum_univ_two, hb, hc]
  rw [this] at hg
  exact mul_ne_zero (right_ne_zero_of_mul db) (left_ne_zero_of_mul dc) hg

lemma fact1 : g1 = mk 1 2 0 1 (by decide) * wm * mk 1 3 0 2 (by decide) := by
  apply glext; simp only [g1, wm, Units.val_mul, mk_val]; decide

lemma fact3 : g3 = 1 * wm * mk 3 1 0 2 (by decide) := by
  apply glext; simp only [g3, wm, Units.val_mul, mk_val, Units.val_one]; decide

/-- The solutions `(b, b')` of `b w b' = g1`, parametrised by the diagonal of `b`. -/
def sol (t : (ZMod 5)ˣ × (ZMod 5)ˣ) : G5 × G5 :=
  (mk t.1 (2 * (t.2 : ZMod 5)) 0 t.2 (by
      rw [mul_zero, sub_zero]; exact mul_ne_zero t.1.ne_zero t.2.ne_zero),
   mk (t.2 : ZMod 5)⁻¹ (3 * (t.2 : ZMod 5)⁻¹) 0 (2 * (t.1 : ZMod 5)⁻¹) (by
      rw [mul_zero, sub_zero]
      exact mul_ne_zero (inv_ne_zero t.2.ne_zero)
        (mul_ne_zero (by decide) (inv_ne_zero t.1.ne_zero))))

lemma sol_fst (t) : (sol t).1.val = !![(t.1 : ZMod 5), 2 * (t.2 : ZMod 5); 0, (t.2 : ZMod 5)] := rfl
lemma sol_snd (t) : (sol t).2.val = !![(t.2 : ZMod 5)⁻¹, 3 * (t.2 : ZMod 5)⁻¹; 0,
    2 * (t.1 : ZMod 5)⁻¹] := rfl

lemma count1 : Nat.card {p : G5 × G5 // InB p.1 ∧ InB p.2 ∧ p.1 * wm * p.2 = g1} = 16 := by
  have mem (t) : InB (sol t).1 ∧ InB (sol t).2 ∧ (sol t).1 * wm * (sol t).2 = g1 := by
    refine ⟨rfl, rfl, ?_⟩
    apply glext
    rw [Units.val_mul, Units.val_mul, sol_fst, sol_snd]
    obtain ⟨a, d⟩ := t
    have key : ∀ a d : ZMod 5, a ≠ 0 → d ≠ 0 →
        !![a, 2 * d; 0, d] * !![0, 1; 1, 0] * !![d⁻¹, 3 * d⁻¹; 0, 2 * a⁻¹]
          = (!![2, 3; 1, 3] : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
      intro a d ha hd
      have h5 : (5 : ZMod 5) = 0 := by decide
      have k : ∀ a d : ZMod 5, a ≠ 0 → d ≠ 0 →
          2 * d * d⁻¹ = 2 ∧ 2 * d * (3 * d⁻¹) + a * (2 * a⁻¹) = 3 ∧ d * d⁻¹ = 1 ∧
          d * (3 * d⁻¹) = 3 := by
        intro a d ha hd
        have h1 : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
        have h2 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
        refine ⟨?_, ?_, h1, ?_⟩
        · linear_combination (2 : ZMod 5) * h1
        · linear_combination (6 : ZMod 5) * h1 + (2 : ZMod 5) * h2 + h5
        · linear_combination (3 : ZMod 5) * h1
      obtain ⟨k1, k2, k3, k4⟩ := k a d ha hd
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · exact k1
      · exact k2
      · exact k3
      · exact k4
    simp only [wm, g1, mk_val]
    exact key a d a.ne_zero d.ne_zero
  let f : (ZMod 5)ˣ × (ZMod 5)ˣ → {p : G5 × G5 // InB p.1 ∧ InB p.2 ∧ p.1 * wm * p.2 = g1} :=
    fun t => ⟨sol t, mem t⟩
  have bij : Function.Bijective f := by
    constructor
    · intro s t h
      have h1 : (sol s).1.val = (sol t).1.val := congrArg (fun p => p.1.1.val) h
      have ea := congrFun (congrFun h1 0) 0
      have ed := congrFun (congrFun h1 1) 1
      simp [sol_fst] at ea ed
      exact Prod.ext (Units.ext ea) (Units.ext ed)
    · rintro ⟨⟨b, c⟩, hb, hc, e⟩
      unfold InB at hb hc
      simp only at hb hc e
      have db := (GeneralLinearGroup.det_ne_zero b)
      rw [det_fin_two, hb, mul_zero, sub_zero] at db
      let a : (ZMod 5)ˣ := Units.mk0 _ (left_ne_zero_of_mul db)
      let d : (ZMod 5)ˣ := Units.mk0 _ (right_ne_zero_of_mul db)
      refine ⟨(a, d), Subtype.ext ?_⟩
      have eb : (sol (a, d)).1 = b := by
        have ev := congrArg Units.val e
        have h10 := congrFun (congrFun ev 1) 0
        have h00 := congrFun (congrFun ev 0) 0
        simp [wm, g1, Matrix.mul_apply, Fin.sum_univ_two, hb, hc] at h10 h00
        have h01 : b.val 0 1 = 2 * b.val 1 1 := by
          linear_combination (b.val 1 1) * h00 - (b.val 0 1) * h10
        apply glext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [sol_fst, a, d, hb, h01]
      have ec : (sol (a, d)).2 = c := by
        have m := (mem (a, d)).2.2
        rw [eb, ← e] at m
        exact mul_left_cancel m
      exact Prod.ext eb ec
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]
  decide

/-- x.grp.linear.borel-and-bruhat.01.solution -/
theorem solution01 :
    (InB g2 ∧ ¬ InBwB g2) ∧ (¬ InB g1 ∧ InBwB g1) ∧ (¬ InB g3 ∧ InBwB g3) ∧
    g1 = mk 1 2 0 1 (by decide) * wm * mk 1 3 0 2 (by decide) ∧
    g3 = 1 * wm * mk 3 1 0 2 (by decide) ∧
    Nat.card {p : G5 × G5 // InB p.1 ∧ InB p.2 ∧ p.1 * wm * p.2 = g1} = 16 := by
  have h2 : InB g2 := by simp [InB, g2]
  refine ⟨⟨h2, not_both _ h2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fact1, fact3, count1⟩
  · unfold InB g1; rw [mk_val]; decide
  · exact ⟨_, _, by simp [InB], by simp [InB], fact1⟩
  · unfold InB g3; rw [mk_val]; decide
  · exact ⟨_, _, by simp [InB], by simp [InB], fact3⟩

end Ex1

/-! ### Exercise 2 -/

section Ex2

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

def mkn {p n : ℕ} [Fact p.Prime] (M : Matrix (Fin n) (Fin n) (ZMod p)) (h : M.det ≠ 0) :
    GL (Fin n) (ZMod p) := GeneralLinearGroup.mkOfDetNeZero M h

lemma mkn_val {p n : ℕ} [Fact p.Prime] (M : Matrix (Fin n) (Fin n) (ZMod p)) (h) :
    (mkn M h).val = M := rfl

abbrev h1m : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1,0,1,1; 0,1,1,0; 1,1,0,0; 0,1,0,1]
abbrev h2m : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![0,1,2; 1,1,0; 2,2,1]
abbrev b2m : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![2,2,1; 0,1,2; 0,0,1]
abbrev u2m : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1,0,0; 0,1,2; 0,0,1]

def h1 : GL (Fin 4) (ZMod 2) := mkn h1m (by decide)
def h2 : GL (Fin 3) (ZMod 3) := mkn h2m (by decide)
def b2 : GL (Fin 3) (ZMod 3) := mkn b2m (by decide)
def u2 : GL (Fin 3) (ZMod 3) := mkn u2m (by decide)

def w1 : Perm (Fin 4) := ⟨![2,3,1,0], ![3,2,0,1], by decide, by decide⟩
def w2 : Perm (Fin 3) := ⟨![2,0,1], ![1,2,0], by decide, by decide⟩

lemma h1_cell : h1 ∈ cell (ZMod 2) w1 := by
  refine ⟨mkn !![1,1,1,0; 0,1,0,1; 0,0,1,1; 0,0,0,1] (by decide), ?_,
    mkn !![1,0,0,1; 0,1,0,1; 0,0,1,1; 0,0,0,1] (by decide), ?_, ?_⟩
  · rw [mem_B]; intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  · rw [mem_B]; intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    change h1m = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h1m, mkn_val, Matrix.mul_apply, Fin.sum_univ_succ, w1] <;> decide

lemma b2_B : b2 ∈ B (ZMod 3) 3 := by
  rw [mem_B]; intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl

lemma u2_B : u2 ∈ B (ZMod 3) 3 := by
  rw [mem_B]; intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl

lemma h2_fact : h2 = u2 * P (ZMod 3) w2 * b2 := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  change h2m = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h2m, u2, u2m, b2, b2m, mkn_val, Matrix.mul_apply, Fin.sum_univ_succ, w2] <;> decide

lemma h2_cell : h2 ∈ cell (ZMod 3) w2 := ⟨u2, u2_B, b2, b2_B, h2_fact⟩

lemma u2_allowed : u2 ∈ Arche.Lessons.Astra.LinearBorelAndBruhat2.Normal.allowed (ZMod 3) w2 := by
  rw [Arche.Lessons.Astra.LinearBorelAndBruhat2.Normal.criterion]
  refine ⟨?_, ?_⟩
  · rw [mem_U]
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
    · fin_cases i <;> rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl

/-- x.grp.linear.borel-and-bruhat.02.solution -/
theorem solution02 :
    (h1 ∈ cell (ZMod 2) w1 ∧ (∀ v, h1 ∈ cell (ZMod 2) v → v = w1) ∧ CertFour.PermSign.Shared.inv w1 = 5 ∧
      (∀ i j, Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat.corner h1 i j =
        Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat.count (fun k => i ≤ w1 k) j) ∧
      Nat.card (B (ZMod 2) 4) = 64 ∧ Nat.card (cell (ZMod 2) w1) = 2048) ∧
    (h2 ∈ cell (ZMod 3) w2 ∧ (∀ v, h2 ∈ cell (ZMod 3) v → v = w2) ∧ CertFour.PermSign.Shared.inv w2 = 2 ∧
      Nat.card (B (ZMod 3) 3) = 216 ∧ Nat.card (cell (ZMod 3) w2) = 1944) ∧
    (!![1,0,0; 0,1,1; 0,0,1] * h2m * !![1,2,0; 0,1,0; 0,0,1] * !![1,0,1; 0,1,0; 0,0,1]
        = (!![0,1,2; 0,0,1; 2,0,0] : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∧
      !![1,0,0; 0,1,1; 0,0,1] * h2m * !![1,2,0; 0,1,0; 0,0,1] * !![1,0,1; 0,1,0; 0,0,1]
        * !![1,0,0; 0,1,1; 0,0,1]
        = (!![0,1,0; 0,0,1; 2,0,0] : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∧
      (P (ZMod 3) w2).val * Matrix.diagonal ![2,1,1] = !![0,1,0; 0,0,1; 2,0,0] ∧
      b2m = Matrix.diagonal ![2,1,1] * !![1,0,0; 0,1,2; 0,0,1] * !![1,0,2; 0,1,0; 0,0,1]
        * !![1,1,0; 0,1,0; 0,0,1]) ∧
    (h2 = u2 * P (ZMod 3) w2 * b2 ∧
      u2 ∈ Arche.Lessons.Astra.LinearBorelAndBruhat2.Normal.allowed (ZMod 3) w2 ∧
      b2 ∈ B (ZMod 3) 3 ∧
      ∀ u ∈ Arche.Lessons.Astra.LinearBorelAndBruhat2.Normal.allowed (ZMod 3) w2,
        ∀ b ∈ B (ZMod 3) 3, h2 = u * P (ZMod 3) w2 * b → u = u2 ∧ b = b2) := by
  have i1 : CertFour.PermSign.Shared.inv w1 = 5 := by decide
  have i2 : CertFour.PermSign.Shared.inv w2 = 2 := by decide
  refine ⟨⟨h1_cell, fun v hv => cell_disjoint hv h1_cell, i1,
      fun i j => Arche.Lessons.Astra.LinearBorelAndBruhat2.Corner.formula h1_cell i j, ?_, ?_⟩,
    ⟨h2_cell, fun v hv => cell_disjoint hv h2_cell, i2, ?_, ?_⟩, ?_,
    h2_fact, u2_allowed, b2_B, ?_⟩
  · rw [card_B]; simp
  · rw [card_cell, i1]; simp
  · rw [card_B]; simp
  · rw [card_cell, i2]; simp
  · have ff : ∀ (A C : Matrix (Fin 3) (Fin 3) (ZMod 3)), (∀ i j, A i j = C i j) → A = C :=
      fun A C h => Matrix.ext h
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      refine ff _ _ fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [h2m, b2m, Matrix.mul_apply, Fin.sum_univ_succ, P_apply, w2, Matrix.diagonal_apply] <;>
        decide
  · intro u hu b hb e
    have hc := (Arche.Lessons.Astra.LinearBorelAndBruhat2.Normal.certificate (ZMod 3) w2).2.2.2.2.2.2.1
      h2 h2_cell
    have := hc.unique (y₁ := (⟨u, hu⟩, ⟨b, hb⟩)) (y₂ := (⟨u2, u2_allowed⟩, ⟨b2, b2_B⟩)) e h2_fact
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    exact this

end Ex2

/-! ### Exercise 3 -/

section Ex3

def sw : Perm (Fin 2) := Equiv.swap 0 1

lemma card_GL2 (p : ℕ) [Fact p.Prime] :
    Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  rw [Matrix.card_GL_field]; simp [Fin.prod_univ_two]

lemma card_dc (p : ℕ) [Fact p.Prime] :
    Nat.card (DoubleCoset.doubleCoset (P (ZMod p) sw) (B (ZMod p) 2 : Set (GL (Fin 2) (ZMod p)))
      (B (ZMod p) 2)) = p * ((p - 1) ^ 2 * p) := by
  have i : CertFour.PermSign.Shared.inv sw = 1 := by decide
  rw [← cell_eq_doubleCoset, card_cell, i]; simp

/-- The three non-zero vectors of `F₂²`, numbered. -/
def vec : Fin 3 → (Fin 2 → ZMod 2) := ![![0,1], ![1,1], ![1,0]]
def idx (v : Fin 2 → ZMod 2) : Fin 3 := if v = ![0,1] then 0 else if v = ![1,1] then 1 else 2

lemma idx_vec : ∀ i, idx (vec i) = i := by decide
lemma vec_idx : ∀ v, v ≠ 0 → vec (idx v) = v := by decide
lemma vec_ne : ∀ i, vec i ≠ 0 := by decide

lemma act_ne (g : GL (Fin 2) (ZMod 2)) (i : Fin 3) : g.val *ᵥ vec i ≠ 0 := by
  intro h
  apply vec_ne i
  apply mulVecLin_injective g
  simpa using h

def act (g : GL (Fin 2) (ZMod 2)) (i : Fin 3) : Fin 3 := idx (g.val *ᵥ vec i)

lemma vec_act (g : GL (Fin 2) (ZMod 2)) (i : Fin 3) : vec (act g i) = g.val *ᵥ vec i :=
  vec_idx _ (act_ne g i)

lemma act_mul (g h : GL (Fin 2) (ZMod 2)) (i : Fin 3) : act (g * h) i = act g (act h i) := by
  unfold act
  rw [show idx (h.val *ᵥ vec i) = act h i from rfl, vec_act, Units.val_mul, mulVec_mulVec]

lemma act_one (i : Fin 3) : act 1 i = i := by
  unfold act; rw [Units.val_one, one_mulVec, idx_vec]

def toPerm : GL (Fin 2) (ZMod 2) →* Perm (Fin 3) where
  toFun g := ⟨act g, act g⁻¹,
    fun i => by rw [← act_mul, inv_mul_cancel, act_one],
    fun i => by rw [← act_mul, mul_inv_cancel, act_one]⟩
  map_one' := Equiv.ext act_one
  map_mul' g h := Equiv.ext (act_mul g h)

lemma toPerm_inj : Function.Injective toPerm := by
  intro g h e
  have key (i : Fin 3) : g.val *ᵥ vec i = h.val *ᵥ vec i := by
    rw [← vec_act, ← vec_act]
    exact congrArg vec (DFunLike.congr_fun e i)
  apply Units.ext
  ext a b
  have hb : ∀ b : Fin 2, ∃ i : Fin 3, vec i = Pi.single b 1 := by decide
  obtain ⟨i, hi⟩ := hb b
  have := congrFun (key i) a
  rw [hi] at this
  simpa using this

lemma iso : ∃ e : GL (Fin 2) (ZMod 2) ≃* Perm (Fin 3),
    (B (ZMod 2) 2).map e.toMonoidHom = Subgroup.zpowers (Equiv.swap 0 1) ∧
    e (P (ZMod 2) sw) = Equiv.swap 0 2 := by
  have cardG : Nat.card (GL (Fin 2) (ZMod 2)) = Nat.card (Perm (Fin 3)) := by
    rw [card_GL2, Nat.card_eq_fintype_card, Fintype.card_perm]; decide
  have bij : Function.Bijective toPerm :=
    (Nat.bijective_iff_injective_and_card _).2 ⟨toPerm_inj, cardG⟩
  let e := MulEquiv.ofBijective toPerm bij
  refine ⟨e, ?_, ?_⟩
  · let t : GL (Fin 2) (ZMod 2) := mkn !![1,1;0,1] (by decide)
    have tB : t ∈ B (ZMod 2) 2 := by
      rw [mem_B]; intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
    have et : toPerm t = Equiv.swap 0 1 := by
      apply Equiv.ext
      change ∀ i, idx (!![1,1;0,1] *ᵥ vec i) = Equiv.swap (0 : Fin 3) 1 i
      decide
    have cardB : Nat.card (B (ZMod 2) 2) = 2 := by rw [card_B]; simp
    have cardZ : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    symm
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le]
      exact ⟨t, tB, et⟩
    · rw [cardZ]
      exact ((Nat.card_congr (e.subgroupMap (B (ZMod 2) 2)).toEquiv.symm).trans cardB).le
  · apply Equiv.ext
    change ∀ i, idx ((P (ZMod 2) sw).val *ᵥ vec i) = Equiv.swap (0 : Fin 3) 2 i
    have : (P (ZMod 2) sw).val = !![0,1;1,0] := by
      ext i j
      rw [P_apply]; fin_cases i <;> fin_cases j <;> rfl
    rw [this]; decide

def w3 : Perm (Fin 3) := ⟨![1,2,0], ![2,0,1], by decide, by decide⟩

/-- x.grp.linear.borel-and-bruhat.03.solution -/
theorem solution03 :
    (Nat.card (DoubleCoset.doubleCoset (P (ZMod 2) sw) (B (ZMod 2) 2 : Set (GL (Fin 2) (ZMod 2)))
        (B (ZMod 2) 2)) = 4 ∧ Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧ ¬ 4 ∣ 6 ∧
      (∃ e : GL (Fin 2) (ZMod 2) ≃* Perm (Fin 3),
        (B (ZMod 2) 2).map e.toMonoidHom = Subgroup.zpowers (Equiv.swap 0 1) ∧
        e (P (ZMod 2) sw) = Equiv.swap 0 2) ∧
      Nat.card (DoubleCoset.doubleCoset (P (ZMod 3) sw) (B (ZMod 3) 2 : Set (GL (Fin 2) (ZMod 3)))
        (B (ZMod 3) 2)) = 36 ∧ Nat.card (GL (Fin 2) (ZMod 3)) = 48 ∧ ¬ 36 ∣ 48) ∧
    (w3⁻¹ ≠ w3 ∧ ∀ (F : Type*) [Field F],
      (P F w3)⁻¹ = P F w3⁻¹ ∧ Disjoint (cell F w3) (cell F w3⁻¹) ∧
      (P F w3)⁻¹ ∉ DoubleCoset.doubleCoset (P F w3) (B F 3 : Set (GL (Fin 3) F)) (B F 3)) ∧
    (∀ (F : Type*) [Field F] (n : ℕ) (w : Perm (Fin n)) (g : GL (Fin n) F),
      g ∈ cell F w → g⁻¹ ∈ cell F w⁻¹) ∧
    (∀ (F : Type*) [Field F],
      (∀ g : GL (Fin 2) F,
        g⁻¹ ∈ DoubleCoset.doubleCoset g (B F 2 : Set (GL (Fin 2) F)) (B F 2)) ∧
      ∀ g : GL (Fin 2) F, (g⁻¹).val 1 0 = -(g.val 1 0) / g.val.det ∧
        ((g⁻¹).val 1 0 = 0 ↔ g.val 1 0 = 0)) := by
  have hw : w3⁻¹ ≠ w3 := by decide
  refine ⟨⟨?_, ?_, by decide, iso, ?_, ?_, by decide⟩, ⟨hw, ?_⟩,
    fun F _ n w g h => inv_mem_cell h, ?_⟩
  · rw [card_dc]; norm_num
  · rw [card_GL2]; norm_num
  · rw [card_dc]; norm_num
  · rw [card_GL2]; norm_num
  · intro F _
    refine ⟨(P_inv w3).symm, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro g h h'
      exact hw (cell_disjoint h' h)
    · rw [← cell_eq_doubleCoset, ← P_inv]
      intro h
      exact hw (cell_disjoint (P_mem_cell _) h)
  · intro F _
    constructor
    · intro g
      obtain ⟨w, hg, _⟩ := Arche.Lessons.Astra.LinearBorelAndBruhat2.Corner.cover g
      have inv2 : ∀ v : Perm (Fin 2), v⁻¹ = v := by decide
      have hi := inv_mem_cell hg
      rw [inv2] at hi
      obtain ⟨b, hb, c, hc, e⟩ := hg
      obtain ⟨b', hb', c', hc', e'⟩ := hi
      rw [DoubleCoset.mem_doubleCoset]
      refine ⟨b' * b⁻¹, (B F 2).mul_mem hb' ((B F 2).inv_mem hb), c⁻¹ * c',
        (B F 2).mul_mem ((B F 2).inv_mem hc) hc', ?_⟩
      rw [e', e]; group
    · intro g
      have d := GeneralLinearGroup.det_ne_zero g
      have h : (g⁻¹).val 1 0 = -(g.val 1 0) / g.val.det := by
        rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
        simp [Matrix.adjugate_fin_two, div_eq_inv_mul]
      refine ⟨h, ?_⟩
      rw [h, div_eq_zero_iff, neg_eq_zero, or_iff_left d]

end Ex3

/-! ### Exercise 4 -/

section Ex4

lemma inv_rev (n : ℕ) : CertFour.PermSign.Shared.inv (Fin.revPerm (n := n)) = n * (n - 1) / 2 := by
  have : inversions (Fin.revPerm (n := n)) = Cells.places n := by
    ext p
    rw [mem_inversions]
    simp [Cells.places]
  unfold CertFour.PermSign.Shared.inv
  rw [this, Cells.count_places]

lemma sum_places (n : ℕ) : ∑ i ∈ Finset.range n, i = n * (n - 1) / 2 := Finset.sum_range_id n

lemma frac_eq (F : Type*) [Field F] [Finite F] (n : ℕ) :
    (Nat.card (cell F (Fin.revPerm (n := n))) : ℚ) / Nat.card (GL (Fin n) F) =
      (Nat.card F : ℚ) ^ (n * (n - 1) / 2) /
        ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i+1), (Nat.card F : ℚ) ^ j := by
  have hflag := (Cells.certificate F (1 : Perm (Fin n))).2.2.1
  have h3 : Nat.card (Flags.Flag F n) =
      ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i+1), Nat.card F ^ j := hflag.2.2.2
  have hG : Nat.card (GL (Fin n) F) = Nat.card (B F n) * Nat.card (Flags.Flag F n) := by
    rw [← hflag.2.2.1, Cells.total, Subgroup.card_mul_index]
  have hB : (Nat.card (B F n) : ℚ) ≠ 0 := by
    have : 0 < Nat.card (B F n) := Nat.card_pos
    exact_mod_cast this.ne'
  rw [hG, Cells.size, inv_rev, h3]
  push_cast
  rw [mul_comm (Nat.card (B F n) : ℚ)]
  exact mul_div_mul_right _ _ hB

lemma prod_form (q : ℚ) (n : ℕ) :
    q ^ (n * (n - 1) / 2) / ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i+1), q ^ j =
      ∏ i ∈ Finset.range n, q ^ i / ∑ j ∈ Finset.range (i+1), q ^ j := by
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_places]

open Filter Topology in
lemma factor_tends (i : ℕ) :
    Tendsto (fun q : ℕ => (q : ℝ) ^ i / ∑ j ∈ Finset.range (i+1), (q : ℝ) ^ j) atTop (𝓝 1) := by
  have key : Tendsto (fun q : ℕ => ∑ j ∈ Finset.range (i+1), ((q : ℝ)⁻¹) ^ j) atTop (𝓝 1) := by
    have h0 : Tendsto (fun q : ℕ => (q : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    have h := tendsto_finsetSum (Finset.range (i+1))
      (fun j _ => h0.pow j)
    have s : ∑ j ∈ Finset.range (i+1), (0 : ℝ) ^ j = 1 := by
      rw [Finset.sum_range_succ']; simp
    rwa [s] at h
  have h := key.inv₀ one_ne_zero
  rw [_root_.inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : ∑ j ∈ Finset.range (i+1), (q : ℝ) ^ j =
      (q : ℝ) ^ i * ∑ j ∈ Finset.range (i+1), ((q : ℝ)⁻¹) ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Nat.add_sub_cancel, pow_sub₀ _ hq0 hj', inv_pow]
  rw [e, div_mul_eq_div_div, div_self (pow_ne_zero _ hq0), one_div]

open Polynomial in
/-- x.grp.linear.borel-and-bruhat.04.solution -/
theorem solution04 :
    (∑ w : Perm (Fin 4), (X : ℤ[X]) ^ CertFour.PermSign.Shared.inv w = (1 + X) * (1 + X + X^2) * (1 + X + X^2 + X^3) ∧
      (1 + X) * (1 + X + X^2) * (1 + X + X^2 + X^3) =
        (1 + 3*X + 5*X^2 + 6*X^3 + 5*X^4 + 3*X^5 + X^6 : ℤ[X]) ∧
      (∀ l : Fin 7, (Finset.univ.filter fun w : Perm (Fin 4) => CertFour.PermSign.Shared.inv w = l.val).card =
        ![1,3,5,6,5,3,1] l) ∧
      (∀ w : Perm (Fin 4), CertFour.PermSign.Shared.inv w < 7) ∧ Fintype.card (Perm (Fin 4)) = 24) ∧
    (Nat.card (B (ZMod 2) 4) = 64 ∧
      (∀ w : Perm (Fin 4), Nat.card (cell (ZMod 2) w) = 64 * 2 ^ CertFour.PermSign.Shared.inv w) ∧
      (∀ w v : Perm (Fin 4), w ≠ v → Disjoint (cell (ZMod 2) w) (cell (ZMod 2) v)) ∧
      (∀ g : GL (Fin 4) (ZMod 2), ∃ w, g ∈ cell (ZMod 2) w) ∧
      64 * (1 + 3*2 + 5*4 + 6*8 + 5*16 + 3*32 + 64) = 64 * 315 ∧ 64 * 315 = 20160 ∧
      Nat.card (GL (Fin 4) (ZMod 2)) = 20160 ∧ 315 = 3 * 7 * 15 ∧
      Nat.card (Flags.Flag (ZMod 2) 4) = 315) ∧
    ((Nat.card (cell (ZMod 2) (Fin.revPerm (n := 4))) : ℚ) / Nat.card (GL (Fin 4) (ZMod 2))
        = 4096 / 20160 ∧ (4096 : ℚ) / 20160 = 64 / 315 ∧
      (∀ (F : Type*) [Field F] [Finite F],
        (Nat.card (cell F (Fin.revPerm (n := 2))) : ℚ) / Nat.card (GL (Fin 2) F)
          = Nat.card F / (Nat.card F + 1)) ∧
      (∀ (F : Type*) [Field F] [Finite F] (n : ℕ),
        (Nat.card (cell F (Fin.revPerm (n := n))) : ℚ) / Nat.card (GL (Fin n) F)
          = (Nat.card F : ℚ) ^ (n*(n-1)/2) * Nat.card (B F n) / Nat.card (GL (Fin n) F) ∧
        (Nat.card (cell F (Fin.revPerm (n := n))) : ℚ) / Nat.card (GL (Fin n) F)
          = (Nat.card F : ℚ) ^ (n*(n-1)/2) /
              ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i+1), (Nat.card F : ℚ) ^ j ∧
        (Nat.card (cell F (Fin.revPerm (n := n))) : ℚ) / Nat.card (GL (Fin n) F)
          = ∏ i ∈ Finset.range n,
              (Nat.card F : ℚ) ^ i / ∑ j ∈ Finset.range (i+1), (Nat.card F : ℚ) ^ j) ∧
      (∀ i : ℕ, Filter.Tendsto
        (fun q : ℕ => (q : ℝ) ^ i / ∑ j ∈ Finset.range (i+1), (q : ℝ) ^ j)
        Filter.atTop (nhds 1)) ∧
      ∀ n : ℕ, Filter.Tendsto
        (fun q : ℕ => ∏ i ∈ Finset.range n,
          (q : ℝ) ^ i / ∑ j ∈ Finset.range (i+1), (q : ℝ) ^ j)
        Filter.atTop (nhds 1)) := by
  have hB : Nat.card (B (ZMod 2) 4) = 64 := by rw [card_B]; simp
  have hcell (w : Perm (Fin 4)) : Nat.card (cell (ZMod 2) w) = 64 * 2 ^ CertFour.PermSign.Shared.inv w := by
    rw [Cells.size, hB, mul_comm]; simp
  have hG : Nat.card (GL (Fin 4) (ZMod 2)) = 20160 := by
    rw [Matrix.card_GL_field]; simp [Fin.prod_univ_four]
  have hflag : Nat.card (Flags.Flag (ZMod 2) 4) = 315 := by
    have h := ((Cells.certificate (ZMod 2) (1 : Perm (Fin 4))).2.2.1).2.2.2
    rw [h]; simp [Finset.prod_range_succ, Finset.sum_range_succ]
  refine ⟨⟨?_, by ring, by decide, by decide, by decide⟩,
    ⟨hB, hcell, ?_, ?_, by norm_num, by norm_num, hG, by norm_num, hflag⟩,
    ?_, by norm_num, ?_, ?_, factor_tends, ?_⟩
  · rw [Cells.identity]
    simp [Finset.prod_range_succ, Finset.sum_range_succ]
  · intro w v h
    rw [Set.disjoint_left]
    intro g a b
    exact h (cell_disjoint a b)
  · intro g
    exact (Arche.Lessons.Astra.LinearBorelAndBruhat2.Corner.cover g).exists
  · have i : CertFour.PermSign.Shared.inv (Fin.revPerm (n := 4)) = 6 := by rw [inv_rev]
    rw [hcell, i, hG]; norm_num
  · intro F _ _
    rw [frac_eq]
    simp [Finset.prod_range_succ, Finset.sum_range_succ, add_comm]
  · intro F _ _ n
    refine ⟨?_, frac_eq F n, (frac_eq F n).trans (prod_form _ n)⟩
    rw [Cells.size, inv_rev]; push_cast; rfl
  · intro n
    have h := tendsto_finsetProd (Finset.range n) (fun i _ => factor_tends i)
    rwa [Finset.prod_const_one] at h

end Ex4

/-! ### Exercise 5 -/

section Ex5

variable {F : Type*} [Field F]

def s01 : Perm (Fin 3) := Equiv.swap 0 1
def s12 : Perm (Fin 3) := Equiv.swap 1 2
def c231 : Perm (Fin 3) := w3
def c312 : Perm (Fin 3) := w3⁻¹
def s321 : Perm (Fin 3) := Equiv.swap 0 2

lemma places (w : Perm (Fin 3)) (g : GL (Fin 3) F) :
    g ∈ Cells.both F w ↔ g ∈ B F 3 ∧
      (w⁻¹ 1 < w⁻¹ 0 → g.val 0 1 = 0) ∧ (w⁻¹ 2 < w⁻¹ 0 → g.val 0 2 = 0) ∧
      (w⁻¹ 2 < w⁻¹ 1 → g.val 1 2 = 0) := by
  rw [Cells.criterion]
  apply and_congr_right'
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩
  · rintro ⟨a, b, c⟩ i j hij hw
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd hij (by decide)
      | exact a hw
      | exact b hw
      | exact c hw

lemma order [Finite F] (w : Perm (Fin 3)) (l : ℕ) (h : CertFour.PermSign.Shared.inv w = l) :
    Nat.card (Cells.both F w) = (Nat.card F - 1)^3 * Nat.card F^(3 - l) := by
  have := ((Cells.certificate F w).2.2.1).1
  rw [h] at this
  exact this

lemma mem_line (w : Perm (Fin 3)) (k : Fin 4) (v : Fin 3 → F) :
    v ∈ (P F w • std F 3).space k ↔ ∀ i, k.val ≤ (w⁻¹ i).val → v i = 0 := by
  have mv (u : Fin 3 → F) (i : Fin 3) : ((P F w).val *ᵥ u) i = u (w⁻¹ i) := by
    simp only [mulVec, dotProduct, P_apply]
    rw [Finset.sum_eq_single (w⁻¹ i)]
    · simp
    · intro b _ hb
      rw [ite_eq_right, zero_mul]
      intro e
      apply hb
      rw [e]; simp
    · simp
  rw [smul_space, Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩ i hi
    change ((P F w).val *ᵥ u) i = 0
    rw [mv]
    exact mem_stdSpace.1 hu _ hi
  · intro h
    refine ⟨fun j => v (w j), mem_stdSpace.2 fun j hj => h _ (by simpa using hj), ?_⟩
    funext i
    change ((P F w).val *ᵥ fun j => v (w j)) i = v i
    rw [mv]
    simp

/-- x.grp.linear.borel-and-bruhat.05.solution -/
theorem solution05 (F : Type*) [Field F] :
    (∀ g : GL (Fin 3) F,
      (g ∈ Cells.both F (1 : Perm (Fin 3)) ↔ g ∈ B F 3) ∧
      (g ∈ Cells.both F s01 ↔ g ∈ B F 3 ∧ g.val 0 1 = 0) ∧
      (g ∈ Cells.both F s12 ↔ g ∈ B F 3 ∧ g.val 1 2 = 0) ∧
      (g ∈ Cells.both F c231 ↔ g ∈ B F 3 ∧ g.val 0 1 = 0 ∧ g.val 0 2 = 0) ∧
      (g ∈ Cells.both F c312 ↔ g ∈ B F 3 ∧ g.val 0 2 = 0 ∧ g.val 1 2 = 0) ∧
      (g ∈ Cells.both F s321 ↔ g ∈ B F 3 ∧ g.val 0 1 = 0 ∧ g.val 0 2 = 0 ∧ g.val 1 2 = 0)) ∧
    ([CertFour.PermSign.Shared.inv (1 : Perm (Fin 3)), CertFour.PermSign.Shared.inv s01, CertFour.PermSign.Shared.inv s12, CertFour.PermSign.Shared.inv c231, CertFour.PermSign.Shared.inv c312, CertFour.PermSign.Shared.inv s321]
      = [0, 1, 1, 2, 2, 3] ∧
      [(1 : Perm (Fin 3)), s01, s12, c231, c312, s321].Nodup ∧
      Fintype.card (Perm (Fin 3)) = 6) ∧
    (∀ [Finite F],
      Nat.card (Cells.both F (1 : Perm (Fin 3))) = (Nat.card F - 1)^3 * Nat.card F^3 ∧
      Nat.card (Cells.both F s01) = (Nat.card F - 1)^3 * Nat.card F^2 ∧
      Nat.card (Cells.both F s12) = (Nat.card F - 1)^3 * Nat.card F^2 ∧
      Nat.card (Cells.both F c231) = (Nat.card F - 1)^3 * Nat.card F ∧
      Nat.card (Cells.both F c312) = (Nat.card F - 1)^3 * Nat.card F ∧
      Nat.card (Cells.both F s321) = (Nat.card F - 1)^3 ∧
      ∀ w : Perm (Fin 3), Nat.card (Cells.both F w) = (Nat.card F - 1)^3 * Nat.card F^(3 - CertFour.PermSign.Shared.inv w)) ∧
    (∀ g : GL (Fin 3) F, g ∈ Cells.both F s321 ↔ g ∈ Flags.T F 3) ∧
    (∀ (w : Perm (Fin 3)) (g : GL (Fin 3) F),
      g ∈ Cells.both F w ↔ g • std F 3 = std F 3 ∧ g • (P F w • std F 3) = P F w • std F 3) ∧
    (∀ (w : Perm (Fin 3)) (k : Fin 4),
      (P F w • std F 3).space k = Submodule.span F
        ((fun i => Pi.single (w i) 1) '' {i : Fin 3 | i.val < k.val})) ∧
    (∀ k : Fin 3, (std F 3).space k.succ ⊓ (P F s321 • std F 3).space (Fin.rev k.castSucc)
      = Submodule.span F {Pi.single k 1}) := by
  have ii : CertFour.PermSign.Shared.inv (1 : Perm (Fin 3)) = 0 ∧ CertFour.PermSign.Shared.inv s01 = 1 ∧ CertFour.PermSign.Shared.inv s12 = 1 ∧ CertFour.PermSign.Shared.inv c231 = 2 ∧
      CertFour.PermSign.Shared.inv c312 = 2 ∧ CertFour.PermSign.Shared.inv s321 = 3 := by decide
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ii
  have p321 : ∀ g : GL (Fin 3) F,
      g ∈ Cells.both F s321 ↔ g ∈ B F 3 ∧ g.val 0 1 = 0 ∧ g.val 0 2 = 0 ∧ g.val 1 2 = 0 := by
    intro g
    rw [places]
    have a : s321⁻¹ 1 < s321⁻¹ 0 := by decide
    have b : s321⁻¹ 2 < s321⁻¹ 0 := by decide
    have c : s321⁻¹ 2 < s321⁻¹ 1 := by decide
    simp only [a, b, c, true_implies]
  refine ⟨fun g => ⟨?_, ?_, ?_, ?_, ?_, p321 g⟩, ⟨by rw [i1, i2, i3, i4, i5, i6],
    by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [places]
    have a : ¬ (1 : Perm (Fin 3))⁻¹ 1 < (1 : Perm (Fin 3))⁻¹ 0 := by decide
    have b : ¬ (1 : Perm (Fin 3))⁻¹ 2 < (1 : Perm (Fin 3))⁻¹ 0 := by decide
    have c : ¬ (1 : Perm (Fin 3))⁻¹ 2 < (1 : Perm (Fin 3))⁻¹ 1 := by decide
    simp only [a, b, c, false_implies, and_true]
  · rw [places]
    have a : s01⁻¹ 1 < s01⁻¹ 0 := by decide
    have b : ¬ s01⁻¹ 2 < s01⁻¹ 0 := by decide
    have c : ¬ s01⁻¹ 2 < s01⁻¹ 1 := by decide
    simp only [a, b, c, false_implies, and_true, true_implies]
  · rw [places]
    have a : ¬ s12⁻¹ 1 < s12⁻¹ 0 := by decide
    have b : ¬ s12⁻¹ 2 < s12⁻¹ 0 := by decide
    have c : s12⁻¹ 2 < s12⁻¹ 1 := by decide
    simp only [a, b, c, false_implies, true_and, true_implies]
  · rw [places]
    have a : c231⁻¹ 1 < c231⁻¹ 0 ∨ True := Or.inr trivial
    have a : c231⁻¹ 1 < c231⁻¹ 0 := by decide
    have b : c231⁻¹ 2 < c231⁻¹ 0 := by decide
    have c : ¬ c231⁻¹ 2 < c231⁻¹ 1 := by decide
    simp only [a, b, c, false_implies, and_true, true_implies]
  · rw [places]
    have a : ¬ c312⁻¹ 1 < c312⁻¹ 0 := by decide
    have b : c312⁻¹ 2 < c312⁻¹ 0 := by decide
    have c : c312⁻¹ 2 < c312⁻¹ 1 := by decide
    simp only [a, b, c, false_implies, true_and, true_implies]
  · intro _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun w => order w _ rfl⟩
    · rw [order _ _ i1]
    · rw [order _ _ i2]
    · rw [order _ _ i3]
    · rw [order _ _ i4]; simp
    · rw [order _ _ i5]; simp
    · rw [order _ _ i6]; simp
  · intro g
    rw [p321, (Flags.borel F 3).2.1]
    constructor
    · rintro ⟨hb, a, b, c⟩ i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij
        | exact a
        | exact b
        | exact c
        | exact hb _ _ (by decide)
    · intro h
      refine ⟨fun i j hij => h i j hij.ne', h 0 1 (by decide), h 0 2 (by decide),
        h 1 2 (by decide)⟩
  · intro w g
    have e : g ∈ Cells.both F w ↔ g ∈ B F 3 ∧ (P F w)⁻¹ * g * P F w ∈ B F 3 := by
      change _ ∧ _ ↔ _
      simp [MulAut.conj_symm_apply]
    have s (h : GL (Fin 3) F) : h ∈ B F 3 ↔ h • std F 3 = std F 3 :=
      ((Flags.borel F 3).1 h).1
    rw [e, s, s, mul_smul, mul_smul, inv_smul_eq_iff]
  · intro w k
    rw [smul_space]
    change Submodule.map _ (stdSpace F 3 k.val) = _
    rw [stdSpace, Submodule.map_span, ← Set.image_comp]
    congr 1
    apply Set.image_congr
    intro i _
    funext j
    change ((P F w).val *ᵥ Pi.single i 1) j = _
    rw [mulVec_single_one]
    simp [P_apply, Pi.single_apply]
  · intro k
    apply le_antisymm
    · rintro v ⟨h1, h2⟩
      have a := mem_stdSpace.1 (show v ∈ stdSpace F 3 k.succ.val from h1)
      have b := (mem_line s321 _ v).1 h2
      rw [Submodule.mem_span_singleton]
      refine ⟨v k, ?_⟩
      funext i
      by_cases h : i = k
      · subst h; simp
      · have : v i = 0 := by
          rcases lt_or_gt_of_ne h with hl | hl
          · apply b
            have : ∀ i k : Fin 3, i < k → (Fin.rev k.castSucc).val ≤ (s321⁻¹ i).val := by decide
            exact this i k hl
          · apply a
            simpa using Nat.succ_le_of_lt (Fin.lt_def.1 hl)
        simp [this, h]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨mem_stdSpace.2 fun i hi => ?_, (mem_line s321 _ _).2 fun i hi => ?_⟩
      · apply Pi.single_eq_of_ne
        rintro rfl
        simp at hi
      · apply Pi.single_eq_of_ne
        rintro rfl
        have : ∀ k : Fin 3, ¬ (Fin.rev k.castSucc).val ≤ (s321⁻¹ k).val := by decide
        exact this _ hi

end Ex5

/-! ### Exercise 6 -/

section Ex6

universe u

/-- x.grp.linear.borel-and-bruhat.06.solution -/
theorem solution06 :
    (∀ (F : Type u) [Field F] (n : ℕ) (w : Perm (Fin n)),
      {g | ∃ u ∈ U F n, ∃ b ∈ B F n, g = u * P F w * b} = cell F w) ∧
    (¬ ∀ (F : Type) [Field F] (n : ℕ), 2 ≤ n → ∀ w : Perm (Fin n), cell F w = cell F w⁻¹) ∧
    (∀ (F : Type u) [Field F], cell F w3 ≠ cell F w3⁻¹) ∧
    (∀ (F : Type u) [Field F] (n : ℕ) (w : Perm (Fin n)),
      cell F w = cell F w⁻¹ ↔ w ^ 2 = 1) ∧
    (∀ (F : Type u) [Field F] (n : ℕ) (w : Perm (Fin n)),
      (∃ H : Subgroup (GL (Fin n) F), (H : Set (GL (Fin n) F)) = cell F w) → w = 1) := by
  have key : ∀ (F : Type u) [Field F] (n : ℕ) (w : Perm (Fin n)),
      cell F w = cell F w⁻¹ ↔ w ^ 2 = 1 := by
    intro F _ n w
    have e : w ^ 2 = 1 ↔ w = w⁻¹ := by rw [pow_two, mul_eq_one_iff_eq_inv]
    rw [e]
    constructor
    · intro h
      exact cell_disjoint (P_mem_cell w) (h ▸ P_mem_cell w)
    · intro h; rw [← h]
  have hw : w3 ^ 2 ≠ 1 := by decide
  refine ⟨?_, ?_, fun F _ h => hw ((key F 3 w3).1 h), key, ?_⟩
  · intro F _ n w
    ext g
    constructor
    · rintro ⟨u, hu, b, hb, rfl⟩
      exact ⟨u, U_le_B hu, b, hb, rfl⟩
    · rintro ⟨b, hb, c, hc, rfl⟩
      obtain ⟨⟨u, t⟩, e, _⟩ := Flags.factors (⟨b, hb⟩ : B F n)
      have ht : t.val ∈ Flags.T F n := t.2
      have conj : (P F w)⁻¹ * t.val * P F w ∈ B F n := by
        rw [Flags.borel F n |>.2.1] at ht
        rw [mem_B]
        intro i j hij
        have : ((P F w)⁻¹ * t.val * P F w).val i j = t.val.val (w i) (w j) := by
          have h := Shared.entry w⁻¹ (t.val.val) (w i) (w j)
          rw [inv_inv] at h
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h
          rw [← P_inv]
          exact h
        rw [this]
        exact ht _ _ fun h => hij.ne' (w.injective h)
      refine ⟨u.val, u.2, (P F w)⁻¹ * t.val * P F w * c, (B F n).mul_mem conj hc, ?_⟩
      change u.val * t.val = b at e
      rw [← e]; group
  · intro h
    have e := h ℚ 3 (by norm_num) w3
    exact hw ((show cell ℚ w3 = cell ℚ w3⁻¹ ↔ w3 ^ 2 = 1 from
      ⟨fun h => by
        rw [pow_two, mul_eq_one_iff_eq_inv]
        exact cell_disjoint (P_mem_cell w3) (h ▸ P_mem_cell w3),
       fun h => by
        rw [pow_two, mul_eq_one_iff_eq_inv] at h
        rw [← h]⟩).1 e)
  · intro F _ n w ⟨H, hH⟩
    have one : (1 : GL (Fin n) F) ∈ cell F w := hH ▸ H.one_mem
    have one' : (1 : GL (Fin n) F) ∈ cell F (1 : Perm (Fin n)) := by
      rw [cell_one]; exact (B F n).one_mem
    exact cell_disjoint one one'

end Ex6

/-! ### Exercise 7 -/

section Ex7

/-- x.grp.linear.borel-and-bruhat.07.solution -/
theorem solution07 (F : Type*) [Field F] (n : ℕ) :
    (∀ g : GL (Fin n) F, ∃ (w : Perm (Fin n)) (u₁ u₂ d : GL (Fin n) F),
      u₁ ∈ U F n ∧ u₂ ∈ U F n ∧ d ∈ Flags.T F n ∧ u₁ * g * u₂ = P F w * d ∧
      g = u₁⁻¹ * P F w * (d * u₂⁻¹) ∧ g ∈ cell F w) ∧
    (∀ i j : Fin n, i ≠ j → P F (Equiv.swap i j) ∉ B F n) ∧
    (∀ (i j : Fin n) (h : j < i) (c : F), c ≠ 0 → Matrix.GeneralLinearGroup.transvection i j h.ne' c ∉ B F n) := by
  refine ⟨fun g => ?_, fun i j hij h => ?_, fun i j h c hc hm => ?_⟩
  · obtain ⟨w, u₁, u₂, d, a, b, c, e, f, _⟩ :=
      Arche.Lessons.Astra.LinearBorelAndBruhat2.Reduction.certificate g
    refine ⟨w, u₁, u₂, d, a, b, c, e, ?_, f⟩
    rw [show u₁⁻¹ * P F w * (d * u₂⁻¹) = u₁⁻¹ * (P F w * d) * u₂⁻¹ by group, ← e]
    group
  · have key (a b : Fin n) (hab : b < a) (e : a = Equiv.swap i j b) : False := by
      have := h a b hab
      rw [P_apply, ite_eq_left e] at this
      exact one_ne_zero this
    rcases lt_or_gt_of_ne hij with l | l
    · exact key j i l (by simp)
    · exact key i j l (by simp)
  · have := hm i j h
    apply hc
    simpa [Matrix.GeneralLinearGroup.transvection, Matrix.transvection, h.ne'] using this

end Ex7

/-! ### Exercise 9 -/

section Ex9

/-- Inversions of `w` split according to whether the position of the value `n` is involved. -/
lemma inv_insert (m : ℕ) (w : Perm (Fin (m+1))) (w' : Perm (Fin m))
    (h : ∀ i, (w' i).castSucc = w ((w.symm (Fin.last m)).succAbove i)) :
    CertFour.PermSign.Shared.inv w = CertFour.PermSign.Shared.inv w' + (m - (w.symm (Fin.last m)).val) := by
  set p := w.symm (Fin.last m) with hp
  have wp : w p = Fin.last m := by simp [hp]
  let e : Fin m × Fin m ↪ Fin (m+1) × Fin (m+1) :=
    ⟨fun q => (p.succAbove q.1, p.succAbove q.2), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.succAbove_right_injective h.1) (Fin.succAbove_right_injective h.2)⟩
  let f : Fin (m+1) ↪ Fin (m+1) × Fin (m+1) := ⟨fun j => (p, j), fun a b h => (Prod.mk.inj h).2⟩
  have split : inversions w = (inversions w').map e ∪ (Finset.Ioi p).map f := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_map, mem_inversions, Finset.mem_Ioi]
    constructor
    · rintro ⟨hab, hw⟩
      by_cases ha : a = p
      · subst ha
        exact Or.inr ⟨b, hab, rfl⟩
      · have hb : b ≠ p := by
          rintro rfl
          rw [wp] at hw
          exact absurd hw (not_lt.2 (Fin.le_last _))
        obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
        obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
        refine Or.inl ⟨(a', b'), ⟨(Fin.succAbove_lt_succAbove_iff).1 hab, ?_⟩, rfl⟩
        rw [← h, ← h] at hw
        exact Fin.castSucc_lt_castSucc_iff.1 hw
    · rintro (⟨⟨x, y⟩, ⟨hxy, hw⟩, he⟩ | ⟨j, hj, he⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        refine ⟨Fin.succAbove_lt_succAbove_iff.2 hxy, ?_⟩
        rw [← h, ← h]
        exact Fin.castSucc_lt_castSucc_iff.2 hw
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        refine ⟨hj, ?_⟩
        rw [wp]
        refine lt_of_le_of_ne (Fin.le_last _) ?_
        rw [← wp]
        exact fun c => hj.ne' (w.injective c)
  have disj : Disjoint ((inversions w').map e) ((Finset.Ioi p).map f) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 hq
    obtain ⟨j, _, hj⟩ := Finset.mem_map.1 hq'
    exact Fin.succAbove_ne p x.1 (Prod.mk.inj hj).1.symm
  unfold CertFour.PermSign.Shared.inv
  rw [split, Finset.card_union_of_disjoint disj, Finset.card_map, Finset.card_map, Fin.card_Ioi]
  omega

lemma remove (m : ℕ) (w : Perm (Fin (m+1))) : ∃ w' : Perm (Fin m),
    ∀ i, (w' i).castSucc = w ((w.symm (Fin.last m)).succAbove i) := by
  set p := w.symm (Fin.last m) with hp
  have wp : w p = Fin.last m := by simp [hp]
  have ne (i : Fin m) : w (p.succAbove i) ≠ Fin.last m := by
    rw [← wp]
    exact fun c => Fin.succAbove_ne p i (w.injective c)
  let f (i : Fin m) : Fin m := (w (p.succAbove i)).castPred (ne i)
  have inj : Function.Injective f := fun a b h =>
    Fin.succAbove_right_injective (w.injective (Fin.castPred_inj.1 h))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj),
    fun i => Fin.castSucc_castPred (w (p.succAbove i)) (ne i)⟩

open Polynomial in
/-- x.grp.linear.borel-and-bruhat.09.solution -/
theorem solution09 :
    (∀ (m : ℕ) (w : Perm (Fin (m+1))),
      (∃ w' : Perm (Fin m), ∀ i, (w' i).castSucc = w ((w.symm (Fin.last m)).succAbove i)) ∧
      (Finset.Ioi (w.symm (Fin.last m))).card = m - (w.symm (Fin.last m)).val ∧
      ∀ w' : Perm (Fin m),
        (∀ i, (w' i).castSucc = w ((w.symm (Fin.last m)).succAbove i)) →
        CertFour.PermSign.Shared.inv w = CertFour.PermSign.Shared.inv w' + (Finset.Ioi (w.symm (Fin.last m))).card) ∧
    (∀ n : ℕ, ∑ w : Perm (Fin n), (X : ℤ[X]) ^ CertFour.PermSign.Shared.inv w =
      ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i+1), (X : ℤ[X]) ^ j) := by
  have card (m : ℕ) (p : Fin (m+1)) : (Finset.Ioi p).card = m - p.val := by
    rw [Fin.card_Ioi]; omega
  refine ⟨fun m w => ⟨remove m w, card m _, fun w' h => ?_⟩, Cells.identity⟩
  rw [card]
  exact inv_insert m w w' h

end Ex9

end Arche.Lessons.Sol.L4.B15
