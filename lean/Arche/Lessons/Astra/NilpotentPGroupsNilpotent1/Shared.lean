import Mathlib

namespace Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Shared

open Matrix Subgroup
open scoped MatrixGroups

abbrev M (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) R

variable {R : Type*} [CommRing R] {n k i j : ℕ} {a b : M R n}

def Gap (k : ℕ) (a : M R n) : Prop := ∀ r l, l.val < r.val + k → a r l = 0

lemma Gap.weaken (h : Gap i a) (e : j ≤ i) : Gap j a :=
  fun r l hl => h r l (by omega)

lemma Gap.add (h : Gap k a) (g : Gap k b) : Gap k (a+b) :=
  fun r l hl => by simp [h r l hl,g r l hl]

lemma Gap.neg (h : Gap k a) : Gap k (-a) := fun r l hl => by simp [h r l hl]

lemma Gap.mul (h : Gap i a) (g : Gap j b) : Gap (i+j) (a*b) := by
  intro r l hl
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t.val < r.val + i
  · rw [h r t ht,zero_mul]
  · rw [g t l (by omega),mul_zero]

lemma Gap.zero (h : Gap k a) (e : n ≤ k) : a = 0 := Matrix.ext fun r l => h r l (by omega)

lemma Gap.pow (h : Gap k a) (m : ℕ) : Gap (m*k) (a^m) := by
  induction m with
  | zero =>
    intro r l e
    have ne : r ≠ l := by omega
    simp [ne]
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h

lemma Gap.inv {g : GL (Fin n) R} (h : Gap k (g.val - 1)) (pos : 0 < k) :
    Gap k ((g⁻¹).val - 1) := by
  let x := -(g.val - 1)
  have hx : Gap k x := h.neg
  have aux (m : ℕ) : ∃ c, Gap k c ∧ (1+c)*g.val = 1 - x^(m+1) := by
    induction m with
    | zero => exact ⟨0,by intro r l _; rfl,by simp [x]⟩
    | succ m ih =>
      obtain ⟨c,hc,e⟩ := ih
      refine ⟨c + x^(m+1),hc.add ((hx.pow _).weaken (Nat.le_mul_of_pos_left k (by omega))),?_⟩
      rw [← add_assoc,Matrix.add_mul,e,pow_succ x (m+1),show g.val = 1 - x by simp [x]]
      noncomm_ring
  obtain ⟨c,hc,e⟩ := aux n
  rw [(hx.pow _).zero (by exact le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_right _ pos)),sub_zero] at e
  have eq : (g⁻¹).val = 1+c := by
    calc
      _ = ((1+c)*g.val) * (g⁻¹).val := by rw [e,Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one]
  rw [eq,add_sub_cancel_left]
  exact hc

lemma gap_iff (g : GL (Fin n) R) : Gap 1 (g.val - 1) ↔
    (∀ i j, j < i → g.val i j = 0) ∧ ∀ i, g.val i i = 1 := by
  constructor
  · intro h
    refine ⟨fun i j e => ?_,fun i => ?_⟩
    · simpa [Matrix.one_apply,e.ne'] using h i j (by omega)
    · simpa [sub_eq_zero] using h i i (by omega)
  · rintro ⟨h,t⟩ i j e
    by_cases eq : i = j
    · simp [eq,t]
    · simp [h i j (by omega),eq]

lemma Gap.prod {g f : GL (Fin n) R} (h : Gap k (g.val-1)) (t : Gap k (f.val-1)) :
    Gap k ((g*f).val-1) := by
  rw [show (g*f).val-1 = (g.val-1)+(f.val-1)+(g.val-1)*(f.val-1) by
    rw [Units.val_mul]; noncomm_ring]
  exact (h.add t).add ((h.mul t).weaken (by omega))

def U (R : Type*) [CommRing R] (n : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {g | (∀ i j, j < i → g.val i j = 0) ∧ ∀ i, g.val i i = 1}
  one_mem' := (gap_iff _).mp (by intro r l _; simp)
  mul_mem' {g f} h t := (gap_iff _).mp (((gap_iff g).mpr h).prod ((gap_iff f).mpr t))
  inv_mem' {g} h := (gap_iff _).mp (((gap_iff g).mpr h).inv (by decide))

open scoped commutatorElement

def X {a b : Fin n} (h : a < b) (x : R) : U R n := by
  let g : GL (Fin n) R :=
    ⟨transvection a b x,transvection a b (-x),
      by simp [transvection_mul_transvection_same a b h.ne],
      by simp [transvection_mul_transvection_same a b h.ne]⟩
  refine ⟨g,(gap_iff _).mp ?_⟩
  change Gap 1 ((1 + single a b x) - 1 : M R n)
  rw [add_sub_cancel_left]
  intro r l hl
  exact single_apply_of_ne _ _ _ _ _ (by omega)

lemma Xval {a b : Fin n} (h : a < b) (x : R) :
    (X h x).val.val = 1 + single a b x := rfl

lemma Xcomm {a b c : Fin n} (h : a < b) (t : b < c) (x y : R) :
    ⁅(X h x)⁻¹,(X t y)⁻¹⁆ = X (h.trans t) (x*y) := by
  have e : X h x * X t y = X t y * X h x * X (h.trans t) (x*y) := by
    apply Subtype.ext
    apply Units.ext
    simp only [Subgroup.coe_mul,Units.val_mul,Xval,Matrix.add_mul,Matrix.mul_add,
      Matrix.one_mul,Matrix.mul_one,single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ (h.trans t).ne',
      single_mul_single_of_ne _ _ _ _ h.ne',add_zero]
    abel
  rw [commutatorElement_def, inv_inv, inv_inv, mul_assoc, mul_assoc, e]
  group

lemma Xmem {a b : Fin n} (h : a < b) (x : R) (k : ℕ) (e : a.val + (k+1) ≤ b.val) :
    X h x ∈ lowerCentralSeries (⊤ : Subgroup (U R n)) k := by
  induction k generalizing b with
  | zero => exact mem_top _
  | succ k ih =>
    let c : Fin n := ⟨b.val-1,by omega⟩
    have l : a < c := by have : c.val = b.val-1 := rfl; omega
    have r : c < b := by have : c.val = b.val-1 := rfl; omega
    have g := ih l (by have : c.val = b.val-1 := rfl; omega)
    have f := commutator_mem_commutator ((lowerCentralSeries _ k).inv_mem g)
      ((⊤ : Subgroup (U R n)).inv_mem (mem_top (X r 1)))
    rw [Xcomm,mul_one] at f
    exact f

theorem lower (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    lowerCentralSeries (⊤ : Subgroup (U R n)) (n-2) ≠ ⊥ := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have ab : a < b := by have : a.val = 0 := rfl; have : b.val = n-1 := rfl; omega
  have g := Xmem ab (1 : R) (n-2) (by have : a.val = 0 := rfl; have : b.val = n-1 := rfl; omega)
  intro e
  rw [e,mem_bot] at g
  have f := congrArg (fun z : U R n => z.val.val a b) g
  change (1 + single a b (1 : R) : M R n) a b = (1 : M R n) a b at f
  simp at f

end Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Shared
