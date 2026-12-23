import Mathlib
open Ordinal Order
open scoped Ordinal Cardinal
noncomputable section
namespace Arche.Lessons.OrdinalSets.Goodstein
abbrev O := Ordinal.{0}

/-- The three evaluations of a hereditary expression, in base b, at ω and in base b+1.
The two remainder bounds are checked when constructing representations. -/
inductive Rep (b : ℕ) : ℕ → O → ℕ → Prop
  | zero : Rep b 0 0 0
  | digit {e r E R u v c} : Rep b e E u → Rep b r R v →
      0 < c → c < b → r < b ^ e → R < ω ^ E →
      Rep b (b ^ e * c + r) (ω ^ E * c + R) ((b+1) ^ u * c + v)

variable {b n m u v : ℕ} {A B : O}

lemma natHead {e c r : ℕ} (hc : 0 < c) : b ^ e ≤ b ^ e * c + r :=
  le_trans (Nat.le_mul_of_pos_right _ hc) (Nat.le_add_right ..)

lemma ordHead {E R : O} {c : ℕ} (hc : 0 < c) : ω ^ E ≤ ω ^ E * c + R := by
  apply le_trans _ le_self_add
  simpa using mul_le_mul_right (show (1 : O) ≤ c by exact_mod_cast hc) ((ω : O) ^ E)

lemma nextDigit {p r c k : ℕ} (h : r < p) (l : c < k) : p * c + r < p * k := by
  calc
    _ < p * c + p := by omega
    _ = p * (c+1) := by rw [Nat.mul_succ]
    _ ≤ _ := Nat.mul_le_mul_left _ l

lemma higher {e d r c : ℕ} (h : r < b ^ e) (l : c < b) (ed : e < d) :
    b ^ e * c + r < b ^ d := by
  apply (nextDigit h l).trans_le
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (by omega) ed

def Aligned (m n : ℕ) (A B : O) :=
  (m < n ∧ A < B) ∨ (m = n ∧ A = B) ∨ (n < m ∧ B < A)

lemma compareRep (hb : 1 < b) (x : Rep b m A u) (y : Rep b n B v) :
    Aligned m n A B := by
  induction x generalizing n B v with
  | zero =>
    cases y with
    | zero => exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    | digit _ _ hc _ _ _ =>
      exact Or.inl ⟨(pow_pos (by omega : 0 < b) _).trans_le (natHead hc),
        (opow_pos _ omega0_pos).trans_le (ordHead hc)⟩
  | @digit e r E R u v c xe xr hc cb hr hR ie ir =>
    cases y with
    | zero =>
      exact Or.inr (Or.inr ⟨(pow_pos (by omega : 0 < b) _).trans_le (natHead hc),
        (opow_pos _ omega0_pos).trans_le (ordHead hc)⟩)
    | @digit d s D S w z k yd ys hk kb hs hS =>
      rcases ie yd with ⟨l,L⟩|⟨rfl,rfl⟩|⟨l,L⟩
      · exact Or.inl ⟨(higher hr cb l).trans_le (natHead hk),
          (opow_mul_add_lt_opow (natCast_lt_omega0 c) hR L).trans_le (ordHead hk)⟩
      · rcases lt_trichotomy c k with l|rfl|l
        · exact Or.inl ⟨(nextDigit hr l).trans_le (Nat.le_add_right ..),
            (opow_mul_add_lt_opow_mul hR (show (c : O) < k by exact_mod_cast l)).trans_le
              le_self_add⟩
        · simpa only [Aligned, Nat.add_lt_add_iff_left, Nat.add_right_inj,
            add_lt_add_iff_left, add_right_inj] using ir ys
        · exact Or.inr (Or.inr ⟨(nextDigit hs l).trans_le (Nat.le_add_right ..),
            (opow_mul_add_lt_opow_mul hS (show (k : O) < c by exact_mod_cast l)).trans_le
              le_self_add⟩)
      · exact Or.inr (Or.inr ⟨(higher hs kb l).trans_le (natHead hc),
          (opow_mul_add_lt_opow (natCast_lt_omega0 k) hS L).trans_le (ordHead hc)⟩)

lemma orderRep (hb : 1 < b) (x : Rep b m A u) (y : Rep b n B v) : m < n ↔ A < B := by
  rcases compareRep hb x y with ⟨l,L⟩|⟨rfl,rfl⟩|⟨l,L⟩
  · exact iff_of_true l L
  · simp
  · exact iff_of_false l.not_gt L.not_gt

lemma tailBound (hb : 1 < b) (x : Rep b m A u) (y : Rep b n B v) :
    m < b ^ n ↔ A < ω ^ B := by
  cases x with
  | zero => exact iff_of_true (pow_pos (by omega) _) (opow_pos _ omega0_pos)
  | @digit e r E R i j c xe _ hc cb hr hR =>
    constructor
    · intro h
      have l : e < n := by
        by_contra! hne
        exact h.not_ge ((Nat.pow_le_pow_right (by omega : 0 < b) hne).trans (natHead hc))
      exact opow_mul_add_lt_opow (natCast_lt_omega0 c) hR ((orderRep hb xe y).mp l)
    · intro h
      have l := (opow_lt_opow_iff_right one_lt_omega0).mp ((ordHead hc).trans_lt h)
      exact higher hr cb ((orderRep hb xe y).mpr l)

lemma total (hb : 1 < b) (n : ℕ) : ∃ A u, Rep b n A u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl|hn
    · exact ⟨_,_,.zero⟩
    let e := Nat.log b n
    let p := b ^ e
    have low : p ≤ n := Nat.pow_log_le_self _ hn
    have pos : 0 < p := pow_pos (by omega) _
    have hi : n < b * p := by
      simpa [p,e,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self hb n
    have rem := Nat.mod_lt n pos
    obtain ⟨E,i,xe⟩ := ih e (Nat.log_lt_self b hn)
    obtain ⟨R,j,xr⟩ := ih _ (rem.trans_le low)
    have h := Rep.digit xe xr (Nat.div_pos low pos) ((Nat.div_lt_iff_lt_mul pos).mpr hi)
      rem ((tailBound hb xr xe).mp rem)
    rw [show b ^ e * (n / p) + n % p = n from Nat.div_add_mod n p] at h
    exact ⟨_,_,h⟩

lemma bump (hb : 1 < b) (x : Rep b n A u) : ∃ v, Rep (b+1) u A v := by
  induction x with
  | zero => exact ⟨_,.zero⟩
  | digit _ _ hc cb _ hR ie ir =>
    obtain ⟨_,xe⟩ := ie
    obtain ⟨_,xr⟩ := ir
    exact ⟨_,.digit xe xr hc (by omega) ((tailBound (by omega) xr xe).mpr hR) hR⟩

def measure (b n : ℕ) (hb : 1 < b) : O := (total hb n).choose

lemma measureRep (hb : 1 < b) (n : ℕ) : ∃ u, Rep b n (measure b n hb) u :=
  (total hb n).choose_spec

def change (b n : ℕ) (hb : 1 < b) : ℕ := (measureRep hb n).choose

def seq (start : ℕ) : ℕ → ℕ
  | 0 => start
  | k+1 => change (k+2) (seq start k) (by omega) - 1

lemma step (hb : 1 < b) (hn : 0 < n) (x : Rep b n A u) :
    measure (b+1) (u-1) (by omega) < measure b n hb := by
  obtain ⟨_,y⟩ := bump hb x
  have pos := (orderRep hb Rep.zero x).mp hn
  have up := (orderRep (by omega) Rep.zero y).mpr pos
  obtain ⟨_,z⟩ := measureRep (b := b+1) (by omega) (u-1)
  have decrease := (orderRep (by omega) z y).mp (by omega)
  obtain ⟨_,w⟩ := measureRep hb n
  rcases compareRep hb x w with ⟨h,_⟩|⟨_,eq⟩|⟨h,_⟩
  · exact (lt_irrefl _ h).elim
  · exact decrease.trans_eq eq
  · exact (lt_irrefl _ h).elim

inductive Replace (b : ℕ) : ℕ → ℕ → Prop
  | zero : Replace b 0 0
  | digit {e r u v c} : Replace b e u → Replace b r v →
      0 < c → c < b → r < b ^ e →
      Replace b (b ^ e * c + r) ((b+1) ^ u * c + v)

lemma annotate (hb : 1 < b) (h : Replace b n u) : ∃ A, Rep b n A u := by
  induction h with
  | zero => exact ⟨_,.zero⟩
  | digit _ _ hc cb hr ie ir =>
    obtain ⟨_,xe⟩ := ie
    obtain ⟨_,xr⟩ := ir
    exact ⟨_,.digit xe xr hc cb hr ((tailBound hb xr xe).mp hr)⟩

lemma forget (x : Rep b n A u) : Replace b n u := by
  induction x with
  | zero => exact .zero
  | digit _ _ hc cb hr _ ie ir => exact .digit ie ir hc cb hr

def Follows (a : ℕ → ℕ) := ∀ k, 0 < a k →
  ∃ u, Replace (k+2) (a k) u ∧ a (k+1) = u-1

lemma ends (a : ℕ → ℕ) (h : Follows a) : ∃ k, a k = 0 := by
  by_contra! hn
  let f := fun k => measure (k+2) (a k) (by omega)
  have dec (k : ℕ) : f (k+1) < f k := by
    have pos := Nat.pos_of_ne_zero (hn k)
    obtain ⟨u,hx,eq⟩ := h k pos
    obtain ⟨A,x⟩ := annotate (by omega) hx
    dsimp [f]
    rw [eq]
    exact step (by omega) pos x
  have ne : (Set.range f).Nonempty := ⟨_,0,rfl⟩
  obtain ⟨k,hk⟩ := wellFounded_lt.min_mem _ ne
  exact wellFounded_lt.not_lt_min (Set.range f) (x := f (k+1))
    ⟨k+1,rfl⟩ ((dec k).trans_eq hk)

/-- logic.sets.goodstein.proof. Every start yields a terminating sequence, and every
sequence satisfying the hereditary replacement rule terminates. -/
theorem goodstein (start : ℕ) :
    (seq start 0 = start ∧ Follows (seq start) ∧ ∃ k, seq start k = 0) ∧
    ∀ a, Follows a → ∃ k, a k = 0 := by
  have h : Follows (seq start) := by
    intro k _
    exact ⟨_,forget (measureRep (b := k+2) (by omega) (seq start k)).choose_spec,by rw [seq]; rfl⟩
  exact ⟨⟨by rw [seq],h,ends _ h⟩,ends⟩


lemma binary {e r E R i j} (x : Rep 2 e E i) (y : Rep 2 r R j)
    (h : r < 2 ^ e) (k : R < ω ^ E) :
    Rep 2 (2 ^ e + r) (ω ^ E + R) (3 ^ i + j) := by
  simpa using Rep.digit x y (by decide : 0 < 1) (by decide) h k

/-- logic.sets.goodstein.proof. The hereditary expression of nineteen. -/
theorem nineteen : Rep 2 19 (ω ^ ((ω : O) ^ (ω : O)) + ω + 1) (3 ^ (3 ^ 3 : ℕ) + 3 + 1) := by
  have one : Rep 2 1 1 1 := by
    simpa using binary Rep.zero Rep.zero (by decide) (by simp)
  have two : Rep 2 2 ω 3 := by
    simpa using binary one Rep.zero (by decide) (by simp)
  have four : Rep 2 4 (ω ^ (ω : O)) (3 ^ 3) := by
    simpa using binary two Rep.zero (by decide) (opow_pos _ omega0_pos)
  have three : Rep 2 3 (ω + 1) 4 := by
    simpa using binary one one (by decide) (by simp)
  rw [add_assoc]
  exact binary four three (by decide) ((tailBound (by decide) three four).mp (by decide))

