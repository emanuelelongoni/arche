import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificates for `ring.cancel.paths.proof` and `x.ring.cancel.stairs.solution`.
-/

namespace Arche.Lessons.Next.N1Cancel.Paths

open Matrix Finset

section Paths

variable {V : Type*} (arrow : V → V → Prop)

/-- The sequence `v 0, ..., v k` is a path of length `k` from `i` to `j`. -/
def IsPath (k : ℕ) (i j : V) (v : Fin (k + 1) → V) : Prop :=
  v 0 = i ∧ v (Fin.last k) = j ∧ ∀ r : Fin k, arrow (v r.castSucc) (v r.succ)

/-- The paths of length `k` from `i` to `j`. -/
abbrev Path (k : ℕ) (i j : V) : Type _ := {v : Fin (k + 1) → V // IsPath arrow k i j v}

/-- All paths from `i` to `j`, of any length. -/
abbrev AllPaths (i j : V) : Type _ := Σ k, Path arrow k i j

instance [Finite V] (k : ℕ) (i j : V) : Finite (Path arrow k i j) :=
  inferInstanceAs (Finite {_v : Fin (k + 1) → V // _})

/-- A path of length `k + 1` to `j` has exactly one last point `v` before `j`, and a path of
length `k` to `v`. -/
def lastPoint (k : ℕ) (i j : V) :
    Path arrow (k + 1) i j ≃ Σ v : {v // arrow v j}, Path arrow k i v.1 where
  toFun p := ⟨⟨p.1 (Fin.last k).castSucc, by
      have h := p.2.2.2 (Fin.last k)
      rwa [Fin.succ_last, p.2.2.1] at h⟩,
    ⟨fun t => p.1 t.castSucc, p.2.1, rfl, fun r => p.2.2.2 r.castSucc⟩⟩
  invFun s := ⟨Fin.snoc (α := fun _ => V) s.2.1 j, by
    refine ⟨?_, Fin.snoc_last _ _, fun r => ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact s.2.2.1
    · refine Fin.lastCases ?_ (fun r => ?_) r
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, s.2.2.2.1]
        exact s.1.2
      · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact s.2.2.2.2 r⟩
  left_inv p := by
    refine Subtype.ext (funext fun t => ?_)
    refine Fin.lastCases ?_ (fun t => ?_) t
    · exact (Fin.snoc_last (α := fun _ => V) _ _).trans p.2.2.1.symm
    · exact Fin.snoc_castSucc (α := fun _ => V) _ _ _
  right_inv := by
    rintro ⟨⟨v, hv⟩, ⟨p, h0, h1, h2⟩⟩
    change p (Fin.last k) = v at h1
    subst h1
    have e : (fun t : Fin (k + 1) => Fin.snoc (α := fun _ => V) p j t.castSucc) = p :=
      funext fun t => Fin.snoc_castSucc (α := fun _ => V) _ _ _
    refine Sigma.ext (Subtype.ext (congrFun e (Fin.last k))) ?_
    refine (Subtype.heq_iff_coe_eq fun q => ?_).mpr e
    change IsPath arrow k i (Fin.snoc (α := fun _ => V) p j (Fin.last k).castSucc) q ↔ _
    rw [Fin.snoc_castSucc]

/-- The only path of length `0` from `i` is the sequence `i`. -/
theorem card_zero [DecidableEq V] (i j : V) :
    Nat.card (Path arrow 0 i j) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    have : Unique (Path arrow 0 i i) :=
      { default := ⟨fun _ => i, rfl, rfl, fun r => r.elim0⟩
        uniq := fun p => Subtype.ext (funext fun t => by
          rw [Fin.fin_one_eq_zero t]; exact p.2.1) }
    exact Nat.card_unique
  · have : IsEmpty (Path arrow 0 i j) := ⟨fun p => h (p.2.1.symm.trans p.2.2.1)⟩
    exact Nat.card_of_isEmpty

variable [Fintype V] [DecidableEq V] [DecidableRel arrow]

/-- The matrix with `1` at `(i, j)` if there is an arrow from `i` to `j`, and `0` otherwise. -/
def adj : Matrix V V ℤ := of fun i j => if arrow i j then 1 else 0

/-- Step 1. The entry of `A^k` at `(i, j)` is the number of paths of length `k` from `i` to `j`. -/
theorem step1 (k : ℕ) (i j : V) : (adj arrow ^ k) i j = Nat.card (Path arrow k i j) := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, card_zero]
    split_ifs <;> simp
  | succ k ih =>
    have hs := Finset.sum_subtype (univ.filter fun v => arrow v j) (F := inferInstance) (p := fun v => arrow v j)
      (by simp) fun v => (Nat.card (Path arrow k i v) : ℤ)
    rw [pow_succ, Matrix.mul_apply, Nat.card_congr (lastPoint arrow k i j), Nat.card_sigma,
      Nat.cast_sum, ← hs, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [ih, adj, of_apply, mul_ite, mul_one, mul_zero]

variable {arrow}

omit [DecidableEq V] [DecidableRel arrow] in
/-- A path of length at least `n` would come back to one of its points, and there is none. -/
theorem no_long (hno : ∀ k, 1 ≤ k → ∀ i, IsEmpty (Path arrow k i i)) (k : ℕ)
    (hk : Fintype.card V ≤ k) (i j : V) : IsEmpty (Path arrow k i j) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨a, b, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt p.1 (by
    rw [Fintype.card_fin]; omega)
  have key (r s : Fin (k + 1)) (hrs : r < s) (e : p.1 r = p.1 s) : False := by
    have hs := s.2
    have hrs' : r.1 < s.1 := hrs
    refine (hno (s.1 - r.1) (by omega) (p.1 r)).false
      ⟨fun t => p.1 ⟨r.1 + t.1, by have := t.2; omega⟩, rfl, ?_, fun t => ?_⟩
    · refine Eq.trans (congrArg p.1 (Fin.ext ?_)) e.symm
      change r.1 + (s.1 - r.1) = s.1
      omega
    · exact p.2.2.2 ⟨r.1 + t.1, by have := t.2; omega⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b h he
  · exact key b a h he.symm

/-- Step 2. `A^n = 0`. -/
theorem step2 (hno : ∀ k, 1 ≤ k → ∀ i, IsEmpty (Path arrow k i i)) :
    adj arrow ^ Fintype.card V = 0 := by
  ext i j
  have := no_long hno _ le_rfl i j
  rw [step1, Nat.card_of_isEmpty]
  rfl

omit [DecidableEq V] [DecidableRel arrow] in
/-- All paths are paths of length less than `n`. -/
theorem short (hno : ∀ k, 1 ≤ k → ∀ i, IsEmpty (Path arrow k i i)) (i j : V) :
    Finite (AllPaths arrow i j) ∧
      Nat.card (AllPaths arrow i j) = ∑ k ∈ range (Fintype.card V), Nat.card (Path arrow k i j) := by
  let e : AllPaths arrow i j ≃ Σ k : Fin (Fintype.card V), Path arrow k i j :=
    { toFun := fun p => ⟨⟨p.1, lt_of_not_ge fun h => (no_long hno p.1 h i j).false p.2⟩, p.2⟩
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨Finite.of_equiv _ e.symm, by
    rw [Nat.card_congr e, Nat.card_sigma,
      ← Fin.sum_univ_eq_sum_range (fun k => Nat.card (Path arrow k i j))]⟩

/-- Step 3. The matrix of the numbers of all paths is the sum of the powers and the inverse. -/
theorem step3 (hno : ∀ k, 1 ≤ k → ∀ i, IsEmpty (Path arrow k i i)) :
    (of fun i j => (Nat.card (AllPaths arrow i j) : ℤ)) =
      ∑ k ∈ range (Fintype.card V), adj arrow ^ k ∧
    (1 - adj arrow) * (∑ k ∈ range (Fintype.card V), adj arrow ^ k) = 1 ∧
    (∑ k ∈ range (Fintype.card V), adj arrow ^ k) * (1 - adj arrow) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [of_apply, (short hno i j).2, Matrix.sum_apply, Nat.cast_sum]
    exact sum_congr rfl fun k _ => (step1 arrow k i j).symm
  · rw [mul_neg_geom_sum, step2 hno, sub_zero]
  · rw [geom_sum_mul_neg, step2 hno, sub_zero]

/-- The arrows of the example, with the points `1, 2, 3, 4` numbered `0, 1, 2, 3`. -/
def four (i j : Fin 4) : Prop :=
  (i, j) ∈ [((0 : Fin 4), (1 : Fin 4)), (0, 2), (1, 2), (1, 3), (2, 3)]

instance : DecidableRel four := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

/-- Paths along arrows that go up in a rank go up. -/
theorem climb {W : Type*} {arr : W → W → Prop} (f : W → ℕ) (hf : ∀ i j, arr i j → f i < f j)
    {k : ℕ} {i j : W} (p : Path arr k i j) : StrictMono fun t => f (p.1 t) :=
  Fin.strictMono_iff_lt_succ.mpr fun r => hf _ _ (p.2.2.2 r)

/-- If all arrows go up, then no path of positive length returns. -/
theorem no_return {W : Type*} {arr : W → W → Prop} (f : W → ℕ)
    (hf : ∀ i j, arr i j → f i < f j) (k : ℕ) (hk : 1 ≤ k) (i : W) : IsEmpty (Path arr k i i) := by
  refine ⟨fun p => ?_⟩
  have h : f (p.1 0) < f (p.1 (Fin.last k)) := climb f hf p (by
    rw [Fin.lt_def]; exact hk)
  rw [p.2.1, p.2.2.1] at h
  exact lt_irrefl _ h

end Paths

/-- `ring.cancel.paths.proof`. Let `V` have `n` elements and let no path of positive length lead
from a point to itself. Then `A^n = 0`, the matrix `B` of the numbers of all paths is a two-sided
inverse of `1 - A` over the integers, and these numbers are finite. In the example the entry at
`(1, 4)` is `3`, for the three paths named there, and there are no others. -/
theorem paths :
    (∀ (V : Type*) [Fintype V] [DecidableEq V] (arrow : V → V → Prop) [DecidableRel arrow],
      (∀ k, 1 ≤ k → ∀ i, IsEmpty (Path arrow k i i)) →
      adj arrow ^ Fintype.card V = 0 ∧
      (∀ i j, Finite (AllPaths arrow i j)) ∧
      (1 - adj arrow) * (of fun i j => (Nat.card (AllPaths arrow i j) : ℤ)) = 1 ∧
      (of fun i j => (Nat.card (AllPaths arrow i j) : ℤ)) * (1 - adj arrow) = 1) ∧
    ((∀ k, 1 ≤ k → ∀ i, IsEmpty (Path four k i i)) ∧
      Nat.card (AllPaths four 0 3) = 3 ∧
      IsPath four 2 0 3 ![0, 1, 3] ∧ IsPath four 2 0 3 ![0, 2, 3] ∧
      IsPath four 3 0 3 ![0, 1, 2, 3]) := by
  refine ⟨fun V _ _ arrow _ hno => ?_, ?_⟩
  · obtain ⟨e, l, r⟩ := step3 hno
    exact ⟨step2 hno, fun i j => (short hno i j).1, by rw [e, l], by rw [e, r]⟩
  · have hno : ∀ k, 1 ≤ k → ∀ i, IsEmpty (Path four k i i) :=
      no_return (fun i : Fin 4 => i.1) (by decide)
    refine ⟨hno, ?_, ⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩⟩
    have h := congrFun (congrFun (step3 hno).1 0) 3
    have c : (∑ k ∈ range (Fintype.card (Fin 4)), adj four ^ k) 0 3 = 3 := by decide
    rw [c, of_apply] at h
    exact_mod_cast h

section Stairs

/-- One may go up by one step or by two. -/
def step (i j : ℕ) : Prop := j = i + 1 ∨ j = i + 2

/-- The same on the staircase with the levels `0, ..., n`. -/
def stepN (n : ℕ) (i j : Fin (n + 1)) : Prop := step i j

instance (n : ℕ) : DecidableRel (stepN n) := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The number of ways to climb from level `0` to level `k`. -/
noncomputable def w (k : ℕ) : ℕ := Nat.card (AllPaths step 0 k)

/-- The matrix with `1` at each place `(i, i + 1)` and `0` elsewhere. -/
def N (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  of fun i j => if j.1 = i.1 + 1 then 1 else 0

theorem step_up (i j : ℕ) (h : step i j) : i < j := by
  rcases h with h | h <;> omega

theorem N_apply (n : ℕ) (i j : Fin (n + 1)) : N n i j = if j.1 = i.1 + 1 then 1 else 0 := rfl

/-- `N^k` has `1` at each place `(i, i + k)` and `0` elsewhere. -/
theorem N_pow (n k : ℕ) (i j : Fin (n + 1)) :
    (N n ^ k) i j = if j.1 = i.1 + k then 1 else 0 := by
  induction k generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, N_apply, ite_mul, one_mul, zero_mul]
    by_cases h : i.1 + k < n + 1
    · rw [sum_eq_single ⟨i.1 + k, h⟩ (fun v _ hv => ite_eq_right fun e => hv (Fin.ext e)) (by simp)]
      simp [add_assoc]
    · rw [sum_eq_zero fun v _ => ite_eq_right (by have := v.2; omega), ite_eq_right (by have := j.2; omega)]

theorem N_end (n k : ℕ) (hk : n + 1 ≤ k) : N n ^ k = 0 := by
  ext i j
  rw [N_pow, ite_eq_right (by have := j.2; omega)]
  rfl

/-- `N + N²` is the matrix of the arrows `i → i + 1` and `i → i + 2`. -/
theorem adj_eq (n : ℕ) : adj (stepN n) = N n + N n ^ 2 := by
  ext i j
  rw [Matrix.add_apply, N_pow, N_apply, adj, of_apply]
  unfold stepN step
  split_ifs <;> omega

/-- Shifting all levels by `i`: the ways from `i` to `j` on the staircase are the ways from `0` to
`j - i`. All levels of a way from `0` to `j - i` are at most `j - i`. -/
def shift (n k : ℕ) (i j : Fin (n + 1)) (hij : i.1 ≤ j.1) :
    Path (stepN n) k i j ≃ Path step k 0 (j.1 - i.1) where
  toFun p := ⟨fun t => (p.1 t).1 - i.1, by
    have lo (t) : i.1 ≤ (p.1 t).1 := by
      have := (climb (fun x : Fin (n + 1) => x.1) (fun _ _ => step_up _ _) p).monotone
        (Fin.zero_le t)
      simpa only [p.2.1] using this
    refine ⟨by simp only [p.2.1, Nat.sub_self], by simp only [p.2.2.1], fun r => ?_⟩
    have h : step _ _ := p.2.2.2 r
    have h1 := lo r.castSucc
    change step ((p.1 r.castSucc).1 - i.1) ((p.1 r.succ).1 - i.1)
    unfold step at h ⊢
    omega⟩
  invFun q := ⟨fun t => ⟨i.1 + q.1 t, by
      have h : q.1 t ≤ q.1 (Fin.last k) := (climb id step_up q).monotone (Fin.le_last t)
      rw [q.2.2.1] at h
      have := j.2
      omega⟩, by
    refine ⟨Fin.ext ?_, Fin.ext ?_, fun r => ?_⟩
    · change i.1 + q.1 0 = i.1
      rw [q.2.1, add_zero]
    · change i.1 + q.1 (Fin.last k) = j.1
      rw [q.2.2.1]
      omega
    · have h := q.2.2.2 r
      change step (i.1 + _) (i.1 + _)
      unfold step at h ⊢
      omega⟩
  left_inv p := by
    refine Subtype.ext (funext fun t => Fin.ext ?_)
    have := (climb (fun x : Fin (n + 1) => x.1) (fun _ _ => step_up _ _) p).monotone
      (Fin.zero_le t)
    simp only [p.2.1] at this
    change i.1 + ((p.1 t).1 - i.1) = (p.1 t).1
    omega
  right_inv q := Subtype.ext (funext fun t => Nat.add_sub_cancel_left _ _)

/-- The number of ways from `i` to `j` on the staircase: `w (j - i)`, or none if `j < i`. -/
theorem ways (n : ℕ) (i j : Fin (n + 1)) :
    Nat.card (AllPaths (stepN n) i j) = if i.1 ≤ j.1 then w (j.1 - i.1) else 0 := by
  split_ifs with h
  · exact Nat.card_congr (Equiv.sigmaCongrRight fun k => shift n k i j h)
  · have : IsEmpty (AllPaths (stepN n) i j) := ⟨fun p => h (by
      have := (climb (fun x : Fin (n + 1) => x.1) (fun _ _ => step_up _ _) p.2).monotone
        (Fin.zero_le (Fin.last p.1))
      simpa only [p.2.2.1, p.2.2.2.1] using this)⟩
    exact Nat.card_of_isEmpty

theorem stairs_no_return (n k : ℕ) (hk : 1 ≤ k) (i : Fin (n + 1)) :
    IsEmpty (Path (stepN n) k i i) :=
  no_return (fun x : Fin (n + 1) => x.1) (fun _ _ => step_up _ _) k hk i

instance ways_finite (k : ℕ) : Finite (AllPaths step 0 k) :=
  have : Finite (AllPaths (stepN k) 0 (Fin.last k)) := (short (stairs_no_return k) 0 _).1
  Finite.of_equiv _ (Equiv.sigmaCongrRight fun l => shift k l 0 (Fin.last k) (Nat.zero_le _))

/-- Step 1. The matrix with `w (j - i)` at `(i, j)` for `j ≥ i` and `0` elsewhere is the two-sided
inverse of `1 - N - N²`. -/
theorem stairs_step1 (n : ℕ) :
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      of fun i j => if i.1 ≤ j.1 then (w (j.1 - i.1) : ℤ) else 0
    (1 - N n - N n ^ 2) * B = 1 ∧ B * (1 - N n - N n ^ 2) = 1 := by
  intro B
  obtain ⟨-, -, l, r⟩ := paths.1 (Fin (n + 1)) (stepN n) (stairs_no_return n)
  have hB : (of fun i j => (Nat.card (AllPaths (stepN n) i j) : ℤ)) = B := by
    ext i j
    rw [of_apply, ways]
    simp only [B, of_apply]
    split_ifs <;> simp
  rw [hB, adj_eq, ← sub_sub] at l r
  exact ⟨l, r⟩

theorem w_zero : w 0 = 1 := by
  have : Unique (AllPaths step 0 0) :=
    { default := ⟨0, fun _ => 0, rfl, rfl, fun r => r.elim0⟩
      uniq := by
        rintro ⟨k, p⟩
        obtain rfl : k = 0 := by
          by_contra h
          exact (no_return id step_up k (by omega) 0).false p
        refine congrArg (Sigma.mk 0) (Subtype.ext (funext fun t => ?_))
        rw [Fin.fin_one_eq_zero t]
        exact p.2.1 }
  exact Nat.card_unique

/-- The ways to a level `j > 0`, sorted by the level `v` before the last step. -/
def lastStep (j : ℕ) (hj : 0 < j) :
    AllPaths step 0 j ≃ Σ v : {v // step v j}, AllPaths step 0 v.1 where
  toFun
    | ⟨0, p⟩ => absurd (p.2.1.symm.trans p.2.2.1) hj.ne
    | ⟨k + 1, p⟩ => ⟨(lastPoint step k 0 j p).1, k, (lastPoint step k 0 j p).2⟩
  invFun s := ⟨s.2.1 + 1, (lastPoint step s.2.1 0 j).symm ⟨s.1, s.2.2⟩⟩
  left_inv
    | ⟨0, p⟩ => absurd (p.2.1.symm.trans p.2.2.1) hj.ne
    | ⟨k + 1, p⟩ => congrArg (Sigma.mk (k + 1)) ((lastPoint step k 0 j).symm_apply_apply p)
  right_inv s := by
    obtain ⟨v, k, q⟩ := s
    have e := (lastPoint step k 0 j).apply_symm_apply ⟨v, q⟩
    exact congrArg
      (fun x : Σ v : {v // step v j}, Path step k 0 v.1 =>
        (⟨x.1, k, x.2⟩ : Σ v : {v // step v j}, AllPaths step 0 v.1)) e

/-- Step 2. To level `1` the last step comes only from level `0`. -/
theorem w_one : w 1 = 1 := by
  let : Unique {v // step v 1} :=
    { default := ⟨0, Or.inl rfl⟩
      uniq := fun v => Subtype.ext (by
        have h := v.2
        unfold step at h
        change v.1 = 0
        omega) }
  unfold w
  rw [Nat.card_congr (lastStep 1 one_pos), Nat.card_congr (Equiv.uniqueSigma _)]
  exact w_zero

/-- Step 2. The last step to level `k + 2` comes from level `k + 1` or from level `k`. -/
theorem w_rec (k : ℕ) : w (k + 2) = w (k + 1) + w k := by
  let e : Bool ≃ {v // step v (k + 2)} :=
    { toFun := fun b => cond b ⟨k + 1, Or.inl rfl⟩ ⟨k, Or.inr rfl⟩
      invFun := fun v => decide (v.1 = k + 1)
      left_inv := by rintro (_ | _) <;> simp
      right_inv := by
        rintro ⟨v, h⟩
        unfold step at h
        by_cases hv : v = k + 1
        · subst hv; simp
        · obtain rfl : v = k := by omega
          simp }
  change Nat.card (AllPaths step 0 (k + 2)) = _
  rw [Nat.card_congr (lastStep (k + 2) (by omega)),
    ← Nat.card_congr (Equiv.sigmaCongrLeft (β := fun v => AllPaths step 0 v.1) e),
    Nat.card_sigma, Fintype.sum_bool]
  rfl

open PowerSeries in
/-- Step 3. The series `W = ∑ w_k x^k` is the inverse of `1 - x - x²`: compare coefficients. -/
theorem series : (1 - X - X ^ 2 : ℤ⟦X⟧) * PowerSeries.mk (fun k => (w k : ℤ)) = 1 := by
  ext k
  rw [sub_mul, sub_mul, one_mul, sq, mul_assoc, map_sub, map_sub]
  rcases k with _ | _ | k
  · simp [w_zero]
  · simp [coeff_succ_X_mul, w_zero, w_one, coeff_one]
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_mk,
      coeff_one, ite_eq_right (by omega), w_rec]
    push_cast
    ring

/-- Products of finite sums: the pairs with `a + b > n` contribute nothing. -/
theorem collect {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → ℕ → A)
    (hf : ∀ a b, n < a + b → f a b = 0) :
    ∑ k ∈ range (n + 1), ∑ x ∈ antidiagonal k, f x.1 x.2 =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), f a b := by
  simp only [Nat.sum_antidiagonal_eq_sum_range_succ f]
  rw [sum_range_diag_flip (n + 1) f]
  refine sum_congr rfl fun a _ => sum_subset (range_mono (by omega)) fun b _ hb => hf a b ?_
  rw [mem_range] at hb
  omega

open PowerSeries in
/-- Step 4. Putting `N` in place of `x`: the finite sum `∑ c_k N^k`, as a map of rings. -/
noncomputable def put (n : ℕ) : ℤ⟦X⟧ →+* Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ where
  toFun f := ∑ k ∈ range (n + 1), coeff k f • N n ^ k
  map_one' := by
    rw [sum_eq_single 0 (fun k _ hk => by rw [coeff_one, ite_eq_right hk, zero_smul]) (by simp)]
    simp
  map_zero' := by simp
  map_add' f g := by simp only [map_add, add_smul, sum_add_distrib]
  map_mul' f g := by
    simp only [coeff_mul, sum_smul, sum_mul_sum]
    rw [← collect n fun a b => coeff a f • N n ^ a * coeff b g • N n ^ b]
    · refine sum_congr rfl fun k _ => sum_congr rfl fun x hx => ?_
      rw [smul_mul_smul_comm, ← pow_add, mem_antidiagonal.mp hx]
    · intro a b h
      rw [smul_mul_smul_comm, ← pow_add, N_end n _ h, smul_zero]

open PowerSeries in
theorem put_X (n : ℕ) : put n X = N n := by
  change ∑ k ∈ range (n + 1), coeff k X • N n ^ k = N n
  simp only [coeff_X, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_range, pow_one]
  split_ifs with h
  · rfl
  · rw [← pow_one (N n), N_end n 1 (by omega)]

open PowerSeries in
/-- `x.ring.cancel.stairs.solution`. Here `w k` is the number of sequences of levels from `0` to `k`
with steps `1` and `2`; it is finite and begins `1, 1, 2, 3, 5, 8`.
(a) The matrix with `w (j - i)` at `(i, j)` for `j ≥ i` and `0` elsewhere is the inverse of
`1 - N - N²`. (b) `W = ∑ w_k x^k` is the inverse of `1 - x - x²`, and the recursion.
(c) `N^k = 0` for `k > n`, and `∑ c_k x^k ↦ ∑ c_k N^k` is a map of rings that sends `x` to `N`,
so `1 - x - x²` to `1 - N - N²` and `W` to its inverse, with the entries of (a). -/
theorem stairs (n : ℕ) :
    let W : ℤ⟦X⟧ := PowerSeries.mk fun k => (w k : ℤ)
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      of fun i j => if i.1 ≤ j.1 then (w (j.1 - i.1) : ℤ) else 0
    ((∀ k, Finite (AllPaths step 0 k)) ∧
      [w 0, w 1, w 2, w 3, w 4, w 5] = [1, 1, 2, 3, 5, 8]) ∧
    ((1 - N n - N n ^ 2) * B = 1 ∧ B * (1 - N n - N n ^ 2) = 1) ∧
    ((1 - X - X ^ 2) * W = 1 ∧ ∀ k, w (k + 2) = w (k + 1) + w k) ∧
    ((∀ k, n + 1 ≤ k → N n ^ k = 0) ∧
      ∃ φ : ℤ⟦X⟧ →+* Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
        (∀ f, φ f = ∑ k ∈ range (n + 1), coeff k f • N n ^ k) ∧ φ X = N n ∧
        φ (1 - X - X ^ 2) = 1 - N n - N n ^ 2 ∧
        (1 - N n - N n ^ 2) * φ W = 1 ∧ φ W * (1 - N n - N n ^ 2) = 1 ∧ φ W = B) := by
  intro W B
  have hφ : put n (1 - X - X ^ 2) = 1 - N n - N n ^ 2 := by
    rw [map_sub, map_sub, map_one, map_pow, put_X]
  refine ⟨⟨ways_finite, ?_⟩, stairs_step1 n, ⟨series, w_rec⟩, N_end n, put n, fun _ => rfl,
    put_X n, hφ, ?_, ?_, ?_⟩
  · simp [w_rec, w_zero, w_one]
  · rw [← hφ, ← map_mul, series, map_one]
  · rw [← hφ, ← map_mul, mul_comm, series, map_one]
  · ext i j
    change (∑ k ∈ range (n + 1), coeff k W • N n ^ k) i j = _
    simp only [Matrix.sum_apply, Matrix.smul_apply, N_pow, W, coeff_mk, B, of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [sum_eq_single (j.1 - i.1) (fun k _ hk => ite_eq_right (by omega))
        (fun hk => absurd (mem_range.mpr (by have := j.2; omega)) hk), ite_eq_left (by omega)]
    · exact sum_eq_zero fun k _ => ite_eq_right (by omega)

end Stairs

end Arche.Lessons.Next.N1Cancel.Paths
