import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Shared

/-! The path determinant by expansion at the first time step. A crossing
would require an equality at some time step. Such states have identical rows.
Giving every position at a single time a weight yields the marked determinant. -/

/- Adapted from #3175, commit 48db35bdc2, to keep the drill proofs independent
of the as-yet unattached counting and variance lemmas on that branch. -/
namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Transfer

open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Shared
open Arche.Lessons.Tilings.Lozenges Arche.Lessons.Tilings.Lozenges.Tri Finset
open scoped Classical

noncomputable section

open Matrix

variable {c N : ℕ}

theorem pascal (t : ℕ) (u v : ℤ) :
    ways (t+1) u v = ways t (u+1) v + ways t u v := by
  rcases lt_trichotomy u v with h | rfl | h
  · have e : (v-u).toNat = (v-(u+1)).toNat + 1 := by omega
    simp only [ways,ite_eq_left h.le,ite_eq_left (show u+1 ≤ v by omega),e,
      Nat.choose_succ_succ,Nat.cast_add]
  · simp [ways]
  · simp [ways, h.not_ge, show ¬ u + 1 ≤ v by omega]

theorem zeroth (u v : ℤ) : ways 0 u v = if u = v then 1 else 0 := by
  by_cases h : u = v
  · simp [ways,h]
  by_cases h' : u ≤ v
  · simp [ways,h,h',Nat.choose_eq_zero_of_lt (by omega : 0 < (v-u).toNat)]
  · simp [ways,h,h']

def rows (X : Line c) (k : ℤ → Fin c → ℝ) : Matrix (Fin c) (Fin c) ℝ :=
  of fun i j => k (X i) j

theorem distribute (X : Line c) (k : ℤ → Fin c → ℝ) :
    (rows X (fun u j => k (u+1) j + k u j)).det =
      ∑ d : Moves c, (rows (advance X d) k).det := by
  simp_rw [← Matrix.det_transpose (rows _ _), Matrix.det_apply']
  rw [Finset.sum_comm (s := (univ : Finset (Moves c)))]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  let f (i : Fin c) (b : Bool) := k (X i + rise b) (σ i)
  change _ = ∑ d : Moves c, ∏ i, f i (d i)
  rw [← Fintype.prod_sum f]
  simp [rows, f, rise]

theorem advance_mono {X : Line c} (hX : StrictMono X) (d : Moves c) :
    Monotone (advance X d) := by
  intro i j h
  rcases h.eq_or_lt with rfl | ht
  · exact le_rfl
  have := hX ht
  unfold advance rise
  split_ifs <;> omega

theorem collide {X : Line c} (h : Monotone X) (hne : ¬ StrictMono X)
    (k : ℤ → Fin c → ℝ) : (rows X k).det = 0 := by
  have e : ¬ Function.Injective X := fun hi => hne (h.strictMono_of_injective hi)
  unfold Function.Injective at e
  push Not at e
  obtain ⟨i,j,hij,ne⟩ := e
  apply det_zero_of_row_eq ne
  funext l
  simp [rows,hij]

theorem initial {X Y : Line c} (hX : StrictMono X) (hY : StrictMono Y) :
    (rows X (fun u j => ways 0 u (Y j))).det = if X = Y then 1 else 0 := by
  by_cases e : X = Y
  · subst Y
    have I : rows X (fun u j => ways 0 u (X j)) = 1 := by
      ext i j
      simp [rows,zeroth,hX.injective.eq_iff,Matrix.one_apply]
    rw [I,Matrix.det_one,ite_eq_left rfl]
  rw [ite_eq_right e,Matrix.det_apply']
  refine sum_eq_zero fun σ _ => ?_
  have h : ∃ i, X (σ i) ≠ Y i := by
    by_contra! h
    have hs : StrictMono σ := by
      intro i j hij
      rw [← hX.lt_iff_lt, h, h]
      exact hY hij
    exact e (funext fun i => by simpa [mono_id hs] using h i)
  obtain ⟨i,hi⟩ := h
  rw [prod_eq_zero (mem_univ i) (by simp [rows,zeroth,hi]),mul_zero]

theorem good_cons {X : Line c} (hX : StrictMono X) (Y : Line c) (d : Moves c)
    (r : Table c N) :
    Good X Y (Fin.cons d r : Table c (N+1)) ↔ Good (advance X d) Y r := by
  simp only [Good,walk_cons]
  refine and_congr_left' ?_
  constructor
  · intro h t ht
    simpa only [walk_cons] using h (t+1) (by omega)
  · rintro h (_ | t) ht
    · simpa only [walk_zero]
    · rw [walk_cons]
      exact h t (by omega)

def total (X Y : Line c) (N t : ℕ) (f : ℤ → ℝ) : ℝ :=
  ∑ r : Table c N, if Good X Y r then ∏ i, f (walk X r t i) else 0

theorem total_first {X : Line c} (hX : StrictMono X) (Y : Line c) (N t : ℕ)
    (f : ℤ → ℝ) :
    total X Y (N+1) (t+1) f = ∑ d : Moves c, total (advance X d) Y N t f := by
  unfold total
  rw [← (Fin.consEquiv (fun _ : Fin (N+1) => Moves c)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,good_cons hX,walk_cons]

theorem total_collision {X : Line c} (hX : ¬ StrictMono X) (Y : Line c)
    (N t : ℕ) (f : ℤ → ℝ) : total X Y N t f = 0 := by
  have bad (r : Table c N) : ¬ Good X Y r := by
    intro h
    apply hX
    simpa using h.1 0 (Nat.zero_le _)
  simp [total,bad]

theorem unmarked {X Y : Line c} (hX : Monotone X) (hY : StrictMono Y) (N : ℕ) :
    total X Y N N (fun _ => 1) = (rows X (fun u j => ways N u (Y j))).det := by
  induction N generalizing X with
  | zero =>
    by_cases h : StrictMono X
    · rw [initial h hY]
      simp [total,Good,h]
    · rw [total_collision h,collide hX h]
  | succ N ih =>
    by_cases h : StrictMono X
    · rw [total_first h]
      simp_rw [pascal]
      rw [distribute X (fun u j => ways N u (Y j))]
      exact sum_congr rfl fun d _ => ih (advance_mono h d)
    · rw [total_collision h,collide hX h]

theorem total_family (a b c t : ℕ) (f : ℤ → ℝ) :
    total (packed 0 c) (packed a c) (a+b) t f =
      ∑ r : Family a b c, ∏ i, f (walk (packed 0 c) r.val t i) := by
  unfold total
  rw [← sum_filter]
  exact sum_subtype _ (fun r => by simp) (fun r => ∏ i, f (walk (packed 0 c) r t i))

/-- The marker is zero away from the finite set of possible sites. -/
def restrictTo (S : Finset ℤ) (f : ℤ → ℝ) (x : ℤ) := if x ∈ S then f x else 0

def kernel (t u : ℕ) (Y : Line c) (S : Finset ℤ) (f : ℤ → ℝ)
    (x : ℤ) (j : Fin c) : ℝ :=
  ∑ y ∈ S, ways t x y * f y * ways u y (Y j)

theorem at_start (N : ℕ) (Y : Line c) (S : Finset ℤ) (f : ℤ → ℝ)
    (x : ℤ) (j : Fin c) :
    kernel 0 N Y S f x j = restrictTo S f x * ways N x (Y j) := by
  simp only [kernel,zeroth,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,restrictTo]

theorem kernel_step (t u : ℕ) (Y : Line c) (S : Finset ℤ) (f : ℤ → ℝ)
    (x : ℤ) (j : Fin c) :
    kernel (t+1) u Y S f x j = kernel t u Y S f (x+1) j + kernel t u Y S f x j := by
  simp only [kernel,pascal,add_mul,sum_add_distrib]

theorem start_weight (X Y : Line c) (N : ℕ) (f : ℤ → ℝ) :
    total X Y N 0 f = (∏ i, f (X i)) * total X Y N N (fun _ => 1) := by
  unfold total
  rw [mul_sum]
  exact sum_congr rfl fun r _ => by simp [mul_ite]

theorem marked {X Y : Line c} (hX : Monotone X) (hY : StrictMono Y)
    (S : Finset ℤ) (f : ℤ → ℝ) (N t : ℕ) (ht : t ≤ N) :
    total X Y N t (restrictTo S f) = (rows X (kernel t (N-t) Y S f)).det := by
  induction t generalizing X N with
  | zero =>
    rw [start_weight,unmarked hX hY, Nat.sub_zero]
    refine Eq.trans (det_mul_column (fun i => restrictTo S f (X i))
      (rows X (fun u j => ways N u (Y j)))).symm ?_
    congr 1
    ext i j
    simp [rows,at_start]
  | succ t ih =>
    cases N with
    | zero => omega
    | succ N =>
      by_cases h : StrictMono X
      · rw [total_first h, Nat.succ_sub_succ_eq_sub]
        have e : kernel (t+1) (N-t) Y S f =
            fun u j => kernel t (N-t) Y S f (u+1) j + kernel t (N-t) Y S f u j :=
          funext fun _ => funext fun _ => kernel_step _ _ _ _ _ _ _
        rw [e,distribute]
        exact sum_congr rfl fun d _ => ih (advance_mono h d) N (by omega)
      · rw [total_collision h,collide hX h]

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Transfer
