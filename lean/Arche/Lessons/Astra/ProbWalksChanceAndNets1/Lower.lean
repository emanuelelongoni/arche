import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Gate

namespace Arche.Lessons.Astra.ProbWalksChanceAndNets1.Lower
noncomputable section

open Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
open Arche.Lessons.Next.N12Walks.GraphWalk
open MeasureTheory ProbabilityTheory Filter Topology
open Finset (sum_mul mul_sum sum_le_sum sum_nonneg sum_div sum_range_succ range)
open scoped Classical ENNReal
open Arche.Lessons.Astra.ProbWalksChanceAndNets1.Gate
open Arche.Lessons.FiniteChance

/-- The fair walk killed on leaving (-h,h). We measure vertical displacement
from the starting point, so this is precisely the strip in Step 5, on
either side of the avenue. -/
def inside (h : ℕ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0,f,x => if x.natAbs < h then f x else 0
  | m+1,f,x => if x.natAbs < h then
      (inside h m f (x+1) + inside h m f (x-1))/2 else 0

lemma outside (h m : ℕ) (f : ℤ → ℝ) (x : ℤ) (hx : h ≤ x.natAbs) :
    inside h m f x = 0 := by
  cases m <;> simp only [inside,ite_eq_right hx.not_gt]

lemma nonneg (h m : ℕ) (f : ℤ → ℝ) (hf : ∀ t, 0 ≤ f t) (x : ℤ) :
    0 ≤ inside h m f x := by
  induction m generalizing x with
  | zero => rw [inside]; split; exact hf _; exact le_rfl
  | succ m ih => rw [inside]; split; exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num); exact le_rfl

lemma restrict (h m : ℕ) {f : ℤ → ℝ} (hf : ∀ t, 0 ≤ f t) (x : ℤ) :
    inside h m f x ≤ S.P m f x := by
  induction m generalizing x with
  | zero => rw [inside,Rule.zero]; split; exact le_rfl; exact hf x
  | succ m ih =>
    rw [inside]
    split
    · rw [fair]
      exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)
    · exact S.nn _ hf _

/-- Finite Doob bound with a terminal payoff bounded above by B.
The additional budget B (x²+m)/h² averages exactly across a fair step,
and on first exit pays for any remaining payoff. Taking f = 1 gives
the exit estimate m/h² from the origin. -/
lemma doob (h m : ℕ) (hh : 0 < h) {B : ℝ} (hb : 0 ≤ B)
    {f : ℤ → ℝ} (hf : ∀ t, f t ≤ B) (x : ℤ) :
    S.P m f x ≤ inside h m f x + B*((x:ℝ)^2 + m)/h^2 := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have out (n : ℕ) (z : ℤ) (hz : h ≤ z.natAbs) :
      S.P n f z ≤ inside h n f z + B*((z:ℝ)^2 + n)/h^2 := by
    rw [outside _ _ _ _ hz,zero_add]
    apply (S.bound n hf z).trans
    rw [le_div_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hb
    have hu : (h:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast (show (h:ℤ) ≤ |z| by rw [← Int.natCast_natAbs]; omega)
    have hu' := pow_le_pow_left₀ hp.le hu 2
    rw [sq_abs] at hu'
    exact hu'.trans (le_add_of_nonneg_right (by positivity))
  induction m generalizing x with
  | zero =>
    by_cases hx : x.natAbs < h
    · rw [Rule.zero,inside,ite_eq_left hx]
      exact le_add_of_nonneg_right (by positivity)
    · exact out _ _ (by omega)
  | succ m ih =>
    by_cases hx : x.natAbs < h
    · rw [fair,inside,ite_eq_left hx]
      have h1 := ih (x+1)
      have h2 := ih (x-1)
      push_cast at h1 h2 ⊢
      exact (div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
    · exact out _ _ (by omega)

lemma switch (h m k : ℕ) (f : ℤ → ℤ → ℝ) (x y : ℤ) :
    inside h m (fun u => S.P k (f u) y) x =
      S.P k (fun v => inside h m (fun u => f u v) x) y := by
  induction m generalizing x with
  | zero =>
    by_cases hx : x.natAbs < h <;> simp only [inside,hx,ite_false,ite_true,S.cn]
  | succ m ih =>
    by_cases hx : x.natAbs < h
    · simp only [inside,hx,ite_true,ih]
      rw [S.div k 2 (fun v => inside h m (fun u => f u v) (x+1) +
        inside h m (fun u => f u v) (x-1)),
        S.add k (fun v => inside h m (fun u => f u v) (x+1))
          (fun v => inside h m (fun u => f u v) (x-1))]
    · simp only [inside,hx,ite_false,S.cn]

def together (h m : ℕ) := inside h m (fun y => inside h m (fun x => δ x y) 0) 0

lemma chance (m : ℕ) (hm : 1 ≤ m) :
    1/(2*Real.sqrt m) ≤ S.P m (fun u => S.P m (δ u) 0) 0 := by
  rw [difference, sub_zero,← two_mul, ← Polya.U, Polya.evenLine]
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have e : Polya.a m = Arche.Lessons.Next.N12Walks.Shared.a m := by
    rw [Polya.a, Nat.centralBinom, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    rfl
  rw [e]
  have h := Arche.Lessons.Next.N12Walks.AtHome.up.monotone hm
  have a1 : Arche.Lessons.Next.N12Walks.Shared.a 1 = 1/2 := by
    norm_num [Arche.Lessons.Next.N12Walks.Shared.a, Nat.choose]
  rw [a1] at h
  have h' := Arche.Lessons.Next.N12Walks.AtHome.a_pos m
  rw [div_le_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ zero_le_one (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hp.le]
  norm_num at h
  linarith

lemma strip (h m : ℕ) (hh : 0 < h) (hm : 1 ≤ m) (q : 8*m ≤ h^2) :
    1/(4*Real.sqrt m) ≤ together h m := by
  have mh : (0:ℝ) < m := by exact_mod_cast hm
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  let B := 1 / Real.sqrt m
  have le : cap m ≤ B := one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith))
  have bp : 0 ≤ B := (cap_pos m).le.trans le
  have a := doob h m hh bp (f := fun u => S.P m (δ u) 0) (fun u => (atom m 0 u).trans le) 0
  have b := doob h m hh bp (f := fun y => inside h m (fun x => δ x y) 0) (fun y => by
    have e : (fun x => δ x y) = δ y := by ext x; simp [δ,eq_comm]
    rw [e]
    exact (restrict h m (δ_nn y) _).trans ((atom m 0 y).trans le)) 0
  rw [switch h m m δ] at a
  have loss : B * m / h^2 ≤ B/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact_mod_cast q) bp
  simp only [Int.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at a b
  unfold together
  unfold B at a b loss
  have hc := chance m hm
  rw [show 1/(2*Real.sqrt m) = (1/Real.sqrt m)/2 by ring] at hc
  rw [show 1/(4*Real.sqrt m) = (1/Real.sqrt m)/4 by ring]
  linarith

def move (v : V) (x : ℤ) : V := (v.1,v.2+x)

/-- Until exit, an ordinary sign walk starting at displacement zero gives
the vertical motion, including when the start is below the avenue. -/
lemma follow (v : V) (m : ℕ) {c : ℝ} (f : ℤ → ℝ) (g : V → ℝ)
    (hg : ∀ a, 0 ≤ g a) (le : ∀ u : ℤ, u.natAbs < ht v → c*f u ≤ g (move v u)) (x : ℤ) :
    c * inside (ht v) m f x ≤ C.P m g (move v x) := by
  induction m generalizing x with
  | zero =>
    rw [inside]
    split
    · exact le x ‹_›
    · rw [mul_zero]; exact hg _
  | succ m ih =>
    rw [inside]
    split
    · rename_i hx
      have ne : v.2+x ≠ 0 := by unfold ht at hx; omega
      unfold move at *
      rw [Cstep,ite_eq_right ne, mul_div_assoc', mul_add,
        add_assoc, show v.2+x-1 = v.2+(x-1) by omega]
      exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)
    · rw [mul_zero]; exact C.nn _ hg _

lemma collision (v : V) (m : ℕ) :
    1/(2*(ht v:ℝ)) * together (ht v) m ≤ D.P m reward (v,v) := by
  rw [product]
  have e : move v 0 = v := by simp [move]
  refine (follow v m (c := 1/(2*(ht v:ℝ))) (fun y => inside (ht v) m (fun x => δ x y) 0)
    (fun u => C.P m (fun w => reward (u,w)) v)
    (fun _ => C.nn m (fun _ => reward_nn _) _) ?_ 0).trans_eq (by rw [e])
  intro y hy
  refine (follow v m (c := 1/(2*(ht v:ℝ))) (fun x => δ x y) (fun w => reward (move v y,w))
    (fun _ => reward_nn _) ?_ 0).trans_eq (by rw [e])
  intro x hx
  by_cases eq : y = x
  · subst y
    have hc : 0 < ht (move v x) ∧ ht (move v x) < 2*ht v := by
      simp only [move,ht] at *
      omega
    simp only [δ, reward, ite_true,mul_one,weight,ite_eq_right hc.1.ne']
    have p : (0:ℝ) < ht (move v x) := by exact_mod_cast hc.1
    exact one_div_le_one_div_of_le p (by exact_mod_cast hc.2.le)
  · rw [δ,ite_eq_right eq,mul_zero]
    exact reward_nn _

lemma per_time (v : V) (m : ℕ) (hm : 1 ≤ m) (q : 8*m ≤ (ht v)^2) :
    1/(8*(ht v:ℝ)*Real.sqrt m) ≤ D.P m reward (v,v) := by
  have hh : 0 < ht v := Nat.pos_of_ne_zero (by intro h; rw [h] at q; norm_num at q; omega)
  apply le_trans _ (collision v m)
  rw [show 1/(8*(ht v:ℝ)*Real.sqrt m) = 1/(2*(ht v:ℝ)) * (1/(4*Real.sqrt m)) by ring]
  exact mul_le_mul_of_nonneg_left (strip _ _ hh hm q) (by positivity)

lemma crowd (v : V) (hp : 0 < ht v) (M : ℕ) (hM : 8*M ≤ ht v^2) :
    Real.sqrt M / (8*(ht v:ℝ)) ≤ ∑ j ∈ range M, D.P (j+1) reward (v,v) := by
  rcases Nat.eq_zero_or_pos M with rfl|m
  · simp
  have p : (0:ℝ) < M := by exact_mod_cast m
  have h : (0:ℝ) < ht v := by exact_mod_cast hp
  calc
    _ = ∑ _j ∈ range M, 1/(8*(ht v:ℝ)*Real.sqrt M) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      field_simp
      nlinarith [Real.sq_sqrt p.le]
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      have hj' : j+1 ≤ M := Finset.mem_range.mp hj
      apply le_trans _ (per_time v (j+1) (by omega) (by omega))
      gcongr

/-- Step 5. Even the finite sum through floor(h²/8) has the claimed
uniform lower bound. Keeping the time-zero term covers M = 0 too. -/
theorem promise (v : V) : 1/23 ≤ total (ht v^2 / 8 + 1) (v,v) := by
  let M := ht v^2 / 8
  change _ ≤ ∑ j ∈ range (M+1), D.P j reward (v,v)
  rw [Finset.sum_range_succ',Rule.zero,reward,ite_eq_left rfl]
  by_cases hv : ht v = 0
  · have hM : M = 0 := by simp [M,hv]
    norm_num [hM,weight,hv]
  have hp : (0:ℝ) < ht v := by exact_mod_cast Nat.pos_of_ne_zero hv
  have q : 8*M ≤ ht v^2 := by unfold M; omega
  have q' : (ht v:ℝ)^2 ≤ 8*(M+1:ℝ) := by
    exact_mod_cast (show ht v^2 ≤ 8*(M+1) by unfold M; omega)
  have he : 8*(ht v:ℝ) ≤ 23*(1+Real.sqrt M) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg M),Real.sqrt_nonneg (M:ℝ)]
  rw [weight,ite_eq_right hv]
  apply le_trans _ (add_le_add_left (crowd v (Nat.pos_of_ne_zero hv) M q) (1/(ht v:ℝ)))
  field_simp
  linarith

end
end Arche.Lessons.Astra.ProbWalksChanceAndNets1.Lower
