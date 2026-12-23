import Mathlib
noncomputable section
namespace Arche.Lessons.FiniteChance.Ruin
open Finset Filter Topology

structure Game where
  N : ℕ
  p : ℝ
  hn : 0 < N
  hp : 0 < p
  lt : p < 1

namespace Game
variable (G : Game)
def q := 1-G.p
def r := G.q/G.p
lemma hq : 0 < G.q := sub_pos.mpr G.lt
lemma hr : 0 < G.r := div_pos G.hq G.hp
lemma pq : G.p+G.q = 1 := by unfold q; ring

-- The finite stopped distribution acts on terminal payoff functions.
def E (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, x => f x
  | t+1, x => if 0 < x ∧ x < G.N then
      G.p * E f t (x+1) + G.q * E f t (x-1) else f x

def alive (x : ℕ) : ℝ := if 0 < x ∧ x < G.N then 1 else 0
def win (x : ℕ) : ℝ := if x = G.N then 1 else 0
def tail (x t : ℕ) := G.E G.alive t x
def hit (x t : ℕ) := G.E G.win t x
def m (x : ℕ) := ∑' t, G.tail x t
def h (x : ℕ) := ⨆ t, G.hit x t

lemma edge (f : ℕ → ℝ) (t x : ℕ) (hx : ¬(0 < x ∧ x < G.N)) :
    G.E f t x = f x := by cases t <;> simp [E,hx]

lemma compare (f g : ℕ → ℝ) (a b : ℝ) (e : ∀ x ≤ G.N, f x ≤ a*g x+b)
    (t x : ℕ) (hx : x ≤ G.N) : G.E f t x ≤ a*G.E g t x+b := by
  induction t generalizing x with
  | zero => exact e x hx
  | succ t ih =>
    rw [E,E]
    split
    · have u := mul_le_mul_of_nonneg_left (ih (x+1) (by omega)) G.hp.le
      have v := mul_le_mul_of_nonneg_left (ih (x-1) (by omega)) G.hq.le
      linarith [congrArg (fun z => z*b) G.pq]
    · exact e x hx

lemma unit (f : ℕ → ℝ) (e : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (t x : ℕ) :
    G.E f t x ∈ Set.Icc (0:ℝ) 1 := by
  induction t generalizing x with
  | zero => exact e x
  | succ t ih =>
    rw [E]
    split
    · exact ⟨add_nonneg (mul_nonneg G.hp.le (ih _).1) (mul_nonneg G.hq.le (ih _).1),
        (add_le_add (mul_le_of_le_one_right G.hp.le (ih _).2)
          (mul_le_of_le_one_right G.hq.le (ih _).2)).trans_eq G.pq⟩
    · exact e x

lemma bounds (x t) : G.tail x t ∈ Set.Icc (0:ℝ) 1 :=
  G.unit G.alive (by intro; unfold alive; split <;> simp) t x

-- k consecutive wins suffice when the target is at most k steps away.
lemma wins (t k x : ℕ) (hx : G.N ≤ x+k) :
    G.tail x (t+k) ≤ 1-G.p^k := by
  induction k generalizing x with
  | zero =>
    have out : ¬(0 < x ∧ x < G.N) := by omega
    simp [tail,G.edge _ _ _ out,alive,out]
  | succ k ih =>
    rw [tail,Nat.add_succ,E]
    split
    · have u := mul_le_mul_of_nonneg_left (ih (x+1) (by omega)) G.hp.le
      have v := mul_le_mul_of_nonneg_left (G.bounds (x-1) (t+k)).2 G.hq.le
      unfold tail at u v
      rw [pow_succ]
      linarith [G.pq]
    · rename_i h
      rw [alive,ite_eq_right h]
      exact sub_nonneg.mpr (pow_le_one₀ G.hp.le G.lt.le)

lemma semigroup (f : ℕ → ℝ) (t k x : ℕ) :
    G.E f (t+k) x = G.E (G.E f t) k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,E]
    conv_rhs => rw [E]
    split
    · rw [ih,ih]
    · exact (G.edge _ _ _ (by assumption)).symm

lemma block (x t : ℕ) (hx : x ≤ G.N) :
    G.tail x (t+G.N) ≤ (1-G.p^G.N)*G.tail x t := by
  unfold tail
  rw [Nat.add_comm,G.semigroup]
  suffices ∀ y ≤ G.N, G.E G.alive G.N y ≤ (1-G.p^G.N)*G.alive y+0 by
    simpa using G.compare _ _ _ _ this t x hx
  intro y _
  by_cases hy : 0 < y ∧ y < G.N
  · have u := G.wins 0 G.N y (by omega)
    rw [zero_add,tail] at u
    simpa [alive,hy] using u
  · simp [G.edge _ _ _ hy,alive,hy]

lemma decay (x : ℕ) (hx : x ≤ G.N) :
    Summable (G.tail x) ∧ Tendsto (fun t : ℕ => (t:ℝ)^2*G.tail x t) atTop (𝓝 0) := by
  have hp := G.hp
  have lo : 0 < 1-G.p^G.N := sub_pos.mpr (pow_lt_one₀ hp.le G.lt G.hn.ne')
  have hi : 1-G.p^G.N < 1 := sub_lt_self _ (by positivity)
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    (show ContinuousOn (fun y : ℝ => y^G.N) (Set.Icc 0 1) by fun_prop)
    (show 1-G.p^G.N ∈ Set.Icc ((0:ℝ)^G.N) (1^G.N) by
      rw [zero_pow G.hn.ne',one_pow]; exact ⟨lo.le,hi.le⟩)
  change z^G.N = 1-G.p^G.N at eq
  have lt : z < 1 := lt_of_le_of_ne hz.2 (by intro e; rw [e,one_pow] at eq; linarith)
  have bd (t : ℕ) : G.tail x t ≤ (1-G.p^G.N)⁻¹*z^t := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases h : t < G.N
      · refine (G.bounds x t).2.trans ?_
        rw [inv_mul_eq_div,le_div_iff₀ lo,one_mul,← eq]
        exact pow_le_pow_of_le_one hz.1 lt.le h.le
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
        rw [add_comm]
        refine (G.block x k hx).trans ?_
        refine (mul_le_mul_of_nonneg_left (ih k (by have := G.hn; omega)) lo.le).trans ?_
        rw [pow_add,eq]; exact le_of_eq (by ring)
  refine ⟨Summable.of_nonneg_of_le (fun t => (G.bounds x t).1) bd
    ((hasSum_geometric_of_lt_one hz.1 lt).summable.mul_left _),?_⟩
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hz.1 lt).const_mul (1-G.p^G.N)⁻¹
  rw [mul_zero] at lim
  apply squeeze_zero (fun t => mul_nonneg (sq_nonneg _) (G.bounds x t).1)
     (g := fun t : ℕ => (1-G.p^G.N)⁻¹*((t:ℝ)^2*z^t)) _ lim
  intro t
  exact (mul_le_mul_of_nonneg_left (bd t) (sq_nonneg (t:ℝ))).trans_eq (by ring)


lemma hitLimit (x : ℕ) : Tendsto (G.hit x) atTop (𝓝 (G.h x)) := by
  have B (y t) := G.unit G.win (by intro; unfold win; split <;> simp) t y
  apply tendsto_atTop_ciSup _ ⟨1,by rintro _ ⟨t,rfl⟩; exact (B x t).2⟩
  apply monotone_nat_of_le_succ
  intro t
  unfold hit
  induction t generalizing x with
  | zero =>
    rw [E,E]
    split
    · rw [win,ite_eq_right (show x ≠ G.N by omega)]
      exact add_nonneg (mul_nonneg G.hp.le (B _ _).1) (mul_nonneg G.hq.le (B _ _).1)
    · exact le_rfl
  | succ t ih =>
    rw [E]
    conv_rhs => rw [E]
    split
    · exact add_le_add (mul_le_mul_of_nonneg_left (ih _) G.hp.le)
        (mul_le_mul_of_nonneg_left (ih _) G.hq.le)
    · exact le_rfl

lemma vanished (x) (hx : x ≤ G.N) : Tendsto (G.tail x) atTop (𝓝 0) :=
  (G.decay x hx).1.tendsto_atTop_zero

def drift (f : ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ x, 0 < x → x < G.N → G.p*f (x+1)+G.q*f (x-1) = f x+d

-- Bounded stopping by summing the expected gains on the still active paths.
lemma stopped (f : ℕ → ℝ) (d : ℝ) (hd : G.drift f d) (x t : ℕ) :
    G.E f t x = f x + d * ∑ k ∈ range t, G.tail x k := by
  have gain (k y : ℕ) : G.E f (k+1) y - G.E f k y = d*G.tail y k := by
    induction k generalizing y with
    | zero =>
      simp only [tail,E,alive]
      split
      · rw [hd y (by omega) (by omega)]; ring
      · ring
    | succ k ih =>
      by_cases h : 0 < y ∧ y < G.N
      · have u := ih (y+1)
        have v := ih (y-1)
        unfold tail at *
        conv_lhs => lhs; rw [E,ite_eq_left h]
        conv_lhs => rhs; rw [E,ite_eq_left h]
        conv_rhs => rhs; rw [E,ite_eq_left h]
        linarith [congrArg (G.p * ·) u,congrArg (G.q * ·) v]
      · simp [tail,G.edge _ _ _ h,alive,h]
  rw [mul_sum]
  simp_rw [← gain,sum_range_sub (fun k => G.E f k x)]
  rw [E]; ring

lemma payoff (f : ℕ → ℝ) (d : ℝ) (hd : G.drift f d) (x) (hx : x ≤ G.N) :
    f x + d*G.m x = f 0 + (f G.N-f 0)*G.h x := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i : Fin (G.N+1) => |f i - f 0|)).bddAbove
  have bound (t y : ℕ) (hy : y ≤ G.N) :
      |G.E f t y - (f 0 + (f G.N-f 0)*G.hit y t)| ≤ C * G.tail y t := by
    induction t generalizing y with
    | zero =>
      simp only [hit,tail,E,win,alive]
      by_cases a : y = G.N
      · simp [a]
      by_cases b : y = 0
      · simp [b, Ne.symm G.hn.ne']
      simpa [a,show 0 < y by omega,show y < G.N by omega] using
        (show |f y-f 0| ≤ C from hC ⟨⟨y,by omega⟩,rfl⟩)
    | succ t ih =>
      by_cases h : 0 < y ∧ y < G.N
      · have u := abs_le.mp (ih (y+1) (by omega))
        have v := abs_le.mp (ih (y-1) (by omega))
        unfold hit tail at *
        simp only [E,ite_eq_left h]
        apply abs_le.mpr
        constructor
        · linarith [mul_le_mul_of_nonneg_left u.1 G.hp.le,mul_le_mul_of_nonneg_left v.1 G.hq.le,
            congrArg (· * f 0) G.pq]
        · linarith [mul_le_mul_of_nonneg_left u.2 G.hp.le,mul_le_mul_of_nonneg_left v.2 G.hq.le,
            congrArg (· * f 0) G.pq]
      · rcases (show y = 0 ∨ y = G.N by omega) with rfl|rfl <;>
          simp [hit,tail,G.edge _ _ _ h,win,alive,Ne.symm G.hn.ne']
  have L := ((G.decay x hx).1.hasSum.tendsto_sum_nat.const_mul d).const_add (f x)
  have R := ((G.hitLimit x).const_mul (f G.N-f 0)).const_add (f 0)
  have Z := (G.vanished x hx).const_mul C
  rw [mul_zero] at Z
  have U := L.sub R
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique U
  apply squeeze_zero_norm _ Z
  intro t
  rw [Real.norm_eq_abs,← G.stopped f d hd]
  exact bound t x hx


lemma ratio : G.p*G.r = G.q := mul_div_cancel₀ _ G.hp.ne'

lemma biased (hp : G.p ≠ 1/2) : G.p-G.q ≠ 0 ∧ G.r ≠ 1 ∧ 1-G.r^G.N ≠ 0 := by
  have b : G.p-G.q ≠ 0 := by intro h; apply hp; linarith [G.pq]
  have e : G.r ≠ 1 := by intro h; have u := G.ratio; rw [h] at u; apply b; linarith
  refine ⟨b,e,fun h => e ?_⟩
  apply (pow_left_inj₀ G.hr.le zero_le_one G.hn.ne').mp
  rw [one_pow]; linarith

def Result (x : ℕ) : Prop :=
  Tendsto (G.tail x) atTop (𝓝 0) ∧ HasSum (G.tail x) (G.m x) ∧
  Tendsto (G.hit x) atTop (𝓝 (G.h x)) ∧
  (G.p = 1/2 → G.h x = x/(G.N:ℝ) ∧ G.m x = x*(G.N-(x:ℝ))) ∧
  (G.p ≠ 1/2 → G.h x = (1-G.r^x)/(1-G.r^G.N) ∧ G.m x = (G.N*G.h x-x)/(G.p-G.q))

/-- prob.finite.ruin.proof-by-a-fair-game. Stop the three compensated payoffs. -/
theorem fairGame (x : ℕ) (hx : x ≤ G.N) : G.Result x := by
  refine ⟨G.vanished x hx,(G.decay x hx).1.hasSum,G.hitLimit x,?_⟩
  have power : G.drift (fun i => G.r^i) 0 := by
    intro i hi _
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    simp only [Nat.succ_sub_one,Nat.succ_eq_add_one,pow_succ]
    linarith [congrArg (· * (G.r^k*G.r)) G.ratio,
      congrArg (· * G.r^k) G.ratio,congrArg (· * (G.r^k*G.r)) G.pq]
  have linear : G.drift (fun i => i) (G.p-G.q) := by
    intro i hi _
    simp only [Nat.cast_sub (show 1 ≤ i from hi)]
    push_cast
    linarith [congrArg (· * (i:ℝ)) G.pq]
  have square (hp : G.p = 1/2) : G.drift (fun i => ((i:ℝ)-x)^2) 1 := by
    intro i hi _
    simp only [Nat.cast_sub (show 1 ≤ i from hi),hp,show G.q = 1/2 by linarith [G.pq]]
    push_cast
    ring
  have L := G.payoff _ _ linear x hx
  simp only [Nat.cast_zero,sub_zero,zero_add] at L
  have N : (G.N:ℝ) ≠ 0 := by exact_mod_cast G.hn.ne'
  constructor
  · intro hp
    have H : G.h x = x/(G.N:ℝ) := by
      rw [show G.p-G.q = 0 by linarith [G.pq],zero_mul,add_zero] at L
      exact (eq_div_iff N).mpr (by linarith)
    refine ⟨H,?_⟩
    have Q := G.payoff _ _ (square hp) x hx
    rw [H] at Q
    push_cast at Q
    field_simp at Q
    apply mul_left_cancel₀ N
    linarith
  · intro hp
    have b := G.biased hp
    have R := G.payoff _ _ power x hx
    rw [pow_zero,zero_mul,add_zero] at R
    exact ⟨(eq_div_iff b.2.2).mpr (by linarith),(eq_div_iff b.1).mpr (by linarith)⟩


lemma equations : G.drift G.h 0 ∧ G.drift G.m (-1) := by
  constructor
  · intro x hx hN
    have e := (G.hitLimit x).comp (tendsto_add_atTop_nat 1)
    have l := ((G.hitLimit (x+1)).const_mul G.p).add ((G.hitLimit (x-1)).const_mul G.q)
    rw [add_zero]
    apply tendsto_nhds_unique l
    simpa [Function.comp_def,hit,E,hx,hN] using e
  · intro x hx hN
    have s := (hasSum_nat_add_iff' (f := G.tail x) 1).mpr (G.decay x hN.le).1.hasSum
    have l := (((G.decay (x+1) (by omega)).1.hasSum).mul_left G.p).add
      (((G.decay (x-1) (by omega)).1.hasSum).mul_left G.q)
    rw [← sub_eq_add_neg]
    apply l.unique
    simpa [tail,E,hx,hN,alive,m] using s

lemma boundary : G.h 0 = 0 ∧ G.h G.N = 1 ∧ G.m 0 = 0 ∧ G.m G.N = 0 := by
  have a : ¬(0 < (0:ℕ) ∧ 0 < G.N) := by simp
  have b : ¬(0 < G.N ∧ G.N < G.N) := by simp
  simp [h,m,tail,hit,G.edge _ _ _ a,G.edge _ _ _ b,win,alive,Ne.symm G.hn.ne']

lemma series (f : ℕ → ℝ) (hf : G.drift f 0) (z : f 0 = 0) (x) (hx : x ≤ G.N) :
    f x = (∑ i ∈ range x, G.r^i)*f 1 := by
  have diff (k : ℕ) (hk : k < G.N) : f (k+1)-f k = G.r^k*f 1 := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      have e := hf (k+1) (by omega) hk
      rw [Nat.add_sub_cancel] at e
      rw [pow_succ',mul_assoc,← ih (by omega)]
      apply mul_left_cancel₀ G.hp.ne'
      rw [← mul_assoc G.p G.r,G.ratio]
      linarith [congrArg (· * f (k+1)) G.pq]
  rw [sum_mul,← sub_zero (f x),← z,← sum_range_sub f x]
  exact sum_congr rfl fun i hi => diff i (lt_of_lt_of_le (mem_range.mp hi) hx)

lemma uniqueMean (f : ℕ → ℝ) (hf : G.drift f (-1)) (z : f 0 = 0) (b : f G.N = 0)
    (x) (hx : x ≤ G.N) : G.m x = f x := by
  let g y := G.m y - f y
  have D : G.drift g 0 := by
    intro y hy hn
    unfold g
    linarith [G.equations.2 y hy hn,hf y hy hn]
  have Z : g 0 = 0 := by simp [g,z,G.boundary.2.2.1]
  have B : g G.N = 0 := by simp [g,b,G.boundary.2.2.2]
  have p : 0 < ∑ i ∈ range G.N, G.r^i :=
    sum_pos (fun _ _ => pow_pos G.hr _) (nonempty_range_iff.mpr G.hn.ne')
  rw [G.series g D Z _ le_rfl] at B
  apply sub_eq_zero.mp
  change g x = 0
  rw [G.series g D Z x hx,(mul_eq_zero.mp B).resolve_left p.ne',mul_zero]

/-- prob.finite.ruin.proof-by-linear-equations. First differences and uniqueness. -/
theorem byEquations (x : ℕ) (hx : x ≤ G.N) : G.Result x := by
  refine ⟨G.vanished x hx,(G.decay x hx).1.hasSum,G.hitLimit x,?_⟩
  have B := G.boundary
  have H := G.equations.1
  have a := G.series G.h H B.1 x hx
  have b := G.series G.h H B.1 G.N le_rfl
  rw [B.2.1] at b
  constructor
  · intro hp
    have e : G.r = 1 := by unfold r q; rw [hp]; norm_num
    simp [e] at a b
    constructor
    · rw [a,eq_div_iff (by exact_mod_cast G.hn.ne' : (G.N:ℝ) ≠ 0)]
      linarith [congrArg (· * (x:ℝ)) b]
    · refine G.uniqueMean (fun y => y*(G.N-(y:ℝ))) ?_ (by simp) (by simp) x hx
      intro i hi _
      simp only [Nat.cast_sub (show 1 ≤ i from hi),Nat.cast_add,Nat.cast_one,hp,
        show G.q = 1/2 by linarith [G.pq]]
      ring
  · intro hp
    have d := G.biased hp
    constructor
    · have eq (y : ℕ) (hy : y ≤ G.N) :
          G.h y*(G.r-1) = (G.r^y-1)*G.h 1 := by
        rw [G.series G.h H B.1 y hy,mul_right_comm,geom_sum_mul]
      have N := eq G.N le_rfl
      rw [B.2.1,one_mul] at N
      rw [eq_div_iff d.2.2]
      apply mul_right_cancel₀ (sub_ne_zero.mpr d.2.1)
      linarith only [congrArg (· * (1-G.r^G.N)) (eq x hx),congrArg (· * (1-G.r^x)) N]
    · refine G.uniqueMean (fun y => (G.N*G.h y-y)/(G.p-G.q)) ?_
        (by simp [B.1]) (by simp [B.2.1]) x hx
      intro i hi hN
      simp only [Nat.cast_sub (show 1 ≤ i from hi),Nat.cast_add,Nat.cast_one]
      have ne := d.1
      field_simp
      linarith [congrArg (· * (G.N:ℝ)) (H i hi hN),congrArg (· * (i:ℝ)) G.pq]
