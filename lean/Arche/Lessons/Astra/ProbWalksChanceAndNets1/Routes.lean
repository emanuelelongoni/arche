import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared

namespace Arche.Lessons.Astra.ProbWalksChanceAndNets1.Routes
noncomputable section

open Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
open Arche.Lessons.Next.N12Walks.GraphWalk
open MeasureTheory ProbabilityTheory Filter Topology
open Finset (sum_mul mul_sum sum_le_sum sum_nonneg sum_div sum_range_succ range)
open scoped Classical ENNReal

def colour (v : V) := (v.1+v.2)%2

lemma flip {x y : V} (h : comb.Adj x y) : colour y = (colour x + 1)%2 := by
  simp only [comb] at h
  unfold colour
  omega

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {v : V} {X : ℕ → Ω → V}

lemma parity (H : IsWalk comb v μ X) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, colour (X n ω) = (colour v + n)%2 := by
  filter_upwards [H.adj dpos, H.start] with ω h e
  intro n
  induction n with
  | zero => simp [e,colour]
  | succ n ih =>
    rw [flip (h n), ih]
    omega

/-- A path of length n with probability at least 4^(-n), tested against
any nonnegative terminal payoff. -/
structure Way (n : ℕ) (v : V) : Prop where
  reach : comb.Reachable 0 v
  parity : colour v = (n:ℤ)%2
  lower : ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → f v ≤ (4:ℝ)^n * C.P n f 0

lemma Way.step {n : ℕ} {u t : V} (p : Way n u) (h : comb.Adj u t) : Way (n+1) t := by
  refine ⟨p.reach.trans h.reachable, by rw [flip h, p.parity]; omega, fun f hf => ?_⟩
  have e : f t ≤ ∑ y ∈ nb comb u, f y := Finset.single_le_sum (fun y _ => hf y) (mem_nb.mpr h)
  have one : f t ≤ 4 * C.P 1 f u := by
    change f t ≤ 4 * ((∑ y ∈ nb comb u, f y)/(deg comb u:ℝ))
    have den : (0:ℝ) < deg comb u := by exact_mod_cast dpos u
    rw [← mul_div_assoc,le_div_iff₀ den, mul_comm 4]
    exact mul_le_mul e (by rw [degree]; split <;> norm_num) den.le ((hf t).trans e)
  rw [Rule.plus, pow_succ', mul_assoc]
  exact one.trans (mul_le_mul_of_nonneg_left (p.lower _ (C.nn 1 hf)) (by norm_num))

lemma route (v : V) : ∃ n, Way n v := by
  have go {x y : V} (p : ∃ n, Way n x) (h : comb.Adj x y) : ∃ n, Way n y :=
    let ⟨n,q⟩ := p
    ⟨n+1,q.step h⟩
  have avenue (x : ℤ) : ∃ n, Way n (x,0) := by
    induction x using Int.induction_on with
    | zero => exact ⟨0,SimpleGraph.Reachable.rfl,rfl,by intro f _; rw [pow_zero, one_mul,Rule.zero]; exact le_rfl⟩
    | succ i ih => exact go ih (by simp [comb])
    | pred i ih => exact go ih (by simp [comb])
  rcases v with ⟨x,y⟩
  induction y using Int.induction_on with
  | zero => exact avenue x
  | succ i ih => exact go ih (by simp [comb])
  | pred i ih => exact go ih (by simp [comb])

lemma conn : comb.Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨fun x y => ?_,⟨0⟩⟩
  exact (route x).choose_spec.reach.symm.trans (route y).choose_spec.reach

lemma extend {n : ℕ} (p : Way n v) {t : ℕ} (h : n ≤ t) (e : (n:ℤ)%2 = (t:ℤ)%2) :
    Way t v := by
  obtain ⟨k,rfl⟩ : ∃ k, t = n+2*k := ⟨(t-n)/2,by omega⟩
  have a : comb.Adj v (v.1,v.2+1) := by simp [comb]
  clear h e
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [show n+2*(k+1) = n+2*k+1+1 by omega]
    exact (ih.step a).step a.symm

lemma common {u v : V} (e : colour u = colour v) : ∃ t, Way t u ∧ Way t v := by
  obtain ⟨n,p⟩ := route u
  obtain ⟨m,q⟩ := route v
  rw [p.parity,q.parity] at e
  rcases le_total n m with a|a
  · exact ⟨m,extend p a e,q⟩
  · exact ⟨n,p,extend q a e.symm⟩

lemma compare {u v : V} {t : ℕ} (p : Way t u) (q : Way t v)
    (f : V × V → ℝ) (hf : ∀ z, 0 ≤ f z) :
    f (u,v) ≤ 4^t * (4^t * D.P t f (0,0)) := by
  rw [product]
  exact (q.lower (fun y => f (u,y)) (fun y => hf _)).trans
    (mul_le_mul_of_nonneg_left
      (p.lower (fun x => C.P t (fun y => f (x,y)) 0)
        (fun x => C.nn t (fun y => hf _) 0)) (by positivity))

theorem transfer {u v : V} (e : colour u = colour v)
    (fin : Summable (fun n => D.P n reward (0,0))) :
    Summable (fun n => D.P n reward (u,v)) := by
  obtain ⟨t,p,q⟩ := common e
  have ht := (summable_nat_add_iff t).mpr fin
  refine Summable.of_nonneg_of_le (fun n => D.nn n reward_nn _) (fun n => ?_)
    ((ht.mul_left ((4:ℝ)^t)).mul_left ((4:ℝ)^t))
  simpa only [add_comm n t, Rule.plus] using compare p q (D.P n reward) (D.nn n reward_nn)

end
end Arche.Lessons.Astra.ProbWalksChanceAndNets1.Routes
