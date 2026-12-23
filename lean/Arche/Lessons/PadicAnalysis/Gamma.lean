import Arche.Lessons.PadicAnalysis.GammaValues
import Arche.Lessons.PadicAnalysis.Integers

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.Gamma
open GammaValues Integers

section extension
variable {p : ℕ} [hp : Fact p.Prime]

/-- Step 2. The values are uniformly continuous for the `p`-adic distance, and the natural numbers
are dense in the complete space `ℤ_p`, so there is a continuous extension. -/
lemma exists_gamma (odd : p ≠ 2) :
    ∃ G : ℤ_[p] → ℤ_[p], Continuous G ∧ ∀ n : ℕ, G n = value p n := by
  let S : Set ℤ_[p] := Set.range fun n : ℕ => (n : ℤ_[p])
  have dense : DenseRange (Subtype.val : S → ℤ_[p]) := by
    rw [DenseRange, Subtype.range_coe]
    exact PadicInt.denseRange_natCast
  let f (x : S) : ℤ_[p] := value p x.2.choose
  have spec (x : S) : ((x.2.choose : ℕ) : ℤ_[p]) = x := x.2.choose_spec
  have unif : UniformContinuous f := by
    rw [Metric.uniformContinuous_iff]
    intro ε he
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p he
    refine ⟨(p:ℝ)^(-k:ℤ), zpow_pos (by exact_mod_cast hp.out.pos) _, fun x y h => ?_⟩
    refine lt_of_le_of_lt ?_ hk
    rw [Subtype.dist_eq, dist_eq_norm, ← spec x, ← spec y] at h
    rw [dist_eq_norm]
    have cong : ((p:ℤ)^k) ∣ ((x.2.choose : ℤ) - (y.2.choose : ℤ)) := by
      rw [← PadicInt.norm_int_le_pow_iff_dvd]
      push_cast
      exact h.le
    have := value_congr odd (k := k) (m := x.2.choose) (n := y.2.choose)
      ((Nat.modEq_iff_dvd).mpr (by exact_mod_cast cong))
    have := (PadicInt.norm_int_le_pow_iff_dvd (p := p)).mpr (by exact_mod_cast this)
    rwa [Int.cast_sub] at this
  refine ⟨_, (uniformContinuous_uniformly_extend (isUniformInducing_val S) dense unif).continuous,
    fun n => ?_⟩
  have := uniformly_extend_of_ind (isUniformInducing_val S) dense unif ⟨(n : ℤ_[p]), n, rfl⟩
  refine this.trans ?_
  have e := spec ⟨(n : ℤ_[p]), n, rfl⟩
  exact congrArg (fun m : ℕ => ((value p m : ℤ) : ℤ_[p])) (Nat.cast_injective e)

/-- The integers `n ≥ 2` are dense. -/
lemma ext_two {f g : ℤ_[p] → ℤ_[p]} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n : ℕ, 2 ≤ n → f n = g n) : f = g := by
  have := ext_nat (f := fun x => f (x+2)) (g := fun x => g (x+2)) (by fun_prop) (by fun_prop)
    fun n => by
      have := h (n+2) (by omega)
      push_cast at this
      exact this
  funext x
  simpa using congrFun this (x-2)

end extension

section equations
variable {p : ℕ} [hp : Fact p.Prime] {G : ℤ_[p] → ℤ_[p]} (hG : Continuous G)
  (h : ∀ n : ℕ, 2 ≤ n → G n = value p n)

lemma norm_natCast_eq_one (n : ℕ) : ‖(n : ℤ_[p])‖ = 1 ↔ ¬ p ∣ n := by
  rw [← Int.natCast_dvd_natCast, ← PadicInt.norm_int_lt_one_iff_dvd, not_lt, Int.cast_natCast]
  exact ⟨fun e => e.ge, fun e => (PadicInt.norm_le_one _).antisymm e⟩

include hG h

/-- Step 3, part (a). The equation is clear for integers `x ≥ 2`, and it holds for all `x` by
continuity, since the units form an open and closed set. -/
lemma step (x : ℤ_[p]) : G (x+1) = (if ‖x‖ = 1 then -x else -1) * G x := by
  have factor : Continuous fun x : ℤ_[p] => if ‖x‖ = 1 then -x else -1 := by
    refine Continuous.if (fun a ha => ?_) continuous_neg continuous_const
    have clopen : IsClopen {x : ℤ_[p] | ‖x‖ = 1} := by
      have := IsUltrametricDist.isClopen_sphere (0 : ℤ_[p]) one_ne_zero
      convert this using 1
      ext x
      simp
    rw [clopen.frontier_eq] at ha
    exact ha.elim
  refine congrFun (ext_two (f := fun x => G (x+1))
    (g := fun x => (if ‖x‖ = 1 then -x else -1) * G x) (by fun_prop) (factor.mul hG) fun n hn => ?_) x
  have := h (n+1) (by omega)
  push_cast at this
  rw [this, h n hn, value_succ]
  simp only [norm_natCast_eq_one]
  by_cases d : p ∣ n <;> simp [d]

omit hG in
lemma at_two : G 2 = 1 := by
  have := h 2 le_rfl
  rw [Nat.cast_ofNat] at this
  rw [this, value_range]
  have : ¬ p ∣ 1 := fun d => hp.out.one_lt.ne' (Nat.dvd_one.mp d)
  have : (range 2).filter (fun j => ¬ p ∣ j) = {1} := by
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    exact ⟨fun ⟨a, b⟩ => by rcases j with _ | j; exacts [(b (dvd_zero p)).elim, by omega],
      by rintro rfl; exact ⟨by omega, this⟩⟩
  simp [this]

/-- `Γ(2) = 1` gives `Γ(1) = -1`. -/
lemma at_one : G 1 = -1 := by
  have := step hG h 1
  rw [one_add_one_eq_two, at_two h, ite_eq_left norm_one, neg_one_mul] at this
  exact (neg_eq_iff_eq_neg.mp this.symm)

/-- `Γ(1) = -1` gives `Γ(0) = 1`. -/
lemma at_zero : G 0 = 1 := by
  have := step hG h 0
  rw [zero_add, at_one hG h, ite_eq_right (by simp), neg_one_mul, neg_inj] at this
  exact this.symm

/-- Step 3. Let `h(x) = Γ(x) Γ(1-x)`. Then `h(x+1)` is `-h(x)` for a unit `x`, and `h(x)`
otherwise. -/
lemma reflect_step (x : ℤ_[p]) :
    G (x+1) * G (1-(x+1)) = (if ‖x‖ = 1 then -1 else 1) * (G x * G (1-x)) := by
  have a := step hG h x
  have b := step hG h (-x)
  rw [norm_neg] at b
  have e : 1 - (x+1) = -x := by ring
  have e' : 1 - x = -x + 1 := by ring
  rw [e, e', a, b]
  split_ifs <;> ring

/-- Step 3, part (b) for the integers `x = n + 1`, by induction: `r = n mod p + 1`. -/
lemma reflect_nat (odd : p ≠ 2) (n : ℕ) :
    G ((n:ℤ_[p])+1) * G (1-((n:ℤ_[p])+1)) = (-1)^(n % p + 1) := by
  induction n with
  | zero => simp [at_one hG h, at_zero hG h]
  | succ n ih =>
    rw [reflect_step hG h, Nat.cast_add, Nat.cast_one, ih, ← Nat.cast_succ]
    simp only [norm_natCast_eq_one]
    have lt := Nat.mod_lt n hp.out.pos
    by_cases d : p ∣ n+1
    · have top : n % p + 1 = p := by
        have := Nat.mod_eq_zero_of_dvd d
        rw [Nat.add_mod, Nat.mod_eq_of_lt hp.out.one_lt] at this
        by_contra ne
        rw [Nat.mod_eq_of_lt (by omega)] at this
        omega
      rw [ite_eq_right (not_not.mpr d), Nat.mod_eq_zero_of_dvd d, top,
        (hp.out.odd_of_ne_two odd).neg_one_pow]
      norm_num
    · have ne : n % p + 1 ≠ p := fun e => d (by
        rw [← Nat.mod_add_div n p, add_right_comm, e]
        exact Nat.dvd_add dvd_rfl (Nat.dvd_mul_right _ _))
      have : (n+1) % p = n % p + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hp.out.one_lt, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_left d, this]
      ring

/-- Step 3, part (b), by continuity in each residue class. -/
lemma reflect (odd : p ≠ 2) (x : ℤ_[p]) (r : ℕ) (r1 : 1 ≤ r) (rp : r ≤ p)
    (hr : (p : ℤ_[p]) ∣ x - r) : G x * G (1-x) = (-1)^r := by
  obtain ⟨y, hy⟩ := hr
  obtain rfl : x = r + p * y := by rw [← hy]; ring
  have := ext_nat (f := fun y : ℤ_[p] => G (r + p*y) * G (1-(r + p*y))) (g := fun _ => (-1)^r)
    (by fun_prop) (by fun_prop) fun m => ?_
  · exact congrFun this y
  have e := reflect_nat hG h odd ((r-1) + p*m)
  have c : (((r-1) + p*m : ℕ) : ℤ_[p]) + 1 = r + p * m := by
    push_cast [Nat.cast_sub r1]
    ring
  rw [c, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel r1] at e
  exact e

end equations

/-- nt.padic-analysis.gamma.proof. For an odd prime `p` there is exactly one continuous function on
`ℤ_p` with the given values at the integers `n ≥ 2`; it satisfies the equations (a) and (b). -/
theorem gamma (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) :
    ∃ G : ℤ_[p] → ℤ_[p],
      (Continuous G ∧ ∀ n : ℕ, 2 ≤ n → G n = (-1)^n * ∏ j ∈ Ioo 0 n with ¬ p ∣ j, (j:ℤ_[p])) ∧
      (∀ F : ℤ_[p] → ℤ_[p], Continuous F →
        (∀ n : ℕ, 2 ≤ n → F n = (-1)^n * ∏ j ∈ Ioo 0 n with ¬ p ∣ j, (j:ℤ_[p])) → F = G) ∧
      (∀ x, IsUnit x → G (x+1) = -x * G x) ∧ (∀ x, ¬ IsUnit x → G (x+1) = -G x) ∧ G 0 = 1 ∧
      ∀ (x : ℤ_[p]) (r : ℕ), 1 ≤ r → r ≤ p → (p : ℤ_[p]) ∣ x - r → G x * G (1-x) = (-1)^r := by
  have cast (n : ℕ) : ((value p n : ℤ) : ℤ_[p]) =
      (-1)^n * ∏ j ∈ Ioo 0 n with ¬ p ∣ j, (j:ℤ_[p]) := by
    rw [value]
    push_cast
    rfl
  obtain ⟨G, cG, hG⟩ := exists_gamma (p := p) odd
  refine ⟨G, ⟨cG, fun n _ => (hG n).trans (cast n)⟩, fun F cF hF => ext_two cF cG fun n hn => ?_,
    fun x hx => ?_, fun x hx => ?_, at_zero cG fun n _ => hG n, reflect cG (fun n _ => hG n) odd⟩
  · rw [hF n hn, hG, cast]
  · rw [step cG fun n _ => hG n, ite_eq_left (PadicInt.isUnit_iff.mp hx)]
  · rw [step cG fun n _ => hG n, ite_eq_right (fun e => hx (PadicInt.isUnit_iff.mpr e)), neg_one_mul]

end Arche.Lessons.PadicAnalysis.Gamma
