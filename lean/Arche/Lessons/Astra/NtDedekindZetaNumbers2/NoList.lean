import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Cubes
import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Density

namespace Arche.Lessons.Astra.NtDedekindZetaNumbers2.NoList
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Shared
open NumberField Module Polynomial Ideal IsDedekindDomain
open scoped Classical IntermediateField
open Arche.Lessons Frobenius DedekindZeta
open Arche.Lessons.MissingAlgebra.KroneckerWeber.Abelian
open scoped Pointwise
open Arche.Lessons.MissingAlgebra.KroneckerWeber.Theorem
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Cyclotomy
open Arche.Lessons.Galois Arche.Lessons.Astra.NtFiniteEquationsNumbers1
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Cubes

variable {p m : ℕ}

lemma multiples (h : p ≡ 1 [MOD 3*m]) : first p ∧ p ≡ 1 [MOD m] :=
  ⟨h.of_dvd (dvd_mul_right _ _),h.of_dvd (dvd_mul_left _ _)⟩

theorem yes (hm : 1 ≤ m) : (progression divides m).Infinite := by
  have : NeZero (3*m) := ⟨by omega⟩
  intro t
  obtain ⟨q,hq,u,e,s⟩ := joint L (3*m) t
  obtain ⟨a,b⟩ := multiples e
  exact u ⟨hq,b,(one hq a).mpr s⟩

theorem no (hm : 1 ≤ m) : (progression (fun p => ¬ divides p) m).Infinite := by
  have : NeZero (3*m) := ⟨by omega⟩
  intro t
  apply noncommuting
  apply smaller (m := 3*m)
  apply contained t
  intro q hq u e
  obtain ⟨a,b⟩ := multiples e
  exact (one hq a).mp (by by_contra v; exact u ⟨hq,b,v⟩)

/-- Both contradictions use class 1, even if the purported rule is imposed
only on the primes in that class modulo 3. -/
theorem impossible (A D : ℕ → Prop) (scope : ∀ p, first p → D p)
    (test : ∀ p : ℕ, p.Prime → first p → (divides p ↔ A p)) : ¬Listed A D := by
  rintro ⟨m,hm,R,T,t,r⟩
  have h : 1 ≤ 3*m := by omega
  obtain ⟨a,⟨ha,u,v⟩,s⟩ := (yes h).exists_notMem_finite t
  obtain ⟨b,⟨hb,w,x⟩,k⟩ := (no h).exists_notMem_finite t
  obtain ⟨ua,ma⟩ := multiples u
  obtain ⟨ub,mb⟩ := multiples w
  have e := (r a ha (scope a ua) s).mp ((test _ ha ua).mp v)
  rw [class_one.mpr ma] at e
  exact x ((test _ hb ub).mpr ((r b hb (scope b ub) k).mpr (by rwa [class_one.mpr mb])))

lemma classes (hp : p.Prime) (e : p ≠ 3) : first p ∨ p ≡ 2 [MOD 3] := by
  have t : ¬3 ∣ p := by
    rw [Nat.prime_dvd_prime_iff_eq Nat.prime_three hp]
    exact Ne.symm e
  rw [Nat.dvd_iff_mod_eq_zero] at t
  unfold first Nat.ModEq
  omega

theorem one_sixth : density (fun p => first p ∧ divides p) (1/6) := by
  have e : (1:ℝ)/6 = 1/(finrank ℚ L : ℝ) := by rw [size]; norm_num
  rw [e]
  apply Density.of_splitting L (Set.finite_singleton 2 |>.insert 3)
  intro p hp t
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at t
  rcases classes hp t.1 with h|h
  · rw [and_iff_right h,one hp h]
  · have u : ¬ first p := by unfold first Nat.ModEq; unfold Nat.ModEq at h; omega
    exact iff_of_false (fun w => u w.1) (two hp h t.2)

theorem one_half : density first (1/2) := by
  have e : (1:ℝ)/2 = 1/(finrank ℚ (cyc 3) : ℝ) := by
    rw [finrank_cyc,Nat.totient_prime Nat.prime_three]; norm_num
  rw [e]
  apply Density.of_splitting (cyc 3) (Set.finite_singleton 3)
  intro p hp t
  have := Fact.mk hp
  exact (cyclo (show ¬ p ∣ 3 by rw [Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]; exact t)).symm

lemma form_class {p : ℕ} (hp : p.Prime) (h : form p) : first p := by
  obtain ⟨u,v,e⟩ := h
  have E := congrArg (Int.cast : ℤ → ZMod 3) e
  push_cast at E
  rw [show (27 : ZMod 3) = 0 by decide,zero_mul,add_zero] at E
  have sq : ∀ a : ZMod 3, a^2 = 0 ∨ a^2 = 1 := by decide
  rcases sq u with z|z
  · have t := (ZMod.natCast_eq_zero_iff p 3).mp (E.trans z)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp t
    norm_num at e
    have u1 : u^2 ≤ 3 := by nlinarith [sq_nonneg v]
    have v0 : v = 0 := by
      by_contra v0
      have vv : 1 ≤ v^2 := by have := sq_pos_of_ne_zero v0; omega
      nlinarith [sq_nonneg u]
    rw [v0] at e
    have low : -1 ≤ u := by nlinarith
    have high : u ≤ 1 := by nlinarith
    interval_cases u <;> norm_num at e
  · exact class_one.mp (E.trans z)

theorem form_iff {p : ℕ} (hp : p.Prime) : form p ↔ first p ∧ divides p := by
  constructor
  · intro h
    have w := form_class hp h
    exact ⟨w,(represented hp w).mpr h⟩
  · exact fun ⟨w,v⟩ => (represented hp w).mp v

theorem example_pair : Nat.Prime 109 ∧ Nat.Prime 37 ∧ 109 ≡ 37 [MOD 36] ∧
    (109:ℤ) = 1^2+27*2^2 ∧ form 109 ∧ ¬form 37 := by
  refine ⟨by decide,by decide,by decide,by norm_num,⟨1,2,by norm_num⟩,?_⟩
  have w : first 37 := by unfold first; decide
  exact mt (represented (by decide : Nat.Prime 37) w).mpr
    TwoIsACube.examples.2.2.2.2.2.2.2

theorem certificate :
    (Nonempty (Gal(L/ℚ) ≃* Equiv.Perm (Fin 3)) ∧ finrank ℚ L = 6 ∧ ¬commutes L) ∧
    f.discr = -108 ∧
    (∀ m : ℕ, 1 ≤ m → (progression divides m).Infinite ∧
      (progression (fun p => ¬ divides p) m).Infinite) ∧
    ¬Listed divides ∧ ¬Listed divides first ∧
    density (fun p => first p ∧ divides p) (1/6) ∧ density first (1/2) ∧
    (∀ p : ℕ, p.Prime → (form p ↔ first p ∧ divides p)) ∧
    ¬Listed form ∧ ¬Listed form first ∧
    Nat.Prime 109 ∧ Nat.Prime 37 ∧ 109 ≡ 37 [MOD 36] ∧
    (109:ℤ) = 1^2+27*2^2 ∧ form 109 ∧ ¬form 37 := by
  refine ⟨⟨symmetric,size,noncommuting⟩,discriminant,fun _ h => ⟨yes h,no h⟩,
    impossible _ _ (fun _ _ => trivial) (fun _ _ _ => Iff.rfl),
    impossible _ _ (fun _ w => w) (fun _ _ _ => Iff.rfl),
    one_sixth,one_half,fun _ hp => form_iff hp,
    impossible _ _ (fun _ _ => trivial) (fun _ hp => represented hp),
    impossible _ _ (fun _ w => w) (fun _ hp => represented hp),example_pair⟩
end
end Arche.Lessons.Astra.NtDedekindZetaNumbers2.NoList
