import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Lift
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Divisors
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.ThreeChains

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Chain
noncomputable section
open Atlas Cyclic Lift ThreeChains MvPolynomial

def localFn (n k : ℕ) (F : Form) (p : P) := eval ![p.1,p.2] (pull n k F)

def orient (i : Fin 2) (p : P) := if i = 0 then p else p.swap

/-- Orders as local holomorphic divisibility at *every* point of either axis. -/
lemma orders {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) {F : Form} (hf : invariant n F)
    (hne : F ≠ 0) (i : Fin 2) :
    ∃ m ∈ F.support, (∀ j ∈ F.support, (exps n k m) i ≤ (exps n k j) i) ∧
    ∀ q, IsGreatest {r | DivAt (localFn n k F ∘ orient i) q r} ((exps n k m) i) := by
  let c := fun j : F.support => F.coeff j.val
  let a := fun j : F.support => exps n k j.val i
  let b := fun j : F.support => exps n k j.val (1-i)
  have inj : Function.Injective fun j => (a j,b j) := by
    intro j l h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    apply Subtype.ext
    apply distinct hn hk hf j.property l.property
    ext t
    unfold a at h1
    unfold b at h2
    fin_cases i <;> fin_cases t <;> first | exact h1 | exact h2
  have e : localFn n k F ∘ orient i = expansion c a b := by
    funext p
    simp only [Function.comp_apply,localFn,pull,map_sum,expansion]
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [evalMono]
    fin_cases i
    · change _ * (p.1 ^ _ * p.2 ^ _) = _ * p.1 ^ _ * p.2 ^ _
      rw [mul_assoc];rfl
    · change _ * (p.2 ^ _ * p.1 ^ _) = _ * p.1 ^ _ * p.2 ^ _
      rw [mul_assoc,mul_comm (p.2 ^ _)];rfl
  obtain ⟨m,hm,_,h⟩ := multiplicity hn hk hf hne i
  rw [e]
  exact ⟨m,hm,h,ThreeChains.order c a b inj (fun j => mem_support_iff.mp j.property)
    ⟨m,hm⟩ (fun j => h j j.property)⟩

theorem certificate (n : ℕ) (hn : 2 ≤ n) :
    (∃ H : Quotient (orbitRel n hn) ≃ₜ Surface n, ∀ p, (H (Quotient.mk _ p)).val = invariants n p) ∧
    Divisors.Geometry n ∧ ContinuousOn (proj n) (Y n) ∧
    (∀ z ∈ Y n, (proj n z).1 * (proj n z).2.1 = (proj n z).2.2 ^ n) ∧
    (∀ K : Set Triple, IsCompact K → IsCompact (Y n ∩ proj n ⁻¹' K)) ∧
    (∀ q : Triple, q.1*q.2.1 = q.2.2^n → q ≠ 0 → ∃! z, z ∈ Y n ∧ proj n z = q) ∧
    (∀ p : P, p ≠ 0 → Local n p) ∧
    (∀ z ∈ Y n, ((proj n z).1 ≠ 0 → patch (n-1) (onA (proj n z)) = z ∧
      DifferentiableAt ℂ onA (proj n z)) ∧ ((proj n z).2.1 ≠ 0 →
      patch 0 (onB (proj n z)) = z ∧ DifferentiableAt ℂ onB (proj n z))) ∧
    (∀ a b, ((∀ s t, mono a b (eta n*s) ((eta n)⁻¹*t) = mono a b s t) ↔
      (n : ℤ) ∣ (a:ℤ)-b) ∧ ((n : ℤ) ∣ (a:ℤ)-b →
      ∀ k ≤ n, n * Cyclic.order n k a b = (n-k)*a+k*b)) ∧
    (∀ k < n, Differentiable ℂ (proj n ∘ patch k) ∧
      (∀ s t, s ≠ 0 → t ≠ 0 → proj n (patch k (coordinates n k s t)) = invariants n (s,t)) ∧
      ∀ F, invariant n F → F ≠ 0 →
        (∀ p q, proj n (patch k p) = invariants n q → localFn n k F p = eval ![q.1,q.2] F) ∧
        ∀ i : Fin 2, ∃ m ∈ F.support, (∀ j ∈ F.support, (exps n k m) i ≤ (exps n k j) i) ∧
          ∀ q, IsGreatest {r | DivAt (localFn n k F ∘ orient i) q r} ((exps n k m) i)) := by
  refine ⟨orbitModel n hn,Divisors.geometry hn,continuous_proj _,fun _ h => equation h,
    Atlas.proper hn,fibre hn,localLift hn,?_,fun a b => ⟨monomialInvariant n hn a b,
      fun hab _ hk => scaledOrder hn hab hk⟩,fun k hk => ⟨holo k n hk,ratio hk,
      fun _ hf ne => ⟨everywhere hn hk hf,orders hn hk hf ne⟩⟩⟩
  intro z hz
  constructor
  · intro ha
    refine ⟨inA hn hz ha,?_⟩
    unfold onA
    fun_prop (disch := assumption)
  · intro hb
    refine ⟨inB hn hz hb,?_⟩
    unfold onB
    fun_prop (disch := assumption)

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Chain
