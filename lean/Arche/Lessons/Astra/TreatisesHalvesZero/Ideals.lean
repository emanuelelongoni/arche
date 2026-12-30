import Mathlib
import Arche.Lessons.Rings.QuotientRings

namespace Arche.Lessons.Astra.TreatisesHalvesZero.Ideals

open Polynomial

lemma integers (I : Ideal ℤ) (hi : I ≠ ⊥) :
    ∃ d : ℤ, IsLeast {x | x ∈ I ∧ 0 < x} d ∧ I = Ideal.span {d} := by
  classical
  obtain ⟨x,hx,hne⟩ := I.ne_bot_iff.mp hi
  have pos : ∃ n : ℕ, (n:ℤ) ∈ I ∧ 0 < (n:ℤ) := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨(-x).toNat,by rw [Int.toNat_of_nonneg (by omega)]; exact I.neg_mem hx,by omega⟩
    · exact ⟨x.toNat,by rw [Int.toNat_of_nonneg h.le]; exact hx,by omega⟩
  let d : ℤ := Nat.find pos
  obtain ⟨hm,hp⟩ : d ∈ I ∧ 0 < d := Nat.find_spec pos
  have least : IsLeast {x | x ∈ I ∧ 0 < x} d := by
    refine ⟨⟨hm,hp⟩,?_⟩
    rintro y ⟨hy,h⟩
    have hl := Nat.find_min' pos (m := y.toNat) (by rw [Int.toNat_of_nonneg h.le]; exact ⟨hy,h⟩)
    unfold d
    omega
  refine ⟨d,least,le_antisymm ?_ (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr hm)⟩
  intro t ht
  have hrem : t % d ∈ I := by
    rw [Int.emod_def]
    exact I.sub_mem ht (I.mul_mem_right _ hm)
  apply Ideal.mem_span_singleton.mpr
  apply Int.dvd_of_emod_eq_zero
  have hn := Int.emod_nonneg t hp.ne'
  exact le_antisymm (le_of_not_gt fun h => (Int.emod_lt_of_pos t hp).not_ge (least.2 ⟨hrem,h⟩)) hn

lemma polynomials {K : Type*} [Field K] (I : Ideal K[X]) (hi : I ≠ ⊥) :
    ∃ p ∈ I, p ≠ 0 ∧ (∀ q ∈ I, q ≠ 0 → p.natDegree ≤ q.natDegree) ∧ I = Ideal.span {p} := by
  classical
  obtain ⟨x,hx,hne⟩ := I.ne_bot_iff.mp hi
  have ex : ∃ n : ℕ, ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = n := ⟨_,x,hx,hne,rfl⟩
  obtain ⟨p,hp,hp0,hd⟩ := Nat.find_spec ex
  have low (q) (hq : q ∈ I) (hn : q ≠ 0) : p.natDegree ≤ q.natDegree := by
    rw [hd]
    exact Nat.find_min' ex ⟨q,hq,hn,rfl⟩
  refine ⟨p,hp,hp0,low,le_antisymm ?_ (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr hp)⟩
  intro q hq
  have he := EuclideanDomain.mod_add_div q p
  have hr : q%p ∈ I := by
    rw [eq_sub_of_add_eq he]
    exact I.sub_mem hq (I.mul_mem_right _ hp)
  have hz : q%p = 0 := by
    by_contra hn
    have h := degree_mod_lt q hp0
    rw [degree_eq_natDegree hn,degree_eq_natDegree hp0] at h
    exact (low _ hr hn).not_gt (by exact_mod_cast h)
  rw [hz,zero_add] at he
  exact Ideal.mem_span_singleton.mpr ⟨q/p,he.symm⟩

noncomputable abbrev reduce (p : ℝ[X]) := Ideal.Quotient.mk (Ideal.span {p})

theorem zero_ideal (K : Type*) [Field K] :
    (∀ I : Ideal ℤ, I ≠ ⊥ → ∃ d : ℤ, IsLeast {x | x ∈ I ∧ 0 < x} d ∧ I = Ideal.span {d}) ∧
    (∀ I : Ideal K[X], I ≠ ⊥ → ∃ p ∈ I, p ≠ 0 ∧
      (∀ q ∈ I, q ≠ 0 → p.natDegree ≤ q.natDegree) ∧ I = Ideal.span {p}) ∧
    (∃ e : (ℝ[X] ⧸ Ideal.span {X^2+1}) ≃+* ℂ, ∀ a b : ℝ,
      e (reduce (X^2+1) (C a+C b*X)) = a+b*Complex.I) ∧
    (∀ a b c d : ℝ, reduce (X^2+1) ((C a+C b*X)*(C c+C d*X)) =
      reduce (X^2+1) (C (a*c-b*d)+C (a*d+b*c)*X)) ∧
    (∀ (f : ℝ[X]) (a : ℝ), reduce (X^2) (f.comp (C a + X)) =
      reduce (X^2) (C (f.eval a)+C (f.derivative.eval a)*X)) ∧
    (∀ (f : ℝ[X]) (a : ℝ), reduce (X-C a) f = reduce (X-C a) (C (f.eval a))) := by
  refine ⟨integers,polynomials,?_,?_,?_,?_⟩
  · obtain ⟨e,he⟩ := Arche.QuotientRings.complex
    exact ⟨e,fun a b => by simpa [Arche.QuotientRings.linear,add_comm] using he b a⟩
  · intro a b c d
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨C b*C d,?_⟩
    simp only [map_add,map_sub,map_mul]
    ring
  · intro f a
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    rw [add_comm (C a),← taylor_apply,X_pow_dvd_iff]
    intro n hn
    interval_cases n <;> simp [taylor_coeff_zero,taylor_coeff_one]
  · intro f a
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      (dvd_iff_isRoot.mpr (by simp [IsRoot])))

end Arche.Lessons.Astra.TreatisesHalvesZero.Ideals
