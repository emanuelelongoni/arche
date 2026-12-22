import Mathlib

open Matrix
namespace Arche.Lessons.LinearSystems.Lines
variable {K : Type*} [Field K] {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)

/-- lin.systems.line.proof, parts (a) and (b). -/
theorem line (u v : Fin n → K) (hu : A *ᵥ u = b) (hv : A *ᵥ v = b) (ne : u ≠ v) :
    (∀ t : K, A *ᵥ (u + t • (v - u)) = b) ∧
    Function.Injective (fun t : K => u + t • (v - u)) := by
  constructor
  · intro t
    rw [mulVec_add, mulVec_smul, mulVec_sub, hu, hv, sub_self, smul_zero, add_zero]
  · intro s t e
    have zero : (s - t) • (v - u) = 0 := by
      rw [sub_smul, add_left_cancel e, sub_self]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr ne.symm)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (s-t) * (v-u) i = 0 from
      congrFun zero i)).resolve_right hi)

/-- lin.systems.line.proof, part (c). -/
theorem trichotomy [Infinite K] :
    (¬ ∃ u, A *ᵥ u = b) ∨ (∃! u, A *ᵥ u = b) ∨ Infinite {u // A *ᵥ u = b} := by
  classical
  by_cases ex : ∃ u, A *ᵥ u = b
  · obtain ⟨u,hu⟩ := ex
    by_cases uniq : ∀ v, A *ᵥ v = b → v = u
    · exact .inr (.inl ⟨u,hu,uniq⟩)
    push Not at uniq
    obtain ⟨v,hv,ne⟩ := uniq
    obtain ⟨mem,inj⟩ := line A b u v hu hv ne.symm
    exact .inr (.inr (Infinite.of_injective
      (fun t : K => (⟨_,mem t⟩ : {w // A *ᵥ w = b})) (fun _ _ e => inj (congrArg Subtype.val e))))
  · exact .inl ex

/-- ring.crt.as-one-equation.proof -/
theorem congruences (m n r s : ℤ) (hm : 0 < m) (hn : 0 < n) :
    Set.BijOn (fun p : ℤ × ℤ => r + m*p.1)
      {p | m*p.1 - n*p.2 = s-r} {x | x ≡ r [ZMOD m] ∧ x ≡ s [ZMOD n]} ∧
    (∀ x, x ≡ r [ZMOD m] → x ≡ s [ZMOD n] →
      ∃! p : ℤ × ℤ, m*p.1 - n*p.2 = s-r ∧ r + m*p.1 = x ∧
        p = ((x-r)/m,(x-s)/n)) ∧
    ((∃ x, x ≡ r [ZMOD m] ∧ x ≡ s [ZMOD n]) ↔ (m.gcd n : ℤ) ∣ s-r) := by
  have forward (u v : ℤ) (e : m*u - n*v = s-r) :
      (r+m*u) ≡ r [ZMOD m] ∧ (r+m*u) ≡ s [ZMOD n] := by
    constructor
    · exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨u,by ring⟩)
    · exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨v,by linarith⟩)
  have inverse (x : ℤ) (a : x ≡ r [ZMOD m]) (b : x ≡ s [ZMOD n]) :
      m*((x-r)/m) - n*((x-s)/n) = s-r ∧ r + m*((x-r)/m) = x := by
    have em := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp a.symm)
    have en := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp b.symm)
    constructor <;> linarith
  have unique (p : ℤ × ℤ) (hp : m*p.1 - n*p.2 = s-r) (x : ℤ)
      (hx : r + m*p.1 = x) : p = ((x-r)/m,(x-s)/n) := by
    apply Prod.ext
    · change p.1 = (x-r)/m
      rw [show x-r = m*p.1 by linarith, Int.mul_ediv_cancel_left _ hm.ne']
    · change p.2 = (x-s)/n
      rw [show x-s = n*p.2 by linarith, Int.mul_ediv_cancel_left _ hn.ne']
  refine ⟨⟨fun p hp => forward _ _ hp, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp q hq e
    exact (unique p hp _ e).trans (unique q hq _ rfl).symm
  · rintro x ⟨a,b⟩
    exact ⟨((x-r)/m,(x-s)/n),(inverse x a b).1,(inverse x a b).2⟩
  · intro x a b
    exact ⟨_,⟨(inverse x a b).1,(inverse x a b).2,rfl⟩,fun _ e => e.2.2⟩
  · constructor
    · rintro ⟨x,a,b⟩
      rw [← (inverse x a b).1]
      exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left m n) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right m n) _)
    · rintro ⟨k,hk⟩
      have bez := Int.gcd_eq_gcd_ab m n
      refine ⟨_, forward (k*m.gcdA n) (-k*m.gcdB n) ?_⟩
      rw [hk,bez]
      ring

/-- lin.systems.line.proof, all three conclusions for the same system. -/
theorem lineAndCases :
    (∀ u v, A *ᵥ u = b → A *ᵥ v = b → u ≠ v →
      (∀ t : K, A *ᵥ (u + t • (v - u)) = b) ∧
      Function.Injective (fun t : K => u + t • (v - u))) ∧
    (Infinite K → (¬ ∃ u, A *ᵥ u = b) ∨ (∃! u, A *ᵥ u = b) ∨
      Infinite {u // A *ᵥ u = b}) :=
  ⟨line A b, fun _ => trichotomy A b⟩

end Arche.Lessons.LinearSystems.Lines
