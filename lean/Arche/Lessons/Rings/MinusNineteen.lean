import Arche.Lessons.Rings.AlmostEuclidean
import Arche.Lessons.Rings.NineteenSmall

namespace Arche.Minus19

theorem short {u v w k : ℤ} {y : R} (hw : 2 ≤ w) (hk : 0 < k)
    (hy : (k:R)*y = Z u (-v)) (nzr : (u^2+19*v^2) % (k*w) ≠ 0) :
    ∃ x : R, 0 < N ((w:R)*x + Z u v*y) ∧ N ((w:R)*x + Z u v*y) < w^2 := by
  let m := u^2+19*v^2
  let q := m / (k*w)
  let r := m % (k*w)
  have kp : 0 < k*w := mul_pos hk (by omega)
  have rp : 0 < r := lt_of_le_of_ne (Int.emod_nonneg _ kp.ne') (Ne.symm nzr)
  have lt : r < k*w := Int.emod_lt_of_pos _ kp
  have conj : Z u v * Z u (-v) = (m:R) := by
    unfold Z m
    push_cast
    linear_combination -(v:R)^2 * coordinates.2.2
  have rem : m = k*w*q + r := by unfold r q; rw [Int.emod_def]; ring
  have e : (k:R)*((w:R)*(-(q:R)) + Z u v*y) = (r:R) := by
    have t : (m:R) = k*w*q+r := by exact_mod_cast rem
    linear_combination t + conj + Z u v * hy
  refine ⟨-(q:R),?_⟩
  have eq := congrArg N e
  rw [mult,castN,castN] at eq
  have kp2 := sq_pos_of_ne_zero hk.ne'
  constructor
  · exact pos_of_mul_pos_right (eq.symm ▸ sq_pos_of_ne_zero rp.ne') kp2.le
  · apply lt_of_mul_lt_mul_left _ kp2.le
    rw [eq,← mul_pow]
    exact pow_lt_pow_left₀ lt rp.le (by decide)

theorem descend {a b : R} (ha : a ≠ 0) (nd : ¬ a ∣ b) :
    ∃ x y : R, 0 < N (a*x + b*y) ∧ N (a*x + b*y) < N a := by
  obtain ⟨u,v,w,i,j,l,hw,bez,e⟩ := fraction ha nd
  have aux : ∃ x y : R, 0 < N ((w:R)*x + Z u v*y) ∧ N ((w:R)*x + Z u v*y) < w^2 := by
    by_cases h : 5 ≤ w
    · exact large h bez
    obtain ⟨k,y,hk,hy,hr⟩ := choose hw (by omega) bez e nd
    obtain ⟨x,hx⟩ := short hw hk hy hr
    exact ⟨x,y,hx⟩
  obtain ⟨x,y,hpos,hlt⟩ := aux
  have eq : (w:R)*(a*x+b*y) = a*((w:R)*x + Z u v*y) := by
    linear_combination y * e
  have t := congrArg N eq
  rw [mult,mult,castN] at t
  have wp := sq_pos_of_ne_zero (show w ≠ 0 by omega)
  refine ⟨x,y,?_,?_⟩
  · exact pos_of_mul_pos_right (t.symm ▸ mul_pos (pos ha) hpos) wp.le
  · apply lt_of_mul_lt_mul_left _ wp.le
    rw [t,mul_comm (w^2)]
    exact mul_lt_mul_of_pos_left hlt (pos ha)

def δ (z : R) : ℕ := (N z).toNat

theorem almost : Arche.Almost.Pair δ := by
  constructor
  · intro a
    by_cases ha : a = 0
    · simp [δ,ha,N]
    have := pos ha
    unfold δ
    exact iff_of_false (by omega) ha
  · intro a b hb
    by_cases ha : a = 0
    · simp [ha]
    have e : N a ≤ N a*N b := by nlinarith [pos ha,pos hb]
    unfold δ
    rw [mult]
    omega
  · intro a b ha nd
    obtain ⟨x,y,p,h⟩ := descend ha nd
    exact ⟨x,y,by unfold δ; omega,by unfold δ; omega⟩

theorem principal : IsPrincipalIdealRing R := Arche.Almost.principal almost

theorem normFacts :
    IsDomain R ∧ θ^2 = θ - 5 ∧ β = 2*θ - 1 ∧ β^2 = -19 ∧
    (∀ z w : R, N (z*w) = N z * N w) ∧ (∀ z : R, N z = 0 ↔ z = 0) ∧
    (∀ z : R, z ≠ 0 → 0 < N z) ∧ (∀ z : R, IsUnit z ↔ z = 1 ∨ z = -1) ∧
    (∀ z : R, N z ≠ 2 ∧ N z ≠ 3) ∧ Irreducible (2 : R) ∧ Irreducible (3 : R) :=
  ⟨inferInstance, coordinates.1, coordinates.2.1, coordinates.2.2, mult, nz,
   fun _ hz => pos hz, arithmetic⟩

theorem obstruction : (¬ ∃ z : R, Side z) ∧ (Criterion → ¬ Arche.Lessons.Rings.Euclid.IsEuclideanDomain R) :=
  ⟨noSide,noEuclidean⟩

theorem almostPrincipal : Arche.Almost.Pair δ ∧ IsPrincipalIdealRing R := ⟨almost,principal⟩

end Arche.Minus19
