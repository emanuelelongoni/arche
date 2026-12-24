import Arche.Lessons.RiemannSurfaces.HyperellipticTorus
import Arche.Lessons.RiemannSurfaces.HyperellipticCurve

/-! Each torus with `℘` and `℘'` is a surface of `y ^ 2 = 4 x ^ 3 - g₂ x - g₃`. -/

namespace Arche.Lessons.RiemannSurfaces.HyperellipticCubic
noncomputable section
open Set Filter Polynomial Topology
open Shared Functions Arche.Lessons.RiemannSurfaces.Degree AlgebraicModel AlgebraicKummer
  HyperellipticGenus EgSphereTorus HyperellipticTorus HyperellipticCurve
open scoped Manifold ContDiff PeriodPair
set_option linter.unusedSectionVars false

lemma only {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {f : X → OnePoint ℂ} (hf : IsDegree f 2)
    (r0 : ∀ p, ram f p ≠ 0) {p q : X} (h : ram f p = 2) (e : f q = f p) : q = p := by
  classical
  by_contra ne
  obtain ⟨fi, s⟩ := hf (f p)
  rw [finsum_mem_eq_finite_toFinset_sum _ fi] at s
  have := Finset.sum_le_sum_of_subset (f := fun p => ram f p)
    (show ({q, p} : Finset X) ⊆ fi.toFinset by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rw [Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
      rcases ha with rfl | rfl
      exacts [e, rfl])
  rw [Finset.sum_pair ne, h, s] at this
  have := r0 q
  omega

variable (L : PeriodPair)

/-- The three half periods. -/
def hp : Fin 3 → ℂ := ![L.ω₁ / 2, L.ω₂ / 2, (L.ω₁ + L.ω₂) / 2]

lemma half (a b : ℚ) (h : ¬ (a.den = 1 ∧ b.den = 1)) : (a * L.ω₁ + b * L.ω₂ : ℂ) ∉ L.lattice :=
  L.mul_ω₁_add_mul_ω₂_mem_lattice.not.mpr h

lemma hp_out (i) : hp L i ∉ L.lattice := by
  fin_cases i
  · convert half L (1/2) 0 (by norm_num) using 1; simp [hp]; ring_nf
  · convert half L 0 (1/2) (by norm_num) using 1; simp [hp]; ring_nf
  · convert half L (1/2) (1/2) (by norm_num) using 1; simp [hp]; ring_nf

lemma hp_two (i) : hp L i + hp L i ∈ L.lattice := by
  fin_cases i
  · convert L.ω₁_mem_lattice using 1; simp [hp]
  · convert L.ω₂_mem_lattice using 1; simp [hp]
  · convert L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice using 1; simp [hp]

lemma hp_ne {i j} (h : i ≠ j) : hp L j - hp L i ∉ L.lattice := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl h
  · convert half L (-1/2) (1/2) (by norm_num) using 1; simp [hp]; ring_nf
  · convert half L 0 (1/2) (by norm_num) using 1; simp [hp]; ring_nf
  · convert half L (1/2) (-1/2) (by norm_num) using 1; simp [hp]; ring_nf
  · convert half L (1/2) 0 (by norm_num) using 1; simp [hp]; ring_nf
  · convert half L 0 (-1/2) (by norm_num) using 1; simp [hp]; ring_nf
  · convert half L (-1/2) 0 (by norm_num) using 1; simp [hp]; ring_nf

theorem torus : Good (cubic L) ∧ ∃ x y : Tor L.lattice → OnePoint ℂ, Model (kum 2 (cubic L)) x y := by
  classical
  obtain ⟨U, V, hU, nU, hV, nV, eU, eV, nc, hd, r2⟩ := weierstrass L
  have r0 p : ram U p ≠ 0 := (ram_pos hU nc p).ne'
  have c0 : cubic L ≠ 0 := fun e => by have := cubic_degree L; rw [e] at this; simp at this
  -- the values at the half periods are the three zeros
  have inj : Function.Injective fun i => ℘[L] (hp L i) := fun i j e => by
    by_contra ne
    have := only hd r0 (r2 _ (hp_out L i) (hp_two L i)) (q := proj L.lattice (hp L j))
      (by rw [eU _ (hp_out L i), eU _ (hp_out L j)]; exact congrArg _ e.symm)
    exact hp_ne L (Ne.symm ne) (proj_eq.mp this)
  have sub : Finset.univ.image (fun i => ℘[L] (hp L i)) ⊆ (cubic L).roots.toFinset := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    rw [Multiset.mem_toFinset, mem_roots c0, IsRoot, cubic_eval]
    exact (Elliptic.Equation.halfRoot L _ (hp_out L i) (hp_two L i)).2
  have cd : (Finset.univ.image fun i => ℘[L] (hp L i)).card = 3 := by
    rw [Finset.card_image_of_injective _ inj]; rfl
  have c1 := Multiset.toFinset_card_le (cubic L).roots
  have c2 := (cubic L).card_roots'
  have c3 := Finset.card_le_card sub
  have dg := cubic_degree L
  have all := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨⟨by omega, by omega⟩, U, V, ?_⟩
  have ex (p) (h : p ∉ ({proj L.lattice 0} : Set (Tor L.lattice))) :
      ∃ z ∉ L.lattice, p = proj L.lattice z := by
    obtain ⟨z, rfl⟩ := proj_surj p
    exact ⟨z, fun hz => h (proj_eq.mpr (by simpa using hz)), rfl⟩
  have out {z} (hz : z ∉ L.lattice) : proj L.lattice z ∉ ({proj L.lattice 0} : Set (Tor L.lattice)) :=
    fun h => hz (by simpa using proj_eq.mp (Eq.symm h))
  have neg {z} (hz : z ∉ L.lattice) : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
  have onto (z) (hz : z ∉ L.lattice) : ℘'[L] z ^ 2 = (cubic L).eval (℘[L] z) := by
    rw [cubic_eval]; exact L.derivWeierstrassP_sq z hz
  refine mk_model hU nU hV nV (finite_singleton (proj L.lattice 0)) (fun p h => ?_) (fun p h => ?_)
    ?_ ?_
  · obtain ⟨z, hz, rfl⟩ := ex p h; rw [eU z hz, eV z hz]; simp
  · obtain ⟨z, hz, rfl⟩ := ex p h
    rw [eU z hz, eV z hz, toC_coe, toC_coe, kum_eval, onto z hz, sub_self]
  · intro p h q h' e
    obtain ⟨z, hz, rfl⟩ := ex p h; obtain ⟨w, hw, rfl⟩ := ex q h'
    simp only [eU z hz, eV z hz, eU w hw, eV w hw, toC_coe, Prod.mk.injEq] at e
    by_contra ne
    have en : U (proj L.lattice (-z)) = U (proj L.lattice z) := by
      rw [eU z hz, eU _ (neg hz), L.weierstrassP_neg]
    have eq : U (proj L.lattice w) = U (proj L.lattice z) := by rw [eU z hz, eU w hw, e.1]
    -- `z` is not a half period
    have nh : z + z ∉ L.lattice := fun h2 => ne (only hd r0 (r2 z hz h2) eq).symm
    have n1 : proj L.lattice (-z) ≠ proj L.lattice z := fun h => nh (by
      simpa using proj_eq.mp h)
    have wz : proj L.lattice w = proj L.lattice (-z) := by
      by_contra n2
      exact no_three hd r0 (Ne.symm ne) n2 (Ne.symm n1) (by rw [eq, en]) (by rw [en])
    have dz : ℘'[L] z = 0 := by
      have a : V (proj L.lattice w) = V (proj L.lattice (-z)) := by rw [wz]
      rw [eV w hw, eV _ (neg hz), L.derivWeierstrassP_neg, ← e.2, OnePoint.coe_eq_coe] at a
      exact CharZero.eq_neg_self_iff.mp a
    have m : ℘[L] z ∈ (cubic L).roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots c0, IsRoot, ← onto z hz, dz, zero_pow two_ne_zero]
    rw [← all] at m
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp m
    have := only hd r0 (r2 _ (hp_out L i) (hp_two L i)) (q := proj L.lattice z)
      (by rw [eU _ (hp_out L i), eU z hz]; exact congrArg _ hi.symm)
    have k := proj_eq.mp this
    refine nh ?_
    have := L.lattice.sub_mem (hp_two L i) (L.lattice.add_mem k k)
    rwa [show hp L i + hp L i - (hp L i - z + (hp L i - z)) = z + z by ring] at this
  · convert finite_empty
    refine eq_empty_of_forall_notMem ?_
    rintro ⟨a, b⟩ ⟨hc, hn⟩
    have hc : (kum 2 (cubic L)).evalEval a b = 0 := hc
    rw [kum_eval, sub_eq_zero] at hc
    obtain ⟨-, sur, -⟩ := stepTwo hU nc
    obtain ⟨p, hp⟩ := sur a
    obtain ⟨p', hp'⟩ := sur OnePoint.infty
    obtain ⟨z, rfl⟩ := proj_surj p
    have hz : z ∉ L.lattice := fun hz => by
      obtain ⟨z', rfl⟩ := proj_surj p'
      by_cases h' : z' ∈ L.lattice
      · have : proj L.lattice z = proj L.lattice z' := proj_eq.mpr (L.lattice.sub_mem h' hz)
        rw [this, hp'] at hp; exact OnePoint.infty_ne_coe _ hp
      · rw [eU z' h'] at hp'; exact OnePoint.coe_ne_infty _ hp'
    rw [eU z hz, OnePoint.coe_eq_coe] at hp
    have := onto z hz
    rw [hp, ← hc] at this
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with k | k
    · exact hn ⟨_, out hz, by simp [eU z hz, eV z hz, hp, k]⟩
    · exact hn ⟨_, out (neg hz), by
        simp [eU _ (neg hz), eV _ (neg hz), L.weierstrassP_neg, L.derivWeierstrassP_neg, hp, k]⟩

end
end Arche.Lessons.RiemannSurfaces.HyperellipticCubic
