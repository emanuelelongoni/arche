import Arche.Lessons.KTheory.Sphere

/-! `x.top.bundles.split-sphere.solution`: sums and tensor squares of bundles over `S²`. -/

namespace Arche.Lessons.KTheory.SplitSphere
open VectorBundles.Shared VectorBundles.Shared.VBundle VectorBundles.Clutching Shared
  Arche.Lessons.KTheory.Ring Sphere

/-- For each `n` there is a line bundle of degree `n`, unique up to isomorphism. -/
theorem exists_line (n : ℤ) : (∃ L : Bun (Sph 2), rk L = 1 ∧ degree L = n) ∧
    ∀ L L' : Bun (Sph 2), rk L = 1 ∧ degree L = n → rk L' = 1 ∧ degree L' = n → Isom L L' := by
  obtain ⟨g, hg⟩ := exists_gdeg 0 n
  exact ⟨⟨clutch g, rk_eq (clutch_rank g), (degree_eq (Isom.refl _)).trans hg⟩, fun L L' h h' =>
    (isom_iff_rank_degree L L').2 ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩⟩

variable {L : ℤ → Bun (Sph 2)} (hL : ∀ n, rk (L n) = 1 ∧ degree (L n) = n)
include hL

/-- Part (a): both sides have the rank `2`, and the degrees are `a + b` and `c + d`. -/
theorem sums (a b c d : ℤ) : Isom ((L a).sum (L b)) ((L c).sum (L d)) ↔ a + b = c + d := by
  rw [isom_iff_rank_degree]
  simp only [rk_sum, degree_sum, (hL _).1, (hL _).2, true_and]

/-- Part (b): the right side has the rank `4` and the degree `s = a + b + c + d`. -/
theorem squares (a b c d : ℤ) :
    (∃ E : Bun (Sph 2), Isom (tensor E E) ((((L a).sum (L b)).sum (L c)).sum (L d))) ↔
      4 ∣ a + b + c + d := by
  constructor
  · rintro ⟨E, h⟩
    obtain ⟨h1, h2⟩ := (isom_iff_rank_degree _ _).1 h
    simp only [rk_sum, degree_sum, rk_tensor, degree_tensor, (hL _).1, (hL _).2] at h1 h2
    have hk : rk E = 2 := by nlinarith [Nat.zero_le (rk E)]
    rw [hk] at h2
    exact ⟨degree E, by push_cast at h2; linarith⟩
  · rintro ⟨e, he⟩
    refine ⟨(L e).sum (L 0), (isom_iff_rank_degree _ _).2 ⟨?_, ?_⟩⟩
    · simp only [rk_sum, rk_tensor, (hL _).1]
    · simp only [rk_sum, degree_sum, degree_tensor, (hL _).1, (hL _).2]
      push_cast; linarith

omit hL in
/-- `x.top.bundles.split-sphere.solution`: the parts (a) and (b), for line bundles `L_n` of degree
`n`, which exist and are unique up to isomorphism. -/
theorem solution :
    (∀ n : ℤ, (∃ L : Bun (Sph 2), rk L = 1 ∧ degree L = n) ∧
      ∀ L L' : Bun (Sph 2), rk L = 1 ∧ degree L = n → rk L' = 1 ∧ degree L' = n → Isom L L') ∧
    ∀ L : ℤ → Bun (Sph 2), (∀ n, rk (L n) = 1 ∧ degree (L n) = n) →
      (∀ a b c d : ℤ, Isom ((L a).sum (L b)) ((L c).sum (L d)) ↔ a + b = c + d) ∧
      ∀ a b c d : ℤ,
        (∃ E : Bun (Sph 2), Isom (tensor E E) ((((L a).sum (L b)).sum (L c)).sum (L d))) ↔
          4 ∣ a + b + c + d :=
  ⟨exists_line, fun _ hL => ⟨sums hL, squares hL⟩⟩

end Arche.Lessons.KTheory.SplitSphere
