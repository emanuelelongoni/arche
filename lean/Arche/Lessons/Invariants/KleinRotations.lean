import Arche.Lessons.Invariants.KleinVertices
namespace Arche.Lessons.Invariants.KleinRotations
noncomputable section
open Matrix Arche.Lessons.Invariants.KleinGroup Arche.Lessons.Invariants.KleinSphere
open Arche.Lessons.Invariants.KleinVertices
open scoped ComplexConjugate

/-! ### The rotation group of the icosahedron -/

lemma R_pt (g : G) {i j : Fin 12} (h : g.1 • pt i = pt j) :
    (R g).1.mulVec (sphere (KleinGroup.vec i)) = sphere (KleinGroup.vec j) := by
  rw [← sphere_act]
  rw [pt, pt, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact (smul_ne_zero_iff_ne g.1).mpr (vec_ne i) ha.symm
  have ha : a • KleinGroup.vec j = g.1.val.mulVec (KleinGroup.vec i) := ha
  rw [← ha, sphere_smul this]

lemma R_inv_pt (g : G) {i j : Fin 12} (h : g.1 • pt i = pt j) :
    (R g)⁻¹.1.mulVec (sphere (KleinGroup.vec j)) = sphere (KleinGroup.vec i) := by
  rw [← R_pt g h, Matrix.mulVec_mulVec]
  have : (R g)⁻¹.1 * (R g).1 = 1 := by
    change ((R g)⁻¹ * R g).1 = 1
    rw [inv_mul_cancel]; rfl
  rw [this, Matrix.one_mulVec]

/-- The powers of `A` fix `∞` and turn the ring of its neighbours. -/
lemma A_pow (k : ℕ) : matA ^ k • pt 0 = pt 0 ∧
    ∀ h : k < 5, matA ^ k • pt 2 = pt ⟨2 + k, by omega⟩ := by
  induction k with
  | zero => exact ⟨by rw [pow_zero, one_smul], fun _ => by rw [pow_zero, one_smul]; rfl⟩
  | succ k ih =>
    refine ⟨by rw [pow_succ', mul_smul, ih.1, A_pt]; rfl, fun h => ?_⟩
    rw [pow_succ', mul_smul, ih.2 (by omega), A_pt]
    congr 1
    have : k < 4 := by omega
    interval_cases k <;> rfl

lemma R_vertices (g : G) : (R g).1.mulVec '' vertices = vertices := by
  have sub (g : G) : (R g).1.mulVec '' vertices ⊆ vertices := by
    rw [vertices_eq]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, h, -⟩ := π_rel g i
    exact ⟨j, (R_pt g h).symm⟩
  refine (sub g).antisymm fun x hx => ?_
  refine ⟨(R g⁻¹).1.mulVec x, sub g⁻¹ ⟨x, hx, rfl⟩, ?_⟩
  rw [Matrix.mulVec_mulVec]
  have : (R g).1 * (R g⁻¹).1 = 1 := by
    change (R g * R g⁻¹).1 = 1
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  rw [this, Matrix.one_mulVec]

/-- `G` moves `∞` to all vertices. -/
lemma transitive (i : Fin 12) : ∃ g : G, g.1 • pt 0 = pt i := by
  obtain ⟨g, hg⟩ : ∃ g : G, (π g).1 ∘ cyc 0 = cyc i ∘ (π g).1 := by
    have key : ∀ i, ∃ t : Equiv.Perm (Fin 5), Equiv.Perm.sign t = 1 ∧ ∀ x, t (cyc 0 x) = cyc i (t x) := by
      decide +kernel
    obtain ⟨t, ht, h⟩ := key i
    obtain ⟨g, hg⟩ := π_surjective ⟨t, Equiv.Perm.mem_alternatingGroup.mpr ht⟩
    exact ⟨g, by rw [hg]; exact funext h⟩
  obtain ⟨j, h1, h2⟩ := π_rel g 0
  refine ⟨g, ?_⟩
  rw [h1]
  congr 1
  apply cyc_injective
  funext x
  obtain ⟨y, rfl⟩ := (π g).1.surjective x
  rw [← h2]
  exact congrFun hg y

/-- A rotation that fixes the north pole and a point with a coordinate `x ≠ 0`, `y = 0` is `1`. -/
lemma rigid {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (h1 : M.mulVec ![0, 0, 1] = ![0, 0, 1]) {x z : ℝ} (hx : x ≠ 0)
    (h2 : M.mulVec ![x, 0, z] = ![x, 0, z]) : M = 1 := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff'] at hM
  obtain ⟨ho, hd⟩ := hM
  have a (i : Fin 3) := congrFun h1 i
  have b (i : Fin 3) := congrFun h2 i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two,
    mul_zero, zero_add, add_zero] at a b
  have a0 : M 0 2 = 0 := by simpa using a 0
  have a1 : M 1 2 = 0 := by simpa using a 1
  have a2 : M 2 2 = 1 := by simpa using a 2
  have b0 : M 0 0 = 1 := by
    have := b 0; simp [a0] at this; exact mul_right_cancel₀ hx (this.trans (one_mul x).symm)
  have b1 : M 1 0 = 0 := by
    have := b 1; simp [a1] at this; exact this.resolve_right hx
  have b2 : M 2 0 = 0 := by
    have := b 2; simp [a2] at this; exact this.resolve_right hx
  have o (i j : Fin 3) := congrFun (congrFun ho i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_three] at o
  have c0 : M 0 1 = 0 := by have := o 0 1; simpa [b0, b1, b2] using this
  have c2 : M 2 1 = 0 := by have := o 2 1; simpa [a0, a1, a2] using this
  have c1 : M 1 1 = 1 := by
    rw [Matrix.det_fin_three] at hd
    simpa [a0, a1, a2, b0, b1, b2, c0, c2] using hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a0, a1, a2, b0, b1, b2, c0, c1, c2]

/-- `G / {1, -1}` is the whole rotation group of the icosahedron: a rotation that preserves the
vertices agrees with an element of `G` at `∞` and at a neighbour of `∞`. -/
lemma range_R (r : specialOrthogonalGroup (Fin 3) ℝ) :
    r ∈ R.range ↔ r.1.mulVec '' vertices = vertices := by
  constructor
  · rintro ⟨g, rfl⟩; exact R_vertices g
  intro hr
  have S0 : sphere (KleinGroup.vec 0) = ![0, 0, 1] := sphere_inf
  have S2 : sphere (KleinGroup.vec 2) = ![(τ + 2)⁻¹ * (-2 * τ), 0, (τ + 2)⁻¹ * τ] := by
    change sphere ![ε ^ 0 * (ε ^ 2 + ε ^ 3), 1] = _
    rw [sphere_v]
    ext i; fin_cases i <;> simp
  have t2 : 0 < (τ + 2)⁻¹ := inv_pos.mpr (by have := tau_pos; positivity)
  have mem (i : Fin 12) : sphere (KleinGroup.vec i) ∈ vertices := by rw [vertices_eq]; exact ⟨i, rfl⟩
  -- move `∞` back
  obtain ⟨i, hi⟩ : ∃ i, sphere (KleinGroup.vec i) = r.1.mulVec (sphere (KleinGroup.vec 0)) := by
    have : r.1.mulVec (sphere (KleinGroup.vec 0)) ∈ vertices := by rw [← hr]; exact ⟨_, mem 0, rfl⟩
    rwa [vertices_eq] at this
  obtain ⟨g, hg⟩ := transitive i
  let r' := (R g)⁻¹ * r
  have fix0 : r'.1.mulVec ![0, 0, 1] = ![0, 0, 1] := by
    change ((R g)⁻¹.1 * r.1).mulVec _ = _
    rw [← S0, ← Matrix.mulVec_mulVec, ← hi, R_inv_pt g hg]
  have pres (x : Fin 3 → ℝ) (hx : x ∈ vertices) : r'.1.mulVec x ∈ vertices := by
    change ((R g)⁻¹.1 * r.1).mulVec _ ∈ _
    rw [← Matrix.mulVec_mulVec, ← map_inv, ← R_vertices g⁻¹]
    exact ⟨_, by rw [← hr]; exact ⟨x, hx, rfl⟩, rfl⟩
  -- the height over the equator is preserved
  have height (x : Fin 3 → ℝ) : r'.1.mulVec x 2 = x 2 := by
    have ho := r'.2
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff'] at ho
    have o (i j : Fin 3) := congrFun (congrFun ho.1 i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at o
    have a (i : Fin 3) := congrFun fix0 i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two,
      mul_zero, zero_add, add_zero] at a
    have a0 : r'.1 0 2 = 0 := by simpa using a 0
    have a1 : r'.1 1 2 = 0 := by simpa using a 1
    have a2 : r'.1 2 2 = 1 := by simpa using a 2
    have c0 : r'.1 2 0 = 0 := by have := o 2 0; simpa [a0, a1, a2] using this
    have c1 : r'.1 2 1 = 0 := by have := o 2 1; simpa [a0, a1, a2] using this
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, a2, c0, c1]
  -- so the neighbour goes to a neighbour, and a power of `A` moves it back
  obtain ⟨j, hj⟩ : ∃ j, sphere (KleinGroup.vec j) = r'.1.mulVec (sphere (KleinGroup.vec 2)) := by
    have := pres _ (mem 2)
    rwa [vertices_eq] at this
  have hz := height (sphere (KleinGroup.vec 2))
  rw [← hj, S2] at hz
  have hz : sphere (KleinGroup.vec j) 2 = (τ + 2)⁻¹ * τ := hz
  have t0 := tau_pos
  have near : (τ + 2)⁻¹ * τ < 1 := by
    rw [inv_mul_lt_iff₀ (by positivity)]; linarith
  have pos : 0 < (τ + 2)⁻¹ * τ := mul_pos t2 t0
  obtain ⟨k, hk, ek⟩ : ∃ k, ∃ h : k < 5, j = ⟨2 + k, by omega⟩ := by
    rcases vec_cases j with ⟨-, e⟩ | ⟨-, e⟩ | ⟨k, hk, hj, -⟩ | ⟨k, hk, -, e⟩
    · rw [e, sphere_inf] at hz
      have hz : (1 : ℝ) = _ := hz
      linarith
    · rw [e, sphere_zero] at hz
      have hz : (-1 : ℝ) = _ := hz
      linarith
    · exact ⟨k, hk, Fin.ext hj⟩
    · rw [e, sphere_w] at hz
      have hz : (τ + 2)⁻¹ * -τ = (τ + 2)⁻¹ * τ := hz
      linarith
  subst ek
  let a : G := ⟨matA ^ k, G.pow_mem A_mem k⟩
  have one : ((R a)⁻¹ * r').1 = 1 := by
    apply rigid ((R a)⁻¹ * r').2 (x := (τ + 2)⁻¹ * (-2 * τ)) (z := (τ + 2)⁻¹ * τ)
    · change ((R a)⁻¹.1 * r'.1).mulVec _ = _
      rw [← Matrix.mulVec_mulVec, fix0, ← S0]
      exact R_inv_pt a (A_pow k).1
    · exact mul_ne_zero t2.ne' (by linarith)
    · change ((R a)⁻¹.1 * r'.1).mulVec _ = _
      rw [← S2, ← Matrix.mulVec_mulVec, ← hj]
      exact R_inv_pt a ((A_pow k).2 hk)
  have one : (R a)⁻¹ * ((R g)⁻¹ * r) = 1 := Subtype.ext one
  refine ⟨g * a, ?_⟩
  rw [map_mul]
  rw [inv_mul_eq_one, eq_inv_mul_iff_mul_eq] at one
  exact one

end
end Arche.Lessons.Invariants.KleinRotations
