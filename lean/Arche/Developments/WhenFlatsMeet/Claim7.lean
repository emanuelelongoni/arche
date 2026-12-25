import Arche.Lessons.First.G1Affine.Equations

set_option autoImplicit false

namespace Arche.Developments.WhenFlatsMeet.Claim7

/-!
Certificate for the claim `m7` of `dev.geo.affine.meet.when-flats-meet`, stated in the section "Every
flat has equations". `K^n` is `Fin n → K`, a space of points over itself. `flat P W` is the flat
`P + W`, defined in the certificate of `geo.affine.meet`. That every flat has equations is the
certificate of `geo.affine.equations`, which is used here.
-/

open Module Arche.Lessons.First.G1Affine.Meet Arche.Lessons.First.G1Affine.Equations

section
variable {K : Type*} [Field K] {n : ℕ}

/-- The left side `a_1 x_1 + ... + a_n x_n` of an equation. -/
def leftSide (a : Fin n → K) : (Fin n → K) →ₗ[K] K where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The solutions of the equation `a_1 x_1 + ... + a_n x_n = b`. -/
def hyperplane (a : Fin n → K) (b : K) : Set (Fin n → K) := {x | ∑ i, a i * x i = b}

/-- An equation in which some coefficient is not 0 has a solution. -/
theorem exists_solution {a : Fin n → K} (ha : a ≠ 0) (b : K) : ∃ x, leftSide a x = b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  refine ⟨Pi.single i ((a i)⁻¹ * b), ?_⟩
  change ∑ j, a j * (Pi.single i ((a i)⁻¹ * b) : Fin n → K) j = b
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, mul_inv_cancel_left₀ hi]

theorem finrank_ker {a : Fin n → K} (ha : a ≠ 0) :
    finrank K (LinearMap.ker (leftSide a)) + 1 = n := by
  have h := LinearMap.finrank_range_add_finrank_ker (leftSide a)
  rw [LinearMap.range_eq_top.2 (exists_solution ha), finrank_top, finrank_self, finrank_fin_fun] at h
  omega

theorem hyperplane_eq {a Q : Fin n → K} {b : K} (hQ : leftSide a Q = b) :
    hyperplane a b = flat Q (LinearMap.ker (leftSide a)) := by
  ext x
  rw [mem_flat, LinearMap.mem_ker, vsub_eq_sub, map_sub, hQ, sub_eq_zero]
  rfl

/-- The first possibility: `U + W` is larger than `W`, so it is everything. -/
theorem cuts {P Q : Fin n → K} {U W : Submodule K (Fin n → K)} (hW : finrank K W + 1 = n)
    (h : ¬ U ≤ W) :
    U ⊔ W = ⊤ ∧ (flat P U ∩ flat Q W).Nonempty ∧ finrank K ↥(U ⊓ W) + 1 = finrank K U := by
  have h1 := Submodule.finrank_lt_finrank_of_lt (right_lt_sup.2 h)
  have h2 := Submodule.finrank_le (U ⊔ W)
  rw [finrank_fin_fun] at h2
  have h3 : U ⊔ W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun]; omega)
  have h4 := finrank_sum U W
  exact ⟨h3, meet_of_sup_eq_top P Q h3, by omega⟩

/-- The second possibility: from a common point, the flat goes only in directions of `W`. -/
theorem nothing_new {P Q : Fin n → K} {U W : Submodule K (Fin n → K)} (h : U ≤ W)
    (hm : (flat P U ∩ flat Q W).Nonempty) : flat P U ⊆ flat Q W := by
  obtain ⟨R, hR⟩ := hm
  rw [flat_eq_of_mem hR.1, flat_eq_of_mem hR.2]
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, h hu, rfl⟩

/-- Count equations: `U` has `n - dim U` equations and `W` has `n - dim W`, and together they lower the
dimension at most by their number. -/
theorem count_equations (U W : Submodule K (Fin n → K)) :
    finrank K U + finrank K W ≤ finrank K ↥(U ⊓ W) + n := by
  obtain ⟨A, b, hA⟩ := enough_equations 0 U
  obtain ⟨B, c, hB⟩ := enough_equations 0 W
  have hU : U = nullSpace A :=
    direction_unique (hA.trans (solutions_eq_flat A b (hA ▸ self_mem_flat 0 U)))
  have hW : W = nullSpace B :=
    direction_unique (hB.trans (solutions_eq_flat B c (hB ▸ self_mem_flat 0 W)))
  -- all equations together
  let f := A.mulVecLin.prod B.mulVecLin
  have hker : LinearMap.ker f = U ⊓ W := by
    conv_rhs => rw [hU, hW]
    exact LinearMap.ker_prod _ _
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_le (LinearMap.range f)
  have h3 := Submodule.finrank_le U
  have h4 := Submodule.finrank_le W
  rw [hker, finrank_fin_fun] at h1
  rw [finrank_prod, finrank_fin_fun, finrank_fin_fun] at h2
  rw [finrank_fin_fun] at h3 h4
  omega

end

/-- The claim `m7`. -/
theorem certificate (K : Type*) [Field K] (n : ℕ) (P : Fin n → K)
    (U : Submodule K (Fin n → K)) :
    -- one linear equation in which not all coefficients are 0; `H` is the set of its solutions
    (∀ (a : Fin n → K) (b : K), a ≠ 0 →
      -- `H` is a flat of dimension `n - 1`
      (∃ (Q : Fin n → K) (W : Submodule K (Fin n → K)),
        {x : Fin n → K | ∑ i, a i * x i = b} = flat Q W ∧ finrank K W + 1 = n) ∧
      ∀ (Q : Fin n → K) (W : Submodule K (Fin n → K)),
        {x : Fin n → K | ∑ i, a i * x i = b} = flat Q W →
        -- if `U` is not contained in `W`, then `U + W` is everything, the flats meet, and the
        -- equation takes one dimension
        (¬ U ≤ W → U ⊔ W = ⊤ ∧
          (∃ R, flat P U ∩ {x | ∑ i, a i * x i = b} = flat R (U ⊓ W)) ∧
          finrank K ↥(U ⊓ W) + 1 = finrank K U) ∧
        -- if `U` is contained in `W` and the flats meet, `F` lies inside `H`
        (U ≤ W → (flat P U ∩ {x | ∑ i, a i * x i = b}).Nonempty →
          flat P U ⊆ {x | ∑ i, a i * x i = b}) ∧
        -- otherwise they have no common point
        (U ≤ W → ¬ flat P U ⊆ {x | ∑ i, a i * x i = b} →
          flat P U ∩ {x | ∑ i, a i * x i = b} = ∅)) ∧
    -- two flats with a common point: the dimension of the intersection is at least `d + e - n`
    ∀ (Q : Fin n → K) (W : Submodule K (Fin n → K)), (flat P U ∩ flat Q W).Nonempty →
      ∃ (R : Fin n → K) (D : Submodule K (Fin n → K)), flat P U ∩ flat Q W = flat R D ∧
        finrank K U + finrank K W ≤ finrank K D + n := by
  refine ⟨fun a b ha => ?_, fun Q W ⟨R, hR⟩ => ⟨R, U ⊓ W, inter_eq hR.1 hR.2, count_equations U W⟩⟩
  obtain ⟨S, hS⟩ := exists_solution ha b
  have hH : {x : Fin n → K | ∑ i, a i * x i = b} = flat S (LinearMap.ker (leftSide a)) :=
    hyperplane_eq hS
  refine ⟨⟨S, _, hH, finrank_ker ha⟩, fun Q W h => ?_⟩
  have hW : finrank K W + 1 = n := by
    rw [direction_unique (h.symm.trans hH)]
    exact finrank_ker ha
  rw [h]
  refine ⟨fun hU => ?_, nothing_new, fun hU hF => ?_⟩
  · obtain ⟨h1, ⟨R, hR⟩, h3⟩ := cuts (P := P) (Q := Q) hW hU
    exact ⟨h1, ⟨R, inter_eq hR.1 hR.2⟩, h3⟩
  · exact Set.not_nonempty_iff_eq_empty.1 fun hm => hF (nothing_new hU hm)

end Arche.Developments.WhenFlatsMeet.Claim7
