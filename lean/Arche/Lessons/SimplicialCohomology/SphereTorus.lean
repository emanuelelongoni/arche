import Arche.Lessons.SimplicialCohomology.TorusHomology

/-! Simplicial maps from a complex without first homology to the torus with seven vertices are zero
on `H₂`, and there is a simplicial map from this torus to the border of a tetrahedron that is not. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.SphereTorus
open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared CupFormula TorusProducts
  TorusHomology

section line
variable {R : Type} [CommRing R]
/-- The coefficients of a cycle: the edges of the kind `+3` give `a i + b i = 0`, and those of the
kind `+1` give `a j + b (j-2) = 0`. So every cycle is a multiple of `z`. -/
lemma multiple (x : (chains R torus).X 2) (hx : (chains R torus).bd 1 x = 0) :
    ∃ r : R, x = r • z R := by
  obtain ⟨b, h₁, h₂⟩ := triangles R
  let W (w : Fin 7 → Fin 7 → R) : (chains R torus).Co 1 := values cyclic 1 fun l => match l with
    | [a, b] => w a b
    | _ => 0
  have hW : ∀ w a b (hK : [a, b].toFinset ∈ torus.faces), step a b →
      W w (sx R [a, b] rfl hK) = w a b := fun w a b hK h =>
    values_sx cyclic _ [a, b] rfl hK (by simpa using h)
  let a i := b.repr x (.inl i)
  let c i := b.repr x (.inr i)
  have ex : x = ∑ i, a i • sx R [i, i+1, i+3] rfl (first_face i) +
      ∑ i, c i • sx R [i, i+2, i+3] rfl (second_face i) := by
    rw [← b.sum_repr x, Fintype.sum_sum_type]
    simp only [h₁, h₂, a, c]
  have eq : ∀ w : Fin 7 → Fin 7 → R, ∑ i, a i * (w (i+1) (i+3) - w i (i+3) + w i (i+1)) +
      ∑ i, c i * (w (i+2) (i+3) - w i (i+3) + w i (i+2)) = 0 := by
    intro w
    have h := congrArg (W w) hx
    rw [ex, map_zero, map_add, map_add, map_sum, map_sum, map_sum, map_sum] at h
    rw [← h]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
      obtain ⟨_, _, _, _, _, k1, k2, k3, k4, k5⟩ := kinds i
    · rw [map_smul, map_smul, bd_triangle, map_add, map_sub, hW _ _ _ _ k4, hW _ _ _ _ k3,
        hW _ _ _ _ k1, smul_eq_mul]
    · rw [map_smul, map_smul, bd_triangle, map_add, map_sub, hW _ _ _ _ k5, hW _ _ _ _ k3,
        hW _ _ _ _ k2, smul_eq_mul]
  have three : ∀ j, c j = - a j := by
    intro j
    have h := eq fun u v => if u = j ∧ v = j+3 then 1 else 0
    simp only [Fin.sum_univ_seven] at h
    fin_cases j <;> simp at h ⊢ <;> linear_combination -h
  have one : ∀ j, a (j+2) = a j := by
    intro j
    have h := eq fun u v => if u = j+2 ∧ v = j+3 then 1 else 0
    simp only [Fin.sum_univ_seven, three] at h
    fin_cases j <;> simp at h ⊢ <;> linear_combination h
  have all : ∀ j, a j = a 0 := by
    have h0 := one 0; have h2 := one 2; have h4 := one 4; have h6 := one 6
    have h1 := one 1; have h3 := one 3
    simp only [Fin.isValue, Fin.reduceAdd, zero_add] at h0 h1 h2 h3 h4 h6
    intro j
    fin_cases j <;> simp_all
  refine ⟨a 0, ?_⟩
  rw [ex, z, smul_sub, Finset.smul_sum, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [three, all, neg_smul]

/-- `H²(T)` over a field with `7 ≠ 0` is spanned by one product of classes of degree 1. -/
lemma spanned (R : Type) [Field R] (h7 : (7 : R) ≠ 0) (o : Directions torus)
    (y : (chains R torus).HC 2) :
    ∃ r : R, r • prod o (show 1 + 1 = 2 from rfl) (Cx.ccl (f R)) (Cx.ccl (g R)) = y := by
  let zz : (chains R torus).Z 2 := ⟨z R, LinearMap.mem_ker.mpr z_cycle⟩
  have span : ∀ x : (chains R torus).H 2, ∃ r : R, r • Cx.hcl zz = x := by
    intro x
    obtain ⟨t, rfl⟩ := Cx.hcl_onto x
    obtain ⟨r, hr⟩ := multiple t.val (LinearMap.mem_ker.mp t.property)
    exact ⟨r, congrArg Cx.hcl (Subtype.ext hr.symm : r • zz = t)⟩
  let D := Universal.dual (chains R torus) 2
  let p := prod o (show 1 + 1 = 2 from rfl) (Cx.ccl (f R)) (Cx.ccl (g R))
  have hp : D p (Cx.hcl zz) ≠ 0 := by
    intro h
    refine product_torus h7 o (D.injective ?_)
    rw [map_zero]
    refine LinearMap.ext fun x => ?_
    obtain ⟨r, rfl⟩ := span x
    change D p (r • Cx.hcl zz) = 0
    rw [map_smul, h, smul_zero]
  refine ⟨D y (Cx.hcl zz) / D p (Cx.hcl zz), D.injective (LinearMap.ext fun x => ?_)⟩
  obtain ⟨r, rfl⟩ := span x
  change D ((D y (Cx.hcl zz) / D p (Cx.hcl zz)) • p) (r • Cx.hcl zz) = D y (r • Cx.hcl zz)
  rw [map_smul D, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
end line

/-- Step 1. -/
theorem to_torus {V : Type} [Finite V] [LinearOrder V] (S : Complex V)
    (hS : Subsingleton (H ℚ S false 2)) (φ : V → Fin 7) (hφ : IsMap S torus φ)
    (x : H ℚ S false 3) : Boundary.induced ℚ hφ false 3 x = 0 := by
  apply (bridge ℚ torus 2).injective
  rw [bridge_induced, map_zero]
  generalize bridge ℚ S 2 x = w
  -- `H¹(S) = 0`
  have none := Universal.trivial_cohomology ℚ S 1 hS
  -- `φ* = 0` on `H²`
  have pull : ∀ y : (chains ℚ torus).HC 2, (pushHom hφ).onHC 2 y = 0 := by
    intro y
    obtain ⟨r, rfl⟩ := spanned ℚ (by norm_num) cyclic y
    rw [map_smul, Cup.natural hφ cyclic (ofOrder S), none ((pushHom hφ).onHC 1 _), map_zero,
      LinearMap.zero_apply, smul_zero]
  -- all classes of `H²(T)` vanish on the image
  obtain ⟨ζ, rfl⟩ := Cx.hcl_onto w
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun F => ?_
  obtain ⟨y, rfl⟩ := (Universal.dual (chains ℚ torus) 2).surjective F
  obtain ⟨c, rfl⟩ := Cx.ccl_onto y
  obtain ⟨u, hu⟩ := (Cx.ccl_zero _).mp (((pushHom hφ).onHC_cl c).symm.trans (pull _))
  change c.val ((pushHom hφ).f 2 ζ.val) = 0
  have e := LinearMap.congr_fun hu ζ.val
  rw [Cx.δ_apply, LinearMap.mem_ker.mp ζ.property, map_zero] at e
  exact e.symm

/-- The border of the tetrahedron. -/
def tetrahedron : Complex (Fin 4) := Cone.shell Finset.univ Finset.univ_nonempty

/-- The vertices `0,1,3` of one triangle go to `0,1,2`, all others to `3`. -/
def ψ : Fin 7 → Fin 4 := ![0, 1, 3, 2, 3, 3, 3]

lemma small {s : Finset (Fin 4)} (h : s.card ≤ 3) : s ∈ tetrahedron.faces :=
  Finset.ssubset_univ_iff.mpr fun e => by rw [e] at h; simp at h

lemma ψ_map : IsMap torus tetrahedron ψ := fun _ hs =>
  small (Finset.card_image_le.trans (torus_small hs))

/-- The image of the cycle of all triangles. Only `{0,1,3}` is mapped onto `{0,1,2}`. Three more
triangles are mapped onto the other three sides of the tetrahedron, and the other ten have two
vertices with the same image. -/
lemma image (R : Type) [CommRing R] : push R ψ (z R).val =
    word R [0, 1, 2] - (word R [0, 3, 2] + word R [1, 2, 3] + word R [3, 0, 1]) := by
  have zv : (z R).val = ∑ i, word R [i, i+1, i+3] - ∑ i, word R [i, i+2, i+3] := by
    change (∑ i, _ : (chains R torus).X 2).val - (∑ i, _ : (chains R torus).X 2).val = _
    rw [sum_val, sum_val]; rfl
  have one : ∀ i : Fin 7, i ≠ 0 → word R ([i, i+1, i+3].map ψ) = 0 := fun i h =>
    word_zero R ((by decide : ∀ i : Fin 7, i ≠ 0 → ¬ ([i, i+1, i+3].map ψ).Nodup) i h)
  have two : ∀ i : Fin 7, i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 5 → word R ([i, i+2, i+3].map ψ) = 0 := fun i h =>
    word_zero R ((by decide : ∀ i : Fin 7, i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 5 →
      ¬ ([i, i+2, i+3].map ψ).Nodup) i h)
  rw [zv, map_sub, map_sum, map_sum]
  simp only [Boundary.onWord]
  rw [Finset.sum_eq_single 0 (fun i _ h => one i h) (by simp),
    ← Finset.sum_subset (Finset.subset_univ {0, 1, 5}) (fun i _ h => two i (by simpa using h)),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc]
  rfl

/-- Step 2. -/
theorem from_torus (R : Type) [CommRing R] [Nontrivial R] :
    ∃ x : H R torus false 3, Boundary.induced R ψ_map false 3 x ≠ 0 := by
  let zz : (chains R torus).Z 2 := ⟨z R, LinearMap.mem_ker.mpr z_cycle⟩
  refine ⟨(bridge R torus 2).symm (Cx.hcl zz), fun h => ?_⟩
  have h' := congrArg (bridge R tetrahedron 2) h
  rw [bridge_induced, LinearEquiv.apply_symm_apply, map_zero, Cx.Hom.onH_cl] at h'
  -- there are no boundaries of degree 2
  have none := noChains R (K := tetrahedron) (n := 3) fun s hs => by
    have := Finset.card_lt_card (show s ⊂ Finset.univ from hs)
    simpa using this
  obtain ⟨y, hy⟩ := (Cx.hcl_zero _).mp h'
  rw [Subsingleton.elim y 0, map_zero] at hy
  have e : push R ψ (z R).val = 0 := congrArg Subtype.val hy.symm
  rw [image] at e
  let l : Fin 4 → List (Fin 4) := ![[0, 1, 2], [0, 3, 2], [1, 2, 3], [3, 0, 1]]
  obtain ⟨b, hb⟩ := wordBasis (R := R) (K := tetrahedron) (k := 3) l (by decide)
    (fun i => small ((List.toFinset_card_le _).trans (by revert i; decide))) (by decide)
    (by decide) (fun s _ h => (by decide : ∀ s : Finset (Fin 4), s.card = 3 →
      ∃ i, (l i).toFinset = s) s h)
  have e' : b 0 - (b 1 + b 2 + b 3) = 0 := by
    apply Subtype.ext
    change (b 0).val - ((b 1).val + (b 2).val + (b 3).val) = 0
    rw [hb, hb, hb, hb]; exact e
  have := congrArg (fun t => b.repr t 0) e'
  simp at this

/-- x.top.cohomology.sphere-torus.solution. For every finite complex `S` with `H₁(S;ℚ) = 0` every
simplicial map to the torus with seven vertices is 0 on `H₂`. In the other direction there is a
simplicial map from this torus to the border of a tetrahedron that is not 0 on `H₂`, over ℚ and
over every other ring with `1 ≠ 0`. -/
theorem sphere_torus :
    (∀ (V : Type) [Finite V] [LinearOrder V] (S : Complex V), Subsingleton (H ℚ S false 2) →
      ∀ (φ : V → Fin 7) (hφ : IsMap S torus φ), Boundary.induced ℚ hφ false 3 = 0) ∧
    ∃ (ψ : Fin 7 → Fin 4) (hψ : IsMap torus tetrahedron ψ),
      ∀ (R : Type) [CommRing R] [Nontrivial R], Boundary.induced R hψ false 3 ≠ 0 :=
  ⟨fun _ _ _ S hS φ hφ => LinearMap.ext (to_torus S hS φ hφ), ψ, ψ_map, fun R _ _ h => by
    obtain ⟨x, hx⟩ := from_torus R
    exact hx (by rw [h]; rfl)⟩
end Arche.Lessons.SimplicialCohomology.SphereTorus
