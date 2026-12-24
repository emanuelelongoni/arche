import Arche.Lessons.IntegerMatrices.HyperbolicBases
import Arche.Lessons.Exterior.Powers
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Steps 2 and 4 of `grp.linear.gl4-f2-is-a8.proof`: `GL_4` over the field with two elements acts
faithfully on the second exterior power of `F2 ^ 4` and preserves a quadratic form. -/

namespace Arche.Lessons.IntegerMatrices.Bivectors

open HyperbolicBases Matrix

/-- `U = F2 ^ 4`. -/
abbrev U := Fin 4 → F2
/-- `V' = Λ² U`. -/
abbrev W := ⋀[F2]^2 U

/-- `v ∧ w`. -/
noncomputable def wedge (v w : U) : W := exteriorPower.ιMulti F2 2 ![v, w]

/-- The coordinate `p_{ij}`. -/
noncomputable def p (i j : Fin 4) : W →ₗ[F2] F2 :=
  exteriorPower.alternatingMapLinearEquiv
    (Matrix.detRowAlternating.compLinearMap (LinearMap.pi ![LinearMap.proj i, LinearMap.proj j]))

/-- `p_{ij}(v ∧ w) = v_i w_j + v_j w_i`. -/
lemma p_wedge (i j : Fin 4) (v w : U) : p i j (wedge v w) = v i * w j + v j * w i := by
  rw [p, wedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (Matrix.of fun a b => (![LinearMap.proj i, LinearMap.proj j] : Fin 2 → U →ₗ[F2] F2) b
    (![v, w] a)) = _
  rw [Matrix.det_fin_two]
  change v i * w j - v j * w i = _
  rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

/-- The quadratic form `p_12 p_34 + p_13 p_24 + p_14 p_23` (with indices from `0`). -/
noncomputable def q' (ω : W) : F2 := p 0 1 ω * p 2 3 ω + p 0 2 ω * p 1 3 ω + p 0 3 ω * p 1 2 ω

lemma β_q' (ω η : W) : β q' ω η =
    p 0 1 ω * p 2 3 η + p 0 1 η * p 2 3 ω + (p 0 2 ω * p 1 3 η + p 0 2 η * p 1 3 ω) +
      (p 0 3 ω * p 1 2 η + p 0 3 η * p 1 2 ω) := by
  unfold β q'
  simp only [map_add]
  linear_combination two (p 0 1 ω * p 2 3 ω + p 0 2 ω * p 1 3 ω + p 0 3 ω * p 1 2 ω) +
    two (p 0 1 η * p 2 3 η + p 0 2 η * p 1 3 η + p 0 3 η * p 1 2 η)

lemma isQ' : IsQ q' where
  zero := by simp [q']
  add := fun u v w => by simp only [β_q', map_add]; ring

/-- The standard basis of `U`. -/
def b (i : Fin 4) : U := Pi.single i 1

/-- `u_12, u_34, u_13, u_24, u_14, u_23` is a hyperbolic basis. -/
lemma hb' : HB q' ![wedge (b 0) (b 1), wedge (b 0) (b 2), wedge (b 0) (b 3)]
    ![wedge (b 2) (b 3), wedge (b 1) (b 3), wedge (b 1) (b 2)] := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> simp [q', p_wedge, b]
  · fin_cases i <;> simp [q', p_wedge, b]
  all_goals fin_cases i <;> fin_cases j <;> simp [β_q', p_wedge, b]

/-- The dimension of `Λ² U` is `6`. -/
lemma card_W : Nat.card W = 4 ^ 3 := by
  rw [Module.natCard_eq_pow_finrank (K := F2), exteriorPower.finrank_eq, Nat.card_zmod]
  simp; decide

instance : Finite W := Nat.finite_of_card_ne_zero (by rw [card_W]; norm_num)

lemma wedge_add_left (u v w : U) : wedge (u + v) w = wedge u w + wedge v w := by
  have h := (exteriorPower.ιMulti F2 2 (M := U)).map_update_add ![u, w] 0 u v
  have e : ∀ x : U, Function.update ![u, w] 0 x = ![x, w] := fun x => by
    ext i; fin_cases i <;> rfl
  rw [e, e, e] at h; exact h

lemma wedge_self (v : U) : wedge v v = 0 :=
  (exteriorPower.ιMulti F2 2 (M := U)).map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)

lemma wedge_zero_left (w : U) : wedge 0 w = 0 := by
  have h := wedge_add_left 0 0 w
  rw [add_zero] at h; exact left_eq_add.mp h

lemma wedge_symm (v w : U) : wedge v w = wedge w v := by
  have h1 := (exteriorPower.ιMulti F2 2 (M := U)).map_swap ![v, w] (show (0 : Fin 2) ≠ 1 by decide)
  have e : (![v, w] ∘ (Equiv.swap 0 1 : Equiv.Perm (Fin 2))) = ![w, v] := by
    ext i; fin_cases i <;> rfl
  rw [e] at h1
  have h2 : wedge w v = -wedge v w := h1
  rw [h2]
  exact eq_neg_of_add_eq_zero_left (vtwo _)

lemma wedge_add_right (u v w : U) : wedge u (v + w) = wedge u v + wedge u w := by
  rw [wedge_symm, wedge_add_left, wedge_symm v, wedge_symm w]

/-- The comparison with the coordinates used in `lin.exterior.decomposable`. -/
noncomputable def cmp : W →ₗ[F2] (Exterior.Powers.Rows 4 2 → F2) :=
  exteriorPower.alternatingMapLinearEquiv (Exterior.Powers.wedge (Pi.basisFun F2 (Fin 4)) 2)

lemma cmp_wedge (v w : U) :
    cmp (wedge v w) = Exterior.Powers.wedge (Pi.basisFun F2 (Fin 4)) 2 ![v, w] := by
  rw [cmp, wedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

lemma indep {v w : U} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) : LinearIndependent F2 ![v, w] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  rcases cases2 s with rfl | rfl <;> rcases cases2 t with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · simp [hw] at h
  · simp [hv] at h
  · rw [one_smul, one_smul] at h
    exact absurd ((eq_neg_of_add_eq_zero_left h).trans (eq_neg_of_add_eq_zero_left (vtwo w)).symm) hvw

/-- `v ∧ w ≠ 0` exactly if `v, w` are independent, that is, different and not `0`. -/
lemma wedge_ne {v w : U} : wedge v w ≠ 0 ↔ v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact h (wedge_zero_left w)
    · exact h (by rw [wedge_symm, wedge_zero_left])
    · exact h (wedge_self v)
  · rintro ⟨hv, hw, hvw⟩ h0
    refine ((Exterior.Powers.decomposable (Pi.basisFun F2 (Fin 4)) ![v, w] ![v, w]).1.mpr
      (indep hv hw hvw)) ?_
    rw [← cmp_wedge, h0, map_zero]

/-- The nonzero vectors of the plane spanned by `v` and `w`. -/
def plane (v w : U) : Finset U := {v, w, v + w}

/-- `v ∧ w` determines the plane that `v` and `w` span: `x ∧ y = v ∧ w ≠ 0` exactly if `x, y` are
different nonzero vectors of this plane. The only nonzero scalar is `1`. -/
lemma same_plane {v w x y : U} (h : wedge v w ≠ 0) :
    wedge x y = wedge v w ↔ x ∈ plane v w ∧ y ∈ plane v w ∧ x ≠ y := by
  constructor
  · intro e
    have hx : wedge x y ≠ 0 := by rw [e]; exact h
    obtain ⟨x0, y0, xy⟩ := wedge_ne.mp hx
    have hc : ∀ a b : U, wedge a b ≠ 0 →
        Exterior.Powers.wedge (Pi.basisFun F2 (Fin 4)) 2 ![a, b] ≠ 0 := fun a b hab => by
      obtain ⟨a0, b0, ab⟩ := wedge_ne.mp hab
      exact (Exterior.Powers.decomposable _ ![a, b] ![a, b]).1.mpr (indep a0 b0 ab)
    have hspan := ((Exterior.Powers.decomposable (Pi.basisFun F2 (Fin 4)) ![v, w] ![x, y]).2
      (hc _ _ h) (hc _ _ hx)).mp ⟨1, by rw [one_smul, ← cmp_wedge, ← cmp_wedge, e]⟩
    have mem : ∀ a : U, a ≠ 0 → a ∈ Submodule.span F2 (Set.range ![x, y]) → a ∈ plane v w := by
      intro a ha hm
      rw [← hspan, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union, Submodule.mem_span_pair] at hm
      obtain ⟨s, t, rfl⟩ := hm
      rcases cases2 s with rfl | rfl <;> rcases cases2 t with rfl | rfl <;> simp [plane] at ha ⊢
    exact ⟨mem x x0 (Submodule.subset_span ⟨0, rfl⟩), mem y y0 (Submodule.subset_span ⟨1, rfl⟩), xy⟩
  · rintro ⟨hx, hy, hxy⟩
    simp only [plane, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | rfl
      | exact wedge_symm _ _
      | (simp only [wedge_add_left, wedge_add_right, wedge_self, zero_add, add_zero]; done)
      | (simp only [wedge_add_left, wedge_add_right, wedge_self, zero_add, add_zero]
         exact wedge_symm _ _)

open scoped Classical in
/-- The products `v ∧ w ≠ 0`. -/
noncomputable def dec : Finset W :=
  ((Finset.univ : Finset (U × U)).filter fun x => wedge x.1 x.2 ≠ 0).image fun x => wedge x.1 x.2

open scoped Classical in
/-- There are `15 · 14 / (3 · 2) = 35` products `v ∧ w ≠ 0`, one for each plane. -/
lemma card_dec : dec.card = 35 := by
  set T := (Finset.univ : Finset (U × U)).filter fun x => wedge x.1 x.2 ≠ 0 with hT
  -- pairs of independent vectors
  have h1 : T.card = 15 * 14 := by
    have : T = ((Finset.univ : Finset U).erase 0).offDiag := by
      ext x
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, wedge_ne, Finset.mem_offDiag,
        Finset.mem_erase, and_true]
    rw [this, Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp
  -- each plane has `3 · 2` ordered bases
  have h2 : ∀ ω ∈ dec, (T.filter fun x => wedge x.1 x.2 = ω).card = 3 * 2 := by
    intro ω hω
    obtain ⟨⟨v, w⟩, hvw, rfl⟩ := Finset.mem_image.mp hω
    have hne : wedge v w ≠ 0 := (Finset.mem_filter.mp hvw).2
    obtain ⟨hv, hw, hd⟩ := wedge_ne.mp hne
    have : (T.filter fun x => wedge x.1 x.2 = wedge v w) = (plane v w).offDiag := by
      ext x
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag,
        ← same_plane hne]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hne, h⟩⟩
    rw [this, Finset.offDiag_card, plane, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hv]
    · simp [hd, hw]
  have h3 := Finset.card_eq_sum_card_image (fun x : U × U => wedge x.1 x.2) T
  change T.card = ∑ ω ∈ dec, _ at h3
  rw [Finset.sum_congr rfl h2, Finset.sum_const, h1, smul_eq_mul] at h3
  change dec.card = 35
  change 15 * 14 = dec.card * (3 * 2) at h3
  omega

/-- `q'(v ∧ w) = 0`. -/
lemma q'_wedge (v w : U) : q' (wedge v w) = 0 := by
  simp only [q', p_wedge]
  linear_combination two (v 0 * v 2 * w 1 * w 3) + two (v 0 * v 3 * w 1 * w 2) +
    two (v 1 * v 2 * w 0 * w 3) + two (v 1 * v 3 * w 0 * w 2) + two (v 0 * v 1 * w 2 * w 3) +
    two (v 2 * v 3 * w 0 * w 1)

/-- `q'(ω) = 0` holds exactly for the products `v ∧ w`: both sets have `35` elements besides `0`. -/
lemma q'_zero (ω : W) : q' ω = 0 ↔ ∃ v w, ω = wedge v w := by
  classical
  constructor
  · intro h
    by_cases h0 : ω = 0
    · exact ⟨0, 0, by rw [h0, wedge_self]⟩
    have := Fintype.ofFinite W
    let Z : Finset W := Finset.univ.filter fun ω => ω ≠ 0 ∧ q' ω = 0
    have hZ : Z.card = 35 := by
      rw [← s_three, ← card_sing isQ' hb' card_W, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : dec ⊆ Z := by
      intro η hη
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hη
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, q'_wedge _ _⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hZ, card_dec])
    have hω : ω ∈ dec := by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h⟩
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hω
    exact ⟨x.1, x.2, hx.symm⟩
  · rintro ⟨v, w, rfl⟩; exact q'_wedge v w

/-! ### The action of the matrices -/

/-- The map that a linear map induces on `Λ²`. -/
noncomputable def ext (M : Type) [AddCommGroup M] [Module F2 M] :
    Module.End F2 M →* Module.End F2 (⋀[F2]^2 M) where
  toFun f := exteriorPower.map 2 f
  map_one' := exteriorPower.map_id
  map_mul' f g := exteriorPower.map_comp (n := 2) g f

/-- Matrices as linear maps. -/
def mat : GL (Fin 4) F2 →* Module.End F2 U where
  toFun g := g.1.mulVecLin
  map_one' := Matrix.mulVecLin_one
  map_mul' g h := Matrix.mulVecLin_mul g.1 h.1

/-- The action of `GL_4` on `Λ² U`. -/
noncomputable def γ : GL (Fin 4) F2 →* Module.End F2 W := (ext U).comp mat

/-- `g (v ∧ w) = g v ∧ g w`. -/
lemma γ_wedge (g : GL (Fin 4) F2) (v w : U) : γ g (wedge v w) = wedge (g.1 *ᵥ v) (g.1 *ᵥ w) := by
  change exteriorPower.map 2 g.1.mulVecLin (exteriorPower.ιMulti F2 2 ![v, w]) = _
  rw [exteriorPower.map_apply_ιMulti, wedge]
  congr 1; ext i; fin_cases i <;> rfl

/-- **Step 2.** `GL_4` preserves `q'`: it permutes the products `v ∧ w`, and `q'` has only the
values `0` and `1`. -/
lemma γ_q (g : GL (Fin 4) F2) (ω : W) : q' (γ g ω) = q' ω := by
  have one : ∀ (g : GL (Fin 4) F2) ω, q' ω = 0 → q' (γ g ω) = 0 := fun g ω h => by
    obtain ⟨v, w, rfl⟩ := (q'_zero ω).mp h
    rw [γ_wedge, q'_wedge]
  have back : γ g⁻¹ (γ g ω) = ω := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  rcases cases2 (q' ω) with h | h
  · rw [one g ω h, h]
  · rw [h]
    refine (cases2 _).resolve_left fun h0 => ?_
    have := one g⁻¹ _ h0
    rw [back, h] at this; exact absurd this (by decide)

lemma avoid (s : Finset U) (h : s.card < 16) : ∃ w, w ∉ s := by
  by_contra! hall
  have : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  rw [this, Finset.card_univ] at h
  simp at h

/-- **Step 4.** The action is faithful: if `g` fixes all `v ∧ w`, it maps every plane to itself, and
so every line, which is the intersection of two planes. -/
lemma γ_faithful {g : GL (Fin 4) F2} (h : γ g = 1) : g = 1 := by
  have fix : ∀ v : U, g.1 *ᵥ v = v := by
    intro v
    by_cases hv : v = 0
    · rw [hv, Matrix.mulVec_zero]
    obtain ⟨w, w', hw, hvw, hw', hvw', h1, h2⟩ : ∃ w w' : U, w ≠ 0 ∧ v ≠ w ∧ w' ≠ 0 ∧ v ≠ w' ∧
        w ≠ w' ∧ w' ≠ v + w := by
      obtain ⟨w, hw⟩ := avoid {0, v} (Finset.card_le_two.trans_lt (by norm_num))
      obtain ⟨w', hw'⟩ := avoid {0, v, w, v + w} (Finset.card_le_four.trans_lt (by norm_num))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw hw'
      exact ⟨w, w', hw.1, Ne.symm hw.2, hw'.1, Ne.symm hw'.2.1, Ne.symm hw'.2.2.1, hw'.2.2.2⟩
    have pl : ∀ w, w ≠ 0 → v ≠ w → g.1 *ᵥ v ∈ plane v w := fun w hw hvw => by
      have e : wedge (g.1 *ᵥ v) (g.1 *ᵥ w) = wedge v w := by rw [← γ_wedge, h]; rfl
      exact ((same_plane (wedge_ne.mpr ⟨hv, hw, hvw⟩)).mp e).1
    have a1 := pl w hw hvw
    have a2 := pl w' hw' hvw'
    simp only [plane, Finset.mem_insert, Finset.mem_singleton] at a1 a2
    rcases a1 with a1 | a1 | a1
    · exact a1
    · rw [a1] at a2
      rcases a2 with a2 | a2 | a2
      · exact absurd a2.symm hvw
      · exact absurd a2 h1
      · refine absurd ?_ h2
        rw [a2, ← add_assoc, vtwo, zero_add]
    · rw [a1] at a2
      rcases a2 with a2 | a2 | a2
      · exact absurd (add_eq_left.mp a2) hw
      · exact absurd a2.symm h2
      · exact absurd (add_left_cancel a2) h1
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [fix, Units.val_one, Matrix.one_mulVec]

/-- `GL_4` as a subgroup of the group `O` of `q'`. -/
noncomputable def toO' : GL (Fin 4) F2 →* O q' :=
  (MonoidHom.toHomUnits γ).codRestrict (O q') fun g ω => γ_q g ω

lemma toO'_injective : Function.Injective toO' := by
  rw [injective_iff_map_eq_one]
  intro g h
  exact γ_faithful (congrArg (fun g : O q' => g.1.1) h)

end Arche.Lessons.IntegerMatrices.Bivectors
