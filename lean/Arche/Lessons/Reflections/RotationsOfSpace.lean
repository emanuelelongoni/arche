import Mathlib
import Arche.Lessons.Reflections.Rotations
noncomputable section
namespace Arche.Lessons.Reflections.RotationsOfSpace
open Rotations MulAction Module
open scoped Classical RealInnerProductSpace
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev O := V ≃ₗᵢ[ℝ] V
abbrev B := OrthonormalBasis (Fin 3) ℝ V
variable (G : Subgroup O)
def proper := ∀ g : G, LinearMap.det g.val.toLinearEquiv.toLinearMap = 1

lemma basisAt (p : V) (hp : ‖p‖ = 1) : ∃ b : B, b 2 = p := by
  obtain ⟨b,h⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (v := fun _ : Fin 3 => p) (s := {2}) (by simp)
    ⟨fun _ => hp, fun i j ne => False.elim (ne (Subsingleton.elim i j))⟩
  exact ⟨b,h 2 rfl⟩

lemma existsPole (d : proper G) (g : G) : ∃ p : V, ‖p‖ = 1 ∧ g.val p = p := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let f := g.val.toLinearEquiv.toLinearMap
  let a := g.val.symm.toLinearEquiv.toLinearMap
  have tr : LinearMap.toMatrix b.toBasis b.toBasis (a - LinearMap.id) =
      (LinearMap.toMatrix b.toBasis b.toBasis (f - LinearMap.id)).transpose := by
    rw [map_sub,map_sub,LinearMap.toMatrix_id,Matrix.transpose_sub,Matrix.transpose_one]
    ext i j
    simp only [Matrix.sub_apply,Matrix.transpose_apply,LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,sub_left_inj]
    change ⟪b i,g.val.symm (b j)⟫ = ⟪b j,g.val (b i)⟫
    rw [← g.val.inner_map_map (b i),g.val.apply_symm_apply,real_inner_comm]
  have same := congrArg Matrix.det tr
  rw [Matrix.det_transpose,LinearMap.det_toMatrix,LinearMap.det_toMatrix] at same
  have prod : f.comp (a - LinearMap.id) = -(f - LinearMap.id) := by
    apply LinearMap.ext; intro x
    change g.val (g.val.symm x - x) = -(g.val x - x)
    rw [map_sub,g.val.apply_symm_apply,neg_sub]
  have e := congrArg LinearMap.det prod
  rw [LinearMap.det_comp,show LinearMap.det f = 1 from d g,one_mul,same,
    ← LinearMap.det_toMatrix b.toBasis (-(f - LinearMap.id)),map_neg,Matrix.det_neg,
    LinearMap.det_toMatrix,Fintype.card_fin] at e
  have zero : LinearMap.det (f - LinearMap.id) = 0 := by linarith
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp zero)
  have fix : g.val x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  exact ⟨_,NormedSpace.norm_normalize nx,by simp [NormedSpace.normalize,map_smul,fix]⟩

variable {G} (b : B)
def xy (x : V) : ℂ := ⟨⟪b 0,x⟫,⟪b 1,x⟫⟩
def u (g : G) := xy b (g.val (b 0))
def w (g : G) := xy b (g.val (b 1))
lemma expand (x : V) :
    (xy b x).re • b 0 + (xy b x).im • b 1 + ⟪b 2,x⟫ • b 2 = x := by
  simpa [Fin.sum_univ_succ,OrthonormalBasis.repr_apply_apply,xy,add_assoc] using b.sum_repr x

lemma height (g : G) {s : ℝ} (h : g.val (b 2) = s • b 2) (x : V) :
    ⟪b 2,x⟫ = s * ⟪b 2,g.val x⟫ := by
  rw [← g.val.inner_map_map (b 2) x,h,real_inner_smul_left]

lemma act (g : G) {s : ℝ} (h : g.val (b 2) = s • b 2) (x : V) :
    xy b (g.val x) = (xy b x).re • u b g + (xy b x).im • w b g := by
  conv => lhs; arg 2; arg 2; rw [← expand b x]
  apply Complex.ext <;> simp [xy,u,w,map_smul,h,inner_add_right,real_inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal]

lemma block (d : proper G) (g : G) {s : ℝ} (h : g.val (b 2) = s • b 2)
    (ss : s*s = 1) :
    ‖u b g‖ = 1 ∧ (u b g).re*(w b g).re + (u b g).im*(w b g).im = 0 ∧
    (u b g).re*(w b g).im - (u b g).im*(w b g).re = s := by
  have z : ⟪b 2,g.val (b 0)⟫ = 0 := by
    have e := height b g h (b 0)
    rw [b.orthonormal.2 (by decide)] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by intro a; simp [a] at ss)
  have n := b.sum_sq_inner_right (g.val (b 0))
  have o := b.sum_inner_mul_inner (g.val (b 0)) (g.val (b 1))
  simp only [Fin.sum_univ_three,g.val.norm_map,b.orthonormal.1,z] at n
  rw [g.val.inner_map_map,b.orthonormal.2 (by decide)] at o
  simp only [Fin.sum_univ_three,real_inner_comm _ (g.val (b 0)),z] at o
  have det := LinearMap.det_toMatrix b.toBasis g.val.toLinearEquiv.toLinearMap
  rw [d g,Matrix.det_fin_three] at det
  simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
    LinearEquiv.coe_coe,LinearIsometryEquiv.coe_toLinearEquiv,h,real_inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal] at det
  norm_num at det
  refine ⟨?_,?_,?_⟩
  · have a := Complex.sq_norm (u b g)
    rw [Complex.normSq_apply] at a
    have t : ‖u b g‖ ^ 2 = 1 := by rw [a]; unfold u xy; dsimp; nlinarith
    nlinarith [norm_nonneg (u b g)]
  · unfold u w xy; dsimp; linarith
  · unfold u w xy; dsimp
    linear_combination s * det - (⟪b 0,g.val (b 0)⟫ * ⟪b 1,g.val (b 1)⟫ -
      ⟪b 1,g.val (b 0)⟫ * ⟪b 0,g.val (b 1)⟫) * ss

lemma fixedXY (d : proper G) (g : G) (h : g.val (b 2) = b 2) (x : V) :
    xy b (g.val x) = u b g * xy b x := by
  have a : g.val (b 2) = (1:ℝ) • b 2 := by rw [one_smul,h]
  obtain ⟨unit,o,t⟩ := block b d g a (by norm_num)
  have n := Complex.sq_norm (u b g)
  rw [unit,Complex.normSq_apply] at n
  have eq : w b g = Complex.I * u b g := by
    apply Complex.ext <;> simp
    · linear_combination (u b g).re*o - (u b g).im*t + (w b g).re*n
    · linear_combination (u b g).im*o + (u b g).re*t + (w b g).im*n
  rw [act b g a,eq]
  apply Complex.ext <;> simp <;> ring

lemma ends (d : proper G) (g : G) (ne : g ≠ 1) :
    ∃ p : V, ‖p‖ = 1 ∧ g.val p = p ∧
      ∀ x : V, ‖x‖ = 1 → g.val x = x → x = p ∨ x = -p := by
  obtain ⟨p,hp,h⟩ := existsPole G d g
  obtain ⟨c,rfl⟩ := basisAt p hp
  refine ⟨_,hp,h,fun x nx fx => ?_⟩
  have rot := fixedXY c d g h
  have non : u c g ≠ 1 := by
    intro e
    apply ne
    apply Subtype.ext
    apply LinearIsometryEquiv.ext
    intro y
    change g.val y = y
    have z := height c g (s := 1) (by rw [h,one_smul]) y
    rw [one_mul] at z
    calc
      _ = _ := (expand c (g.val y)).symm
      _ = y := by rw [rot,e,one_mul,← z,expand]
  have zero : xy c x = 0 := by
    have a := rot x
    rw [fx] at a
    exact (mul_eq_zero.mp (show (u c g - 1)*xy c x = 0 by rw [sub_mul,one_mul,← a,sub_self])).resolve_left
      (sub_ne_zero.mpr non)
  have e := expand c x
  simp [zero] at e
  have t := congrArg norm e
  rw [norm_smul,hp,mul_one,nx,Real.norm_eq_abs] at t
  rcases eq_or_eq_neg_of_abs_eq t with a|a <;> simp [a] at e <;> aesop

def Pole (G : Subgroup O) := {x : V // ‖x‖ = 1 ∧ ∃ g : G, g ≠ 1 ∧ g.val x = x}
instance : MulAction G (Pole G) where
  smul g x := ⟨g.val x.val,by
    obtain ⟨n,k,h,e⟩ := x.property
    refine ⟨by rw [g.val.norm_map,n],g*k*g⁻¹,by simpa using h,?_⟩
    change g.val (k.val (g.val.symm (g.val x.val))) = _
    rw [g.val.symm_apply_apply,e]⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
def flipPole (x : Pole G) : Pole G := ⟨-x.val,by
  obtain ⟨n,k,h,e⟩ := x.property
  exact ⟨by rw [norm_neg,n],k,h,by rw [map_neg,e]⟩⟩
lemma distinct (x : Pole G) : flipPole x ≠ x := by
  intro e
  have t : -x.val = x.val := congrArg Subtype.val e
  have a := x.property.1
  have zero : x.val = 0 := by
    have z : (2:ℝ) • x.val = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp t
    exact (smul_eq_zero.mp z).resolve_left (by norm_num)
  rw [zero,norm_zero] at a
  exact zero_ne_one a

variable [Fintype G]
abbrev finitePoles (d : proper G) : Fintype (Pole G) := by
  have h : Set.Finite {x : V | ‖x‖ = 1 ∧ ∃ g : G, g ≠ 1 ∧ g.val x = x} := by
    refine (Set.finite_iUnion (f := fun g : {g : G // g ≠ 1} =>
      {x : V | ‖x‖ = 1 ∧ g.val.val x = x}) ?_).subset ?_
    · intro g
      obtain ⟨p,_,_,a⟩ := ends d g.val g.property
      exact (Set.finite_singleton p |>.insert (-p)).subset fun x hx =>
        (a x hx.1 hx.2).symm
    rintro x ⟨n,g,h,e⟩
    exact Set.mem_iUnion.mpr ⟨⟨g,h⟩,n,e⟩
  exact h.fintype

variable [Fintype (Pole G)]
def poles (d : proper G) : Poles G (Pole G) where
  opp := flipPole
  ne := distinct
  antipodal g p := Subtype.ext (map_neg g.val p.val)
  nontrivial p := by
    obtain ⟨_,g,h,e⟩ := p.property
    exact ⟨g,h,Subtype.ext e⟩
  two g h := by
    obtain ⟨p,n,e,a⟩ := ends d g h
    let q : Pole G := ⟨p,n,g,h,e⟩
    have eq : Finset.univ.filter (fun x : Pole G => g • x = x) = {flipPole q,q} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro t
        exact (a x.val x.property.1 (congrArg Subtype.val t)).symm.imp
          (fun r => Subtype.ext r) (fun r => Subtype.ext r)
      rintro (rfl|rfl)
      · exact Subtype.ext (show g.val (-p) = -p by rw [map_neg,e])
      exact Subtype.ext e
    rw [eq]
    simp [distinct]

def frame (d : proper G) (p : Pole G) : Frame (poles d) p := by
  let c := (basisAt p.val p.property.1).choose
  have cp : c 2 = p.val := (basisAt p.val p.property.1).choose_spec
  have ax (g : G) (a : axis (poles d) p g) : g.val (c 2) = sign G p g • c 2 := by
    rw [cp,sign]
    split
    · next e => rw [one_smul]; exact congrArg Subtype.val e
    · next e => rw [neg_one_smul]; exact congrArg Subtype.val (a.resolve_left e)
  have ss (g : G) : sign G p g * sign G p g = 1 := by unfold sign; split <;> norm_num
  refine ⟨u c,w c,fun g a => (block c d g (ax g a) (ss g)).1,
    fun g a => (block c d g (ax g a) (ss g)).2.1,
    fun g a => (block c d g (ax g a) (ss g)).2.2,?_,?_⟩
  · intro g k a t r v s
    apply Subtype.ext
    apply LinearIsometryEquiv.ext
    intro x
    have eq : xy c (g.val x) = xy c (k.val x) := by
      rw [act c g (ax g a),act c k (ax k t),r,v]
    have z := height c g (ax g a) x
    rw [height c k (ax k t) x,s] at z
    have nz : sign G p k ≠ 0 := by intro e; have := ss k; simp [e] at this
    calc
      _ = _ := (expand c (g.val x)).symm
      _ = _ := by rw [eq,← mul_left_cancel₀ nz z,expand]
  intro g k a t z
  let x := z.re • c 0 + z.im • c 1
  have e : xy c x = z := by
    apply Complex.ext <;> simp [xy,x,inner_add_right,real_inner_smul_right,
      orthonormal_iff_ite.mp c.orthonormal]
  have m : (g*k).val (c 2) = (sign G p k * sign G p g) • c 2 := by
    change g.val (k.val (c 2)) = _
    rw [ax k t,map_smul,ax g a,mul_smul]
  have y := act c (g*k) m x
  change xy c (g.val (k.val x)) = _ at y
  rw [act c g (ax g a),act c k (ax k t),e] at y
  exact y.symm

lemma representatives (G : Subgroup O) [Fintype G] [Fintype (Pole G)] :
    ∃ l : List (Pole G), enumerate G l ∧ (l.map (order G)).Pairwise (· ≤ ·) := by
  let S := orbitRel G (Pole G)
  let mk := Quotient.mk S
  let r := (Finset.univ.image (fun q : Quotient S => q.out)).toList
  let le := fun x y : Pole G => decide (order G x ≤ order G y)
  have perm := List.mergeSort_perm r le
  refine ⟨_,⟨perm.nodup_iff.mpr (Finset.nodup_toList _),?_⟩,?_⟩
  · intro p
    refine ⟨(mk p).out,⟨perm.mem_iff.mpr ?_,Quotient.exact (Quotient.out_eq (mk p)).symm⟩,?_⟩
    · exact Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨mk p,Finset.mem_univ _,rfl⟩)
    rintro y ⟨hy,h⟩
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp (perm.mem_iff.mp hy))
    have eq : mk p = q := (Quotient.sound (s := S) h).trans q.out_eq
    rw [eq]
  rw [List.pairwise_map]
  simpa [le] using List.pairwise_mergeSort (le := le)
    (by simp [le]; exact fun _ _ _ => le_trans)
    (by simp [le]; exact fun _ _ => le_total _ _) r

omit [Fintype G] [Fintype (Pole G)] in
/-- grp.reflections.rotations.proof. In coordinates perpendicular to the pole,
each stabiliser element is multiplication by a unit complex number. -/
theorem stabilizerAction (d : proper G) (p : Pole G) :
    ∃ c : B, c 2 = p.val ∧ ∀ g : stabilizer G p, ‖u c g.val‖ = 1 ∧
      ∀ x : V, xy c (g.val.val x) = u c g.val * xy c x := by
  obtain ⟨c,h⟩ := basisAt p.val p.property.1
  refine ⟨c,h,fun g => ?_⟩
  have e : g.val.val (c 2) = c 2 := by
    rw [h]
    exact congrArg Subtype.val (show g.val • p = p from g.property)
  exact ⟨(block c d g.val (s := 1) (by rw [one_smul,e]) (by norm_num)).1,fixedXY c d g.val e⟩

omit [Fintype (Pole G)] in
/-- grp.reflections.rotations.proof. For an actual finite subgroup of real
orthogonal transformations of determinant one, count poles and classify
the sorted orders, with the cyclic and dihedral conclusions. -/
theorem rotations (d : proper G) (big : 2 ≤ Fintype.card G) :
    letI := finitePoles d
    (∃ l : List (Pole G), enumerate G l ∧ (l.map (order G)).Pairwise (· ≤ ·)) ∧
    ∀ l : List (Pole G), enumerate G l → (l.map (order G)).Pairwise (· ≤ ·) →
      table (Fintype.card G) (l.map (order G)) ∧
      (l.map (order G) = [Fintype.card G,Fintype.card G] →
        IsCyclic G ∧ ∃ p : Pole G, ∀ g : G, g • p = p) ∧
      (∀ n, 3 ≤ n → l.map (order G) = [2,2,n] → Fintype.card G = 2*n → DihedralPlane G n) := by
  let := finitePoles d
  exact ⟨representatives G,fun l rep sort => classification (poles d) (frame d) l rep big sort⟩

end Arche.Lessons.Reflections.RotationsOfSpace
