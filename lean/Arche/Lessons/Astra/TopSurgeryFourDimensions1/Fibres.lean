import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Face
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Collar
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Paths
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Fibres
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open CategoryTheory Rims Borders Round Equation Rays Parametrize Paths

instance : SimplyConnectedSpace S :=
  TauCeti.simplyConnectedSpace_sphere_of_lt_finrank (by simp [Space,finrank_prod]) _ zero_le_one

def north : S := ⟨pole,by simp [pole_norm]⟩
def atBase (n : ℕ) : P n := ⟨base,core_P n (Face.base_core n)⟩

def up (n : ℕ) : C(P n,body n) :=
  ⟨fun q => ⟨(q.val,pole),.inl ⟨q.property,pole_frontier⟩⟩,by fun_prop⟩
def down (n : ℕ) : C(body n,P n) :=
  ⟨fun z => ⟨z.val.1,((body_iff _).mp z.property).1⟩,by fun_prop⟩
def reset (n : ℕ) := (up n).comp (down n)
def includeDir (n : ℕ) : C(P n × S,body n) :=
  ⟨fun y => ⟨(y.1.val,y.2.val),.inl ⟨y.1.property,(cube_frontier _).mpr (unit_norm _)⟩⟩,
    by fun_prop⟩

/-- Increase the maximum norm of the last three coordinates to one. -/
def inflate (s : ℝ) (t : unitInterval) := (1-t.val)*s+t.val

lemma inflate_mem {s : ℝ} (h : 0 ≤ s) (k : s ≤ 1) (t : unitInterval) :
    inflate s t ∈ Icc (0:ℝ) 1 := by
  have p := t.property.1
  have q := sub_nonneg.mpr t.property.2
  exact ⟨add_nonneg (mul_nonneg q h) p,by unfold inflate; nlinarith⟩

lemma inflate_pos {s : ℝ} (h : 0 < s) (t : unitInterval) : 0 < inflate s t := by
  have q := sub_nonneg.mpr t.property.2
  rcases t.property.1.eq_or_lt with e|l
  · simpa [inflate,← e]
  exact add_pos_of_nonneg_of_pos (mul_nonneg q h.le) l

lemma inflate_body (z : body n) (t : unitInterval) (w : S) :
    (z.val.1,scaled (inflate ‖z.val.2‖ t) w) ∈ body n := by
  obtain ⟨p,h,r⟩ := (body_iff _).mp z.property
  have k := inflate_mem (norm_nonneg _) h t
  rw [body_iff]
  dsimp only
  rw [scale_norm k.1]
  refine ⟨p,k.2,?_⟩
  exact r.imp_left fun a => by rw [a,inflate]; ring

/-- In every fibre choose a path to the pole, keeping the punctured
part punctured whenever we start there. -/
lemma connector (z : body n) :
    ∃ p : Path z (reset n z), (∀ t, (p t).val.1 = z.val.1) ∧
      (∀ t, z.val.2 ≠ 0 → (p t).val.2 ≠ 0) := by
  obtain ⟨w,ew⟩ := polar z.val.2
  let a := PathConnectedSpace.somePath w north
  let f : unitInterval → body n := fun t => ⟨_,inflate_body z t (a t)⟩
  have cf : Continuous f := by unfold f inflate scaled; fun_prop
  have f0 : f 0 = z := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change scaled (inflate ‖z.val.2‖ 0) (a 0) = _
    simpa [inflate,a.source] using ew
  have f1 : f 1 = reset n z := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change scaled (inflate ‖z.val.2‖ 1) (a 1) = pole
    rw [a.target]
    simp [inflate,scaled,north]
  refine ⟨⟨⟨f,cf⟩,f0,f1⟩,fun _ => rfl,?_⟩
  intro t h
  change scaled (inflate ‖z.val.2‖ t) (a t) ≠ 0
  have u := inflate_pos (norm_pos_iff.mpr h) t
  exact norm_pos_iff.mp ((scale_norm u.le _).symm ▸ u)

theorem connectors (n : ℕ) :
    ∃ δ : ∀ z : body n, Path z (reset n z), δ (Face.origin n) = Path.refl (Face.origin n) ∧
      (∀ z t, (δ z t).val.1 = z.val.1) ∧
      ∀ z t, z.val.2 ≠ 0 → (δ z t).val.2 ≠ 0 := by
  classical
  choose p h k using connector (n := n)
  have ex (z : body n) : ∃ q : Path z (reset n z),
      (∀ t, (q t).val.1 = z.val.1) ∧ (∀ t, z.val.2 ≠ 0 → (q t).val.2 ≠ 0) ∧
      ∀ t, z = Face.origin n → q t = z := by
    by_cases hz : z = Face.origin n
    · subst z; exact ⟨Path.refl _,fun _ => rfl,fun _ h => h,fun _ _ => rfl⟩
    exact ⟨p z,h z,k z,fun _ he => (hz he).elim⟩
  choose δ l m e using ex
  exact ⟨δ,Path.ext (funext fun t => e _ t rfl),l,m⟩

def middle (n : ℕ) : Set (body n) := {z | z.val.2 ≠ 0}
def collar (i : Rim n) : Set (body n) := {z | coreGap i z.val.1 < 0}
def cover (n : ℕ) : Option (Rim n) → Set (body n) := fun i => i.elim (middle n) collar

lemma covers (z : body n) : ∃ i, cover n i ∈ 𝓝 z := by
  by_cases k : z.val.2 ≠ 0
  · have c : Continuous (fun x : body n => x.val.2) := by fun_prop
    exact ⟨none,c.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds k)⟩
  have b := ((body_iff _).mp z.property).2.2.resolve_left
    (by rw [not_not.mp k,norm_zero]; norm_num)
  obtain ⟨i,e⟩ := (rim_iff _ ((body_iff _).mp z.property).1).mp b
  have lt : coreGap i z.val.1 < 0 := lt_of_not_ge fun h => (flat_pos i _ h).ne' e
  have c : Continuous (fun x : body n => coreGap i x.val.1) := by fun_prop
  exact ⟨some i,c.continuousAt (gt_mem_nhds lt)⟩

def midDir (n : ℕ) : C(middle n,S) where
  toFun x := ⟨‖x.val.val.2‖⁻¹ • x.val.val.2,by
    simp [norm_smul,norm_ne_zero_iff.mpr (show x.val.val.2 ≠ 0 from x.property)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have c : Continuous (fun x : middle n => x.val.val.2) := by fun_prop
    exact (c.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul c

def midBase (n : ℕ) := (down n).comp (ContinuousMap.subtypeVal (middle n))

theorem middle_homotopy (n : ℕ) : (ContinuousMap.subtypeVal (middle n)).Homotopic
    ((includeDir n).comp ((midBase n).prodMk (midDir n))) := by
  let f : unitInterval × middle n → body n := fun z =>
    ⟨_,inflate_body z.2.val z.1 (midDir n z.2)⟩
  have c : Continuous f := by unfold f scaled inflate; fun_prop
  refine ⟨{ toFun := f, continuous_toFun := c, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    refine Subtype.ext (Prod.ext rfl ?_)
    change scaled (inflate ‖x.val.val.2‖ 0) (midDir n x) = x.val.val.2
    have ne := norm_ne_zero_iff.mpr (show x.val.val.2 ≠ 0 from x.property)
    simpa [inflate,scaled,midDir] using smul_inv_smul₀ ne x.val.val.2
  · intro x
    refine Subtype.ext (Prod.ext rfl ?_)
    change scaled (inflate ‖x.val.val.2‖ 1) (midDir n x) = (midDir n x).val
    simp [scaled,inflate]

variable (i : Rim n)

lemma first_mem (z : collar i) : z.val.val.1 ∈ P n := ((body_iff _).mp z.val.property).1
lemma first_gap (z : collar i) : coreGap i z.val.val.1 ≤ 0 := le_of_lt z.property

def move (z : unitInterval × collar i) := Collar.slide i 0 z.1 z.2.val.val.1

@[fun_prop] lemma move_cont : Continuous (move i) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have nz := (Collar.rho_pos i (first_mem i z.2) (first_gap i z.2)).ne'
  unfold move Collar.slide
  fun_prop (disch := exact nz)

lemma move_in (z : unitInterval × collar i) : (move i z,z.2.val.val.2) ∈ body n := by
  rw [body_iff]
  obtain ⟨p,h,r⟩ := (body_iff _).mp z.2.val.property
  refine ⟨Collar.slide_mem i 0 z.1 p (first_gap i z.2),h,?_⟩
  rcases r with r|r
  · exact .inl r
  · right
    change Collar.slide i 0 z.1 z.2.val.val.1 ∈ frontier (P n)
    rw [Collar.keep_rim i z.1 p (first_gap i z.2) r]
    exact r

def atRim (i : Rim n) : C(collar i, P n) where
  toFun z := ⟨move i (1,z),Collar.slide_mem i 0 1 (first_mem i z) (first_gap i z)⟩
  continuous_toFun := by fun_prop

def moved (i : Rim n) : C(collar i, body n) where
  toFun z := ⟨_,move_in i (1,z)⟩
  continuous_toFun := by fun_prop

lemma move_homotopy : (ContinuousMap.subtypeVal (collar i)).Homotopic (moved i) := by
  refine ⟨{ toFun := fun z => ⟨_,move_in i z⟩
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := fun _ => rfl }⟩
  intro z
  exact Subtype.ext (Prod.ext (Collar.slide_init _ _ _) rfl)

def toPole (w : Space) (t : unitInterval) : Space :=
  (1-t.val) • w + t.val • pole

lemma toPole_mem (z : collar i) (t : unitInterval) :
    ((atRim i z).val,toPole z.val.val.2 t) ∈ body n := by
  refine .inr ⟨Collar.on_rim i (first_mem i z) (first_gap i z),?_⟩
  have m := (cube_mem _).mpr ((body_iff _).mp z.val.property).2.1
  exact (convex_closedBall (0:Space) (1:ℝ)) m ((cube_mem _).mpr pole_norm.le)
    (sub_nonneg.mpr t.property.2) t.property.1 (by ring)

lemma rim_homotopy : (moved i).Homotopic
    ((includeDir n).comp ((atRim i).prodMk (ContinuousMap.const _ north))) := by
  refine ⟨{ toFun := fun z => ⟨_,toPole_mem i z.2 z.1⟩
            continuous_toFun := by unfold toPole; fun_prop
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro z
    refine Subtype.ext (Prod.ext rfl ?_)
    change toPole z.val.val.2 0 = z.val.val.2
    simp [toPole]
  · intro z
    refine Subtype.ext (Prod.ext rfl ?_)
    change toPole z.val.val.2 1 = pole
    simp [toPole]

/-- Punctured part and collars form the open cover used in the text,
read on the original side of the homeomorphism. -/
theorem natural {x y : FundamentalGroupoid (body n)}
    (δ : ∀ z : body n, Path z (reset n z))
    (proj : ∀ z t, (δ z t).val.1 = z.val.1)
    (live : ∀ z t, z.val.2 ≠ 0 → (δ z t).val.2 ≠ 0)
    (f : x ⟶ y) :
    f ≫ arr (δ y.as) = arr (δ x.as) ≫ (FundamentalGroupoid.map (reset n)).map f := by
  refine Paths.combine (cover n) covers (reset n) δ ?_ f
  intro o a b p hp
  cases o with
  | none =>
    have cl : ∀ z ∈ middle n, ∀ t, δ z t ∈ middle n := fun z hz t => live z t hz
    exact local_paths _ _ cl (midBase n) (midDir n) _ (middle_homotopy n)
      (fun z t => Subtype.ext (proj _ _)) p hp
  | some i =>
    have cl : ∀ z ∈ collar i, ∀ t, δ z t ∈ collar i := by
      intro z hz t
      change coreGap i (δ z t).val.1 < 0
      rw [proj]; exact hz
    refine local_paths _ _ cl (atRim i) _ _ ((move_homotopy i).trans (rim_homotopy i))
      ?_ p hp
    intro z t
    apply Subtype.ext
    exact congrArg (Collar.slide i 0 1) (proj z.val t)

theorem section_inverse (n : ℕ) (g : FundamentalGroup (body n) (Face.origin n)) :
    FundamentalGroup.map (up n) (atBase n) (FundamentalGroup.map (down n) (Face.origin n) g) = g := by
  obtain ⟨δ,e,l,m⟩ := connectors n
  have a := natural δ l m g.toArrow
  change g.toArrow ≫ arr (δ (Face.origin n)) =
    arr (δ (Face.origin n)) ≫ (FundamentalGroupoid.map (reset n)).map g.toArrow at a
  rw [e] at a
  change g.toArrow ≫ 𝟙 _ = 𝟙 _ ≫ (FundamentalGroupoid.map (reset n)).map g.toArrow at a
  rw [Category.comp_id,Category.id_comp] at a
  have b := congrArg (FundamentalGroup.fromArrow (x := Face.origin n)) a.symm
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  have he : FundamentalGroup.fromPath (.mk p) = g := congrArg FundamentalGroup.fromPath hp
  rw [← he] at b ⊢
  exact b

/-- All loops come from the planar figure. Projection is already a
left inverse of the section, so there are no new relations. -/
def sectionEquiv (n : ℕ) :
    FundamentalGroup (P n) (atBase n) ≃* FundamentalGroup (body n) (Face.origin n) :=
  MulEquiv.ofBijective (FundamentalGroup.map (up n) (atBase n))
    ⟨Function.LeftInverse.injective (g := FundamentalGroup.map (down n) (Face.origin n))
      (fun g => by
        obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
        have h : FundamentalGroup.fromPath (.mk p) = g := congrArg FundamentalGroup.fromPath hp
        rw [← h]
        rfl),
      fun g => ⟨_,section_inverse n g⟩⟩

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Fibres
