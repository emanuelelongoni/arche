import Arche.Lessons.Astra.LinearProjectiveSpace1.Duality
open Arche.Lessons.Astra.LinearProjectiveSpace1.Duality
namespace Arche.Lessons.Astra.LinearProjectiveSpace1.Hyperplanes
open Module Matrix Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization
noncomputable section
variable {n : ℕ} {F : Type*} [Field F]


abbrev Fixed (g : GL (Fin n) F) := {p : Point n F // g • p = p}
abbrev FixedH (g : GL (Fin n) F) := {H : Hyper n F // move g H = H}
abbrev tr (g : GL (Fin n) F) := twist (g⁻¹)
abbrev E (g : GL (Fin n) F) (a : Fˣ) := LinearMap.ker (g.val - a.val • 1).mulVecLin

lemma dim (M : Matrix (Fin n) (Fin n) F) :
    finrank F (LinearMap.ker M.mulVecLin) = finrank F (LinearMap.ker Mᵀ.mulVecLin) := by
  let L := LinearMap.range M.mulVecLin
  let e := dotProductEquiv F (Fin n)
  have he : (LinearMap.ker Mᵀ.mulVecLin).map e.toLinearMap = L.dualAnnihilator := by
    ext f
    obtain ⟨v,rfl⟩ := e.surjective f
    rw [Submodule.map_equiv_eq_comap_symm,Submodule.mem_comap,LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply,LinearMap.mem_ker,Submodule.mem_dualAnnihilator]
    change Mᵀ *ᵥ v = 0 ↔ _
    rw [mulVec_transpose,← dotProduct_eq_zero_iff]
    constructor
    · rintro h _ ⟨x,rfl⟩
      change v ⬝ᵥ M *ᵥ x = 0
      rw [dotProduct_mulVec,h]
    · intro h x
      rw [← dotProduct_mulVec]
      exact h _ ⟨x,rfl⟩
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  rw [← he,LinearEquiv.finrank_map_eq] at d
  exact Nat.add_left_cancel (M.mulVecLin.finrank_range_add_finrank_ker.trans d.symm)

def onE (g : GL (Fin n) F) (a : Fˣ) : E g a ≃ₗ[F] E (tr g) a :=
  LinearEquiv.ofFinrankEq _ _ (by
    have d := dim (g.val - a.val • 1)
    rw [transpose_sub,transpose_smul,transpose_one] at d
    have ht : (tr g).val = g.valᵀ := by rw [tr,twist_val,inv_inv]
    unfold E; rw [ht]; exact d)

def proj {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (e : V ≃ₗ[F] W) : ℙ F V ≃ ℙ F W where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv := by
    intro x
    induction x using Projectivization.ind with
    | h v hv =>
      rw [map_mk,map_mk,mk_eq_mk_iff']
      exact ⟨1,by simp⟩
  right_inv := by
    intro x
    induction x using Projectivization.ind with
    | h v hv =>
      rw [map_mk,map_mk,mk_eq_mk_iff']
      exact ⟨1,by simp⟩

lemma memE (g : GL (Fin n) F) (a : Fˣ) (v : Vec n F) :
    v ∈ E g a ↔ g • v = a.val • v := by
  rw [LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero]; rfl

abbrev allE (g : GL (Fin n) F) := Σ a : Fˣ, ℙ F (E g a)

def forget (g : GL (Fin n) F) (i : allE g) : Fixed g :=
  ⟨Projectivization.map (E g i.1).subtype (E g i.1).subtype_injective i.2,by
    rcases i with ⟨a,x⟩
    induction x using Projectivization.ind with
    | h v hv =>
      rw [map_mk,smul_mk,mk_eq_mk_iff']
      exact ⟨a.val,((memE g a v.val).mp v.property).symm⟩⟩

lemma rep_mem (g : GL (Fin n) F) (i : allE g) : (forget g i).val.rep ∈ E g i.1 := by
  rcases i with ⟨a,x⟩
  induction x using Projectivization.ind with
  | h v hv =>
    simp only [forget,map_mk]
    obtain ⟨u,h⟩ := exists_smul_eq_mk_rep F _ (show (E g a).subtype v ≠ 0 from
      ((E g a).subtype_injective.ne hv))
    rw [← h]
    exact (E g a).smul_mem u.val v.property

def pieces (g : GL (Fin n) F) : allE g ≃ Fixed g := Equiv.ofBijective (forget g) (by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ h
    have ha := (memE g a _).mp (rep_mem g ⟨a,x⟩)
    have hb := (memE g b _).mp (rep_mem g ⟨b,y⟩)
    rw [h] at ha
    have e : a = b := Units.ext (smul_left_injective F
      (forget g ⟨b,y⟩).val.rep_ne_zero (ha.symm.trans hb))
    subst b
    have xy : x = y := Projectivization.map_injective (E g a).subtype
      (E g a).subtype_injective (congrArg Subtype.val h)
    rw [xy]
  · rintro ⟨x,hx⟩
    induction x using Projectivization.ind with
    | h v hv =>
      rw [smul_mk,mk_eq_mk_iff] at hx
      obtain ⟨a,ha⟩ := hx
      let v' : E g a := ⟨v,(memE g a v).mpr ha.symm⟩
      have hv' : v' ≠ 0 := fun e => hv (congrArg Subtype.val e)
      exact ⟨⟨a,Projectivization.mk F v' hv'⟩,rfl⟩)

def fixedDual (g : GL (Fin n) F) : FixedH g ≃ Fixed (tr g) :=
  delta.subtypeEquiv fun H => by
    rw [← delta.injective.eq_iff,equivariant,tr,map_inv,inv_smul_eq_iff]
    exact eq_comm

def fixed (g : GL (Fin n) F) : Fixed g ≃ FixedH g :=
  (pieces g).symm.trans ((Equiv.sigmaCongrRight (fun a => proj (onE g a))).trans
    ((pieces (tr g)).trans (fixedDual g).symm))

lemma finite_point [Finite F] : Finite (Point n F) :=
  Finite.of_surjective (Projectivization.mk' F) fun x => ⟨⟨x.rep,x.rep_ne_zero⟩,mk_rep x⟩


def same : Point 2 F ≃ Hyper 2 F :=
  (equivSubmodule F (Vec 2 F)).trans ((Equiv.refl _).subtypeEquiv fun _ => by simp; rfl)

lemma same_act (g : GL (Fin 2) F) (x : Point 2 F) : same (g • x) = move g (same x) := by
  apply Subtype.ext
  change (g • x).submodule = x.submodule.map (act g).toLinearMap
  induction x using Projectivization.ind with
  | h v hv =>
    rw [smul_mk,submodule_mk,submodule_mk,Submodule.map_span,Set.image_singleton]
    rfl

lemma noMap (hn : 3 ≤ n) (φ : Point n F → Hyper n F)
    (h : ∀ (g : SL(n,F)) (x : Point n F), φ (g • x) = move g.toGL (φ x)) : False := by
  let o : Fin n := ⟨0,by omega⟩
  let w : Vec n F := Pi.single o 1
  have hw : w ≠ 0 := by simp [w]
  let p := Projectivization.mk F w hw
  obtain ⟨v,hv,hH⟩ := exists_row (φ p)
  -- Use a shear from the top row if i = o, otherwise a shear in the lower block.
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hall
    exact hv (funext hall)
  obtain ⟨j,hij,hjo⟩ : ∃ j : Fin n, i ≠ j ∧ j ≠ o := by
    by_cases h1 : i.val = 1
    · exact ⟨⟨2,by omega⟩,by intro e; have he := congrArg Fin.val e; simp at he; omega,by simp [o]⟩
    · exact ⟨⟨1,by omega⟩,by intro e; have he := congrArg Fin.val e; simp at he; omega,by simp [o]⟩
  let g : SL(n,F) := SpecialLinearGroup.transvection hij 1
  have hg : g • w = w := by
    change (1 + Matrix.single i j (1 : F)) *ᵥ w = w
    rw [add_mulVec,one_mulVec,single_mulVec_eq]
    simp [w,hjo]
  have hp : g • p = p := by
    unfold p; rw [smul_mk,mk_eq_mk_iff']
    exact ⟨1,(one_smul F w).trans hg.symm⟩
  have hp' : g⁻¹ • p = p := by rw [inv_smul_eq_iff,hp]
  have fix := congrArg delta (h g⁻¹ p)
  rw [hp',← hH,equivariant,delta_kernel,smul_mk,mk_eq_mk_iff'] at fix
  obtain ⟨a,ha⟩ := fix
  have hat : (twist (SpecialLinearGroup.toGL g⁻¹)).val =
      (1 + Matrix.single j i (1 : F)) := by
    rw [twist_val,map_inv, inv_inv]
    change (1 + Matrix.single i j (1 : F))ᵀ = _
    rw [transpose_add,transpose_one,transpose_single]
  change a • ((twist (SpecialLinearGroup.toGL g⁻¹)).val *ᵥ v) = v at ha
  rw [hat,add_mulVec,one_mulVec,single_mulVec_eq,one_mul] at ha
  have hai : a * v i = v i := by simpa [hij] using congrFun ha i
  have ha1 : a = 1 := mul_right_cancel₀ hi (hai.trans (one_mul _).symm)
  rw [ha1,one_smul] at ha
  exact hi (by simpa using congrFun ha j)

def twistP : PGL(Fin n,F) →* PGL(Fin n,F) :=
  QuotientGroup.map _ _ twist.toMonoidHom (by
    intro z hz
    apply Subgroup.mem_center_iff.mpr
    intro g
    obtain ⟨a,rfl⟩ := twist.surjective g
    change twist a * twist z = twist z * twist a
    rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hz])

def moveP (g : PGL(Fin n,F)) (H : Hyper n F) : Hyper n F := delta.symm (twistP g • delta H)

lemma moveP_mk (g : GL (Fin n) F) (H : Hyper n F) : moveP (ProjGenLinGroup.mk g) H = move g H := by
  apply delta.injective
  rw [moveP,Equiv.apply_symm_apply,equivariant]
  rfl

def NoEquivariant {Γ : Type*} [Group Γ] [MulAction Γ (Point n F)]
    (m : Γ → Hyper n F → Hyper n F) : Prop :=
  ¬ ∃ φ : Point n F ≃ Hyper n F, ∀ (g : Γ) (x : Point n F), φ (g • x) = m g (φ x)

def moveS (g : SL(n,F)) (H : Hyper n F) := move g.toGL H
def movePS (g : PSL(n,F)) (H : Hyper n F) := moveP g.toPGL H

theorem hyperplanes (n : ℕ) (F : Type*) [Field F] :
    (∀ g : GL (Fin n) F, (twist g).val = (g⁻¹).valᵀ ∧ twist (twist g) = g) ∧
    (∀ H : Hyper n F, ∃ v : Vec n F, ∃ hv : v ≠ 0, kernel v hv = H) ∧
    (∀ (v u : Vec n F) (hv : v ≠ 0) (hu : u ≠ 0),
      kernel v hv = kernel u hu ↔ ∃ c : Fˣ, c • u = v) ∧
    (∀ (v : Vec n F) (hv : v ≠ 0), delta (kernel v hv) = Projectivization.mk F v hv) ∧
    (∀ (g : GL (Fin n) F) (H : Hyper n F), delta (move g H) = twist g • delta H) ∧
    (∀ g : GL (Fin n) F, Nonempty (Fixed g ≃ FixedH g) ∧
      (Finite F → Finite (Fixed g) ∧ Finite (FixedH g) ∧ Nat.card (Fixed g) = Nat.card (FixedH g))) ∧
    (∀ (g : GL (Fin 2) F) (x : Point 2 F), same (g • x) = move g (same x)) ∧
    (∀ (g : GL (Fin n) F) (H : Hyper n F), moveP (ProjGenLinGroup.mk g) H = move g H) ∧
    (3 ≤ n → NoEquivariant (moveS (n := n) (F := F)) ∧ NoEquivariant (move (n := n) (F := F)) ∧
      NoEquivariant (moveP (n := n) (F := F)) ∧ NoEquivariant (movePS (n := n) (F := F))) := by
  obtain ⟨aut,ex,un,de,eq⟩ := duality n F
  refine ⟨aut,ex,un,de,eq,?_,same_act,moveP_mk,?_⟩
  · intro g
    refine ⟨⟨fixed g⟩,fun h => ?_⟩
    have : Finite (Point n F) := finite_point
    exact ⟨inferInstance,Finite.of_equiv _ (fixed g),Nat.card_congr (fixed g)⟩
  · intro hn
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨φ,h⟩
      exact noMap hn φ h
    · rintro ⟨φ,h⟩
      exact noMap hn φ (fun g => h g.toGL)
    · rintro ⟨φ,h⟩
      apply noMap hn φ
      intro g x
      exact (h (ProjGenLinGroup.mk g.toGL) x).trans (moveP_mk _ _)
    · rintro ⟨φ,h⟩
      apply noMap hn φ
      intro g x
      exact (h (g : PSL(n,F)) x).trans (moveP_mk g.toGL _)

end
end Arche.Lessons.Astra.LinearProjectiveSpace1.Hyperplanes
