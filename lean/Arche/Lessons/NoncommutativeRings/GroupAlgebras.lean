import Mathlib
namespace Arche.Lessons.NoncommutativeRings.GroupAlgebras

open MonoidAlgebra Module
noncomputable section

lemma split {K A B C : Type*} [Field K] [Ring A] [Ring B] [Ring C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K C]
    (f : A →ₐ[K] B) (g : A →ₐ[K] C) (e : A) (fe : f e = 1) (ge : g e = 0)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (dim : finrank K A = finrank K B + finrank K C) :
    Nonempty (A ≃ₐ[K] B × C) := by
  have onto : Function.Surjective (f.prod g) := by
    rintro ⟨b,c⟩
    obtain ⟨x,rfl⟩ := hf b
    obtain ⟨y,rfl⟩ := hg c
    exact ⟨x*e+y*(1-e),by simp [fe,ge]⟩
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (f.prod g).toLinearMap) (by rw [Module.finrank_prod,dim])).mpr onto
  have idem : e*e = e := inj (by change (f.prod g) _ = (f.prod g) _; simp [fe,ge])
  have central (x : A) : e*x = x*e :=
    inj (by change (f.prod g) _ = (f.prod g) _; simp [fe,ge])
  exact ⟨AlgEquiv.ofBijective (f.prod g) ⟨inj,onto⟩⟩

abbrev S := Equiv.Perm (Fin 3)
abbrev V := Fin 2 → ℂ
def plane (x : V) : Fin 3 → ℂ := ![x 0,x 1,-(x 0+x 1)]
def act (s : S) (x : V) : V := fun i => plane x (s.symm i.castSucc)

lemma plane_act (s : S) (x : V) : plane (act s x) = fun j => plane x (s.symm j) := by
  have h : ∑ j, plane x (s.symm j) = 0 := by
    rw [Equiv.sum_comp s.symm]
    simp [Fin.sum_univ_succ,plane]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
  funext j
  fin_cases j
  · rfl
  · rfl
  · change -(plane x (s.symm 0)+plane x (s.symm 1)) = plane x (s.symm 2)
    change plane x (s.symm 0) + (plane x (s.symm 1) + plane x (s.symm 2)) = 0 at h
    linear_combination -h

def rho : S →* End ℂ V where
  toFun s :=
    { toFun := act s
      map_add' := by
        intro x y
        funext i
        simp only [act,Pi.add_apply]
        generalize s.symm i.castSucc = j
        fin_cases j <;> simp [plane]; ring
      map_smul' := by
        intro a x
        funext i
        simp only [act,Pi.smul_apply,RingHom.id_apply]
        generalize s.symm i.castSucc = j
        fin_cases j <;> simp [plane]; ring }
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    fin_cases i <;> rfl
  map_mul' s t := by
    apply LinearMap.ext
    intro x
    funext i
    change plane x _ = plane (act t x) _
    rw [plane_act]
    rfl

abbrev R := MonoidAlgebra ℂ S
def rep := MonoidAlgebra.lift ℂ (End ℂ V) S rho
abbrev a : S := Equiv.swap 0 1
abbrev b : S := Equiv.swap 1 2
abbrev c : S := a*b

lemma irreducible (U : Submodule ℂ V)
    (stable : ∀ s : S, ∀ x ∈ U, act s x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases hu : U = ⊥
  · exact Or.inl hu
  right
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  have swapA (v : V) : act a v = ![v 1,v 0] := by funext i; fin_cases i <;> rfl
  have swapB (v : V) : act b v = ![v 0,-(v 0+v 1)] := by funext i; fin_cases i <;> rfl
  have axis (v : V) (hv : v ∈ U) (hne : v 0 + 2*v 1 ≠ 0) : ![0,1] ∈ U := by
    have h := U.smul_mem (v 0 + 2*v 1)⁻¹ (U.sub_mem hv (stable b v hv))
    rw [swapB] at h
    convert h using 1
    funext i
    fin_cases i
    · change (0:ℂ) = _ * (v 0-v 0)
      rw [sub_self,mul_zero]
    · change (1:ℂ) = _ * (v 1 - -(v 0+v 1))
      rw [show v 1 - -(v 0 + v 1) = v 0 + 2*v 1 by ring,inv_mul_cancel₀ hne]
  have y : ![0,1] ∈ U := by
    by_cases h : x 0 + 2*x 1 = 0
    · apply axis _ (stable a x hx)
      rw [swapA]
      change x 1 + 2*x 0 ≠ 0
      intro e
      apply nx
      funext i
      fin_cases i
      · change x 0 = 0
        linear_combination (2*e-h)/3
      · change x 1 = 0
        linear_combination (2*h-e)/3
    · exact axis x hx h
  have z := stable a _ y
  rw [swapA] at z
  apply top_unique
  intro v _
  convert U.add_mem (U.smul_mem (v 0) z) (U.smul_mem (v 1) y) using 1
  funext i
  fin_cases i <;> simp

lemma burnside : Function.Surjective rep := by
  let A := rep.range
  have simple : IsSimpleModule A V := by
    refine (isSimpleModule_iff A V).mpr ⟨fun U => ?_⟩
    have hu := irreducible (U.restrictScalars ℂ) (fun s x hx =>
      U.smul_mem (⟨rho s,of ℂ S s,MonoidAlgebra.lift_of rho s⟩ : A) hx)
    rcases hu with e|e
    · left; exact SetLike.ext fun x => SetLike.ext_iff.mp e x
    · right; exact SetLike.ext fun x => SetLike.ext_iff.mp e x
  have scalar (f : End A V) : ∃ t : ℂ, ∀ x, f x = t • x := by
    obtain ⟨t,ht⟩ := End.exists_eigenvalue (f.restrictScalars ℂ)
    obtain ⟨x,hx,nz⟩ := ht.exists_hasEigenvector
    let g : End A V := f - t • LinearMap.id
    have hz : g x = 0 := sub_eq_zero.mpr (End.mem_eigenspace_iff.mp hx)
    have hg := (LinearMap.injective_or_eq_zero (R := A) g).resolve_left (fun i => nz (i (hz.trans (map_zero g).symm)))
    exact ⟨t,fun y => sub_eq_zero.mp (show g y = 0 by rw [hg]; rfl)⟩
  intro T
  let basis := Module.finBasis ℂ V
  let F : End (End A V) V :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := by
        intro f x
        obtain ⟨t,ht⟩ := scalar f
        change T (f x) = f (T x)
        rw [ht,ht,map_smul] }
  obtain ⟨r,hr⟩ := jacobson_density (R := A) F (Finset.univ.image basis)
  have e : T = r.val := basis.ext (fun i => hr _ (Finset.mem_image_of_mem basis (Finset.mem_univ i)))
  rw [e]
  exact r.property

def signs : S →* ℂ × ℂ where
  toFun s := (1, ((Equiv.Perm.sign s : ℤˣ) : ℤ))
  map_one' := by simp
  map_mul' x y := by simp

def chars := MonoidAlgebra.lift ℂ (ℂ × ℂ) S signs

/-- ring.noncomm.eg-group-algebras, the symmetric group on three letters. -/
theorem three : Nonempty (R ≃ₐ[ℂ] (ℂ × ℂ) × Matrix (Fin 2) (Fin 2) ℂ) := by
  let e : R := (3:ℂ)⁻¹ • (1 + of ℂ S c + of ℂ S (c*c))
  let g := LinearMap.toMatrixAlgEquiv'.toAlgHom.comp rep
  apply split chars g e
  · have sc : signs c = 1 := by
      ext <;> simp [signs,c,a,b]
    simp only [e,map_smul,map_add,map_one,chars,lift_of]
    rw [map_mul signs c c,sc]
    ext <;> norm_num
  · suffices rep e = 0 by simp [g,this]
    simp only [e,rep,map_smul,map_add,map_one,lift_of]
    apply LinearMap.ext
    intro x
    funext i
    have h : act c x = ![-(x 0+x 1),x 0] := by funext j; fin_cases j <;> rfl
    have t : act (c*c) x = ![x 1,-(x 0+x 1)] := by funext j; fin_cases j <;> rfl
    change (3:ℂ)⁻¹ * (x i + act c x i + act (c*c) x i) = 0
    rw [h,t]
    fin_cases i <;> simp; ring
  · rintro ⟨x,y⟩
    refine ⟨((x+y)/2) • (1:R) + ((x-y)/2) • of ℂ S a, ?_⟩
    simp only [chars,map_add,map_smul,map_one,lift_of]
    ext <;> simp [signs,a] <;> ring
  · exact LinearMap.toMatrixAlgEquiv'.surjective.comp burnside
  · rw [finrank_eq_card_basis (MonoidAlgebra.basis S ℂ)]
    simp [S,Fintype.card_perm,finrank_prod,Module.finrank_matrix,Nat.factorial]
namespace Eight
open QuaternionGroup
abbrev Q := QuaternionGroup 2
abbrev H := Quaternion ℝ
abbrev Four := ℝ × ℝ × ℝ × ℝ
abbrev G := MonoidAlgebra ℝ Q

-- a is i and x is j, so xa is -k.
def table : Q → (ℤ × ℤ × ℤ × ℤ) × Quaternion ℤ
  | .a i => match i.val with
    | 0 => ((1,1,1,1),⟨1,0,0,0⟩)
    | 1 => ((1,-1,1,-1),⟨0,1,0,0⟩)
    | 2 => ((1,1,1,1),⟨-1,0,0,0⟩)
    | _ => ((1,-1,1,-1),⟨0,-1,0,0⟩)
  | .xa i => match i.val with
    | 0 => ((1,1,-1,-1),⟨0,0,1,0⟩)
    | 1 => ((1,-1,-1,1),⟨0,0,0,-1⟩)
    | 2 => ((1,1,-1,-1),⟨0,0,-1,0⟩)
    | _ => ((1,-1,-1,1),⟨0,0,0,1⟩)

set_option maxHeartbeats 800000 in
lemma mult (s t : Q) : table (s*t) = table s * table t := by
  cases s <;> cases t <;> rename_i i j <;> fin_cases i <;> fin_cases j <;> rfl

def four : Q →* Four where
  toFun s := let z := (table s).1; (z.1,z.2.1,z.2.2.1,z.2.2.2)
  map_one' := by
    change ((↑(1:ℤ):ℝ), (↑(1:ℤ):ℝ), (↑(1:ℤ):ℝ), (↑(1:ℤ):ℝ)) = (1:Four)
    simp
  map_mul' s t := by simp [mult]

def quat : Q →* H where
  toFun s := let z := (table s).2; ⟨z.re,z.imI,z.imJ,z.imK⟩
  map_one' := by
    change (⟨↑(1:ℤ),↑(0:ℤ),↑(0:ℤ),↑(0:ℤ)⟩ : H) = 1
    norm_num
  map_mul' s t := by
    rw [mult]
    ext <;> simp [sub_eq_add_neg]

def f := MonoidAlgebra.lift ℝ Four Q four
def g := MonoidAlgebra.lift ℝ H Q quat
abbrev u (s : Q) := of ℝ Q s

lemma f0 : f (u (.a 2)) = 1 := by
  rw [f,u,lift_of]
  change ((↑(1:ℤ):ℝ), (↑(1:ℤ):ℝ), (↑(1:ℤ):ℝ), (↑(1:ℤ):ℝ)) = (1:Four)
  simp

lemma g0 : g (u (.a 2)) = -1 := by
  rw [g,u,lift_of]
  change (⟨↑(-1:ℤ),↑(0:ℤ),↑(0:ℤ),↑(0:ℤ)⟩ : H) = -1
  norm_num; rfl

lemma ontoFour : Function.Surjective f := by
  rintro ⟨w,x,y,z⟩
  refine ⟨((w+x+y+z)/4) • (1:G) + ((w-x+y-z)/4) • u (.a 1) +
    ((w+x-y-z)/4) • u (.xa 0) + ((w-x-y+z)/4) • u (.xa 1), ?_⟩
  have i : four (.a 1) = (1,-1,1,-1) := by
    change ((↑(1:ℤ):ℝ),(↑(-1:ℤ):ℝ),(↑(1:ℤ):ℝ),(↑(-1:ℤ):ℝ)) = _
    norm_num
  have j : four (.xa 0) = (1,1,-1,-1) := by
    change ((↑(1:ℤ):ℝ),(↑(1:ℤ):ℝ),(↑(-1:ℤ):ℝ),(↑(-1:ℤ):ℝ)) = _
    norm_num
  have k : four (.xa 1) = (1,-1,-1,1) := by
    change ((↑(1:ℤ):ℝ),(↑(-1:ℤ):ℝ),(↑(-1:ℤ):ℝ),(↑(1:ℤ):ℝ)) = _
    norm_num
  simp only [f,u,map_add,map_smul,map_one,lift_of,i,j,k]
  ext <;> simp <;> ring

lemma ontoH : Function.Surjective g := by
  intro h
  refine ⟨h.re • (1:G) + h.imI • u (.a 1) + h.imJ • u (.xa 0) + h.imK • u (.xa 3), ?_⟩
  have i : quat (.a 1) = ⟨0,1,0,0⟩ := by
    change (⟨↑(0:ℤ),↑(1:ℤ),↑(0:ℤ),↑(0:ℤ)⟩ : H) = _
    norm_num
  have j : quat (.xa 0) = ⟨0,0,1,0⟩ := by
    change (⟨↑(0:ℤ),↑(0:ℤ),↑(1:ℤ),↑(0:ℤ)⟩ : H) = _
    norm_num
  have k : quat (.xa 3) = ⟨0,0,0,1⟩ := by
    change (⟨↑(0:ℤ),↑(0:ℤ),↑(0:ℤ),↑(1:ℤ)⟩ : H) = _
    norm_num
  simp only [g,u,map_add,map_smul,map_one,lift_of,i,j,k]
  ext <;> simp

/-- ring.noncomm.eg-group-algebras, the quaternion group of order eight. -/
theorem eight : Nonempty (G ≃ₐ[ℝ] Four × H) := by
  let e := (2:ℝ)⁻¹ • ((1:G) + u (.a 2))
  refine split f g e ?_ ?_ ontoFour ontoH ?_
  · unfold e
    rw [map_smul,map_add,map_one,f0]
    ext <;> norm_num
  · simp only [e,map_smul,map_add,map_one,g0,add_neg_cancel,smul_zero]
  · rw [finrank_eq_card_basis (MonoidAlgebra.basis Q ℝ)]
    simp [Q,Four,H,QuaternionGroup.card,finrank_prod,Quaternion.finrank_eq_four]
end Eight

end

/-- ring.noncomm.eg-group-algebras: both real and complex decompositions. -/
theorem certificate :
    Nonempty (R ≃ₐ[ℂ] (ℂ × ℂ) × Matrix (Fin 2) (Fin 2) ℂ) ∧
    Nonempty (Eight.G ≃ₐ[ℝ] Eight.Four × Eight.H) :=
  ⟨three,Eight.eight⟩
end Arche.Lessons.NoncommutativeRings.GroupAlgebras
