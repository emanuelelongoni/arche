import Mathlib
import Arche.Lessons.Linear.SolidModels

namespace Arche.Lessons.Zoo.TetrahedronRotations

open Matrix MulAction Arche.Lessons.Linear RotationGroupsOfSolids
attribute [local instance] RotationGroupsOfSolids.action
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
local notation "V" => (Fin 3 → ℝ)
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "S" => specialOrthogonalGroup (Fin 3) ℝ

-- group
/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Indices start at zero. -/
def v : Fin 4 → V := ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Distinct labels. -/
theorem distinct : Function.Injective v := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [v,funext_iff,Fin.forall_fin_succ]

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. The labelled vertices exhaust the model. -/
theorem vertices : Set.range v = tetra := by
  ext x
  simp [tetra,v]; tauto

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Vertex indexing. -/
def labels : Fin 4 ≃ ↥tetra :=
  (Equiv.ofInjective v distinct).trans (Equiv.subtypeEquivRight (fun x => Set.ext_iff.mp vertices x))

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Each image has a label. -/
theorem moves (g : Rot tetra) (i : Fin 4) : ∃ j, g • v i = v j := by
  have hm : g • v i ∈ tetra := by
    exact ((memRot _ _).mp g.property).le ⟨v i,vertices ▸ Set.mem_range_self i,rfl⟩
  obtain ⟨j,hj⟩ := vertices.ge hm
  exact ⟨j,hj.symm⟩

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. group on the four labels. -/
theorem recording : ∃ ρ : Rot tetra →* Equiv.Perm (Fin 4),
    ∀ g i, g • v i = v (ρ g i) := by
  choose f hf using moves
  have inj (g : Rot tetra) : Function.Injective (f g) := by
    intro i j h
    apply distinct
    apply MulAction.injective g
    exact (hf g i).trans ((congrArg v h).trans (hf g j).symm)
  refine ⟨{ toFun := fun g => Equiv.ofBijective (f g)
              (Finite.injective_iff_bijective.mp (inj g))
            map_one' := ?_
            map_mul' := ?_ }, hf⟩
  · apply Equiv.ext
    intro i
    change f 1 i = i
    apply distinct
    rw [← hf]; exact one_smul _ _
  · intro g h
    apply Equiv.ext
    intro i
    change f (g*h) i = f g (f h i)
    apply distinct
    rw [← hf, ← hf, ← hf]; exact mul_smul g h _

-- injective
/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Three basis columns. -/
def cols (a b c : V) : M := (Matrix.of ![a,b,c])ᵀ

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Agreement on three columns of nonzero determinant. -/
theorem agree {A B : M} {a b c : V} (hd : (cols a b c).det ≠ 0)
    (ha : A *ᵥ a = B *ᵥ a) (hb : A *ᵥ b = B *ᵥ b) (hc : A *ᵥ c = B *ᵥ c) :
    A = B := by
  have h : A * cols a b c = B * cols a b c := by
    ext i j
    fin_cases j
    · exact congrFun ha i
    · exact congrFun hb i
    · exact congrFun hc i
  simpa only [Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), mul_one]
    using congrArg (· * (cols a b c)⁻¹) h

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. The first three vertices determine a rotation. -/
theorem faithful (ρ : Rot tetra →* Equiv.Perm (Fin 4))
    (h : ∀ g i, g • v i = v (ρ g i)) : Function.Injective ρ := by
  intro g f he
  have same (i : Fin 4) : g • v i = f • v i := by rw [h,h,he]
  have hd : (cols (v 0) (v 1) (v 2)).det = 4 := by norm_num [cols,det_fin_three,v]
  apply Subtype.ext
  apply Subtype.ext
  exact agree (by rw [hd]; norm_num : (cols (v 0) (v 1) (v 2)).det ≠ 0)
    (same 0) (same 1) (same 2)


-- orbit
/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Half turns, including the trivial choice. -/
def D : Fin 4 → S := ![1,d₁,d₂,d₃]

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. The double transpositions. -/
theorem turns (i j : Fin 4) :
    D i • v j = v (![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] i j) := by
  change (D i).val *ᵥ v j = _
  fin_cases i <;> fin_cases j <;>
    norm_num [D,d₁,d₂,d₃,v,funext_iff,Fin.forall_fin_succ,mulVec,dotProduct,Fin.sum_univ_three]

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Preservation on labels suffices. -/
theorem preserves (g : S) (h : ∀ i, ∃ j, g • v i = v j) : g ∈ Rot tetra := by
  apply onto (vertices ▸ Set.finite_range v)
  intro x hx
  obtain ⟨i,rfl⟩ := vertices.ge hx
  obtain ⟨j,hj⟩ := h i
  exact vertices.le ⟨j,hj.symm⟩

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Membership of the half turns. -/
theorem Dmem (i : Fin 4) : D i ∈ Rot tetra :=
  preserves _ fun j => ⟨_,turns i j⟩

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Read the half turn from its first image. -/
theorem first (i : Fin 4) : D i • v 0 = v i := by
  rw [turns]; fin_cases i <;> rfl

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. All four vertices occur. -/
theorem fullOrbit : orbit (Rot tetra) (v 0) = tetra := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨j,hj⟩ := moves g 0
    exact vertices.le ⟨j,hj.symm⟩
  · intro hx
    obtain ⟨i,rfl⟩ := vertices.ge hx
    exact ⟨⟨D i,Dmem i⟩,first i⟩

-- stabiliser (a)
/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. The coordinate cycle fixes the first vertex. -/
theorem cycleImages (i : Fin 4) : cyc • v i = v (![0,2,3,1] i) := by
  change cyc.val *ᵥ v i = _
  fin_cases i <;>
    norm_num [cyc,v,funext_iff,Fin.forall_fin_succ,mulVec,dotProduct,Fin.sum_univ_three]

open PolesOfRotationGroup
local notation "H" => stab (Rot tetra) (v 0)

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Three rotations in the stabiliser. -/
def C (k : Fin 3) : H :=
  ⟨cyc^k.val, Subgroup.pow_mem _ (show cyc ∈ H from
    ⟨preserves _ fun i => ⟨_,cycleImages i⟩,cycleImages 0⟩) _⟩

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Distinguish the three powers at the second vertex. -/
theorem second (k : Fin 3) : (C k).val • v 1 = v k.succ := by
  change (cyc^k.val) • v 1 = _
  fin_cases k
  · exact one_smul S (v 1)
  · change (cyc^1) • v 1 = v 2
    rw [pow_one]; exact cycleImages 1
  · change (cyc^2) • v 1 = v 3
    rw [sq]
    exact (mul_smul cyc cyc (v 1)).trans
      ((congrArg (fun x : V => cyc • x) (cycleImages 1)).trans (cycleImages 2))


-- stabiliser (b)
/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Exhibit the common normal line and a basis for each second vertex. -/
theorem normalLine (k : Fin 3) :
    ∃ n : V, n ⬝ᵥ v 0 = 0 ∧ n ⬝ᵥ v k.succ = 0 ∧ n ⬝ᵥ n = 2 ∧
      (cols (v 0) (v k.succ) n).det ≠ 0 ∧
      ∀ x : V, x ⬝ᵥ v 0 = 0 → x ⬝ᵥ v k.succ = 0 → ∃ c : ℝ, x = c • n := by
  fin_cases k
  · refine ⟨![0,1,-1], ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [dotProduct,Fin.sum_univ_three,v,cols,det_fin_three]
    intro x h h'
    refine ⟨x 1, ?_⟩
    funext j
    fin_cases j <;> norm_num <;> linarith
  · refine ⟨![1,0,-1], ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [dotProduct,Fin.sum_univ_three,v,cols,det_fin_three]
    intro x h h'
    refine ⟨x 0, ?_⟩
    funext j
    fin_cases j <;> norm_num <;> linarith
  · refine ⟨![1,-1,0], ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [dotProduct,Fin.sum_univ_three,v,cols,det_fin_three]
    intro x h h'
    refine ⟨x 0, ?_⟩
    funext j
    fin_cases j <;> norm_num <;> linarith

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Two fixed vertices force the identity by the determinant on the normal line. -/
theorem fixesTwo (g : Rot tetra) (k : Fin 3) (ha : g.val • v 0 = v 0)
    (hb : g.val • v k.succ = v k.succ) : g = 1 := by
  obtain ⟨n,na,nb,nn,hd,line⟩ := normalLine k
  have iso (x y : V) : (g.val • x) ⬝ᵥ (g.val • y) = x ⬝ᵥ y := dot g.val x y
  obtain ⟨c,hc⟩ := line (g.val • n)
    (by simpa only [ha,na] using iso n (v 0))
    (by simpa only [hb,nb] using iso n (v k.succ))
  have sign : c = 1 ∨ c = -1 := by
    have h := iso n n
    rw [hc,smul_dotProduct,dotProduct_smul,nn,smul_eq_mul,smul_eq_mul] at h
    exact mul_eq_zero.mp (show (c-1)*(c- -1) = 0 by nlinarith) |>.imp sub_eq_zero.mp sub_eq_zero.mp
  let B := cols (v 0) (v k.succ) n
  have diag : g.val.val * B = Matrix.of (fun i j => ![1,1,c] j * B i j) := by
    ext i j
    fin_cases j
    · exact (congrFun ha i).trans (one_mul _).symm
    · exact (congrFun hb i).trans (one_mul _).symm
    · exact congrFun hc i
  have detEq := congrArg Matrix.det diag
  rw [det_mul,det_mul_row,Fin.prod_univ_three] at detEq
  have detc : g.val.val.det = c := by
    apply mul_right_cancel₀ (show B.det ≠ 0 from hd)
    simpa using detEq
  have one : c = 1 := by
    rcases sign with h|h
    · exact h
    · linarith [(mem_specialOrthogonalGroup_iff.mp g.val.property).2]
  rw [one,one_smul] at hc
  apply Subtype.ext
  apply Subtype.ext
  change g.val.val = (1:M)
  exact agree hd (ha.trans (one_mulVec _).symm) (hb.trans (one_mulVec _).symm)
    (hc.trans (one_mulVec _).symm)


-- stabiliser (c)
/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. The second image determines a stabiliser element. -/
theorem determined (g h : H) (eq : g.val • v 1 = h.val • v 1) : g = h := by
  let t : Rot tetra := ⟨h.val⁻¹ * g.val, (Rot tetra).mul_mem
    ((Rot tetra).inv_mem h.property.1) g.property.1⟩
  have ht := fixesTwo t 0 (h⁻¹ * g : H).property.2 (by
    exact (mul_smul h.val⁻¹ g.val (v 1)).trans
      ((congrArg (fun x : V => h.val⁻¹ • x) eq).trans (inv_smul_smul h.val (v 1))))
  apply Subtype.ext
  exact (inv_mul_eq_one.mp (show h.val⁻¹ * g.val = 1 from congrArg Subtype.val ht)).symm

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Exactly the three powers of the cycle. -/
theorem stabiliser : Function.Bijective C := by
  constructor
  · intro i j eq
    apply Fin.succ_injective
    apply distinct
    rw [← second,← second,eq]
  · intro g
    obtain ⟨i,hi⟩ := moves ⟨g.val,g.property.1⟩ 1
    change g.val • v 1 = v i at hi
    cases i using Fin.cases with
    | zero =>
      have bad : v 1 = v 0 := MulAction.injective g.val
        (hi.trans (show g.val • v 0 = v 0 from g.property.2).symm)
      exact absurd (distinct bad) (by decide)
    | succ k => exact ⟨k,determined _ _ ((second k).trans hi.symm)⟩

-- list
/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. The twelve products indexed by the two choices. -/
def products (p : Fin 4 × Fin 3) : Rot tetra :=
  ⟨D p.1 * (C p.2).val,(Rot tetra).mul_mem (Dmem _) (C p.2).property.1⟩

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. Recover the first factor at v₁, then cancel and read the exponent at v₂. -/
theorem separate : Function.Injective products := by
  rintro ⟨i,k⟩ ⟨j,l⟩ eq
  have readD (a : Fin 4) (b : Fin 3) : (products (a,b)).val • v 0 = v a :=
    (mul_smul (D a) (C b).val (v 0)).trans
      ((congrArg (fun x : V => D a • x) (show (C b).val • v 0 = v 0 from
        (C b).property.2)).trans (first a))
  have ij := distinct ((readD i k).symm.trans
    ((congrArg (fun g : Rot tetra => g.val • v 0) eq).trans (readD j l)))
  subst j
  have kl : C k = C l := Subtype.ext (mul_left_cancel
    (show D i * (C k).val = D i * (C l).val from congrArg Subtype.val eq))
  rw [stabiliser.1 kl]

/-- grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices, proving grp.zoo.a4-tetrahedron.
The bijection lists D i * cyc ^ k.val once each. -/
theorem actOnTheFourVertices :
    tetraAction ∧ Nat.card (Rot tetra) = 12 ∧ Function.Bijective products := by
  -- group
  obtain ⟨ρ,hρ⟩ := recording
  -- injective
  have inj := faithful ρ hρ
  let : Finite (Rot tetra) := Finite.of_injective ρ inj
  -- orbit
  have ho : Nat.card (orbit (Rot tetra) (v 0)) = 4 := by
    rw [fullOrbit,← Nat.card_congr labels,Nat.card_fin]
  -- stabiliser
  have hs : Nat.card H = 3 := by
    rw [← Nat.card_congr (Equiv.ofBijective C stabiliser),Nat.card_fin]
  -- order: grp.actions.orbit-stabiliser-finite-count via countOrbit
  have order : Nat.card (Rot tetra) = 12 := by
    rw [← countOrbit _ (v 0),ho,hs]
  -- image: grp.zoo.a4-unique-subgroup-of-order-12-in-s4 via
  -- Equiv.Perm.eq_alternatingGroup_of_index_eq_two.
  have image : tetraAction := by
    let f := MonoidHom.ofInjective inj
    have size : Nat.card ρ.range = 12 := (Nat.card_congr f.toEquiv).symm.trans order
    have idx := ρ.range.index_mul_card
    rw [size,Nat.card_perm,Nat.card_fin] at idx
    have two : ρ.range.index = 2 := by norm_num [Nat.factorial] at idx; omega
    have alt := Equiv.Perm.eq_alternatingGroup_of_index_eq_two two
    exact ⟨f.trans (MulEquiv.subgroupCongr alt),labels,hρ⟩
  -- list
  exact ⟨image,order,(Nat.bijective_iff_injective_and_card products).mpr
    ⟨separate,by rw [Nat.card_prod,Nat.card_fin,Nat.card_fin,order]⟩⟩

/-- grp.zoo.a4-tetrahedron, from grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices. -/
theorem tetraAction_proved : tetraAction := actOnTheFourVertices.1

end
end Arche.Lessons.Zoo.TetrahedronRotations
