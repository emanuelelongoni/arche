import Mathlib
import Arche.Lessons.Linear.SolidModels

namespace Arche.Lessons.Zoo.CubeRotations

open Matrix MulAction Arche.Lessons.Linear RotationGroupsOfSolids
attribute [local instance] RotationGroupsOfSolids.action
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
local notation "V" => (Fin 3 → ℝ)
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "S" => specialOrthogonalGroup (Fin 3) ℝ

-- order
/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Three basis columns. -/
def cols (a b c : V) : M := (Matrix.of ![a,b,c])ᵀ


/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Unit coordinate vectors with either sign. -/
def axis (i : Fin 3) (s : Bool) : V := if s then e i else -e i

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Six possible first columns. -/
theorem six : Nat.card ↥oct = 6 := by
  let f : Fin 3 × Bool → ↥oct := fun p => ⟨axis p.1 p.2, p.1, by
    cases p.2 <;> simp [axis]⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i,s⟩ ⟨j,t⟩ h
      have eq : axis i s = axis j t := congrArg Subtype.val h
      have hi := congrFun eq i
      by_cases he : i = j
      · subst j
        cases s <;> cases t <;> norm_num [axis,e] at hi <;> rfl
      · cases s <;> cases t <;> norm_num [axis,e,Pi.single_apply,he] at hi
    · rintro ⟨x,i,rfl|rfl⟩
      · exact ⟨(i,true),rfl⟩
      · exact ⟨(i,false),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,Nat.card_fin]
  norm_num [Nat.card_eq_fintype_card]

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Remove the first column and its negative. -/
def choices (a : ↥oct) : Set V := oct \ {a.val,-a.val}

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Four possible second columns. -/
theorem four (a : ↥oct) : (choices a).ncard = 4 := by
  have h : -a.val ∈ oct := by
    obtain ⟨i,hi⟩ := a.property
    exact ⟨i,by rcases hi with h|h <;> simp [h]⟩
  have ne : a.val ≠ -a.val := by
    obtain ⟨i,hi⟩ := a.property
    intro he
    have := congrFun he i
    rcases hi with h|h <;> norm_num [h,e] at this
  have sub : ({a.val,-a.val} : Set V) ⊆ oct := by
    rintro x (rfl|rfl)
    · exact a.property
    · exact h
  rw [choices,Set.ncard_sdiff sub,Set.ncard_pair ne,← Nat.card_coe_set_eq,six]

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. The two successive choices. -/
abbrev Pairs := Σ a : ↥oct, ↥(choices a)

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Column count, before filling the unique last column. -/
theorem countPairs : Nat.card Pairs = 24 := by
  let : Finite ↥oct := Nat.finite_of_card_ne_zero (by rw [six]; decide)
  let : Fintype ↥oct := Fintype.ofFinite _
  let (a : ↥oct) : Finite ↥(choices a) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_coe_set_eq,four]; decide)
  rw [Nat.card_sigma]
  simp only [Nat.card_coe_set_eq,four,Finset.sum_const,Finset.card_univ,
    ← Nat.card_eq_fintype_card,smul_eq_mul]
  rw [← Nat.card_coe_set_eq,six]

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Perpendicular signed axes have different indices. -/
theorem axesDot {i j : Fin 3} {a b : V} (ha : a = e i ∨ a = -e i)
    (hb : b = e j ∨ b = -e j) : a ⬝ᵥ b = 0 ↔ i ≠ j := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    by_cases h : i = j <;> simp [e,h,Ne.symm]

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Signed axes are unit vectors. -/
theorem unitAxis {a : V} (ha : a ∈ oct) : a ⬝ᵥ a = 1 := by
  rcases ha with ⟨i,rfl|rfl⟩ <;> simp [e]

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Orthogonality excludes both signs of the same axis. -/
theorem other {a b : V} (ha : a ∈ oct) (h : a ⬝ᵥ b = 0) : b ∉ ({a,-a} : Set V) := by
  rintro (rfl|rfl) <;> simp [unitAxis ha] at h

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. The remaining index gives precisely the two possible last columns. -/
theorem remaining (a : ↥oct) (b : ↥(choices a)) :
    a.val ⬝ᵥ b.val = 0 ∧ ∃ k, ∀ c ∈ oct, (a.val ⬝ᵥ c = 0 ∧ b.val ⬝ᵥ c = 0) ↔
      c = e k ∨ c = -e k := by
  obtain ⟨i,hi⟩ := a.property
  obtain ⟨j,hj⟩ := b.property.1
  have ij : i ≠ j := by
    rintro rfl
    apply b.property.2
    rcases hi with h|h <;> rcases hj with h'|h' <;> simp [h,h']
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    by_cases h : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,h⟩
    by_cases h' : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,h'⟩
    exact ⟨2,by omega⟩
  refine ⟨(axesDot hi hj).mpr ij,k,?_⟩
  rintro c ⟨l,hl⟩
  constructor
  · intro h
    have il := (axesDot hi hl).mp h.1
    have jl := (axesDot hj hl).mp h.2
    rwa [show k = l by omega]
  · intro h
    exact ⟨(axesDot hi h).mpr hk.1,(axesDot hj h).mpr hk.2⟩


/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Orthonormal columns. -/
theorem orth {a b c : V} (ha : a ∈ oct) (hb : b ∈ oct) (hc : c ∈ oct)
    (ab : a ⬝ᵥ b = 0) (ac : a ⬝ᵥ c = 0) (bc : b ⬝ᵥ c = 0) :
    cols a b c ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_iff']
  ext i j
  change (![a,b,c] i) ⬝ᵥ (![a,b,c] j) = (1:M) i j
  have ba := (dotProduct_comm b a).trans ab
  have ca := (dotProduct_comm c a).trans ac
  have cb := (dotProduct_comm c b).trans bc
  fin_cases i <;> fin_cases j <;>
    simp [unitAxis ha,unitAxis hb,unitAxis hc,ab,ac,bc,ba,ca,cb]

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. A valid completion must be perpendicular and positively oriented. -/
def good (a b c : V) : Prop :=
  c ∈ oct ∧ (a ⬝ᵥ c = 0 ∧ b ⬝ᵥ c = 0) ∧ (cols a b c).det = 1

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Negating the third column reverses the determinant. -/
theorem flipDet (a b c : V) : (cols a b (-c)).det = -(cols a b c).det := by
  simp [cols,det_fin_three]; ring

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. The two candidate determinants are opposite units, so exactly one is +1. -/
theorem completion (a : ↥oct) (b : ↥(choices a)) : ∃! c, good a.val b.val c := by
  obtain ⟨ab,k,hk⟩ := remaining a b
  have hp : e k ∈ oct := ⟨k,Or.inl rfl⟩
  have hn : -e k ∈ oct := ⟨k,Or.inr rfl⟩
  have p := (hk _ hp).mpr (Or.inl rfl)
  have n := (hk _ hn).mpr (Or.inr rfl)
  have h := orth a.property b.property.1 hp ab p.1 p.2
  have d := congrArg Matrix.det ((mem_orthogonalGroup_iff' _ _).mp h)
  rw [det_mul,det_transpose,det_one] at d
  have signs : (cols a.val b.val (e k)).det = 1 ∨ (cols a.val b.val (e k)).det = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [sq,d,one_pow]
  rcases signs with s|s
  · refine ⟨e k,⟨hp,p,s⟩,?_⟩
    rintro c ⟨hc,perp,det⟩
    rcases (hk c hc).mp perp with he|rfl
    · exact he
    · rw [flipDet,s] at det; norm_num at det
  · refine ⟨-e k,⟨hn,n,by rw [flipDet,s,neg_neg]⟩,?_⟩
    rintro c ⟨hc,perp,det⟩
    rcases (hk c hc).mp perp with rfl|he
    · rw [s] at det; norm_num at det
    · exact he

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Read signed columns using cubeStep. -/
theorem signedCol (g : Rot cube) (i : Fin 3) : g.val.val.col i ∈ oct := by
  simpa only [e,mulVec_single_one] using (cubeStep.2 g.val).mp g.property i

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Different columns are perpendicular. -/
theorem colDot (g : Rot cube) {i j : Fin 3} (h : i ≠ j) :
    g.val.val.col i ⬝ᵥ g.val.val.col j = 0 := by
  simpa [e,mulVec_single_one,h,Ne.symm h] using dot g.val (e i) (e j)

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Record the first two columns. -/
def readPair (g : Rot cube) : Pairs :=
  ⟨⟨_,signedCol g 0⟩,⟨_,signedCol g 1,other (signedCol g 0) (colDot g (by decide))⟩⟩

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Reassemble a matrix from its columns. -/
theorem rebuild (A : M) : cols (A.col 0) (A.col 1) (A.col 2) = A := by
  ext i j; fin_cases j <;> rfl

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Each pair is realised once. -/
theorem pairBijective : Function.Bijective readPair := by
  constructor
  · have valid (g : Rot cube) : good (g.val.val.col 0) (g.val.val.col 1) (g.val.val.col 2) :=
      ⟨signedCol g 2,⟨colDot g (by decide),colDot g (by decide)⟩,
        by rw [rebuild]; exact (mem_specialOrthogonalGroup_iff.mp g.val.property).2⟩
    intro g h eq
    have a : g.val.val.col 0 = h.val.val.col 0 := congrArg (fun p => p.1.val) eq
    have b : g.val.val.col 1 = h.val.val.col 1 := congrArg (fun p => p.2.val) eq
    have gh := valid g
    rw [a,b] at gh
    have c := (completion (readPair h).1 (readPair h).2).unique gh (valid h)
    apply Subtype.ext
    apply Subtype.ext
    conv_lhs => rw [← rebuild g.val.val,a,b,c,rebuild]
  · rintro ⟨a,b⟩
    obtain ⟨c,⟨hc,perp,d⟩,_⟩ := completion a b
    let g : S := ⟨cols a.val b.val c,mem_specialOrthogonalGroup_iff.mpr
      ⟨orth a.property b.property.1 hc (remaining a b).1 perp.1 perp.2,d⟩⟩
    have hg : g ∈ Rot cube := by
      apply (cubeStep.2 g).mpr
      intro i
      rw [e,mulVec_single_one]
      fin_cases i
      · exact a.property
      · exact b.property.1
      · exact hc
    exact ⟨⟨g,hg⟩,rfl⟩

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. The column-by-column count. -/
theorem order : Nat.card (Rot cube) = 24 :=
  (Nat.card_congr (Equiv.ofBijective readPair pairBijective)).trans countPairs


-- homomorphism
open scoped Pointwise

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Representatives in the order of the atom. -/
def corner : Fin 4 → V := ![![1,1,1],![-1,1,1],![1,-1,1],![1,1,-1]]

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. The labelled antipodal pairs. -/
def v (i : Fin 4) : Set V := {corner i,-corner i}

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. All eight corners. -/
theorem corners : cube = both corner := by
  ext x
  constructor
  · intro hx
    have form : x = ![x 0,x 1,x 2] := by funext i; fin_cases i <;> rfl
    rw [form]
    rcases hx 0 with a|a <;> rcases hx 1 with b|b <;> rcases hx 2 with c|c <;>
      norm_num [both,corner,a,b,c,funext_iff,Fin.forall_fin_succ]
    all_goals norm_num [Fin.exists_fin_succ]
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩) j <;> fin_cases i <;> fin_cases j <;> norm_num [corner]

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Each diagonal appears once. -/
theorem distinct : Function.Injective v := by
  intro i j h
  have he : corner i ∈ v j := h ▸ (show corner i ∈ v i from Or.inl rfl)
  fin_cases i <;> fin_cases j <;> norm_num [v,corner,funext_iff,Fin.forall_fin_succ] at he <;> rfl

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. The four pairs exhaust the model. -/
theorem vertices : Set.range v = diagonals := by
  rw [diagonals,corners]
  ext d
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨corner i,Or.inl ⟨i,rfl⟩,rfl⟩
  · rintro ⟨x,(⟨i,rfl⟩|⟨i,rfl⟩),rfl⟩
    · exact ⟨i,rfl⟩
    · exact ⟨i,by simp [v,Set.pair_comm]⟩

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Diagonal indexing. -/
def labels : Fin 4 ≃ ↥diagonals :=
  (Equiv.ofInjective v distinct).trans (Equiv.subtypeEquivRight (fun x => Set.ext_iff.mp vertices x))

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. A rotation carries opposite corners to opposite corners. -/
theorem moves (g : Rot cube) (i : Fin 4) : ∃ j, g • v i = v j := by
  have hm : g • v i ∈ diagonals := by
    have hc : corner i ∈ cube := corners.ge (Or.inl ⟨i,rfl⟩)
    refine ⟨g.val.val *ᵥ corner i,((memRot _ _).mp g.property).le ⟨_,hc,rfl⟩,?_⟩
    change _ = g.val.val.mulVec '' {corner i,-corner i}
    rw [Set.image_pair,mulVec_neg]
  obtain ⟨j,hj⟩ := vertices.ge hm
  exact ⟨j,hj.symm⟩

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. homomorphism on the four labels. -/
theorem recording : ∃ ρ : Rot cube →* Equiv.Perm (Fin 4),
    ∀ g i, g • v i = v (ρ g i) := by
  choose f hf using moves
  have inj (g : Rot cube) : Function.Injective (f g) := by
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
/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Agreement on three columns of nonzero determinant. -/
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

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. Coordinates relative to the last three representatives. -/
theorem combination (x y z : ℝ) :
    cols (corner 1) (corner 2) (corner 3) *ᵥ ![x,y,z] =
      x • corner 1 + y • corner 2 + z • corner 3 := by
  funext i
  simp [mulVec,dotProduct,Fin.sum_univ_three,cols,mul_comm]

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals. The kernel is trivial by the unique coefficients of u₁ in the other three. -/
theorem fixesDiagonals (g : Rot cube) (h : ∀ i, g • v i = v i) : g = 1 := by
  have signs (i : Fin 4) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      g.val.val *ᵥ corner i = s • corner i := by
    have mem : g.val.val *ᵥ corner i ∈ v i :=
      (h i).le ⟨corner i,Or.inl rfl,rfl⟩
    rcases mem with he|he
    · exact ⟨1,Or.inl rfl,by rw [one_smul]; exact he⟩
    · exact ⟨-1,Or.inr rfl,by rw [neg_one_smul]; exact he⟩
  choose s hs hg using signs
  have rel : corner 1 + corner 2 + corner 3 = corner 0 := by
    funext i; fin_cases i <;> norm_num [corner]
  have eq := congrArg g.val.val.mulVec rel
  rw [mulVec_add,mulVec_add,hg,hg,hg,hg,← rel,smul_add,smul_add] at eq
  have hd : (cols (corner 1) (corner 2) (corner 3)).det = 4 := by
    norm_num [cols,corner,det_fin_three]
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr
    (show IsUnit (cols (corner 1) (corner 2) (corner 3)).det by rw [hd]; norm_num)
  have same : ![s 1,s 2,s 3] = ![s 0,s 0,s 0] :=
    mulVec_injective_of_isUnit unit (by rw [combination,combination,eq])
  have h1 : s 1 = s 0 := congrFun same 0
  have h2 : s 2 = s 0 := congrFun same 1
  have h3 : s 3 = s 0 := congrFun same 2
  have scalar : g.val.val = s 0 • (1:M) := by
    apply agree (a := corner 1) (b := corner 2) (c := corner 3)
    · rw [hd]; norm_num
    · rw [hg,h1,smul_mulVec,one_mulVec]
    · rw [hg,h2,smul_mulVec,one_mulVec]
    · rw [hg,h3,smul_mulVec,one_mulVec]
  rcases hs 0 with pos|neg
  · rw [pos,one_smul] at scalar
    exact Subtype.ext (Subtype.ext scalar)
  · have d := (mem_specialOrthogonalGroup_iff.mp g.val.property).2
    rw [scalar,neg,neg_one_smul,det_neg,det_one] at d
    norm_num at d

/-- grp.zoo.s4-cube.proof-act-on-the-four-diagonals, proving grp.zoo.s4-cube. -/
theorem actOnTheFourDiagonals : cubeAction ∧ Nat.card (Rot cube) = 24 := by
  -- order
  have size := order
  -- homomorphism
  obtain ⟨θ,hθ⟩ := recording
  -- injective
  have inj : Function.Injective θ := by
    intro g h eq
    have ker : θ (h⁻¹ * g) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
    have triv := fixesDiagonals (h⁻¹ * g) (fun i => by rw [hθ,ker]; rfl)
    exact (inv_mul_eq_one.mp triv).symm
  -- surjective
  have bij : Function.Bijective θ := (Nat.bijective_iff_injective_and_card θ).mpr
    ⟨inj,by rw [size,Nat.card_perm,Nat.card_fin]; rfl⟩
  exact ⟨⟨MulEquiv.ofBijective θ bij,labels,hθ⟩,size⟩

/-- grp.zoo.s4-cube, from grp.zoo.s4-cube.proof-act-on-the-four-diagonals. -/
theorem cubeAction_proved : cubeAction := actOnTheFourDiagonals.1

end
end Arche.Lessons.Zoo.CubeRotations
