import Mathlib
import Arche.Lessons.Linear.RotationGroupsOfSolids

namespace Arche.Lessons.Linear.SymmetryGroupsOfSolids

open Matrix MulAction RotationGroupsOfSolids
open scoped Pointwise
noncomputable section
local notation "J" => Fin 3
local notation "V" => (Fin 3 → ℝ)
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "O" => orthogonalGroup (Fin 3) ℝ
local notation "P" => Equiv.Perm (Fin 4)

/-- grp.linear.symmetry-groups-of-the-solids. Orthogonal action on columns. -/
local instance action : MulAction O V where
  smul g := g.val.mulVec
  one_smul x := one_mulVec x
  mul_smul g h x := (mulVec_mulVec x g.val h.val).symm

/-- grp.linear.symmetry-groups-of-the-solids. Setwise stabilizer in O(3). -/
def Sym (X : Set V) : Subgroup O := stabilizer O X

/-- grp.linear.symmetry-groups-of-the-solids. Mapping onto X. -/
theorem memSym (g : O) (X : Set V) : g ∈ Sym X ↔ g.val.mulVec '' X = X := Iff.rfl

/-- grp.linear.symmetry-groups-of-the-solids. Central inversion. -/
def z : O := ⟨-1, by rw [mem_orthogonalGroup_iff]; simp⟩

/-- grp.linear.symmetry-groups-of-the-solids. Determinant kernel. -/
def H (X : Set V) : Subgroup (Sym X) :=
  ((detMonoidHom.comp (orthogonalGroup J ℝ).subtype).comp (Sym X).subtype).ker

/-- grp.linear.symmetry-groups-of-the-solids. The same rotations in the two ambient groups. -/
def identify (X : Set V) : H X ≃* Rot X where
  toFun g := ⟨⟨g.val.val.val, mem_specialOrthogonalGroup_iff.mpr
    ⟨g.val.val.property,g.property⟩⟩,g.val.property⟩
  invFun g := ⟨⟨⟨g.val.val,(mem_specialOrthogonalGroup_iff.mp g.val.property).1⟩,
    g.property⟩,(mem_specialOrthogonalGroup_iff.mp g.val.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- grp.linear.symmetry-groups-of-the-solids. Rotations and their negatives. -/
def halves (R : Subgroup (specialOrthogonalGroup J ℝ)) : Set O :=
  {g | ∃ a : R, g.val = a.val.val ∨ g.val = -a.val.val}

/-- grp.linear.symmetry-groups-of-the-solids. Internal product and multiplication map. -/
def Split (X : Set V) : Prop :=
  z ∈ Sym X ∧ ∃ K : Subgroup (Sym X),
    (∀ g : Sym X, g ∈ K ↔ g = 1 ∨ g.val = z) ∧
    (H X).Normal ∧ K.Normal ∧ H X ⊓ K = ⊥ ∧
    (↑(H X) : Set (Sym X)) * (K : Set (Sym X)) = Set.univ ∧
    Nat.card K = 2 ∧ IsCyclic K ∧
    ∃ f : (H X × K) ≃* Sym X, ∀ h k, f (h,k) = h.val * k.val

/-- grp.linear.symmetry-groups-of-the-solids.proof-split-off-minus-one-or-act-on-the-vertices.
Step split. No finiteness is needed for the splitting or for Nat.card. -/
theorem splitStep (X : Set V) (neg : ∀ x ∈ X, -x ∈ X) :
    Split X ∧ (Sym X : Set O) = halves (Rot X) ∧
    Nat.card (Sym X) = 2 * Nat.card (Rot X) := by
  have hz : z ∈ Sym X := by
    rw [memSym]
    change (-1 : M).mulVec '' X = X
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [neg_mulVec] using neg y hy
    · exact fun hx => ⟨-x,neg x hx,by simp [neg_mulVec]⟩
  let b : Sym X := ⟨z,hz⟩
  have bb : b * b = 1 := by
    apply Subtype.ext; apply Subtype.ext
    change (-1 : M) * -1 = 1
    simp
  have db : b.val.val.det = -1 := by
    change (-1 : M).det = -1
    norm_num [det_neg]
  have ne : b ≠ 1 := by
    intro he
    rw [he] at db
    change (1 : M).det = -1 at db
    norm_num at db
  let K : Subgroup (Sym X) := {
    carrier := {g | g = 1 ∨ g = b}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro a c (rfl|rfl) (rfl|rfl) <;> simp [bb]
    inv_mem' := by
      rintro a (rfl|rfl) <;> simp [inv_eq_of_mul_eq_one_right bb] }
  have hn : (H X).Normal := by unfold H; infer_instance
  have central : K ≤ Subgroup.center (Sym X) := by
    rintro g (rfl|rfl)
    · exact (Subgroup.center _).one_mem
    apply Subgroup.mem_center_iff.mpr
    intro a
    apply Subtype.ext; apply Subtype.ext
    change a.val.val * (-1 : M) = -1 * a.val.val
    simp
  have kn := Subgroup.normal_of_le_center central
  have meet : H X ⊓ K = ⊥ := by
    apply eq_bot_iff.mpr
    rintro g ⟨hg,rfl|rfl⟩
    · exact Subgroup.mem_bot.mpr rfl
    change b.val.val.det = 1 at hg
    linarith
  have cover : (↑(H X) : Set (Sym X)) * (K : Set (Sym X)) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro g
    have d := congrArg det ((mem_orthogonalGroup_iff _ _).mp g.val.property)
    rw [det_mul,det_transpose,det_one] at d
    rcases mul_self_eq_one_iff.mp d with h|h
    · exact ⟨g,h,1,K.one_mem,mul_one _⟩
    · refine ⟨g*b,?_,b,Or.inr rfl,by change g*b*b = g; rw [mul_assoc,bb,mul_one]⟩
      change (g.val.val * b.val.val).det = 1
      rw [det_mul,h,db]; norm_num
  have comp := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (disjoint_iff.mpr meet) cover
  let m : (H X × K) →* Sym X := {
    toFun p := p.1.val * p.2.val
    map_one' := one_mul _
    map_mul' := by
      rintro ⟨a,c⟩ ⟨d,k⟩
      change a.val * d.val * (c.val * k.val) = a.val * c.val * (d.val * k.val)
      rw [← mul_assoc, mul_assoc a.val d.val,
        Subgroup.mem_center_iff.mp (central c.property) d.val, mul_assoc, mul_assoc, mul_assoc] }
  let f : (H X × K) ≃* Sym X := MulEquiv.ofBijective m (by exact comp)
  have size : Nat.card K = 2 := by
    let j : Bool → K := fun t => if t then ⟨b,Or.inr rfl⟩ else 1
    have bij : Function.Bijective j := by
      constructor
      · intro x y he
        have h := congrArg Subtype.val he
        cases x <;> cases y <;> simp [j,ne,Ne.symm ne] at h ⊢
      · rintro ⟨a,rfl|rfl⟩
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective j bij), Nat.card_eq_fintype_card]
    rfl
  refine ⟨⟨hz,K,fun g => or_congr_right (Subtype.ext_iff (a1 := g) (a2 := b)),hn,kn,meet,cover,
    size,isCyclic_of_prime_card size,f,fun _ _ => rfl⟩,?_,?_⟩
  · ext g
    constructor
    · intro hg
      obtain ⟨a,ha,c,hc,h⟩ := Set.eq_univ_iff_forall.mp cover ⟨g,hg⟩
      refine ⟨identify X ⟨a,ha⟩,?_⟩
      have hh := congrArg (fun t : Sym X => t.val.val) h
      change a.val.val * c.val.val = g.val at hh
      rcases hc with rfl|rfl
      · exact Or.inl (by change g.val = a.val.val; simpa using hh.symm)
      · change a.val.val * (-1 : M) = g.val at hh
        exact Or.inr (by change g.val = -a.val.val; simpa using hh.symm)
    · rintro ⟨a,ha⟩
      let t := (identify X).symm a
      rcases ha with ha|ha
      · exact (show t.val.val = g from Subtype.ext ha.symm) ▸ t.val.property
      · have he : t.val.val * z = g := by
          apply Subtype.ext
          change a.val.val * (-1 : M) = g.val
          simpa using ha.symm
        exact he ▸ (Sym X).mul_mem t.val.property hz
  · rw [← Nat.card_congr f.toEquiv,Nat.card_prod,size,
      Nat.card_congr (identify X).toEquiv,mul_comm]


/-- grp.linear.symmetry-groups-of-the-solids. Transport the product across a quoted isomorphism. -/
theorem productType {X : Set V} (s : Split X) {G : Type} [Group G] (a : Rot X ≃* G) :
    ∃ K : Subgroup (Sym X), Nat.card K = 2 ∧ Nonempty (Sym X ≃* G × K) := by
  obtain ⟨_,K,_,_,_,_,_,n,_,f,_⟩ := s
  exact ⟨K,n,⟨f.symm.trans (MulEquiv.prodCongr ((identify X).trans a) (MulEquiv.refl K))⟩⟩

/-- grp.linear.symmetry-groups-of-the-solids. Signed coordinate columns. -/
def colSign (j : J) (b : Bool) : V := if b then e j else -e j

/-- grp.linear.symmetry-groups-of-the-solids. Choose one sign on each permuted axis. -/
def signedMatrix (p : Equiv.Perm J × (J → Bool)) : M :=
  of fun r i => colSign (p.1 i) (p.2 i) r

/-- grp.linear.symmetry-groups-of-the-solids. Step cube, column test and count. -/
theorem signedCount :
    (∀ g : O, g ∈ Sym oct ↔ ∀ i, g.val *ᵥ e i ∈ oct) ∧
    Nat.card (Sym oct) = 48 := by
  have neg : ∀ x ∈ oct, -x ∈ oct := by
    rintro x ⟨i,rfl|rfl⟩ <;> exact ⟨i,by simp⟩
  have test (g : O) : g ∈ Sym oct ↔ ∀ i, g.val *ᵥ e i ∈ oct := by
    constructor
    · exact fun h i => ((memSym _ _).mp h).le ⟨e i,⟨i,Or.inl rfl⟩,rfl⟩
    intro h
    have fin : oct.Finite := by
      apply ((Set.finite_range e).union (Set.finite_range fun i => -e i)).subset
      rintro x ⟨i,rfl|rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    have maps : Set.MapsTo g.val.mulVec oct oct := by
      rintro x ⟨i,rfl|rfl⟩
      · exact h i
      · rw [mulVec_neg]; exact neg _ (h i)
    have inj : Function.Injective g.val.mulVec := MulAction.injective g
    exact (fin.injOn_iff_bijOn_of_mapsTo maps |>.mp inj.injOn).image_eq
  have orth (p : Equiv.Perm J × (J → Bool)) : signedMatrix p ∈ orthogonalGroup J ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    change colSign (p.1 i) (p.2 i) ⬝ᵥ colSign (p.1 j) (p.2 j) = (1 : M) i j
    by_cases h : i = j
    · subst j; cases p.2 i <;> simp [colSign,e]
    · cases p.2 i <;> cases p.2 j <;>
        simp [colSign,e,h,Ne.symm h]
  let f : (Equiv.Perm J × (J → Bool)) → Sym oct := fun p =>
    ⟨⟨signedMatrix p,orth p⟩,(test _).mpr fun i => by
      change signedMatrix p *ᵥ Pi.single i 1 ∈ oct
      rw [mulVec_single_one]
      change colSign (p.1 i) (p.2 i) ∈ oct
      exact ⟨p.1 i,by cases p.2 i <;> simp [colSign]⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro p q eq
      have cols (i : J) : p.1 i = q.1 i ∧ p.2 i = q.2 i := by
        have h := congrArg (fun g : Sym oct => g.val.val (p.1 i) i) eq
        change colSign (p.1 i) (p.2 i) (p.1 i) = colSign (q.1 i) (q.2 i) (p.1 i) at h
        by_cases he : p.1 i = q.1 i <;> cases hp : p.2 i <;> cases hq : q.2 i <;>
          norm_num [colSign,e,Pi.single_apply,hp,hq,he] at h <;> simp [he]
      exact Prod.ext (Equiv.ext fun i => (cols i).1) (funext fun i => (cols i).2)
    · intro g
      have col (i : J) : ∃ j b, g.val.val *ᵥ e i = colSign j b := by
        obtain ⟨j,h|h⟩ := (test _).mp g.property i
        · exact ⟨j,true,h⟩
        · exact ⟨j,false,h⟩
      choose a b hab using col
      have inj : Function.Injective a := by
        intro i j he
        by_contra hn
        have d : (g.val.val *ᵥ e i) ⬝ᵥ (g.val.val *ᵥ e j) = e i ⬝ᵥ e j := by
          rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec,
            (mem_orthogonalGroup_iff' _ _).mp g.val.property,one_mulVec]
        rw [hab,hab,he] at d
        cases hi : b i <;> cases hj : b j <;>
          norm_num [hi,hj,colSign,e,single_dotProduct,Pi.single_apply,hn,Ne.symm hn] at d
      refine ⟨(Equiv.ofBijective a (Finite.injective_iff_bijective.mp inj),b),?_⟩
      apply Subtype.ext; apply Subtype.ext
      ext r i
      have h := hab i
      rw [e,mulVec_single_one] at h
      exact congrFun h.symm r
  refine ⟨test,?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,Nat.card_perm,
    Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card]
  rfl


/-- grp.linear.symmetry-groups-of-the-solids. The prose numbering starts at one. -/
def v : Fin 4 → V := ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]

/-- grp.linear.symmetry-groups-of-the-solids. Coordinates agree with the imported set. -/
theorem vertices : tetra = Set.range v := by
  ext x
  simp [tetra,v]
  tauto

/-- grp.linear.symmetry-groups-of-the-solids. A permutation of these columns gives a symmetry. -/
theorem permutes (g : O) (p : P) (h : ∀ i, g.val *ᵥ v i = v (p i)) : g ∈ Sym tetra := by
  rw [memSym,vertices,← Set.range_comp,show g.val.mulVec ∘ v = v ∘ p from funext h]
  exact p.surjective.range_comp v

/-- grp.linear.symmetry-groups-of-the-solids. Gram matrix of the vertices. -/
theorem gram (i j : Fin 4) : v i ⬝ᵥ v j = if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;> norm_num [v,dotProduct,Fin.sum_univ_three]

/-- grp.linear.symmetry-groups-of-the-solids. Reflection of grp.linear.reflection-in-a-hyperplane
for a normal of squared length eight. -/
def mirror (a : V) : M := 1 - (1/4 : ℝ) • vecMulVec a a

/-- grp.linear.symmetry-groups-of-the-solids. Matrix form of the quoted reflection facts. -/
theorem reflection (a : V) (ha : a ⬝ᵥ a = 8) :
    mirror a ∈ orthogonalGroup J ℝ ∧ (mirror a).det = -1 ∧
    ∀ x, mirror a *ᵥ x = x - ((a ⬝ᵥ x) / 4) • a := by
  refine ⟨?_,?_,?_⟩
  · rw [mem_orthogonalGroup_iff]
    unfold mirror
    rw [transpose_sub,transpose_one,transpose_smul,transpose_vecMulVec,
      sub_mul,mul_sub,mul_sub,one_mul,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
      vecMulVec_mul_vecMulVec,ha,vecMulVec_smul]
    module
  · have d : (mirror a).det = 1 - (a ⬝ᵥ a) / 4 := by
      simp [mirror,det_fin_three,vecMulVec_apply,dotProduct,Fin.sum_univ_three]
      ring
    rw [d,ha]; norm_num
  · intro x
    rw [mirror,sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
    ext i
    change x i - 1/4 * (a i * (a ⬝ᵥ x)) = x i - (a ⬝ᵥ x)/4 * a i
    ring

/-- grp.linear.symmetry-groups-of-the-solids. Equal lengths give the exchange,
and equal off-diagonal products fix the remaining two vertices. -/
theorem exchange (i j : Fin 4) (h : i ≠ j) :
    ∃ s : Sym tetra, s.val.val = mirror (v i - v j) ∧ s.val.val.det = -1 ∧
      ∀ k, s.val.val *ᵥ v k = v (Equiv.swap i j k) := by
  have n : (v i - v j) ⬝ᵥ (v i - v j) = 8 := by
    norm_num [sub_dotProduct,dotProduct_sub,gram,h,Ne.symm h]
  obtain ⟨o,d,t⟩ := reflection _ n
  have act (k : Fin 4) : mirror (v i - v j) *ᵥ v k = v (Equiv.swap i j k) := by
    rw [t,sub_dotProduct,gram,gram]
    by_cases hi : k = i
    · subst k; norm_num [Ne.symm h]
    by_cases hj : k = j
    · subst k; norm_num [h]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj,Ne.symm hi,Ne.symm hj]
  exact ⟨⟨⟨_,o⟩,permutes ⟨_,o⟩ (Equiv.swap i j) act⟩,rfl,d,act⟩


/-- grp.linear.symmetry-groups-of-the-solids. The first three vertices determine the matrix. -/
theorem faithful :
    ∃ π : Sym tetra →* P, Function.Injective π ∧
      ∀ g i, g.val.val *ᵥ v i = v (π g i) := by
  have inj : Function.Injective v := by
    intro i j h
    by_contra hn
    have d := gram i j
    rw [h,gram] at d
    norm_num [hn] at d
  have moves (g : Sym tetra) (i : Fin 4) : ∃ j, g.val.val *ᵥ v i = v j := by
    have m := (memSym _ _).mp g.property
    simp only [vertices] at m
    obtain ⟨j,hj⟩ := m.le (Set.mem_image_of_mem _ (Set.mem_range_self i))
    exact ⟨j,hj.symm⟩
  choose p hp using moves
  have pinj (g : Sym tetra) : Function.Injective (p g) := by
    intro i j h
    apply inj
    have gi : Function.Injective g.val.val.mulVec := MulAction.injective g.val
    apply gi
    rw [hp,hp,h]
  let π : Sym tetra →* P := {
    toFun g := Equiv.ofBijective (p g) (Finite.injective_iff_bijective.mp (pinj g))
    map_one' := by
      apply Equiv.ext; intro i
      apply inj
      change v (p 1 i) = v i
      rw [← hp]; exact one_mulVec _
    map_mul' := by
      intro g k
      apply Equiv.ext; intro i
      apply inj
      change v (p (g*k) i) = v (p g (p k i))
      rw [← hp,← hp,← hp,mulVec_mulVec]
      rfl }
  refine ⟨π,?_,hp⟩
  intro g k he
  let B : M := of fun r i => v i.castSucc r
  have size : B.det = 4 := by norm_num [B,v,det_fin_three]
  have eq : g.val.val * B = k.val.val * B := by
    ext r i
    have h : g.val.val *ᵥ v i.castSucc = k.val.val *ᵥ v i.castSucc := by
      rw [hp,hp]
      exact congrArg v (Equiv.congr_fun he i.castSucc)
    exact congrFun h r
  have cancel := congrArg (fun A : M => A * B⁻¹) eq
  have unit : IsUnit B.det := by rw [size]; norm_num
  apply Subtype.ext; apply Subtype.ext
  simpa only [mul_assoc,mul_nonsing_inv B unit,mul_one] using cancel

/-- grp.linear.symmetry-groups-of-the-solids. Odd types of grp.zoo.s4-cycle-types,
using Mathlib's cycle sign formula and the lower bound two on cycle lengths. -/
theorem oddTypes (p : P) :
    (↑(Equiv.Perm.sign p : ℤˣ) : ℤ) = -1 ↔ p.cycleType = {2} ∨ p.cycleType = {4} := by
  rw [Equiv.Perm.sign_of_cycleType]
  have bound := p.sum_cycleType_le
  rw [Fintype.card_fin] at bound
  have lo : ∀ a ∈ p.cycleType, 2 ≤ a := fun _ h => Equiv.Perm.two_le_of_mem_cycleType h
  generalize p.cycleType = s at *
  obtain ⟨l,rfl⟩ := Quotient.exists_rep s
  change (l : Multiset ℕ).sum ≤ 4 at bound
  change ∀ a ∈ (l : Multiset ℕ), 2 ≤ a at lo
  change (↑((-1 : ℤˣ) ^ ((l : Multiset ℕ).sum + (l : Multiset ℕ).card)) : ℤ) = -1 ↔
    (l : Multiset ℕ) = {2} ∨ (l : Multiset ℕ) = {4}
  match l with
  | [] => norm_num
  | [a] =>
    have ha := lo a (by simp)
    simp at bound
    interval_cases a <;> norm_num
  | [a,b] =>
    have ha := lo a (by simp)
    have hb := lo b (by simp)
    simp at bound
    obtain rfl : a = 2 := by omega
    obtain rfl : b = 2 := by omega
    norm_num
  | a::b::c::t =>
    have ha := lo a (by simp)
    have hb := lo b (by simp)
    have hc := lo c (by simp)
    simp at bound
    omega

/-- grp.linear.symmetry-groups-of-the-solids. The two counts transported to the stabilizer. -/
theorem six (f : Sym tetra ≃* P) (n : ℕ) (h : n = 2 ∨ n = 4) :
    Nat.card {g : Sym tetra // (f g).cycleType = {n}} = 6 := by
  let e : {g : Sym tetra // (f g).cycleType = {n}} ≃ {p : P // p.cycleType = {n}} :=
    f.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype,
    Equiv.Perm.card_of_cycleType_singleton (by omega) (by rw [Fintype.card_fin]; omega)]
  rcases h with rfl|rfl <;> rfl


/-- grp.linear.symmetry-groups-of-the-solids. The two classes of improper symmetries
are specified by cycle type, with the actual matrix for every transposition. -/
def TetraResult : Prop :=
  z ∉ Sym tetra ∧ Nat.card (Sym tetra) = 24 ∧
  ∃ f : Sym tetra ≃* P,
    (∀ g i, g.val.val *ᵥ v i = v (f g i)) ∧
    (∀ i j : Fin 4, i ≠ j →
      (f.symm (Equiv.swap i j)).val.val = mirror (v i - v j) ∧
      (f.symm (Equiv.swap i j)).val.val.det = -1) ∧
    (∀ g, g.val.val.det = ((Equiv.Perm.sign (f g) : ℤˣ) : ℤ)) ∧
    (∀ g, g.val.val.det = -1 ↔ (f g).cycleType = {2} ∨ (f g).cycleType = {4}) ∧
    (∀ g, (f g).cycleType = {4} → orderOf g = 4) ∧
    Nat.card {g // (f g).cycleType = {2}} = 6 ∧ Nat.card {g // (f g).cycleType = {4}} = 6

/-- grp.linear.symmetry-groups-of-the-solids.proof-split-off-minus-one-or-act-on-the-vertices.
Step tetrahedron. Use swap induction twice, first for generation, then for agreement. -/
theorem tetraStep : TetraResult := by
  have nz : z ∉ Sym tetra := by
    intro h
    have m := ((memSym _ _).mp h).le (Set.mem_image_of_mem _ (show v 0 ∈ tetra by
      rw [vertices]; exact Set.mem_range_self _))
    change (-1 : M) *ᵥ v 0 ∈ tetra at m
    norm_num [neg_mulVec,tetra,v,funext_iff,Fin.forall_fin_succ] at m
  obtain ⟨π,inj,act⟩ := faithful
  have swaps (i j : Fin 4) (h : i ≠ j) :
      ∃ s : Sym tetra, π s = Equiv.swap i j ∧ s.val.val = mirror (v i - v j) ∧
        s.val.val.det = -1 := by
    obtain ⟨s,a,d,t⟩ := exchange i j h
    refine ⟨s,Equiv.ext fun k => ?_,a,d⟩
    have eq := (act s k).symm.trans (t k)
    by_contra hn
    have u := gram (π s k) (Equiv.swap i j k)
    rw [eq,gram] at u
    norm_num [hn] at u
  have ontoπ : Function.Surjective π := by
    intro p
    induction p using Equiv.Perm.swap_induction_on with
    | one => exact ⟨1,map_one π⟩
    | swap_mul p i j h ih =>
      obtain ⟨s,hs,_⟩ := swaps i j h
      obtain ⟨g,hg⟩ := ih
      exact ⟨s*g,by rw [map_mul,hs,hg]⟩
  let f := MulEquiv.ofBijective π ⟨inj,ontoπ⟩
  have size : Nat.card (Sym tetra) = 24 := by
    rw [Nat.card_congr f.toEquiv,Nat.card_perm,Nat.card_fin]; rfl
  have refls (i j : Fin 4) (h : i ≠ j) :
      (f.symm (Equiv.swap i j)).val.val = mirror (v i - v j) ∧
      (f.symm (Equiv.swap i j)).val.val.det = -1 := by
    obtain ⟨s,hs,rest⟩ := swaps i j h
    change f s = _ at hs
    rw [← hs,f.symm_apply_apply]
    exact rest
  have agree (p : P) : (f.symm p).val.val.det = ((Equiv.Perm.sign p : ℤˣ) : ℤ) := by
    induction p using Equiv.Perm.swap_induction_on with
    | one =>
      rw [map_one,map_one]
      change (1 : M).det = _
      simp
    | swap_mul p i j h ih =>
      rw [map_mul,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap h]
      change ((f.symm (Equiv.swap i j)).val.val * (f.symm p).val.val).det = _
      rw [det_mul,(refls i j h).2,ih]
      simp
  have sign (g : Sym tetra) : g.val.val.det = ((Equiv.Perm.sign (f g) : ℤˣ) : ℤ) := by
    simpa only [f.symm_apply_apply] using agree (f g)
  refine ⟨nz,size,f,act,refls,sign,?_,?_,six f 2 (.inl rfl),six f 4 (.inr rfl)⟩
  · intro g
    rw [sign,← oddTypes]
    norm_cast
  · intro g hg
    rw [← f.orderOf_eq,← Equiv.Perm.lcm_cycleType,hg,Multiset.lcm_singleton]
    rfl


/-- grp.linear.false-tetrahedron-symmetry-is-a4-times-c2.witness. The displayed matrix. -/
def g₄ : M := !![-1,0,0; 0,0,1; 0,-1,0]

/-- grp.linear.false-tetrahedron-symmetry-is-a4-times-c2.witness.
The order obstruction for every group of order two, without any catalogue hypotheses.
The closing remarks on centres and semidirect products are not needed here. -/
theorem witness :
    (∃ g : Sym tetra, g.val.val = g₄ ∧ orderOf g = 4) ∧
    ∀ (C : Type*) [Group C], Nat.card C = 2 →
      (∀ a : alternatingGroup (Fin 4) × C, orderOf a ≠ 4) ∧
      IsEmpty (Sym tetra ≃* alternatingGroup (Fin 4) × C) := by
  -- It is a symmetry: the permutation is (1 3 2 4) in the prose numbering.
  have orth : g₄ ∈ orthogonalGroup J ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [g₄,Matrix.mul_apply,Fin.sum_univ_three]
  let p : P := {
    toFun := ![2,3,1,0]
    invFun := ![3,2,0,1]
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }
  have move (i : Fin 4) : g₄ *ᵥ v i = v (p i) := by
    funext j
    fin_cases i <;> fin_cases j <;> norm_num [g₄,v,p,mulVec,dotProduct,Fin.sum_univ_three]
  let g : Sym tetra := ⟨⟨g₄,orth⟩,permutes ⟨_,orth⟩ p move⟩
  -- It has order four.
  have sq : (g^2).val.val = !![1,0,0;0,-1,0;0,0,-1] := by
    rw [sq]
    change g₄ * g₄ = _
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [g₄,Matrix.mul_apply,Fin.sum_univ_three]
  have ord : orderOf g = 4 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · intro he
      change g^2 = 1 at he
      rw [he] at sq
      have d := congrArg (fun A : M => A 1 1) sq
      change (1 : M) 1 1 = (-1 : ℝ) at d
      norm_num at d
    · change g^(2*2) = 1
      rw [pow_mul,pow_two]
      apply Subtype.ext; apply Subtype.ext
      change (g^2).val.val * (g^2).val.val = (1 : M)
      rw [sq]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three]
  refine ⟨⟨g,rfl,ord⟩,?_⟩
  -- A₄ × C₂ has no element of order four. Use the imported A₄ spectrum.
  intro C _ hc
  have none : ∀ a : alternatingGroup (Fin 4) × C, orderOf a ≠ 4 := by
    rintro ⟨a,c⟩ h
    have cs : c^2 = 1 := by rw [← hc]; exact pow_card_eq_one'
    have ns : a^2 ≠ 1 := by
      intro he
      have h2 : (a,c)^2 = 1 := Prod.ext he cs
      have hd := orderOf_dvd_of_pow_eq_one h2
      rw [h] at hd
      omega
    have fourth := pow_orderOf_eq_one (a,c)
    rw [h] at fourth
    have a4 : a^4 = 1 := congrArg Prod.fst fourth
    have oa : orderOf a = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) ns a4
    have mem : orderOf a ∈ orders (alternatingGroup (Fin 4)) := ⟨a,rfl⟩
    rw [spectra.1,oa] at mem
    norm_num at mem
  exact ⟨none,⟨fun f => none (f g) ((f.orderOf_eq g).trans ord)⟩⟩


/-- grp.linear.symmetry-groups-of-the-solids. The two centrally symmetric dual pairs. -/
def PairResult (X Y : Set V) (G : Type) [Group G] (n : ℕ) : Prop :=
  Sym X = Sym Y ∧ Nat.card (Sym X) = 2*n ∧ Nat.card (Rot X) = n ∧
  Split X ∧ Split Y ∧ Nonempty (Rot X ≃* G) ∧
  ∃ K : Subgroup (Sym X), Nat.card K = 2 ∧ Nonempty (Sym X ≃* G × K)

/-- grp.linear.symmetry-groups-of-the-solids and
grp.linear.symmetry-groups-of-the-solids.proof-split-off-minus-one-or-act-on-the-vertices.
Parts 1–4 and the index-two remark. Only the cube and icosahedron action
isomorphisms from grp.linear.rotation-groups-of-the-solids are hypotheses.
Part 1 extends to arbitrary sets. The order-four obstruction is separate (witness). -/
theorem symmetryGroupsOfSolids (hc : cubeAction) (hi : icoAction) :
    (∀ X : Set V, (∀ x ∈ X, -x ∈ X) → Split X ∧
      (Sym X : Set O) = halves (Rot X) ∧ Nat.card (Sym X) = 2 * Nat.card (Rot X)) ∧
    (PairResult cube oct P 24 ∧ (∀ g : O, g ∈ Sym cube ↔ ∀ i, g.val *ᵥ e i ∈ oct)) ∧
    PairResult ico dod (alternatingGroup (Fin 5)) 60 ∧
    TetraResult ∧
    (Sym tetra ≤ Sym cube ∧ (Sym tetra).relIndex (Sym cube) = 2 ∧
      (Sym tetra : Set O) ≠ {g : O | g ∈ Sym cube ∧ g.val.det = 1}) := by
  -- split
  have split := splitStep
  -- cube
  have cubePart : PairResult cube oct P 24 ∧
      (∀ g : O, g ∈ Sym cube ↔ ∀ i, g.val *ᵥ e i ∈ oct) := by
    obtain ⟨test,n⟩ := signedCount
    obtain ⟨so,uo,_⟩ := split oct (by rintro x ⟨i,rfl|rfl⟩ <;> exact ⟨i,by simp⟩)
    obtain ⟨sc,uc,_⟩ := split cube (by
      intro x hx i
      rcases hx i with h|h <;> simp [h])
    have eq : Sym cube = Sym oct := SetLike.coe_injective
      (uc.trans ((congrArg halves cubeStep.1).trans uo.symm))
    obtain ⟨a,_⟩ := hc
    have r : Nat.card (Rot cube) = 24 := by
      rw [Nat.card_congr a.toEquiv,Nat.card_perm,Nat.card_fin]; rfl
    exact ⟨⟨eq,eq.symm ▸ n,r,sc,so,⟨a⟩,productType sc a⟩,by rw [eq]; exact test⟩
  -- icosahedron
  have icoPart : PairResult ico dod (alternatingGroup (Fin 5)) 60 := by
    have neg {n : ℕ} (a : Fin n → V) : ∀ x ∈ both a, -x ∈ both a := by
      rintro x (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact Or.inr ⟨i,rfl⟩
      · exact Or.inl ⟨i,by simp⟩
    obtain ⟨a,_⟩ := hi
    have r : Nat.card (Rot ico) = 60 := by
      rw [Nat.card_congr a.toEquiv,nat_card_alternatingGroup,Nat.card_fin]; rfl
    have duality := equal r ((transfer a).trans spectra.2.2) (dual (generators r))
    obtain ⟨si,ui,size⟩ := split ico (neg u)
    obtain ⟨sd,ud,_⟩ := split dod (neg w)
    have eq : Sym ico = Sym dod := SetLike.coe_injective
      (ui.trans ((congrArg halves duality).trans ud.symm))
    exact ⟨eq,by rw [size,r],r,si,sd,⟨a⟩,productType si a⟩
  -- tetrahedron
  have tet := tetraStep
  -- index-two
  have indexPart : Sym tetra ≤ Sym cube ∧ (Sym tetra).relIndex (Sym cube) = 2 ∧
      (Sym tetra : Set O) ≠ {g : O | g ∈ Sym cube ∧ g.val.det = 1} := by
    have incl : Sym tetra ≤ Sym cube := by
      intro g hg
      have m := (memSym _ _).mp hg
      rw [memSym,← corners,Set.image_union,m,Set.image_image]
      have h : (fun x => g.val *ᵥ (-x)) = (fun x => -x) ∘ g.val.mulVec :=
        funext fun _ => mulVec_neg _ _
      rw [h,Set.image_comp,m]
    refine ⟨incl,?_,?_⟩
    · have h := (Sym tetra).relIndex_mul_card (Sym cube)
      rw [inf_eq_left.mpr incl,tet.2.1,cubePart.1.2.1] at h
      omega
    · obtain ⟨s,_,d,_⟩ := exchange 0 1 (by decide)
      intro he
      have hs : s.val ∈ (Sym tetra : Set O) := s.property
      rw [he] at hs
      exact (by norm_num : (-1 : ℝ) ≠ 1) (d.symm.trans hs.2)
  exact ⟨split,cubePart,icoPart,tet,indexPart⟩

end
end Arche.Lessons.Linear.SymmetryGroupsOfSolids
