import Arche.Lessons.SmallSimple.OneSixtyEight
import Arche.Lessons.Astra.LinearPslSimple1.Orders
namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Code
open Arche.Lessons.SmallSimple.OneSixtyEight
open Equiv Matrix
open scoped MatrixGroups
noncomputable section

abbrev K := ZMod 2
abbrev J := ZMod 7
abbrev Space := P1 → K

def B (j : J) (p : P1) : K :=
  Option.elim p 1 fun z => if z-j = 1 ∨ z-j = 2 ∨ z-j = 4 then 1 else 0

def block (x : P1) : Space := Option.elim x 0 B

def shift (g : Perm P1) : Space →ₗ[K] Space where
  toFun s p := s (g⁻¹ p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma composition (g h : Perm P1) (s : Space) : shift (g*h) s = shift g (shift h s) := rfl
lemma shift_const (g : Perm P1) (u : K) : shift g (fun _ => u) = fun _ => u := rfl
lemma shift_T (j : J) : shift T (B j) = B (j+1) := by
  funext p
  change B j (T⁻¹ p) = _
  revert j p
  decide +kernel
lemma shift_D (j : J) : shift D (B j) = B (2*j) := by
  funext p
  change B j (D⁻¹ p) = _
  revert j p
  decide +kernel

lemma shift_T_pow (j : J) (n : ℕ) : shift (T^n) (B j) = B (j+n) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,add_zero]; rfl
  | succ n ih => rw [pow_succ',composition,ih,shift_T,Nat.cast_succ,add_assoc]

lemma shift_D_pow (j : J) (n : ℕ) : shift (D^n) (B j) = B (2^n*j) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul]; rfl
  | succ n ih => rw [pow_succ',composition,ih,shift_D,pow_succ',mul_assoc]

lemma base : B 0 + B 1 = B 5 + 1 ∧ B 0 + B 3 = B 2 + 1 := by
  constructor <;> funext p <;> revert p <;> decide +kernel

lemma differences (e : J) (he : e ≠ 0) : ∃ k : J, B 0 + B e = B k + 1 := by
  have cases : ∀ e : J, e ≠ 0 → ∃ n : Fin 3, e = 2^n.val*1 ∨ e = 2^n.val*3 := by decide
  obtain ⟨n,h|h⟩ := cases e he
  · refine ⟨2^n.val*5, ?_⟩
    have r := congrArg (shift (D^n.val)) base.1
    rw [map_add,map_add,shift_D_pow,shift_D_pow,shift_D_pow,mul_zero,← h] at r
    exact r
  · refine ⟨2^n.val*2, ?_⟩
    have r := congrArg (shift (D^n.val)) base.2
    rw [map_add,map_add,shift_D_pow,shift_D_pow,shift_D_pow,mul_zero,← h] at r
    exact r

lemma distinct_sum (j k : J) (ne : j ≠ k) : ∃ l : J, B j + B k = B l + 1 := by
  obtain ⟨l,hl⟩ := differences (k-j) (sub_ne_zero.mpr ne.symm)
  refine ⟨l+j, ?_⟩
  have r := congrArg (shift (T^j.val)) hl
  rw [map_add,map_add,shift_T_pow,shift_T_pow,shift_T_pow,ZMod.natCast_zmod_val,
      zero_add,sub_add_cancel] at r
  exact r

lemma twice (s : Space) : s + s = 0 := by
  funext p
  exact (by decide : ∀ k : K, k + k = 0) (s p)

lemma block_sum (p q : P1) : ∃ (r : P1) (u : K), block p + block q = block r + fun _ => u := by
  induction p using OnePoint.rec with
  | infty => exact ⟨q,0,(zero_add _).trans (add_zero _).symm⟩
  | coe j =>
    induction q using OnePoint.rec with
    | infty => exact ⟨pt j,0,rfl⟩
    | coe k =>
      by_cases h : j = k
      · subst k
        exact ⟨inf,0,(twice _).trans (zero_add _).symm⟩
      obtain ⟨l,hl⟩ := distinct_sum j k h
      exact ⟨pt l,1,hl⟩

def code : Submodule K Space where
  carrier := {s | ∃ (r : P1) (u : K), s = block r + fun _ => u}
  zero_mem' := ⟨inf,0,(zero_add _).symm⟩
  add_mem' := by
    rintro _ _ ⟨p,a,rfl⟩ ⟨q,b,rfl⟩
    obtain ⟨r,u,e⟩ := block_sum p q
    refine ⟨r,u+(a+b),?_⟩
    rw [add_add_add_comm,e,add_assoc]
    rfl
  smul_mem' := by
    rintro k s ⟨p,a,rfl⟩
    rcases (by decide : ∀ k : K, k = 0 ∨ k = 1) k with rfl|rfl
    · exact ⟨inf,0, (zero_smul _ _).trans (zero_add _).symm⟩
    · exact ⟨p,a,one_smul _ _⟩


def E : Submodule K code where
  carrier := {s | ∃ u : K, s.val = fun _ => u}
  zero_mem' := ⟨0,rfl⟩
  add_mem' := by
    rintro s t ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [Submodule.coe_add,hu,hv];rfl⟩
  smul_mem' := by
    rintro k s ⟨u,hu⟩
    exact ⟨k*u,by rw [Submodule.coe_smul_of_tower,hu];rfl⟩

abbrev U := ↥code ⧸ E
def entry (p : P1) : code := ⟨block p,p,0,(add_zero _).symm⟩
def beta (p : P1) : U := E.mkQ (entry p)
def b (j : J) := beta (pt j)

lemma distinct : ∀ p q : P1, ∀ r : K, (∀ x, block p x - block q x = r) → p = q := by
  decide +kernel

lemma unique : Function.Bijective beta := by
  constructor
  · intro p q h
    obtain ⟨r,hr⟩ := (Submodule.Quotient.eq E).mp h
    exact distinct p q r (congrFun hr)
  · intro z
    obtain ⟨s,rfl⟩ := Submodule.Quotient.mk_surjective E z
    obtain ⟨p,u,hu⟩ := s.property
    refine ⟨p,(Submodule.Quotient.eq E).mpr ⟨-u,?_⟩⟩
    change block p - s.val = _
    rw [hu,sub_add_eq_sub_sub,sub_self,zero_sub]
    rfl

lemma line_card : Nat.card P1 = 8 := by
  change Nat.card (Option J) = 8
  rw [Nat.card_eq_fintype_card,Fintype.card_option,ZMod.card]

lemma code_card : Nat.card code = 16 := by
  let f : P1 × K → code := fun p => ⟨block p.1 + fun _ => p.2, p.1,p.2,rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨p,x⟩ ⟨q,y⟩ e
      have h : block p + (fun _ => x) = block q + (fun _ => y) := congrArg Subtype.val e
      have eq := distinct p q (y-x) (fun z => by
        have he : block p z + x = block q z + y := congrFun h z
        linear_combination he)
      subst q
      exact Prod.ext rfl (congrFun (add_left_cancel h) inf)
    · intro s
      obtain ⟨p,u,e⟩ := s.property
      exact ⟨(p,u),Subtype.ext e.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod,line_card,
      Nat.card_eq_fintype_card,ZMod.card]

lemma dims : Module.finrank K code = 4 ∧ Module.finrank K E = 1 ∧ Module.finrank K U = 3 := by
  have size : Nat.card U = 8 := (Nat.card_congr (Equiv.ofBijective beta unique)).symm.trans line_card
  have len := code_card
  rw [Module.natCard_eq_pow_finrank (K := K),Nat.card_eq_fintype_card (α := K),ZMod.card] at size len
  have a : Module.finrank K code = 4 := Nat.pow_right_injective (a := 2) le_rfl len
  have c : Module.finrank K U = 3 := Nat.pow_right_injective (a := 2) le_rfl size
  have t : Module.finrank K U + Module.finrank K E = Module.finrank K code :=
    E.finrank_quotient_add_finrank
  exact ⟨a,by omega,c⟩

lemma relate {j k l : J} (h : B j + B k = B l + 1) : b j + b k = b l := by
  unfold b beta
  rw [← map_add]
  refine (Submodule.Quotient.eq E).mpr ⟨1,?_⟩
  change B j + B k - B l = 1
  rw [h,add_sub_cancel_left]

lemma combos : b 0 + b 1 = b 5 ∧ b 0 + b 2 = b 3 ∧ b 1 + b 2 = b 6 ∧
    b 0 + b 1 + b 2 = b 4 := by
  have d := congrArg (shift D) base.1
  have t := congrArg (shift T) base.1
  have s := congrArg (shift (T^2)) base.2
  rw [map_add,map_add,shift_D,shift_D,shift_D] at d
  rw [map_add,map_add,shift_T,shift_T,shift_T] at t
  rw [map_add,map_add,shift_T_pow,shift_T_pow,shift_T_pow] at s
  refine ⟨relate base.1,relate d,relate t,?_⟩
  rw [relate base.1,add_comm]
  exact relate s

def basisList : Fin 3 → U := ![b 0,b 1,b 2]

lemma spanning : ⊤ ≤ Submodule.span K (Set.range basisList) := by
  let L := Submodule.span K (Set.range basisList)
  have a : b 0 ∈ L := Submodule.subset_span ⟨0,rfl⟩
  have d : b 1 ∈ L := Submodule.subset_span ⟨1,rfl⟩
  have e : b 2 ∈ L := Submodule.subset_span ⟨2,rfl⟩
  obtain ⟨r,s,t,u⟩ := combos
  intro x _
  obtain ⟨p,rfl⟩ := unique.2 x
  induction p using OnePoint.rec with
  | infty => exact L.zero_mem
  | coe j =>
    change b j ∈ L
    fin_cases j
    · exact a
    · exact d
    · exact e
    · exact s ▸ L.add_mem a e
    · exact u ▸ L.add_mem (L.add_mem a d) e
    · exact r ▸ L.add_mem a d
    · exact t ▸ L.add_mem d e

def basis : Module.Basis (Fin 3) K U :=
  basisOfTopLeSpanOfCardEqFinrank basisList spanning (by rw [Fintype.card_fin,dims.2.2])

lemma basis_eq (i : Fin 3) : basis i = basisList i := by
  rw [basis, coe_basisOfTopLeSpanOfCardEqFinrank]


/-- The permutation and complement flag in the inversion table. -/
def index (j : J) : J := ![0,4,2,3,1,6,5] j
def flag (j : J) : K := ![1,1,1,0,1,0,0] j
lemma shift_W (j : J) : shift W (B j) = B (index j) + fun _ => flag j := by
  funext p
  change B j (W⁻¹ p) = B (index j) p + flag j
  revert j p
  decide +kernel

lemma generate : C = Subgroup.closure ({T,W} : Set (Perm P1)) := by
  let L := Subgroup.closure ({T,W} : Set (Perm P1))
  have t : T ∈ L := Subgroup.subset_closure (by simp)
  have w : W ∈ L := Subgroup.subset_closure (by simp)
  let up := fun u : J => SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) u
  let down := fun u : J => SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) u
  have upper (u : J) : moebius (up u) = T^u.val := by
    apply perm_ext
    · rw [moebius_inf,T_pow_inf]
      revert u
      decide +kernel
    · intro z
      rw [moebius_pt,T_pow,ZMod.natCast_zmod_val]
      revert u z
      decide +kernel
  have lower (u : J) : down u = slW * up (-u) * slW⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq).mpr
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    revert i j u
    decide +kernel
  have mw : moebius slW = W := perm_ext ((moebius_inf slW).trans (by decide +kernel))
    fun z => (moebius_pt slW z).trans (by revert z; decide +kernel)
  apply le_antisymm
  · rw [← moebius_range]
    rintro _ ⟨m,rfl⟩
    apply SL2.transvection_induction (fun s => moebius s ∈ L) _ _ m
    · intro i j ne u
      have cases : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
      rcases cases i j ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · change moebius (up u) ∈ L
        rw [upper]
        exact L.pow_mem t _
      · change moebius (down u) ∈ L
        rw [lower,map_mul,map_mul,map_inv,upper,mw]
        exact L.mul_mem (L.mul_mem w (L.pow_mem t _)) (L.inv_mem w)
    · intro m n hm hn
      rw [map_mul]
      exact L.mul_mem hm hn
  · rw [Subgroup.closure_le]
    rintro g (rfl|rfl)
    · exact T_mem_C
    · exact W_mem_C

def Keeps (g : Perm P1) := ∀ s ∈ code, shift g s ∈ code

lemma keeps_of_blocks (g : Perm P1) (h : ∀ j, shift g (B j) ∈ code) : Keeps g := by
  rintro _ ⟨p,u,rfl⟩
  rw [map_add,shift_const]
  apply code.add_mem
  · induction p using OnePoint.rec with
    | infty => exact code.zero_mem
    | coe j => exact h j
  · exact ⟨inf,u,(zero_add _).symm⟩

lemma stable {g : Perm P1} (hg : g ∈ C) : Keeps g := by
  rw [generate] at hg
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    rcases h with rfl|rfl
    · exact keeps_of_blocks _ (fun j => ⟨pt (j+1),0,(shift_T j).trans (add_zero _).symm⟩)
    · exact keeps_of_blocks _ (fun j => ⟨pt (index j),flag j,shift_W j⟩)
  | one => exact fun _ h => h
  | mul g h _ _ ig ih => exact fun s hs => ig _ (ih s hs)
  | inv g _ ih =>
    intro s hs
    let f : code → code := fun v => ⟨shift g v.val,ih v.val v.property⟩
    have back (v : Space) : shift g⁻¹ (shift g v) = v := by
      rw [← composition,inv_mul_cancel];rfl
    have inj : Function.Injective f := by
      intro v w eq
      have e : shift g v.val = shift g w.val := congrArg Subtype.val eq
      exact Subtype.ext ((back _).symm.trans ((congrArg (shift g⁻¹) e).trans (back _)))
    obtain ⟨v,hv⟩ := Finite.surjective_of_injective inj ⟨s,hs⟩
    have e : shift g v.val = s := congrArg Subtype.val hv
    rw [← e,back]
    exact v.property

abbrev G := PSL(2,J)
def project : G →* Perm P1 := QuotientGroup.lift _ moebius ker_eq_center.ge

lemma member (g : G) : project g ∈ C := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective g
  rw [← moebius_range]
  exact ⟨A,rfl⟩

def onCode (g : G) : code →ₗ[K] code :=
  (shift (project g)).restrict (stable (member g))

def onQ (g : G) : U →ₗ[K] U :=
  E.mapQ E (onCode g) (by
    rintro v ⟨k,hk⟩
    refine ⟨k,?_⟩
    change shift (project g) v.val = _
    rw [hk,shift_const])

lemma induced (g : G) (v : code) : onQ g (E.mkQ v) = E.mkQ (onCode g v) := rfl

def endos : G →* (U →ₗ[K] U) where
  toFun := onQ
  map_one' := by
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := E.mkQ_surjective z
    change onQ 1 _ = E.mkQ v
    rw [induced]
    apply congrArg E.mkQ
    apply Subtype.ext
    change shift (project 1) v.val = _
    rw [map_one];rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := E.mkQ_surjective z
    change onQ (g*h) (E.mkQ v) = onQ g (onQ h (E.mkQ v))
    rw [induced,induced,induced]
    apply congrArg E.mkQ
    apply Subtype.ext
    change shift (project (g*h)) v.val = shift (project g) (shift (project h) v.val)
    rw [map_mul,composition]

def X : G := QuotientGroup.mk slT
def Y : G := QuotientGroup.mk slW

lemma projX : project X = T :=
  perm_ext ((moebius_inf slT).trans (by decide +kernel))
    fun z => (moebius_pt slT z).trans (by revert z; decide +kernel)
lemma projY : project Y = W :=
  perm_ext ((moebius_inf slW).trans (by decide +kernel))
    fun z => (moebius_pt slW z).trans (by revert z; decide +kernel)

lemma moveX (j : J) : onQ X (b j) = b (j+1) := by
  unfold b beta
  rw [induced]
  apply congrArg E.mkQ
  apply Subtype.ext
  change shift (project X) (B j) = B (j+1)
  rw [projX,shift_T]

lemma moveY (j : J) : onQ Y (b j) = b (index j) := by
  unfold b beta
  rw [induced]
  refine (Submodule.Quotient.eq E).mpr ⟨flag j,?_⟩
  change shift (project Y) (B j) - B (index j) = _
  rw [projY,shift_W,add_sub_cancel_left]

def rho : G →* LinearMap.GeneralLinearGroup K U := endos.toHomUnits
def matrices : LinearMap.GeneralLinearGroup K U ≃* GL (Fin 3) K :=
  Units.mapEquiv (LinearMap.toMatrixAlgEquiv basis).toMulEquiv

lemma matrix_entry (g : G) (i j : Fin 3) :
    (matrices (rho g)).val i j = basis.repr (onQ g (basis j)) i :=
  LinearMap.toMatrix_apply basis basis (onQ g) i j

lemma bx : onQ X (basis 0) = basis 1 ∧ onQ X (basis 1) = basis 2 ∧
    onQ X (basis 2) = basis 0 + basis 2 := by
  simp only [basis_eq]
  exact ⟨moveX 0, moveX 1, (moveX 2).trans combos.2.1.symm⟩

lemma bys : onQ Y (basis 0) = basis 0 ∧ onQ Y (basis 1) = basis 0 + basis 1 + basis 2 ∧
    onQ Y (basis 2) = basis 2 := by
  simp only [basis_eq]
  exact ⟨moveY 0, (moveY 1).trans combos.2.2.2.symm, moveY 2⟩

lemma mat_X : (matrices (rho X)).val = !![0,0,1;1,0,0;0,1,1] := by
  ext i j
  rw [matrix_entry]
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl|rfl|rfl
  · rw [bx.1,Module.Basis.repr_self,Finsupp.single_apply]
    fin_cases i <;> rfl
  · rw [bx.2.1,Module.Basis.repr_self,Finsupp.single_apply]
    fin_cases i <;> rfl
  · rw [bx.2.2,map_add,_root_.add_apply,Module.Basis.repr_self,Module.Basis.repr_self,
      Finsupp.single_apply,Finsupp.single_apply]
    fin_cases i <;> rfl

lemma mat_Y : (matrices (rho Y)).val = !![1,1,0;0,1,0;0,1,1] := by
  ext i j
  rw [matrix_entry]
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl|rfl|rfl
  · rw [bys.1,Module.Basis.repr_self,Finsupp.single_apply]
    fin_cases i <;> rfl
  · rw [bys.2.1,map_add,map_add,_root_.add_apply,_root_.add_apply,Module.Basis.repr_self,
      Module.Basis.repr_self,Module.Basis.repr_self,Finsupp.single_apply,Finsupp.single_apply,
      Finsupp.single_apply]
    fin_cases i <;> rfl
  · rw [bys.2.2,Module.Basis.repr_self,Finsupp.single_apply]
    fin_cases i <;> rfl

lemma facts : Nat.card G = 168 ∧ IsSimpleGroup G :=
  Arche.Lessons.Astra.LinearPslSimple1.Orders.tabulated (by
    rw [Nat.card_eq_fintype_card,ZMod.card];decide)

lemma card_maps : Nat.card (LinearMap.GeneralLinearGroup K U) = 168 :=
  (Nat.card_congr matrices.toEquiv).trans card_GL3

lemma iso : Function.Bijective rho := by
  let : IsSimpleGroup G := facts.2
  let : Finite (LinearMap.GeneralLinearGroup K U) := Finite.of_injective _ matrices.injective
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨injective_of_simple rho (g := X) ?_,
    facts.1.trans card_maps.symm⟩
  intro hx
  have h := mat_X
  rw [hx,map_one] at h
  have bad : (1 : K) = 0 := congrArg (fun m => m 0 0) h
  exact one_ne_zero bad

theorem certificate :
    (∀ s, s ∈ code ↔ ∃ p : P1, ∃ u : K, s = block p + fun _ => u) ∧
    Nat.card code = 16 ∧ Module.finrank K code = 4 ∧ Module.finrank K E = 1 ∧
    Module.finrank K U = 3 ∧ Function.Bijective beta ∧
    (∀ g : G, Keeps (project g)) ∧
    (∀ i, basis i = ![b 0,b 1,b 2] i) ∧
    project X = T ∧ project Y = W ∧
    Nat.card G = 168 ∧ Nat.card (LinearMap.GeneralLinearGroup K U) = 168 ∧
    Nat.card (GL (Fin 3) K) = 168 ∧
    ∃ e : G ≃* LinearMap.GeneralLinearGroup K U,
      (∀ g : G, ∀ v : code, (e g).val (E.mkQ v) = E.mkQ (onCode g v)) ∧
      (matrices (e X)).val = !![0,0,1;1,0,0;0,1,1] ∧
      (matrices (e Y)).val = !![1,1,0;0,1,0;0,1,1] :=
  ⟨fun _ => Iff.rfl,code_card,dims.1,dims.2.1,dims.2.2,unique,fun g => stable (member g),
   basis_eq,projX,projY,facts.1,card_maps,card_GL3,MulEquiv.ofBijective rho iso,induced,
   mat_X,mat_Y⟩

end
end Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Code
