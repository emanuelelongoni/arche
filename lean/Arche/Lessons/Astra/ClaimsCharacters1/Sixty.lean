import Arche.Lessons.Zoo.IcosahedronCensus
import Arche.Lessons.Induction.Support
import Arche.Lessons.Characters.Shared

noncomputable section
namespace Arche.Lessons.Astra.ClaimsCharacters1.Sixty
open Arche.Lessons.Linear RotationGroupsOfSolids EulerRotation
open Arche.Lessons.Zoo.IcosahedronRotations Arche.Lessons.Induction.Support
open Matrix Finset
open scoped Classical
attribute [local instance] RotationGroupsOfSolids.action vectorAction
local notation "V" => (Fin 3 → ℝ)
abbrev G := ↥(Rot ico)
local instance : Fintype G := Fintype.ofFinite _
set_option maxHeartbeats 700000

def space : Representation ℂ G (Fin 3 → ℂ) where
  toFun g := (Complex.ofRealHom.mapMatrix g.val.val).mulVecLin
  map_one' := by change (Complex.ofRealHom.mapMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVecLin = _
                 rw [map_one,Matrix.mulVecLin_one]; rfl
  map_mul' g h := by
    change (Complex.ofRealHom.mapMatrix (g.val.val * h.val.val)).mulVecLin = _
    rw [map_mul,Matrix.mulVecLin_mul]; rfl

def X (g : G) : ℂ := g.val.val.trace

lemma space_char : space.character = X := by
  funext g
  unfold Representation.character
  change LinearMap.trace ℂ _ (Complex.ofRealHom.mapMatrix g.val.val).mulVecLin = _
  rw [Matrix.trace_mulVecLin_eq]
  simp [X,Matrix.trace, Fin.sum_univ_three]

@[simp] lemma Xone : X 1 = 3 := by rw [← space_char,Representation.char_one]; simp
@[simp] lemma Xinv (g : G) : X g⁻¹ = X g := by
  rw [← space_char, ← Arche.Lessons.Characters.Shared.conjugate, space_char]
  simp [X]

lemma trFacts (g : G) :
    (X g = 3 → g = 1) ∧ X (g^2) = X g ^ 2 - 2 * X g ∧
    X (g^3) = X g ^ 3 - 3 * X g ^ 2 + 3 := by
  obtain ⟨⟨z,hz,hfix⟩,facts⟩ := eulerRotation g.val.val g.val.property
  obtain ⟨⟨P,hp,hz'⟩,_,_,t,tr,eq,_,H⟩ := facts z hz hfix
  have mul := (H P hp hz').1
  have hi := (mem_orthogonalGroup_iff _ _).mp hp.1
  have tracePow (n : ℕ) : X (g ^ n) = ((rot t ^ n).trace : ℂ) := by
    have e : g.val.val ^ n * P = P * rot t ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Matrix.mul_assoc,mul,← Matrix.mul_assoc,ih,Matrix.mul_assoc,pow_succ]
    have f := trace_mul_comm (g.val.val ^ n * P) Pᵀ
    rw [Matrix.mul_assoc,hi,mul_one,e,← Matrix.mul_assoc] at f
    have hi' : Pᵀ * P = 1 := mul_eq_one_comm.mp hi
    rw [hi',one_mul] at f
    unfold X
    rw [Subgroup.coe_pow]
    exact congrArg Complex.ofReal f
  refine ⟨fun h => Subtype.ext (Subtype.ext (eq.mpr (by exact_mod_cast (show (g.val.val.trace : ℂ) = 3 from h)))), ?_⟩
  rw [tracePow 2,tracePow 3,X,tr]
  have hc := Real.sin_sq_add_cos_sq t
  norm_num [pow_succ, Matrix.trace, rot, Matrix.mul_apply, Fin.sum_univ_three, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hs : (Real.sin t : ℂ)^2 + (Real.cos t : ℂ)^2 = 1 := by exact_mod_cast hc
  constructor
  · linear_combination -2 * hs
  · linear_combination -6 * (Real.cos t : ℂ) * hs


lemma nontriv {g : G} {n : ℕ} (ho : orderOf g = n) (hn : n ≠ 1) : X g ≠ 3 :=
  fun h => hn (ho.symm.trans (orderOf_eq_one_iff.mpr ((trFacts g).1 h)))

lemma two {g : G} (ho : orderOf g = 2) : X g = -1 := by
  have h := (trFacts g).2.1
  rw [show g^2 = 1 from ho ▸ pow_orderOf_eq_one g,Xone] at h
  have p : (X g - 3) * (X g + 1) = 0 := by linear_combination -h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp p).resolve_left
    (sub_ne_zero.mpr (nontriv ho (by decide))))

lemma three {g : G} (ho : orderOf g = 3) : X g = 0 := by
  have h := (trFacts g).2.2
  rw [show g^3 = 1 from (congrArg (fun n : ℕ => g^n) ho.symm).trans (pow_orderOf_eq_one g),Xone] at h
  have p : (X g - 3) * X g ^ 2 = 0 := by linear_combination -h
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp p).resolve_left
    (sub_ne_zero.mpr (nontriv ho (by decide))))

lemma five {g : G} (ho : orderOf g = 5) : X g ^ 2 = X g + 1 := by
  have hp : g^5 = 1 := ho ▸ pow_orderOf_eq_one g
  have e : g^3 = (g^2)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact hp)
  have h := (trFacts g).2.2
  rw [e,Xinv,(trFacts g).2.1] at h
  have p : (X g - 3) * (X g ^ 2 - (X g + 1)) = 0 := by linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr (nontriv ho (by decide))))

def orderSet (n : ℕ) := univ.filter fun g : G => orderOf g = n
lemma cnt (n : ℕ) : (orderSet n).card = {g : G | orderOf g = n}.ncard := by
  rw [← Set.ncard_coe_finset]
  simp [orderSet]

lemma five_sum : ∑ g ∈ orderSet 5, X g = 12 := by
  have h (g : G) (hg : g ∈ orderSet 5) := (mem_filter.mp hg).2
  have e : ∑ g ∈ orderSet 5, X (g^2) = ∑ g ∈ orderSet 5, X g := by
    refine sum_bij' (fun g _ => g^2) (fun g _ => g^3) ?_ ?_ ?_ ?_ ?_
    · intro g hg; simp [orderSet,orderOf_pow', h g hg]
    · intro g hg; simp [orderSet,orderOf_pow', h g hg]
    · intro g hg
      rw [← pow_mul,show 2*3 = 5+1 from rfl, pow_succ,← h g hg,pow_orderOf_eq_one,one_mul]
    · intro g hg
      rw [← pow_mul,show 3*2 = 5+1 from rfl, pow_succ,← h g hg,pow_orderOf_eq_one,one_mul]
    · intros; rfl
  have t : ∑ g ∈ orderSet 5, X (g^2) = ∑ g ∈ orderSet 5, (1-X g) := by
    apply sum_congr rfl
    intro g hg
    rw [(trFacts g).2.1,five (h g hg)]
    ring
  rw [e,sum_sub_distrib,sum_const,cnt,countRotations.2.1] at t
  norm_num at t
  linear_combination t / 2


lemma total (f : G → ℂ) (a b c d : ℂ)
    (h2 : ∀ g, orderOf g = 2 → f g = a)
    (h3 : ∀ g, orderOf g = 3 → f g = b)
    (h5 : ∀ g, orderOf g = 5 → f g = c + d * X g) :
    ∑ g, f g = f 1 + 15*a + 20*b + 24*c + 12*d := by
  have e (g : G) : f g = (if g = 1 then f 1 else 0) +
      (if orderOf g = 2 then a else 0) + (if orderOf g = 3 then b else 0) +
      (if orderOf g = 5 then c + d * X g else 0) := by
    by_cases h : g = 1
    · simp [h]
    rcases C1 h with u|u|u
    · simp [h,u,h5 g u]
    · simp [h,u,h3 g u]
    · simp [h,u,h2 g u]
  rw [sum_congr rfl (fun g _ => e g)]
  have os (n : ℕ) : (univ.filter fun g : G => orderOf g = n) = orderSet n := rfl
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← sum_filter,os,
    sum_const,cnt,countRotations.2.1,countRotations.2.2.1,countRotations.2.2.2,← mul_sum,five_sum]
  norm_num
  ring

def F := X * X - X - 1
def T := X * F - X - F
def B := X * T - T - F - F
def Y := T - B

lemma vir : X ∈ Virt ℂ G ∧ F ∈ Virt ℂ G ∧ B ∈ Virt ℂ G ∧ Y ∈ Virt ℂ G := by
  have x : X ∈ Virt ℂ G := AddSubgroup.subset_closure (space_char ▸ char_mem space)
  have o : (1 : G → ℂ) ∈ Virt ℂ G := AddSubgroup.subset_closure chars_one
  have f : F ∈ Virt ℂ G := sub_mem (sub_mem (virt_mul x x) x) o
  have t : T ∈ Virt ℂ G := sub_mem (sub_mem (virt_mul x f) x) f
  have b : B ∈ Virt ℂ G := sub_mem (sub_mem (sub_mem (virt_mul x t) t) f) f
  exact ⟨x,f,b,sub_mem t b⟩

lemma vals (g : G) (hg : orderOf g = 5) : F g = 0 ∧ B g = -1 ∧ Y g = 1 - X g := by
  have f : F g = 0 := by simp [F,← sq,five hg]
  have t : T g = -X g := by simp [T,f]
  have b : B g = -1 := by simp [B,f,t,← sq,five hg]
  exact ⟨f,b,by rw [Y,Pi.sub_apply,b,t];ring⟩

lemma irr : (1 : G → ℂ) ∈ Irr ℂ G ∧ X ∈ Irr ℂ G ∧ Y ∈ Irr ℂ G ∧
    B ∈ Irr ℂ G ∧ F ∈ Irr ℂ G := by
  obtain ⟨x,f,b,y⟩ := vir
  refine ⟨irr_of_norm (AddSubgroup.subset_closure chars_one) ?_ (n := 1) (by simp),
    irr_of_norm x ?_ (n := 3) (by simp), irr_of_norm y ?_ (n := 3) (by norm_num [Y,B,T,F]),
    irr_of_norm b ?_ (n := 4) (by norm_num [B,T,F]), irr_of_norm f ?_ (n := 5) (by norm_num [F])⟩
  all_goals rw [pr, groupOrder]
  · simp [← Nat.card_eq_fintype_card, groupOrder]
  · rw [total _ 1 0 1 1]
    · norm_num
    · intro g hg; simp [two hg]
    · intro g hg; simp [three hg]
    · intro g hg; rw [Xinv,← sq,five hg];ring
  · rw [total _ 1 0 2 (-1)]
    · norm_num [Y,B,T,F]
    · intro g hg; norm_num [Y,B,T,F,two hg]
    · intro g hg; norm_num [Y,B,T,F,three hg]
    · intro g hg
      rw [(vals _ hg).2.2,(vals _ (show orderOf g⁻¹ = 5 by simpa using hg)).2.2,Xinv]
      linear_combination five hg
  · rw [total _ 0 1 1 0]
    · norm_num [B,T,F]
    · intro g hg; norm_num [B,T,F,two hg]
    · intro g hg; norm_num [B,T,F,three hg]
    · intro g hg
      rw [(vals _ hg).2.1,(vals _ (show orderOf g⁻¹ = 5 by simpa using hg)).2.1];ring
  · rw [total _ 1 1 0 0]
    · norm_num [F]
    · intro g hg; norm_num [F,two hg]
    · intro g hg; norm_num [F,three hg]
    · intro g hg; rw [(vals _ hg).1];ring


def rows : Fin 5 → G → ℂ := ![1,X,Y,B,F]
def degrees : Fin 5 → ℕ := ![1,3,3,4,5]

lemma degrees_ok (i : Fin 5) : rows i 1 = degrees i := by
  fin_cases i <;> norm_num [rows,degrees,Y,B,T,F]

lemma irr_rows (i : Fin 5) : rows i ∈ Irr ℂ G := by
  obtain ⟨a,b,c,d,e⟩ := irr
  fin_cases i
  exact a
  exact b
  exact c
  exact d
  exact e

lemma distinct : Function.Injective rows := by
  have h : X ≠ Y := by
    obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (orderSet 5).card by rw [cnt,countRotations.2.1];decide)
    have o := (mem_filter.mp hg).2
    intro he
    have e := (congrFun he g).trans (vals g o).2.2
    have ex : X g = 1/2 := by linear_combination e/2
    have f := five o
    rw [ex] at f
    norm_num at f
  intro i j he
  have d : degrees i = degrees j := by
    exact_mod_cast ((degrees_ok i).symm.trans ((congrFun he 1).trans (degrees_ok j)))
  have alt : ∀ i j, degrees i = degrees j → i = j ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by decide
  rcases alt i j d with eq|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact eq
  · exact (h he).elim
  · exact (h he.symm).elim

def reg : G → ℂ := fun g => if g = 1 then 60 else 0

lemma reg_formula :
    reg = 1 + (3:ℂ) • X + (3:ℂ) • Y + (4:ℂ) • B + (5:ℂ) • F := by
  funext g
  by_cases h : g = 1
  · norm_num [reg,h,Y,B,T,F]
  rcases C1 h with o|o|o
  · obtain ⟨hf,hb,hy⟩ := vals g o
    simp [reg,h,hf,hb,hy]; ring
  · norm_num [reg,h,Y,B,T,F,three o]
  · norm_num [reg,h,Y,B,T,F,two o]

lemma complete : Set.range rows = Irr ℂ G := by
  ext f
  constructor
  · rintro ⟨i,rfl⟩; exact irr_rows i
  intro hf
  by_contra hn
  have orth (i : Fin 5) : pr (rows i) f = 0 := by
    have ne : rows i ≠ f := fun he => hn ⟨i,he⟩
    obtain ⟨_,ρ,_,he⟩ := irr_rows i
    obtain ⟨_,σ,_,he'⟩ := hf
    rw [← he,← he'] at ne ⊢
    exact pr_ne σ ρ ne
  have hz : pr reg f = 0 := by
    rw [reg_formula,pr_add,pr_add,pr_add,pr_add,pr_smul,pr_smul,pr_smul,pr_smul,
      show pr 1 f = 0 from orth 0,show pr X f = 0 from orth 1,show pr Y f = 0 from orth 2,
      show pr B f = 0 from orth 3,show pr F f = 0 from orth 4]
    ring
  obtain ⟨n,hn',e⟩ := irr_one hf
  simp [pr,reg,ite_mul,e] at hz
  omega

def corners (g : G) : ℂ := ({x ∈ ico | g • x = x}.ncard : ℂ)
lemma corner_formula : corners = 1 + X + Y + F := by
  funext g
  by_cases h : g = 1
  · subst g
    norm_num [corners,vertices,Y,B,T,F]
  have fixed : (∃ x ∈ ico, g • x = x) ↔ orderOf g = 5 := by
    rw [← show g ∈ {g : G | orderOf g = 5} ↔ orderOf g = 5 from Iff.rfl,byOrder.1,rotates]
    exact ⟨fun t => ⟨h,t⟩,fun t => t.2⟩
  by_cases o : orderOf g = 5
  · obtain ⟨x,hx,he⟩ := fixed.mpr o
    have eq : {y ∈ ico | g • y = y} = {x,-x} := by
      ext y
      constructor
      · rintro ⟨hy,hy'⟩
        exact fixedPair h he hy' (vertexShell.equal hx hy)
      · rintro (rfl|hy)
        · exact ⟨hx,he⟩
        · change y = -x at hy
          rw [hy]
          exact ⟨opposite hx,(mulVec_neg x g.val.val).trans (congrArg Neg.neg he)⟩
    obtain ⟨hf,_,hy⟩ := vals g o
    rw [corners,eq,Set.ncard_pair (vertexShell.antipodal hx)]
    simp [hf,hy];ring
  · have eq : {x ∈ ico | g • x = x} = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      o (fixed.mp ⟨x,hx.1,hx.2⟩)
    rw [corners,eq]
    rcases C1 h with t|t|t
    · contradiction
    · norm_num [Y,B,T,F,three t]
    · norm_num [Y,B,T,F,two t]

theorem table :
    Nat.card G = 60 ∧ ico.ncard = 12 ∧ Set.range rows = Irr ℂ G ∧ Function.Injective rows ∧
    (∀ i, rows i 1 = degrees i) ∧ corners = rows 0 + rows 1 + rows 2 + rows 4 :=
  ⟨groupOrder,vertices,complete,distinct,degrees_ok,corner_formula⟩


def perm (α : Type) [MulAction G α] : Representation ℂ G (α → ℂ) where
  toFun g := { toFun := fun x i => x (g⁻¹ • i)
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_smul]

lemma perm_char {α : Type} [MulAction G α] [Fintype α] (g : G) :
    (perm α).character g = ((univ.filter fun i : α => g • i = i).card : ℂ) := by
  rw [Representation.character,LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ α),Matrix.trace]
  simp [perm,Pi.single_apply,eq_comm]
  congr 1
  ext i
  simp only [mem_filter,eq_inv_smul_iff]
  grind

local instance vert : Fintype ↥ico := finI.fintype
local instance vertexAction : MulAction G ↥ico where
  smul g x := ⟨g • x.val,moves g x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

lemma coord : (perm ↥ico).character = corners := by
  funext g
  rw [perm_char,corners]
  congr 1
  rw [← Set.ncard_coe_finset]
  have e : Subtype.val '' (↑(univ.filter fun i : ↥ico => g • i = i) : Set ↥ico) =
      {x ∈ ico | g • x = x} := by
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.property,congrArg Subtype.val (mem_filter.mp hi).2⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,Subtype.ext h⟩,rfl⟩
  rw [← e,Set.ncard_image_of_injective _ Subtype.val_injective]
  apply congrArg Set.ncard
  ext; simp

theorem certificate :
    Nat.card G = 60 ∧ ico.ncard = 12 ∧ Set.range rows = Irr ℂ G ∧ Function.Injective rows ∧
    (∀ i, rows i 1 = degrees i) ∧ (perm ↥ico).character = rows 0 + rows 1 + rows 2 + rows 4 :=
  ⟨groupOrder,vertices,complete,distinct,degrees_ok,coord.trans corner_formula⟩

/-- A truncated vertex is a directed edge of the icosahedron. -/
abbrev Ball := Σ x : ↥ico, ↥{y ∈ ico | edge x.val y}
local instance adj (x : ↥ico) : Fintype ↥{y ∈ ico | edge x.val y} :=
  (finI.subset (show {y ∈ ico | edge x.val y} ⊆ ico from fun _ h => h.1)).fintype
set_option synthInstance.maxHeartbeats 120000
lemma ball_ext {p q : Ball} (h : p.1 = q.1) (e : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  change x = u at h
  subst u
  exact congrArg (Sigma.mk x) (Subtype.ext e)
local instance ballAction : MulAction G Ball where
  smul g p := ⟨g • p.1, ⟨g • p.2.val,moves g p.2.property.1,(edgeMove _ _ _).mpr p.2.property.2⟩⟩
  one_smul p := by
    apply ball_ext (one_smul G p.1)
    exact one_smul G p.2.val
  mul_smul g h p := by
    apply ball_ext (mul_smul g h p.1)
    exact mul_smul g h p.2.val

lemma countBall : Nat.card Ball = 60 := by
  rw [Nat.card_sigma]
  have hs (x : ↥ico) : Nat.card ↥{y ∈ ico | edge x.val y} = 5 := fiveNeighbours x.property
  simp_rw [hs]
  rw [sum_const,card_univ,← Nat.card_eq_fintype_card,show Nat.card ↥ico = 12 from vertices]
  decide

lemma free (g : G) (p : Ball) (e : g • p = p) : g = 1 :=
  twoFixed p.1.property p.2.property.1 p.2.property.2
    (congrArg (fun p : Ball => p.1.val) e) (congrArg (fun p : Ball => p.2.val) e)

lemma ballChar : (perm Ball).character = reg := by
  funext g
  rw [perm_char,reg]
  by_cases hg : g = 1
  · simp [hg,← Nat.card_eq_fintype_card,countBall]
  · simp [hg,show ∀ i : Ball, g • i ≠ i from fun i e => hg (free g i e)]

def disp := Representation.tprod (perm Ball) space
def copies : Fin 5 → ℕ := ![3,7,9,12,15]

theorem football :
    Nat.card Ball = 60 ∧ (∀ g : G, ∀ p : Ball, g • p = p → g = 1) ∧
    disp.character 1 = 180 ∧ space.character 1 = 3 ∧
    (disp.character - space.character - space.character) 1 = 174 ∧
    (disp.character - space.character - space.character) = ∑ i, copies i • rows i ∧
    (∀ i, rows i ∈ Irr ℂ G) ∧ ∑ i, copies i = 46 := by
  have d : disp.character = (3:ℂ) • reg := by
    rw [disp, Representation.char_tensor,ballChar,space_char]
    funext g
    by_cases h : g = 1 <;> simp [reg,h]; ring
  refine ⟨countBall,free,by rw [d]; norm_num [reg],by rw [space_char,Xone],
    by rw [d,space_char]; norm_num [reg],?_,irr_rows,by decide⟩
  rw [d,reg_formula,space_char]
  funext g
  norm_num [Fin.sum_univ_succ,copies,rows]
  ring

end Arche.Lessons.Astra.ClaimsCharacters1.Sixty
