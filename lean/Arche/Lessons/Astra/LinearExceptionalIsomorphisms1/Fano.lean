import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Shared

namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Fano
open Arche.Lessons.SmallSimple.OneSixtyEight
open Matrix Subgroup
open scoped MatrixGroups
noncomputable section
abbrev L := GL (Fin 3) (ZMod 2)
local instance : IsSimpleGroup L := Shared.simple3

/-- These are exactly the three matrices of the Fano model. The six
relations only involve products of the displayed 3 by 3 matrices. -/
lemma relations :
    orderOf matT = 7 ∧ orderOf matD = 3 ∧ matD * matT * matD⁻¹ = matT^2 ∧
    orderOf matW = 2 ∧ (matW*matD)^2 = 1 ∧ (matT*matW)^3 = 1 := by
  refine ⟨orderOf_eq_prime ?_ ?_,orderOf_eq_prime ?_ ?_,?_,orderOf_eq_prime ?_ ?_,?_,?_⟩
  all_goals decide +kernel

def S : Sylow 7 L :=
  Sylow.ofCard (zpowers matT) (by
    rw [Nat.card_zpowers,relations.1,← (default : Sylow 7 L).card_eq_multiplicity]
    exact (card_sylow card_GL3 default).1.symm)

def N : Subgroup L := normalizer (S : Set L)

lemma sizeN : Nat.card N = 21 := by
  have e := N.index_mul_card
  have idx : N.index = 8 := S.card_eq_index_normalizer.symm.trans (card_sylow card_GL3 S).2
  rw [idx,card_GL3] at e
  omega

lemma tmem : matT ∈ N := le_normalizer (H := zpowers matT) (mem_zpowers matT)

lemma dmem : matD ∈ N := by
  change matD ∈ normalizer (zpowers matT : Set L)
  rw [mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
  change zpowers (matD * matT * matD⁻¹) = _
  rw [relations.2.2.1]
  apply eq_of_le_of_card_ge (zpowers_le.mpr (pow_mem (mem_zpowers matT) 2))
  rw [Nat.card_zpowers,Nat.card_zpowers,Nat.Coprime.orderOf_pow (by rw [relations.1];decide)]

lemma wout : matW ∉ N := by
  intro hw
  have h := orderOf_dvd_natCard (⟨matW,hw⟩ : N)
  rw [Subgroup.orderOf_mk,relations.2.2.2.1,sizeN] at h
  exact (by decide : ¬ 2 ∣ 21) h

lemma genN : Subgroup.closure ({matT,matD} : Set L) = N := by
  let K := Subgroup.closure ({matT,matD} : Set L)
  have a := orderOf_dvd_natCard (⟨matT,Subgroup.subset_closure (by simp)⟩ : K)
  have b := orderOf_dvd_natCard (⟨matD,Subgroup.subset_closure (by simp)⟩ : K)
  rw [Subgroup.orderOf_mk,relations.1] at a
  rw [Subgroup.orderOf_mk,relations.2.1] at b
  refine eq_of_le_of_card_ge ?_ ?_
  · rw [Subgroup.closure_le]
    rintro x (rfl|rfl)
    exacts [tmem,dmem]
  · rw [sizeN]
    exact Nat.le_of_dvd Nat.card_pos ((show Nat.Coprime 7 3 by decide).mul_dvd_of_dvd_of_dvd a b)

lemma generate : Subgroup.closure ({matT,matD,matW} : Set L) = ⊤ := by
  let K := Subgroup.closure ({matT,matD,matW} : Set L)
  have lt : N < K := by
    refine lt_of_le_not_ge ?_ (fun h => wout (h (Subgroup.subset_closure (by simp))))
    rw [← genN]
    exact Subgroup.closure_mono (by grind)
  have ltcard := card_lt_of_lt lt
  rw [sizeN] at ltcard
  have e := K.index_mul_card
  rw [card_GL3] at e
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore with h|h
  · have hd := K.index_normalCore_dvd_factorial_index
    rw [h,index_bot,card_GL3] at hd
    have hi : K.index ≤ 4 := by
      have hdvd := card_dvd_of_le lt.le
      rw [sizeN] at hdvd
      have : 42 ≤ Nat.card K := by omega
      nlinarith
    have bad := hd.trans (Nat.factorial_dvd_factorial hi)
    exact False.elim ((by decide : ¬ 168 ∣ Nat.factorial 4) bad)
  · exact top_unique (h ▸ K.normalCore_le : ⊤ ≤ K)

def label (z : P1) : Sylow 7 L := Option.elim z S fun i => matT ^ i.val • (matW • S)

lemma atPt (z : ZMod 7) : label (pt z) = matT ^ z.val • (matW • S) := rfl

lemma zero : label (pt 0) = matW • S := by rw [atPt,ZMod.val_zero,pow_zero,one_smul]

lemma periodic (i : ℕ) : matT ^ ((i : ZMod 7).val) = matT ^ i := by
  rw [ZMod.val_natCast,← relations.1,pow_mod_orderOf]

lemma shift (z : P1) : matT • label z = label (T z) := by
  induction z using OnePoint.rec with
  | infty => exact Sylow.smul_eq_iff_mem_normalizer.mpr tmem
  | coe z =>
    rw [T_pt,atPt,atPt,← mul_smul,← pow_succ']
    have e := periodic (z.val+1)
    rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at e
    rw [e]

lemma ww : matW * matW = 1 := by
  rw [← sq]; exact (orderOf_eq_prime_iff.mp relations.2.2.2.1).1

lemma wd : matW * matD = matD⁻¹ * matW := by
  have eq := relations.2.2.2.2.1
  rw [sq,mul_eq_one_iff_eq_inv,_root_.mul_inv_rev] at eq
  rw [eq,← mul_eq_one_iff_eq_inv.mp ww]

lemma scale (z : P1) : matD • label z = label (D z) := by
  have d : matD • S = S := Sylow.smul_eq_iff_mem_normalizer.mpr dmem
  have w : matD • (matW • S) = matW • S := by
    have h := congrArg (fun y : L => y • S) wd
    rw [mul_smul,mul_smul,d] at h
    exact (eq_inv_smul_iff.mp h)
  induction z using OnePoint.rec with
  | infty => exact d
  | coe z =>
    have e : matD * matT ^ z.val = matT ^ (2*z.val) * matD := by
      rw [← mul_inv_eq_iff_eq_mul,← MulAut.conj_apply,map_pow,MulAut.conj_apply,relations.2.2.1,pow_mul]
    have p := periodic (2*z.val)
    rw [Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val] at p
    rw [D_pt,atPt,atPt,← mul_smul,e,mul_smul,w,p]

lemma braid : matW * matT * matW = matT⁻¹ * matW * matT⁻¹ := by
  have e := relations.2.2.2.2.2
  rw [pow_succ,sq,mul_eq_one_iff_eq_inv,_root_.mul_inv_rev,← mul_eq_one_iff_eq_inv.mp ww] at e
  rw [mul_assoc matT⁻¹ matW matT⁻¹,eq_inv_mul_iff_mul_eq]
  simpa only [mul_assoc] using e

lemma turnOne : matW • label (pt 1) = label (pt (-1)) := by
  have a : matT • label (pt 0) = label (pt 1) := by rw [shift,T_pt,zero_add]
  have b : matT⁻¹ • label (pt 0) = label (pt (-1)) := by
    rw [inv_smul_eq_iff,shift,T_pt,neg_add_cancel]
  have t : matT⁻¹ • S = S := Sylow.smul_eq_iff_mem_normalizer.mpr (N.inv_mem tmem)
  rw [← a,← b,zero,← mul_smul,← mul_smul,braid,mul_smul,t,mul_smul]

lemma turn (z : P1) : matW • label z = label (W z) := by
  let ok (x : P1) := matW • label x = label (W x)
  have step (x : P1) (h : ok x) : ok (D x) := by
    have rel : D (W (D x)) = W x := (by decide +kernel : ∀ y : P1, D (W (D y)) = W y) x
    unfold ok at *
    rw [← scale,← mul_smul,wd,mul_smul,h,inv_smul_eq_iff,scale,rel]
  have a : ok (pt 1) := by unfold ok; rw [show W (pt 1) = pt (-1) by decide +kernel,turnOne]
  have b : ok (pt (-1)) := by
    unfold ok
    rw [show W (pt (-1)) = pt 1 by decide +kernel]
    rw [← turnOne,← mul_smul,ww,one_smul]
  have cover : ∀ y : P1, y = inf ∨ y = pt 0 ∨ y = pt 1 ∨ y = pt (-1) ∨
      y = D (pt 1) ∨ y = D (pt (-1)) ∨ y = D (D (pt 1)) ∨ y = D (D (pt (-1))) := by decide +kernel
  rcases cover z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show W inf = pt 0 by decide,zero]; rfl
  · rw [show W (pt 0) = inf by decide,zero,← mul_smul,ww,one_smul]; rfl
  · exact a
  · exact b
  · exact step _ a
  · exact step _ b
  · exact step _ (step _ a)
  · exact step _ (step _ b)

lemma acts (g : L) : ∃ f : Equiv.Perm P1, ∀ z, g • label z = label (f z) := by
  have hg : g ∈ Subgroup.closure ({matT,matD,matW} : Set L) := by rw [generate]; exact mem_top _
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl|rfl|rfl
    exacts [⟨T,shift⟩,⟨D,scale⟩,⟨W,turn⟩]
  | one => exact ⟨1,fun z => one_smul _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f,hf⟩ := hx
    obtain ⟨g,hg⟩ := hy
    exact ⟨f*g,fun z => by rw [mul_smul,hg,hf];rfl⟩
  | inv x _ hx =>
    obtain ⟨f,hf⟩ := hx
    exact ⟨f⁻¹,fun z => by rw [inv_smul_eq_iff,hf];simp⟩

lemma bijective : Function.Bijective label := by
  refine (Nat.bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩
  · intro P
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq L S P
    obtain ⟨f,hf⟩ := acts g
    exact ⟨f inf,(hf inf).symm.trans hg⟩
  · rw [(card_sylow card_GL3 S).2,Nat.card_eq_fintype_card]; decide +kernel

def labels := Equiv.ofBijective label bijective

lemma induced {g : L} {f : Equiv.Perm P1} (e : ∀ z, g • label z = label (f z)) :
    num labels.symm g = f := by
  ext z
  change labels.symm (g • label z) = f z
  rw [e]
  exact labels.symm_apply_apply _

lemma normalForms (g : L) : g ∈ N ↔ ∃ a b : ℤ, g = matT^a * matD^b := by
  let f : zpowers matT × zpowers matD → N :=
    fun p => ⟨p.1.val * p.2.val, N.mul_mem (zpowers_le.mpr tmem p.1.property)
      (zpowers_le.mpr dmem p.2.property)⟩
  have dis : Disjoint (zpowers matT) (zpowers matD) := by
    apply disjoint_of_coprime_natCard
    rw [Nat.card_zpowers,Nat.card_zpowers,relations.1,relations.2.1]
    decide
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ e
    have eq : x.val * y.val = u.val * v.val := congrArg Subtype.val e
    have h : u.val⁻¹*x.val = v.val*y.val⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← eq,mul_inv_cancel_right]
    have z := Subgroup.disjoint_def.mp dis ((zpowers matT).mul_mem
      ((zpowers matT).inv_mem u.property) x.property)
      (h.symm ▸ (zpowers matD).mul_mem v.property ((zpowers matD).inv_mem y.property))
    have e₁ := inv_mul_eq_one.mp z
    exact Prod.ext (Subtype.ext e₁.symm) (Subtype.ext (mul_left_cancel (eq.trans (by rw [e₁]))))
  have bij := (Nat.bijective_iff_injective_and_card f).mpr ⟨inj,by
    rw [Nat.card_prod,Nat.card_zpowers,Nat.card_zpowers,sizeN,relations.1,relations.2.1]⟩
  constructor
  · intro hg
    obtain ⟨⟨x,y⟩,h⟩ := bij.2 ⟨g,hg⟩
    obtain ⟨a,ha⟩ := mem_zpowers_iff.mp x.property
    obtain ⟨b,hb⟩ := mem_zpowers_iff.mp y.property
    exact ⟨a,b,by rw [ha,hb];exact congrArg Subtype.val h.symm⟩
  · rintro ⟨a,b,rfl⟩
    exact N.mul_mem (N.zpow_mem tmem _) (N.zpow_mem dmem _)

theorem fano :
    Nat.card L = 168 ∧ Nat.card PSL(2,ZMod 7) = 168 ∧
    Nat.card (Sylow 7 L) = 8 ∧ (∀ U : Sylow 7 L, Nat.card U = 7) ∧
    (S : Subgroup L) = zpowers matT ∧ N = Subgroup.closure ({matT,matD} : Set L) ∧
    Nat.card N = 21 ∧ matW ∉ N ∧ Subgroup.closure ({matT,matD,matW} : Set L) = ⊤ ∧
    labels inf = S ∧ (∀ z, labels (pt z) = matT ^ z.val • (matW • S)) ∧
    (∀ z, matT • labels z = labels (T z)) ∧ (∀ z, matD • labels z = labels (D z)) ∧
    (∀ z, matW • labels z = labels (W z)) ∧
    ∃ φ : L ≃* PSL(2,ZMod 7), ∀ g z, labels ((pslEquiv (φ g)).val z) = g • labels z := by
  have t : num labels.symm matT = T := induced shift
  have d : num labels.symm matD = D := induced scale
  have w : num labels.symm matW = W := induced turn
  have inj := injective_of_simple (num labels.symm) (t ▸ T_ne_one : num labels.symm matT ≠ 1)
  have card := (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm.trans card_GL3
  have eq : (num labels.symm).range = moebius.range := by
    rw [moebius_range]
    exact eq_C card ⟨_,t⟩ ⟨_,d⟩ ⟨_,w⟩
  let e := (MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr eq)
  refine ⟨card_GL3,(Nat.card_congr pslEquiv.toEquiv).trans card_moebius,
    (card_sylow card_GL3 S).2,fun U => (card_sylow card_GL3 U).1,rfl,genN.symm,
    sizeN,wout,generate,rfl,atPt,shift,scale,turn,e.trans pslEquiv.symm,?_⟩
  intro g z
  rw [MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
  exact labels.apply_symm_apply (g • labels z)

end
end Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Fano
