import Arche.Lessons.CertFour.LinIwasawa.Line
import Arche.Lessons.Permutations.AutOfS6

namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Sylow
open Equiv Matrix Arche.Lessons.CertFour.LinIwasawa.Line
open scoped MatrixGroups
noncomputable section

abbrev F := ZMod 5
abbrev X := Option F
local instance prime : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev G := Perm (Fin 5)
abbrev P := PGL(2,F)
abbrev c : G := c[0,1,2,3,4]
abbrev tau : G := swap 0 1

-- The five letters 0,...,4 represent 1,...,5 in the presentation.
def gen (a : X) : G :=
  match (show Option F from a) with
  | none => c
  | some z => (![c[0,1,3,2,4], c[0,1,2,4,3], c[0,1,3,4,2],
      c[0,1,4,3,2], c[0,1,4,2,3]] : Fin 5 → G) z

def R (a : X) := Subgroup.zpowers (gen a)

lemma ord (a : X) : orderOf (gen a) = 5 := by
  apply orderOf_eq_prime_iff.mpr
  change Option F at a
  revert a
  decide +kernel

lemma size (a : X) : Nat.card (R a) = 5 := (Nat.card_zpowers _).trans (ord a)

lemma canonical (a : X) (g : G) (hg : g ∈ R a) (h : g 0 = 1) : g = gen a := by
  rw [R,mem_zpowers_iff_mem_range_orderOf,ord,Finset.mem_image] at hg
  obtain ⟨m,hm,rfl⟩ := hg
  have tab : ∀ (z : Option F) (i : Fin 5), (gen z ^ i.val) 0 = 1 → i.val = 1 := by
    decide +kernel
  rw [show m = 1 from tab a ⟨m,Finset.mem_range.mp hm⟩ h,pow_one]

lemma distinct : Function.Injective R := by
  intro a b e
  have ha : gen a ∈ R b := e ▸ Subgroup.mem_zpowers _
  have init : ∀ z : X, gen z 0 = 1 := by decide +kernel
  have eq := canonical b _ ha (init a)
  have tab : ∀ i j : Option F, gen i = gen j → i = j := by decide +kernel
  exact tab a b eq

set_option maxHeartbeats 2400000 in
lemma exhaust (H : Subgroup G) (h : Nat.card H = 5) : ∃! a, R a = H := by
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g,hg⟩ := exists_ne (1 : H)
  have g5 : g.val ^ 5 = 1 := by
    have hh : g ^ Nat.card H = 1 := pow_card_eq_one'
    rw [h] at hh
    exact congrArg Subtype.val hh
  have ne : g.val ≠ 1 := fun e => hg (Subtype.ext e)
  have moves : ∀ f : G, f ^ 5 = 1 → f ≠ 1 → ∃ i : Fin 5, (f ^ i.val) 0 = 1 := by
    decide +kernel
  obtain ⟨i,hi⟩ := moves g.val g5 ne
  have tab : ∀ f : G, f ^ 5 = 1 → f 0 = 1 → ∃ a : Option F, gen a = f := by decide +kernel
  obtain ⟨a,ha⟩ := tab (g.val ^ i.val) (by rw [← pow_mul,mul_comm,pow_mul,g5,one_pow]) hi
  have eq : R a = H := by
    apply Subgroup.eq_of_le_of_card_ge
    · apply Subgroup.zpowers_le.mpr
      rw [ha]
      exact H.pow_mem g.property _
    · rw [size,h]
  exact ⟨a,eq,fun b hb => distinct (hb.trans eq.symm)⟩

abbrev Y := {Q : Subgroup G // Nat.card Q = 5}
attribute [local instance] Arche.Lessons.Permutations.AutOfS6.conjugateFive

def label : X ≃ Y :=
  Equiv.ofBijective (fun a => ⟨R a,size a⟩) ⟨fun _ _ h => distinct (congrArg Subtype.val h),
    fun Q => by obtain ⟨a,ha,_⟩ := exhaust Q.val Q.property; exact ⟨a,Subtype.ext ha⟩⟩

def act : G →* Perm X :=
  label.symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G Y)

lemma sends (g : G) (a : X) : R (act g a) = (R a).map (MulAut.conj g).toMonoidHom :=
  congrArg Subtype.val (label.apply_symm_apply (g • label a))

lemma move (g : G) (a b : X) (h : ∃ i : Fin 5, g * gen a * g⁻¹ = gen b ^ i.val) :
    act g a = b := by
  apply distinct
  apply Subgroup.eq_of_le_of_card_ge
  · rw [sends,R,MonoidHom.map_zpowers,Subgroup.zpowers_le]
    change g * gen a * g⁻¹ ∈ R b
    obtain ⟨i,e⟩ := h
    rw [e]
    exact (R b).pow_mem (Subgroup.mem_zpowers _) _
  · rw [size,size]

def shift : X → X := Option.map (· + 1)
def flip5 : X → X
  | none => some 3
  | some z => (![some 4,some 2,some 1,none,some 0] : Fin 5 → X) z

lemma moves_c (z : X) : act c z = shift z := by
  apply move
  revert z
  decide +kernel

lemma moves_tau (z : X) : act tau z = flip5 z := by
  apply move
  revert z
  decide +kernel

lemma faithful : Function.Injective act := by
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra h
  have inc := Perm.alternatingGroup_le_of_normal (by simp : 5 ≤ Nat.card (Fin 5))
    (act.ker.nontrivial_iff_ne_bot.mpr h)
  have hc : c ∈ alternatingGroup (Fin 5) := by
    rw [Perm.mem_alternatingGroup,Perm.sign_of_cycleType,show c.cycleType = {5} by decide +kernel]
    decide
  have kill := MonoidHom.mem_ker.mp (inc hc)
  have bad : shift (some 0) = some 0 :=
    (moves_c _).symm.trans (DFunLike.congr_fun kill _)
  exact (by decide : shift (some 0) ≠ some 0) bad

lemma generators : Subgroup.closure ({c,tau} : Set G) = ⊤ := by
  have o : orderOf c = 5 := ord none
  have cyc := Perm.isCycle_of_prime_order' (σ := c) (by rw [o]; decide) (by rw [o]; decide)
  exact Perm.closure_cycle_adjacent_swap cyc (by decide +kernel) 0

def point : X ≃ OnePoint F := Equiv.refl _
def moeb : P →* Perm X :=
  point.symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom P (OnePoint F))

lemma point_moeb (m : P) (z : X) : point (moeb m z) = m • point z :=
  point.apply_symm_apply _

lemma inj : Function.Injective moeb := by
  refine (injective_iff_map_eq_one _).mpr fun m h => ?_
  have fix (z : OnePoint F) : m • z = z := by
    obtain ⟨z,rfl⟩ := point.surjective z
    rw [← point_moeb,h]
    rfl
  exact eq_one_of_fix (fix _) (fix _) (fix _)

def mu : P := ProjGenLinGroup.mk (mat (3:F) 3 1 2 (by decide))

lemma mu_inf : mu • (OnePoint.infty : OnePoint F) = ((3 : F) : OnePoint F) := by
  rw [mu,mk_smul,OnePoint.smul_infty_eq_ite]
  change (if (1:F) = 0 then OnePoint.infty else ((3 / 1 : F) : OnePoint F)) = _
  simp

lemma mu_fin (z : F) : mu • (z : OnePoint F) =
    if z+2 = 0 then OnePoint.infty else ((3*(z+1)/(z+2) : F) : OnePoint F) := by
  rw [mu,mk_smul,OnePoint.smul_some_eq_ite]
  change (if (1:F)*z+2 = 0 then OnePoint.infty else (((3*z+3)/(1*z+2) : F) : OnePoint F)) = _
  simp [mul_add]

lemma gen_c : act c = moeb (aff 1 1) := by
  apply Perm.ext
  intro z
  apply point.injective
  rw [moves_c,point_moeb]
  cases z with
  | none => exact (aff_infty _ _).symm
  | some z =>
    change ((z+1:F) : OnePoint F) = aff 1 1 • (z : OnePoint F)
    simp [aff_coe]

lemma gen_tau : act tau = moeb mu := by
  apply Perm.ext
  intro z
  apply point.injective
  rw [moves_tau,point_moeb]
  cases z with
  | none => exact mu_inf.symm
  | some z =>
    change _ = mu • (z : OnePoint F)
    rw [mu_fin]
    change flip5 (some z) = if z+2 = 0 then none else some (3*(z+1)/(z+2))
    revert z
    decide +kernel

lemma onto : ∃ φ : G ≃* P, ∀ g, moeb (φ g) = act g := by
  have all : ⊤ ≤ moeb.range.comap act := by
    rw [← generators, Subgroup.closure_le]
    rintro g (rfl|h)
    · exact ⟨aff 1 1,gen_c.symm⟩
    obtain rfl : g = tau := h
    exact ⟨mu,gen_tau.symm⟩
  have sub : act.range ≤ moeb.range := by
    rintro _ ⟨g,rfl⟩
    exact all (Subgroup.mem_top g)
  let E := MonoidHom.ofInjective faithful
  let D := MonoidHom.ofInjective inj
  have eq : act.range = moeb.range := by
    apply Subgroup.eq_of_le_of_card_ge sub
    rw [← Nat.card_congr D.toEquiv, ← Nat.card_congr E.toEquiv,card_pgl,Nat.card_perm,
      Nat.card_fin,Nat.card_zmod]
    decide
  let J := MulEquiv.subgroupCongr eq
  refine ⟨(E.trans J).trans D.symm,fun g => ?_⟩
  exact congrArg Subtype.val (D.apply_symm_apply (J (E g)))

lemma alternating (φ : G ≃* P) :
    (alternatingGroup (Fin 5)).map φ.toMonoidHom =
    (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range := by
  have eq : (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range = H F := by
    ext g
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨S, rfl⟩ := QuotientGroup.mk_surjective s
      exact ⟨S, rfl⟩
    · rintro ⟨S, rfl⟩
      exact ⟨QuotientGroup.mk S, rfl⟩
  have e : (H F).comap φ.toMonoidHom = alternatingGroup (Fin 5) := by
    apply Perm.eq_alternatingGroup_of_index_eq_two
    rw [Subgroup.index_comap_of_surjective _ φ.surjective,index_H]
    exact squares_odd (by rw [Nat.card_zmod]; decide)
  rw [eq,← e,Subgroup.map_comap_eq_self_of_surjective φ.surjective]

/-- Explicit relabellings of the chosen powers as in the six-subgroup calculation. -/
lemma powers :
    c * gen (some 0) * c⁻¹ = gen (some 1) ∧
    c * gen (some 1) * c⁻¹ = gen (some 2) ^ 3 ∧
    c * gen (some 2) ^ 3 * c⁻¹ = gen (some 3) ^ 4 ∧
    c * gen (some 3) ^ 4 * c⁻¹ = gen (some 4) ^ 3 ∧
    tau * gen none * tau⁻¹ = gen (some 3) ^ 4 ∧
    tau * gen (some 0) * tau⁻¹ = gen (some 4) ^ 4 ∧
    tau * gen (some 1) * tau⁻¹ = gen (some 2) ^ 4 := by decide +kernel

theorem certificate :
    Nat.card Y = 6 ∧
    (∀ a, Nat.card (R a) = 5) ∧
    (∀ Q : Subgroup G, Nat.card Q = 5 → ∃! a, R a = Q) ∧
    (∀ Q : Subgroup G, Nat.card Q = 5 → ∃! g : G, g ∈ Q ∧ g 0 = 1) ∧
    ∃ φ : G ≃* P,
      (∀ g a, R (moeb (φ g) a) = (R a).map (MulAut.conj g).toMonoidHom) ∧
      φ c = aff 1 1 ∧ φ tau = mu ∧
      φ c • (OnePoint.infty : OnePoint F) = OnePoint.infty ∧
      (∀ z : F, φ c • (z : OnePoint F) = ((z+1:F) : OnePoint F)) ∧
      φ tau • (OnePoint.infty : OnePoint F) = ((3 : F) : OnePoint F) ∧
      (∀ z : F, φ tau • (z : OnePoint F) =
        if z+2 = 0 then OnePoint.infty else ((3*(z+1)/(z+2) : F) : OnePoint F)) ∧
      (alternatingGroup (Fin 5)).map φ.toMonoidHom =
        (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range := by
  obtain ⟨φ,hφ⟩ := onto
  have ec := inj ((hφ c).trans gen_c)
  have et := inj ((hφ tau).trans gen_tau)
  refine ⟨?_,size,exhaust,?_,φ,fun g a => by rw [hφ,sends],ec,et,
    by rw [ec,aff_infty],fun z => by simp [ec,aff_coe],by rw [et,mu_inf],
    fun z => by rw [et,mu_fin],alternating φ⟩
  · rw [← Nat.card_congr label]
    exact (card_line (F := F)).trans (by rw [Nat.card_zmod])
  · intro Q hQ
    obtain ⟨a,rfl,_⟩ := exhaust Q hQ
    have init : ∀ z : X, gen z 0 = 1 := by decide +kernel
    exact ⟨gen a,⟨Subgroup.mem_zpowers _,init a⟩,fun g hg => canonical a g hg.1 hg.2⟩

end
end Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Sylow
