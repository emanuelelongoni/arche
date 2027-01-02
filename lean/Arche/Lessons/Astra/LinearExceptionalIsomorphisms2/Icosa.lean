import Arche.Lessons.Astra.LinearPslSimple1.Orders
import Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral
import Arche.Lessons.Catalogue.Actions.SimpleGroupIndex

namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa
open Matrix Equiv
open scoped MatrixGroups
open Arche.Lessons.Astra.LinearPslSimple1.Orders
open Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral
open Arche.Lessons.Next.N2Obey.ThreeOrders
open Arche.Lessons.Catalogue.Actions.SimpleGroupIndex

variable {F : Type*} [Field F]
noncomputable section

lemma field_data [Finite F] (h : Nat.card F = 9) :
    (3 : F) = 0 ∧ ∃ i : F, i^2 = -1 := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨p, hp, n, prime, eq⟩ := FiniteField.card' F
  have hd : p ∣ (3:ℕ)^2 := by
    rw [show (3:ℕ)^2 = 9 from rfl, ← h, eq]
    exact dvd_pow_self _ n.property.ne'
  have ep := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 3)).mp
    (prime.dvd_of_dvd_pow hd)
  subst p
  obtain ⟨i,hi⟩ := (FiniteField.isSquare_neg_one_iff (F := F)).mpr (by rw [h]; decide)
  exact ⟨by simpa using CharP.cast_eq_zero F 3, i, by rw [sq, ← hi]⟩

def flip (F : Type*) [Field F] : SL(2,F) := ⟨!![0,-1;1,0], by simp [det_fin_two]⟩
def trans (t : F) : SL(2,F) := ⟨!![1,t;0,1], by simp [det_fin_two]⟩
def proj (F : Type*) [Field F] : SL(2,F) →* PSL(2,F) :=
  QuotientGroup.mk' (Subgroup.center SL(2,F))

lemma trace_identity (C : SL(2,F)) :
    C.val ^ 2 = C.val.trace • C.val - 1 := by
  have hd := C.property
  rw [det_fin_two] at hd
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;>
    first | ring1 | linear_combination -hd

lemma fifth (C : SL(2,F)) (ht : C.val.trace ^ 2 + C.val.trace = 1) : C^5 = 1 := by
  let t := C.val.trace
  let D := C.val
  have ht' : t * t = 1 - t := by change t^2 + t = 1 at ht; rw [← sq]; linear_combination ht
  have h2 : D^2 = t • D - 1 := trace_identity C
  have h3 : D^3 = -t • (D + 1) := by
    rw [pow_succ, h2, sub_mul, smul_mul_assoc, ← sq, h2, smul_sub, smul_smul, ht', one_mul]
    module
  have h4 : D^4 = -D + t • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [pow_succ, h3, smul_mul_assoc, add_mul, ← sq, one_mul, h2, neg_smul, smul_add,
      smul_sub, smul_smul, ht']
    module
  apply Subtype.ext
  change D^5 = 1
  rw [pow_succ, h4, add_mul, neg_mul, ← sq, h2, smul_mul_assoc, one_mul]
  abel

lemma relations (h : (3:F) = 0) (i : F) (hi : i^2 = -1) :
    let a := proj F (flip F)
    let b := proj F (trans (1+i))
    a^2 = 1 ∧ b^3 = 1 ∧ (a*b)^5 = 1 ∧ a ≠ 1 ∧ b ≠ 1 ∧ a*b ≠ 1 := by
  have ht : (1+i)^2 + (1+i) = 1 := by linear_combination hi + i*h
  have hn : 1+i ≠ 0 := by intro z; rw [z,zero_pow (by decide),zero_add] at ht; exact zero_ne_one ht
  have prod : (flip F * trans (1+i)).val = !![0,-1;1,1+i] := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [flip,trans,Matrix.mul_apply,Fin.sum_univ_two]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
    refine ⟨-1,by simp,?_⟩
    rw [Matrix.SpecialLinearGroup.coe_pow]
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [flip,sq,Matrix.mul_apply,Fin.sum_univ_two,Matrix.scalar_apply]
  · have e : trans (1+i)^3 = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
      ext j k
      fin_cases j <;> fin_cases k <;>
        simp [trans,pow_succ,Matrix.mul_apply,Fin.sum_univ_two]
      linear_combination (1+i)*h
    rw [← map_pow,e,map_one]
  · rw [← map_mul,← map_pow,fifth _ (by rw [prod]; simpa [trace_fin_two] using ht),map_one]
  · intro e
    obtain ⟨r,_,hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff (flip F)).mp e)
    simpa [flip,Matrix.scalar_apply] using congrArg (fun M => M 1 0) hr
  · intro e
    obtain ⟨r,_,hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff (trans (1+i))).mp e)
    exact hn (by simpa [trans, Matrix.scalar_apply] using (congrArg (fun M => M 0 1) hr).symm)
  · rw [← map_mul]
    intro e
    obtain ⟨r,_,hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff (flip F * trans (1+i))).mp e)
    rw [prod] at hr
    simpa [Matrix.scalar_apply] using congrArg (fun M => M 1 0) hr

lemma icosahedral {G : Type*} [Group G] (x y : G)
    (hx : x^2 = 1) (hy : y^3 = 1) (hxy : (x*y)^5 = 1) (hne : x ≠ 1) :
    ∃ H : Subgroup G, H = Subgroup.closure {x,y} ∧
      Nonempty (alternatingGroup (Fin 5) ≃* H) ∧ Nat.card H = 60 := by
  let f : P 5 →* G := toGroup x y hx hy hxy
  have ha : f (A 5) = x := toGroup_a _ _ _ _ _
  have hb : f (B 5) = y := toGroup_b _ _ _ _ _
  obtain ⟨hc,e,_,_⟩ := five
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have : IsSimpleGroup (P 5) := e.isSimpleGroup
  have hf : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right ?_
    intro top
    exact hne (ha.symm.trans (MonoidHom.mem_ker.mp (top ▸ Subgroup.mem_top _)))
  let j := MonoidHom.ofInjective hf
  refine ⟨f.range, ?_, ⟨e.symm.trans j⟩, (Nat.card_congr j.toEquiv).symm.trans hc⟩
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    change g ∈ (Subgroup.closure ({x,y} : Set G)).comap f
    apply PresentedGroup.generated_by
    intro k
    fin_cases k
    · change f (A 5) ∈ Subgroup.closure ({x,y} : Set G)
      rw [ha]
      exact Subgroup.subset_closure (by simp)
    · change f (B 5) ∈ Subgroup.closure ({x,y} : Set G)
      rw [hb]
      exact Subgroup.subset_closure (by simp)
  · apply (Subgroup.closure_le _).mpr
    rintro _ (rfl|rfl)
    exacts [⟨_,ha⟩, ⟨_,hb⟩]

lemma six_cosets {G : Type*} [Group G] [IsSimpleGroup G] (hc : Nat.card G = 360)
    (H : Subgroup G) (hi : H.index = 6) :
    ∃ (e : G ⧸ H ≃ Fin 6) (φ : G ≃* alternatingGroup (Fin 6)),
      ∀ g : G, ∀ q : G ⧸ H, (φ g).val (e q) = e (g • q) := by
  have h : 1 < H.index := by omega
  obtain ⟨_, ⟨e⟩, he, _, _⟩ := testTheTwoKernels H h
  obtain ⟨hinj, hr⟩ := he e
  have heven (g : G) : labelled H e g ∈ alternatingGroup (Fin H.index) :=
    hr (by omega) ⟨g,rfl⟩
  let f := (labelled H e).codRestrict _ heven
  have inj : Function.Injective f := fun _ _ eq => hinj (congrArg Subtype.val eq)
  have : Nontrivial (Fin H.index) := Fin.nontrivial_iff_two_le.mpr h
  have bij := inj.bijective_of_nat_card_le (by
    rw [nat_card_alternatingGroup, Nat.card_fin, hi, hc]; decide)
  suffices ∃ (e : G ⧸ H ≃ Fin H.index) (φ : G ≃* alternatingGroup (Fin H.index)),
      ∀ g : G, ∀ q : G ⧸ H, (φ g).val (e q) = e (g • q) by
    rwa [hi] at this
  exact ⟨e, MulEquiv.ofBijective f bij, labelled_apply H e⟩

theorem certificate [Finite F] (h : Nat.card F = 9) :
    ∃ H : Subgroup PSL(2,F), Nonempty (alternatingGroup (Fin 5) ≃* H) ∧ H.index = 6 ∧
      ∃ (e : PSL(2,F) ⧸ H ≃ Fin 6) (φ : PSL(2,F) ≃* alternatingGroup (Fin 6)),
        ∀ g : PSL(2,F), ∀ q : PSL(2,F) ⧸ H, (φ g).val (e q) = e (g • q) := by
  obtain ⟨h3,i,hi⟩ := field_data h
  obtain ⟨ha,hb,hab,hn,_,_⟩ := relations h3 i hi
  obtain ⟨H,_,iso,hs⟩ := icosahedral _ _ ha hb hab hn
  obtain ⟨hc, simple⟩ := tabulated (F := F) (n := 2) (m := 360) (by rw [h]; decide)
  have idx : H.index = 6 := by
    have eq := H.index_mul_card
    rw [hs,hc] at eq
    omega
  exact ⟨H,iso,idx,six_cosets hc H idx⟩

end
end Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa
