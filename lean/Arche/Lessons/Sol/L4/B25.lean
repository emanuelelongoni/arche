import Mathlib
import Arche.Lessons.CertFour.LinIwasawa.AlternatingFive

/-! Solutions of the exercises `x.grp.linear.iwasawa.05` to `.12`. A primitive action is
`MulAction.IsPreprimitive` on a type with at least two points (`Nontrivial`). -/

namespace Arche.Lessons.Sol.L4.B25

open MulAction Equiv
open scoped Pointwise commutatorElement

set_option linter.unusedSectionVars false

section General

variable {G X : Type*} [Group G] [MulAction G X]

/-- A normal subgroup not contained in the kernel of a primitive action is transitive. -/
theorem trans_of_not_le [IsPreprimitive G X] (N : Subgroup G) [N.Normal]
    (h : ¬ N ≤ (toPermHom G X).ker) (x y : X) : ∃ n ∈ N, n • x = y := by
  have h' : fixedPoints N X ≠ Set.univ := by
    intro e
    apply h
    intro n hn
    rw [MonoidHom.mem_ker]
    ext z
    have hz : z ∈ fixedPoints N X := e ▸ Set.mem_univ z
    exact hz ⟨n, hn⟩
  have := IsQuasiPreprimitive.isPretransitive_of_normal (G := G) (X := X) (N := N) h'
  obtain ⟨n, hn⟩ := exists_smul_eq N x y
  exact ⟨n, n.2, hn⟩

theorem factor (N : Subgroup G) (h : ∀ x y : X, ∃ n ∈ N, n • x = y) (x : X) (g : G) :
    ∃ n ∈ N, ∃ s ∈ stabilizer G x, g = n * s := by
  obtain ⟨n, hn, e⟩ := h x (g • x)
  refine ⟨n, hn, n⁻¹ * g, ?_, by group⟩
  rw [mem_stabilizer_iff, mul_smul, ← e, inv_smul_smul]

theorem not_le_ker [FaithfulSMul G X] (N : Subgroup G) (hN : N ≠ ⊥) :
    ¬ N ≤ (toPermHom G X).ker := by
  intro h
  apply hN
  rw [Subgroup.eq_bot_iff_forall]
  intro n hn
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro z
  have := MonoidHom.mem_ker.1 (h hn)
  rw [one_smul]
  exact Equiv.ext_iff.1 this z

/-- A transitive abelian normal subgroup of a faithful action is free. -/
theorem free_of_comm [FaithfulSMul G X] (N : Subgroup G)
    (ht : ∀ x y : X, ∃ n ∈ N, n • x = y) (hc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) :
    ∀ n ∈ N, ∀ x : X, n • x = x → n = 1 := by
  intro n hn x hx
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨m, hm, rfl⟩ := ht x y
  rw [one_smul, ← mul_smul, hc n hn m hm, mul_smul, hx]

theorem bij_of_regular (N : Subgroup G) (x : X) (ht : ∀ x y : X, ∃ n ∈ N, n • x = y)
    (hf : ∀ n ∈ N, ∀ x : X, n • x = x → n = 1) :
    Function.Bijective (fun n : N => (n : G) • x) := by
  constructor
  · intro a b h
    have h' : ((b : G)⁻¹ * a) • x = x := by
      rw [mul_smul]; simp only at h; rw [h, inv_smul_smul]
    have := hf _ (N.mul_mem (N.inv_mem b.2) a.2) x h'
    exact Subtype.ext (inv_mul_eq_one.1 this).symm
  · intro y
    obtain ⟨n, hn, e⟩ := ht x y
    exact ⟨⟨n, hn⟩, e⟩

end General

/-! ### Exercise 5 -/

/-- x.grp.linear.iwasawa.05.solution -/
theorem missingLine :
    (∀ (G X : Type*) [Group G] [MulAction G X] (N : Subgroup G) [N.Normal] (x : X),
      (∀ g : G, ∃ n ∈ N, ∃ s ∈ stabilizer G x, g = n * s) →
      ∀ A : Subgroup (stabilizer G x), A.Normal →
        (∀ s ∈ stabilizer G x,
          N.map (MulAut.conj s).toMonoidHom = N ∧
          (A.map (stabilizer G x).subtype).map (MulAut.conj s).toMonoidHom
            = A.map (stabilizer G x).subtype ∧
          (N ⊔ A.map (stabilizer G x).subtype).map (MulAut.conj s).toMonoidHom
            = N ⊔ A.map (stabilizer G x).subtype) ∧
        ((N ⊔ A.map (stabilizer G x).subtype : Subgroup G) : Set G)
          = (N : Set G) * (A.map (stabilizer G x).subtype : Set G) ∧
        (N ⊔ A.map (stabilizer G x).subtype).Normal) ∧
    (∃ (A : Subgroup (stabilizer (Perm (Fin 3)) ())) (s : Perm (Fin 3)),
      letI : MulAction (Perm (Fin 3)) Unit := inferInstance
      s ∈ stabilizer (Perm (Fin 3)) () ∧
      (∀ g : Perm (Fin 3), ∃ n ∈ (⊥ : Subgroup (Perm (Fin 3))),
        ∃ t ∈ stabilizer (Perm (Fin 3)) (), g = n * t) ∧
      (⊥ ⊔ A.map (stabilizer (Perm (Fin 3)) ()).subtype).map (MulAut.conj s).toMonoidHom
        ≠ ⊥ ⊔ A.map (stabilizer (Perm (Fin 3)) ()).subtype) := by
  constructor
  · intro G X _ _ N _ x hfac A hA
    have hN : ∀ s : G, N.map (MulAut.conj s).toMonoidHom = N := fun s =>
      Subgroup.Normal.map_conj_eq N s
    have hAs : ∀ s ∈ stabilizer G x,
        (A.map (stabilizer G x).subtype).map (MulAut.conj s).toMonoidHom
          = A.map (stabilizer G x).subtype := by
      intro s hs
      have le : ∀ t ∈ stabilizer G x,
          (A.map (stabilizer G x).subtype).map (MulAut.conj t).toMonoidHom
            ≤ A.map (stabilizer G x).subtype := by
        rintro t ht _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨⟨t, ht⟩ * a * ⟨t, ht⟩⁻¹, hA.conj_mem a ha _, by simp⟩
      refine le_antisymm (le s hs) fun a ha => ?_
      refine ⟨s⁻¹ * a * s, ?_, by simp [mul_assoc]⟩
      have := le s⁻¹ (inv_mem hs) ⟨a, ha, rfl⟩
      simpa using this
    have hsup : ∀ s ∈ stabilizer G x,
        (N ⊔ A.map (stabilizer G x).subtype).map (MulAut.conj s).toMonoidHom
          = N ⊔ A.map (stabilizer G x).subtype := by
      intro s hs
      rw [Subgroup.map_sup, hN, hAs s hs]
    refine ⟨fun s hs => ⟨hN s, hAs s hs, hsup s hs⟩, Subgroup.normal_mul _ _, ?_⟩
    refine ⟨fun m hm g => ?_⟩
    obtain ⟨n, hn, s, hs, rfl⟩ := hfac g
    have h1 : s * m * s⁻¹ ∈ N ⊔ A.map (stabilizer G x).subtype := by
      rw [← hsup s hs]; exact ⟨m, hm, rfl⟩
    have hn' : n ∈ N ⊔ A.map (stabilizer G x).subtype := Subgroup.mem_sup_left hn
    have := mul_mem (mul_mem hn' h1) (inv_mem hn')
    simpa [mul_assoc] using this
  · have hst : ∀ g : Perm (Fin 3), g ∈ stabilizer (Perm (Fin 3)) () := fun g => rfl
    let a : stabilizer (Perm (Fin 3)) () := ⟨swap 0 1, hst _⟩
    refine ⟨Subgroup.zpowers a, swap 0 2, hst _, fun g => ⟨1, one_mem _, g, hst _, by simp⟩, ?_⟩
    intro h
    have hm : (Subgroup.zpowers a).map (stabilizer (Perm (Fin 3)) ()).subtype
        = Subgroup.zpowers (swap 0 1) := MonoidHom.map_zpowers _ _
    rw [hm, bot_sup_eq] at h
    have h1 : (MulAut.conj (swap 0 2 : Perm (Fin 3))) (swap 0 1)
        ∈ Subgroup.zpowers (swap (0 : Fin 3) 1) := by
      rw [← h]; exact ⟨_, Subgroup.mem_zpowers _, rfl⟩
    have h2 : ∀ p ∈ Subgroup.zpowers (swap (0 : Fin 3) 1), p 2 = 2 := by
      intro p hp
      have : Subgroup.zpowers (swap (0 : Fin 3) 1) ≤ stabilizer (Perm (Fin 3)) (2 : Fin 3) := by
        rw [Subgroup.zpowers_le, mem_stabilizer_iff]; decide
      exact this hp
    exact absurd (h2 _ h1) (by simp only [MulAut.conj_apply]; decide)

/-! ### Exercise 6 -/

theorem criterion_of_maximal (G : Type*) [Group G] (S A : Subgroup G) (hS : IsCoatom S)
    (_hAS : A ≤ S) (hA : ∀ s ∈ S, ∀ a ∈ A, s * a * s⁻¹ ∈ A)
    (hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hgen : Subgroup.normalClosure (A : Set G) = ⊤) :
    (∀ N : Subgroup G, N.Normal → N ≤ S.normalCore ∨
      ((N : Set G) * (A : Set G) = Set.univ ∧ commutator G ≤ N)) ∧
    (commutator G = ⊤ → IsSimpleGroup (G ⧸ S.normalCore)) := by
  have main : ∀ N : Subgroup G, N.Normal → N ≤ S.normalCore ∨
      ((N : Set G) * (A : Set G) = Set.univ ∧ commutator G ≤ N) := by
    intro N _
    refine or_iff_not_imp_left.2 fun h => ?_
    have hlt : ¬ N ≤ S := fun hle => h (Subgroup.normal_le_normalCore.2 hle)
    have htop : N ⊔ S = ⊤ := hS.2 _ (lt_of_le_of_ne le_sup_right fun e => hlt (e ▸ le_sup_left))
    have hfac : ∀ g : G, ∃ n ∈ N, ∃ s ∈ S, g = n * s := by
      intro g
      have hg : g ∈ N ⊔ S := htop ▸ Subgroup.mem_top g
      rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
      obtain ⟨n, hn, s, hs, rfl⟩ := hg
      exact ⟨n, hn, s, hs, rfl⟩
    have htopA : N ⊔ A = ⊤ := by
      rw [← top_le_iff, ← hgen, Subgroup.normalClosure, Subgroup.closure_le]
      intro c hc
      obtain ⟨a, ha, hac⟩ := Group.mem_conjugatesOfSet_iff.1 hc
      obtain ⟨g, rfl⟩ := isConj_iff.1 hac
      obtain ⟨n, hn, s, hs, rfl⟩ := hfac g
      have e : n * s * a * (n * s)⁻¹
          = (n * ((s * a * s⁻¹) * n⁻¹ * (s * a * s⁻¹)⁻¹)) * (s * a * s⁻¹) := by group
      rw [SetLike.mem_coe, e]
      exact Subgroup.mul_mem_sup (N.mul_mem hn ((inferInstance : N.Normal).conj_mem _
        (N.inv_mem hn) _)) (hA s hs a ha)
    refine ⟨by rw [← Subgroup.normal_mul, htopA]; rfl, ?_⟩
    have red : ∀ g : G, ∃ a ∈ A, QuotientGroup.mk' N g = QuotientGroup.mk' N a := by
      intro g
      have hg : g ∈ N ⊔ A := htopA ▸ Subgroup.mem_top g
      rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
      obtain ⟨n, hn, a, ha, rfl⟩ := hg
      refine ⟨a, ha, ?_⟩
      rw [map_mul, show QuotientGroup.mk' N n = 1 from (QuotientGroup.eq_one_iff n).2 hn, one_mul]
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' N ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    obtain ⟨s, hs, es⟩ := red a
    obtain ⟨t, hu, et⟩ := red b
    rw [es, et, ← map_mul, ← map_mul, hab s hs t hu]
  refine ⟨main, fun hperf => ?_⟩
  have : Nontrivial (G ⧸ S.normalCore) := by
    refine QuotientGroup.nontrivial_iff.2 fun h => hS.1 ?_
    exact top_le_iff.1 (h ▸ Subgroup.normalCore_le S)
  refine ⟨fun H hH => ?_⟩
  have hsurj := QuotientGroup.mk'_surjective S.normalCore
  rcases main (H.comap (QuotientGroup.mk' S.normalCore)) inferInstance with h | ⟨_, h⟩
  · left
    rw [← Subgroup.map_comap_eq_self_of_surjective hsurj H, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
    exact h
  · right
    rw [hperf, top_le_iff] at h
    rw [← Subgroup.map_comap_eq_self_of_surjective hsurj H, h,
      Subgroup.map_top_of_surjective _ hsurj]

/-- x.grp.linear.iwasawa.06.solution -/
theorem directComputation :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (S A : Subgroup G),
      (∀ g : G, ∃ n ∈ N, ∃ s ∈ S, g = n * s) → A ≤ S → (∀ s ∈ S, ∀ a ∈ A, s * a * s⁻¹ ∈ A) →
      (∀ g : G, ∀ a ∈ A, ∃ n ∈ N, ∃ a' ∈ A, g * a * g⁻¹ = n * a') ∧
      (Subgroup.normalClosure (A : Set G) = ⊤ →
        (N : Set G) * (A : Set G) = Set.univ ∧
        Nonempty (A ⧸ N.subgroupOf A ≃* G ⧸ N))) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] [IsPreprimitive G X] (N : Subgroup G) [N.Normal],
      ¬ N ≤ (toPermHom G X).ker → ∀ x : X,
        (∀ a b : X, ∃ n ∈ N, n • a = b) ∧ ∀ g : G, ∃ n ∈ N, ∃ s ∈ stabilizer G x, g = n * s) ∧
    (∀ (G : Type*) [Group G] (S : Subgroup G), IsCoatom S → ∀ (N : Subgroup G) [N.Normal],
      ¬ N ≤ S.normalCore → ∀ g : G, ∃ n ∈ N, ∃ s ∈ S, g = n * s) ∧
    (∀ (G : Type*) [Group G] (S A : Subgroup G), IsCoatom S → A ≤ S →
      (∀ s ∈ S, ∀ a ∈ A, s * a * s⁻¹ ∈ A) → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      Subgroup.normalClosure (A : Set G) = ⊤ →
      (∀ N : Subgroup G, N.Normal → N ≤ S.normalCore ∨
        ((N : Set G) * (A : Set G) = Set.univ ∧ commutator G ≤ N)) ∧
      (commutator G = ⊤ → IsSimpleGroup (G ⧸ S.normalCore))) := by
  refine ⟨?_, ?_, ?_, fun G _ S A => criterion_of_maximal G S A⟩
  · intro G _ N _ S A hfac hAS hA
    have key : ∀ g : G, ∀ a ∈ A, ∃ n ∈ N, ∃ a' ∈ A, g * a * g⁻¹ = n * a' := by
      intro g a ha
      obtain ⟨n, hn, s, hs, rfl⟩ := hfac g
      refine ⟨n * ((s * a * s⁻¹) * n⁻¹ * (s * a * s⁻¹)⁻¹), ?_, s * a * s⁻¹, hA s hs a ha, by group⟩
      exact N.mul_mem hn ((inferInstance : N.Normal).conj_mem _ (N.inv_mem hn) _)
    refine ⟨key, fun hgen => ?_⟩
    have htop : N ⊔ A = ⊤ := by
      rw [← top_le_iff, ← hgen, Subgroup.normalClosure, Subgroup.closure_le]
      intro c hc
      obtain ⟨a, ha, hac⟩ := Group.mem_conjugatesOfSet_iff.1 hc
      obtain ⟨g, rfl⟩ := isConj_iff.1 hac
      obtain ⟨n, hn, a', ha', e⟩ := key g a ha
      rw [SetLike.mem_coe, e]
      exact Subgroup.mul_mem_sup hn ha'
    refine ⟨by rw [← Subgroup.normal_mul, htop]; rfl, ?_⟩
    have hsurj : Function.Surjective ((QuotientGroup.mk' N).comp A.subtype) := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      have hg : g ∈ N ⊔ A := htop ▸ Subgroup.mem_top g
      rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
      obtain ⟨n, hn, a, ha, rfl⟩ := hg
      refine ⟨⟨a, ha⟩, ?_⟩
      change (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk (n * a)
      rw [QuotientGroup.eq]
      have := (inferInstance : N.Normal).conj_mem n hn a⁻¹
      simpa [mul_assoc] using this
    have hker : ((QuotientGroup.mk' N).comp A.subtype).ker = N.subgroupOf A := by
      ext a
      simp [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ hsurj)⟩
  · intro G X _ _ _ N _ h x
    exact ⟨trans_of_not_le N h, factor N (trans_of_not_le N h) x⟩
  · intro G _ S hS N _ h g
    have hlt : ¬ N ≤ S := fun hle => h (Subgroup.normal_le_normalCore.2 hle)
    have htop : N ⊔ S = ⊤ := hS.2 _ (lt_of_le_of_ne le_sup_right fun e => hlt (e ▸ le_sup_left))
    have hg : g ∈ N ⊔ S := htop ▸ Subgroup.mem_top g
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
    obtain ⟨n, hn, s, hs, rfl⟩ := hg
    exact ⟨n, hn, s, hs, rfl⟩

/-! ### Exercise 7 -/

open Arche.Lessons.CertFour.LinIwasawa in
/-- x.grp.linear.iwasawa.07.solution -/
theorem findTheFlaw :
    (∀ (G X : Type*) [Group G] [MulAction G X] [IsPreprimitive G X] (x : X)
      (A N : Subgroup G) [N.Normal], A ≤ stabilizer G x →
      (∀ s ∈ stabilizer G x, ∀ a ∈ A, s * a * s⁻¹ ∈ A) → ¬ N ≤ (toPermHom G X).ker →
      (∀ a b : X, ∃ n ∈ N, n • a = b) ∧
      (∀ g : G, ∃ n ∈ N, ∃ s ∈ stabilizer G x, g = n * s) ∧
      (∀ n : G, ∀ s ∈ stabilizer G x,
        A.map (MulAut.conj (n * s)).toMonoidHom = A.map (MulAut.conj n).toMonoidHom) ∧
      (∀ n ∈ N, ∀ a ∈ A, ∃ m ∈ N, ∃ a' ∈ A, n * a * n⁻¹ = m * a') ∧
      ((∀ n ∈ N, A.map (MulAut.conj n).toMonoidHom = A) →
        Subgroup.normalClosure (A : Set G) = ⊤ → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
        A = ⊤ ∧ ∀ a b : G, a * b = b * a)) ∧
    (let A5 := alternatingGroup (Fin 5)
     let V : Subgroup A5 := AlternatingFive.V
     IsPreprimitive A5 (Fin 5) ∧ (toPermHom A5 (Fin 5)).ker = ⊥ ∧
     V ≤ stabilizer A5 (4 : Fin 5) ∧ (∀ s ∈ stabilizer A5 (4 : Fin 5), ∀ a ∈ V, s * a * s⁻¹ ∈ V) ∧
     (∀ a ∈ V, ∀ b ∈ V, a * b = b * a) ∧ Subgroup.normalClosure (V : Set A5) = ⊤ ∧
     ¬ (⊤ : Subgroup A5) ≤ (toPermHom A5 (Fin 5)).ker ∧
     (∃ n : A5, (n : Perm (Fin 5)) = c[0, 1, 4] ∧ V.map (MulAut.conj n).toMonoidHom ≠ V ∧
       (V.map (MulAut.conj n).toMonoidHom : Set A5)
         = AlternatingFive.Vj ((n : Perm (Fin 5)) 4)) ∧
     ¬ ∀ a b : A5, a * b = b * a) := by
  constructor
  · intro G X _ _ _ x A N _ hAx hA hN
    have ht := trans_of_not_le N hN
    have hconj : ∀ s ∈ stabilizer G x, A.map (MulAut.conj s).toMonoidHom = A := by
      intro s hs
      refine le_antisymm ?_ fun a ha => ?_
      · rintro _ ⟨a, ha, rfl⟩; exact hA s hs a ha
      · refine ⟨s⁻¹ * a * s, ?_, by simp [mul_assoc]⟩
        simpa using hA s⁻¹ (inv_mem hs) a ha
    refine ⟨ht, factor N ht x, ?_, ?_, ?_⟩
    · intro n s hs
      conv_rhs => rw [← hconj s hs]
      rw [Subgroup.map_map]
      congr 1
      ext a
      simp [mul_assoc]
    · intro n hn a ha
      refine ⟨n * (a * n⁻¹ * a⁻¹), ?_, a, ha, by group⟩
      exact N.mul_mem hn ((inferInstance : N.Normal).conj_mem _ (N.inv_mem hn) _)
    · intro hn hgen hab
      have : A.Normal := by
        refine ⟨fun a ha g => ?_⟩
        obtain ⟨n, hn', s, hs, rfl⟩ := factor N ht x g
        have h1 : s * a * s⁻¹ ∈ A := hA s hs a ha
        have h2 : n * (s * a * s⁻¹) * n⁻¹ ∈ A := by
          rw [← hn n hn']; exact ⟨_, h1, rfl⟩
        simpa [mul_assoc] using h2
      have htop : A = ⊤ := by
        rw [← top_le_iff, ← hgen]
        exact Subgroup.normalClosure_le_normal le_rfl
      exact ⟨htop, fun a b => hab a (htop ▸ Subgroup.mem_top a) b (htop ▸ Subgroup.mem_top b)⟩
  · intro A5 V
    have hprim : IsPreprimitive A5 (Fin 5) :=
      alternatingGroup.isPreprimitive_of_three_le_card (Fin 5) (by simp)
    have hker : (toPermHom A5 (Fin 5)).ker = ⊥ := AlternatingFive.kernel_trivial
    have hsimple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
    have hnc : ¬ ∀ a b : A5, a * b = b * a := by
      intro h
      have := h ⟨c[0, 1, 2], Perm.mem_alternatingGroup.2 (by decide)⟩ ⟨c[0, 1, 3], Perm.mem_alternatingGroup.2 (by decide)⟩
      exact absurd (congrArg Subtype.val this) (by decide)
    have hVne : V ≠ ⊥ := by
      intro h
      have : (⟨AlternatingFive.v1, AlternatingFive.double_v1.even⟩ : A5) ∈ V := Or.inr (Or.inl rfl)
      rw [h, Subgroup.mem_bot] at this
      exact absurd (congrArg Subtype.val this) (by decide)
    have hgen : Subgroup.normalClosure (V : Set A5) = ⊤ := by
      have hnn : (Subgroup.normalClosure (V : Set A5)).Normal := Subgroup.normalClosure_normal
      refine hnn.eq_bot_or_eq_top.resolve_left fun h => hVne ?_
      rw [eq_bot_iff, ← h]; exact Subgroup.le_normalClosure
    refine ⟨hprim, hker, AlternatingFive.V_normalIn.1, AlternatingFive.V_normalIn.2,
      AlternatingFive.V_abelian, hgen, ?_, ?_, hnc⟩
    · rw [hker, le_bot_iff]
      exact top_ne_bot
    · let n : A5 := ⟨c[0, 1, 4], Perm.mem_alternatingGroup.2 (by decide)⟩
      have hfix : ∀ g : A5, g ∈ V.map (MulAut.conj n).toMonoidHom →
          (g : Perm (Fin 5)) ((n : Perm (Fin 5)) 4) = (n : Perm (Fin 5)) 4 := by
        rintro _ ⟨a, ha, rfl⟩
        have h4 : (a : Perm (Fin 5)) 4 = 4 := AlternatingFive.V_normalIn.1 ha
        change ((n : Perm (Fin 5)) * a * (n : Perm (Fin 5))⁻¹) ((n : Perm (Fin 5)) 4) = _
        rw [Perm.mul_apply, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply, h4]
      have heq : (V.map (MulAut.conj n).toMonoidHom : Set A5)
          = AlternatingFive.Vj ((n : Perm (Fin 5)) 4) := by
        ext g
        constructor
        · intro hg
          have h4 := hfix g hg
          obtain ⟨a, ha, rfl⟩ := hg
          rcases AlternatingFive.mem_V.1 ha with rfl | ⟨hd, _⟩
          · exact Or.inl (map_one _)
          · exact Or.inr ⟨hd.conj (n : Perm (Fin 5)), h4⟩
        · intro hg
          refine ⟨n⁻¹ * g * n, AlternatingFive.mem_V.2 ?_, by simp [mul_assoc]⟩
          rcases hg with rfl | ⟨hd, h4⟩
          · exact Or.inl (by simp)
          · refine Or.inr ⟨?_, ?_⟩
            · have := hd.conj (n : Perm (Fin 5))⁻¹
              rwa [inv_inv] at this
            · change (n : Perm (Fin 5))⁻¹ ((g : Perm (Fin 5)) ((n : Perm (Fin 5)) 4)) = 4
              rw [h4, Perm.coe_inv, Equiv.symm_apply_apply]
      refine ⟨n, rfl, fun h => ?_, heq⟩
      have hv : (⟨AlternatingFive.v1, AlternatingFive.double_v1.even⟩ : A5) ∈ V := Or.inr (Or.inl rfl)
      rw [← h] at hv
      exact absurd (hfix _ hv) (by change ¬ AlternatingFive.v1 (c[0, 1, 4] 4) = c[0, 1, 4] 4; decide)

/-! ### Affine groups of the line -/

/-- The maps `x ↦ cx + k` with `c ≠ 0`, as a group of permutations. -/
def Aff (K : Type*) [Field K] : Subgroup (Perm K) where
  carrier := {σ | ∃ c k : K, c ≠ 0 ∧ ∀ x, σ x = c * x + k}
  one_mem' := ⟨1, 0, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro σ τ ⟨c, k, hc, h⟩ ⟨d, l, hd, h'⟩
    exact ⟨c * d, c * l + k, mul_ne_zero hc hd, fun x => by rw [Perm.mul_apply, h', h]; ring⟩
  inv_mem' := by
    rintro σ ⟨c, k, hc, h⟩
    refine ⟨c⁻¹, -(c⁻¹ * k), inv_ne_zero hc, fun x => ?_⟩
    apply σ.injective
    rw [show σ (σ⁻¹ x) = x from σ.apply_symm_apply x, h]
    field_simp
    ring

/-- The translations. -/
def Tr (K : Type*) [Field K] : Subgroup (Aff K) where
  carrier := {σ | ∃ k : K, ∀ x, (σ : Perm K) x = x + k}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro σ τ ⟨k, h⟩ ⟨l, h'⟩
    exact ⟨l + k, fun x => by rw [Subgroup.coe_mul, Perm.mul_apply, h', h, add_assoc]⟩
  inv_mem' := by
    rintro σ ⟨k, h⟩
    refine ⟨-k, fun x => (σ : Perm K).injective ?_⟩
    rw [Subgroup.coe_inv, show (σ : Perm K) ((σ : Perm K)⁻¹ x) = x from
      (σ : Perm K).apply_symm_apply x, h]
    ring

variable (K : Type*) [Field K]

/-- The affine map `x ↦ cx + k`. -/
def aff (c k : K) (hc : c ≠ 0) : Aff K :=
  ⟨⟨fun x => c * x + k, fun x => c⁻¹ * (x - k), fun x => by field_simp; ring,
    fun x => by field_simp; ring⟩, c, k, hc, fun _ => rfl⟩

theorem aff_apply (c k : K) (hc : c ≠ 0) (x : K) : (aff K c k hc : Perm K) x = c * x + k := rfl

instance : (Tr K).Normal := by
  refine ⟨fun t ⟨k, h⟩ g => ?_⟩
  obtain ⟨c, l, hc, hg⟩ := g.2
  refine ⟨c * k, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (g : Perm K).surjective x
  have : ((g * t * g⁻¹ : Aff K) : Perm K) ((g : Perm K) y) = (g : Perm K) ((t : Perm K) y) := by
    simp [Perm.mul_apply]
  rw [this, h, hg, hg]; ring

theorem tr_trans (x y : K) : ∃ t ∈ Tr K, t • x = y := by
  refine ⟨aff K 1 (y - x) one_ne_zero, ⟨y - x, fun z => by rw [aff_apply, one_mul]⟩, ?_⟩
  change (1 : K) * x + (y - x) = y
  ring

theorem tr_free : ∀ t ∈ Tr K, ∀ x : K, t • x = x → t = 1 := by
  rintro t ⟨k, h⟩ x hx
  have hk : k = 0 := by
    have : (t : Perm K) x = x := hx
    rw [h] at this
    simpa using this
  apply Subtype.ext
  ext z
  simp [h, hk]

theorem tr_comm : ∀ a ∈ Tr K, ∀ b ∈ Tr K, a * b = b * a := by
  rintro a ⟨k, h⟩ b ⟨l, h'⟩
  apply Subtype.ext
  ext z
  simp only [Subgroup.coe_mul, Perm.mul_apply, h, h']
  ring

theorem aff_primitive : IsPreprimitive (Aff K) K := by
  have : IsMultiplyPretransitive (Aff K) K 2 := by
    rw [is_two_pretransitive_iff]
    intro a b c d hab hcd
    have h1 : a - b ≠ 0 := sub_ne_zero.2 hab
    have h2 : c - d ≠ 0 := sub_ne_zero.2 hcd
    refine ⟨aff K ((c - d) / (a - b)) (c - (c - d) / (a - b) * a) (div_ne_zero h2 h1), ?_, ?_⟩
    · change (c - d) / (a - b) * a + (c - (c - d) / (a - b) * a) = c
      ring
    · change (c - d) / (a - b) * b + (c - (c - d) / (a - b) * a) = d
      field_simp
      ring
  exact isPreprimitive_of_is_two_pretransitive this

/-! ### Exercise 8 -/

theorem semidirect_of_regular (G X : Type*) [Group G] [MulAction G X] (N : Subgroup G)
    [N.Normal] (x : X) (ht : ∀ a b : X, ∃ n ∈ N, n • a = b)
    (hf : ∀ n ∈ N, ∀ a : X, n • a = a → n = 1) :
    (∀ g : G, ∃! p : N × stabilizer G x, g = (p.1 : G) * p.2) ∧
    N ⊓ stabilizer G x = ⊥ ∧ N ⊔ stabilizer G x = ⊤ ∧
    Nonempty (N ⋊[(MulAut.conjNormal (H := N)).comp (stabilizer G x).subtype] stabilizer G x
      ≃* G) ∧
    Function.Bijective (fun n : N => (n : G) • x) ∧
    (∀ s ∈ stabilizer G x, ∀ n : N, s • (n : G) • x = (s * n * s⁻¹) • x) := by
  have hbij := bij_of_regular N x ht hf
  have huniq : ∀ p q : N × stabilizer G x, (p.1 : G) * p.2 = (q.1 : G) * q.2 → p = q := by
    intro p q h
    have h1 : p.1 = q.1 := by
      apply hbij.1
      have := congrArg (fun g : G => g • x) h
      simpa [mul_smul, mem_stabilizer_iff.1 p.2.2, mem_stabilizer_iff.1 q.2.2] using this
    rw [h1] at h
    exact Prod.ext h1 (Subtype.ext (mul_left_cancel h))
  have hex : ∀ g : G, ∃ p : N × stabilizer G x, g = (p.1 : G) * p.2 := by
    intro g
    obtain ⟨n, hn, s, hs, e⟩ := factor N ht x g
    exact ⟨(⟨n, hn⟩, ⟨s, hs⟩), e⟩
  refine ⟨?_, ?_, ?_, ?_, hbij, ?_⟩
  · intro g
    obtain ⟨p, hp⟩ := hex g
    exact ⟨p, hp, fun q hq => huniq q p (hq.symm.trans hp)⟩
  · rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    exact hf g hg.1 x hg.2
  · rw [eq_top_iff]
    intro g _
    obtain ⟨p, hp⟩ := hex g
    rw [hp]
    exact Subgroup.mul_mem_sup p.1.2 p.2.2
  · let φ := (MulAut.conjNormal (H := N)).comp (stabilizer G x).subtype
    let f : N ⋊[φ] stabilizer G x →* G :=
      SemidirectProduct.lift N.subtype (stabilizer G x).subtype (fun s => by
        ext n
        simp [φ, MulAut.conjNormal_apply])
    have hf' : ∀ p, f p = (p.left : G) * p.right := fun p => by
      conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right p]
      rw [map_mul]
      simp [f]
    refine ⟨MulEquiv.ofBijective f ⟨fun p q h => ?_, fun g => ?_⟩⟩
    · rw [hf', hf'] at h
      have := huniq (p.left, p.right) (q.left, q.right) h
      exact SemidirectProduct.ext (Prod.ext_iff.1 this).1 (Prod.ext_iff.1 this).2
    · obtain ⟨p, hp⟩ := hex g
      exact ⟨⟨p.1, p.2⟩, by rw [hf']; exact hp.symm⟩
  · intro s hs n
    rw [mul_smul, mul_smul, inv_smul_eq_iff.2 (mem_stabilizer_iff.1 hs).symm]

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- x.grp.linear.iwasawa.08.solution -/
theorem regularNormal :
    (∀ (G X : Type*) [Group G] [MulAction G X] (N : Subgroup G) [N.Normal] (x : X),
      (∀ a b : X, ∃ n ∈ N, n • a = b) → (∀ n ∈ N, ∀ a : X, n • a = a → n = 1) →
      (∀ g : G, ∃! p : N × stabilizer G x, g = (p.1 : G) * p.2) ∧
      N ⊓ stabilizer G x = ⊥ ∧ N ⊔ stabilizer G x = ⊤ ∧
      Nonempty (N ⋊[(MulAut.conjNormal (H := N)).comp (stabilizer G x).subtype] stabilizer G x
        ≃* G) ∧
      Function.Bijective (fun n : N => (n : G) • x) ∧
      (∀ s ∈ stabilizer G x, ∀ n : N, s • (n : G) • x = (s * n * s⁻¹) • x)) ∧
    (∃ (V : Subgroup (Perm (Fin 4))) (_ : V.Normal), Nat.card V = 4 ∧
      (∀ a b : Fin 4, ∃ n ∈ V, n • a = b) ∧ (∀ n ∈ V, ∀ a : Fin 4, n • a = a → n = 1) ∧
      Nonempty (stabilizer (Perm (Fin 4)) (3 : Fin 4) ≃* Perm (Fin 3)) ∧
      Nonempty (V ⋊[(MulAut.conjNormal (H := V)).comp (stabilizer (Perm (Fin 4)) (3 : Fin 4)).subtype]
        stabilizer (Perm (Fin 4)) (3 : Fin 4) ≃* Perm (Fin 4)) ∧
      (∃ m : Fin 3 → Perm (Fin 4), m 0 = swap 0 3 * swap 1 2 ∧
        (∀ i, m i ∈ V ∧ m i ≠ 1 ∧ m i 3 = i.castSucc) ∧ Function.Injective m ∧
        ∀ s : Perm (Fin 4), s 3 = 3 → ∀ i j : Fin 3, s i.castSucc = j.castSucc →
          s * m i * s⁻¹ = m j)) ∧
    ((∀ a b : ZMod 5, ∃ t ∈ Tr (ZMod 5), t • a = b) ∧
      (∀ t ∈ Tr (ZMod 5), ∀ a : ZMod 5, t • a = a → t = 1) ∧ (Tr (ZMod 5)).Normal ∧
      Nat.card (Tr (ZMod 5)) = 5 ∧ IsCyclic (Tr (ZMod 5)) ∧
      (∀ g : Aff (ZMod 5), g ∈ stabilizer (Aff (ZMod 5)) (0 : ZMod 5) ↔
        ∃ c : ZMod 5, c ≠ 0 ∧ ∀ x, (g : Perm (ZMod 5)) x = c * x) ∧
      Nat.card (stabilizer (Aff (ZMod 5)) (0 : ZMod 5)) = 4 ∧
      IsCyclic (stabilizer (Aff (ZMod 5)) (0 : ZMod 5)) ∧
      Nonempty (Tr (ZMod 5) ⋊[(MulAut.conjNormal (H := Tr (ZMod 5))).comp
          (stabilizer (Aff (ZMod 5)) (0 : ZMod 5)).subtype]
        stabilizer (Aff (ZMod 5)) (0 : ZMod 5) ≃* Aff (ZMod 5)) ∧
      (∀ (s t : Aff (ZMod 5)) (c k : ZMod 5), (∀ x, (s : Perm (ZMod 5)) x = c * x) →
        (∀ x, (t : Perm (ZMod 5)) x = x + k) →
        ∀ x, ((s * t * s⁻¹ : Aff (ZMod 5)) : Perm (ZMod 5)) x = x + c * k)) := by
  refine ⟨fun G X _ _ N _ x => semidirect_of_regular G X N x, ?_, ?_⟩
  · let m : Fin 3 → Perm (Fin 4) := ![swap 0 3 * swap 1 2, swap 1 3 * swap 0 2,
      swap 2 3 * swap 0 1]
    let V : Subgroup (Perm (Fin 4)) :=
      { carrier := {σ | σ = 1 ∨ σ = m 0 ∨ σ = m 1 ∨ σ = m 2}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
            simp only [Set.mem_ofPred_eq, m] <;> decide
        inv_mem' := by
          rintro a (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq, m] <;> decide }
    have hV : ∀ σ, σ ∈ V ↔ σ = 1 ∨ σ = m 0 ∨ σ = m 1 ∨ σ = m 2 := fun σ => Iff.rfl
    have hnorm : V.Normal := by
      refine ⟨fun n hn g => ?_⟩
      rw [hV] at hn ⊢
      revert hn
      revert n g
      decide
    have ht : ∀ a b : Fin 4, ∃ n ∈ V, n • a = b := by
      intro a b
      simp only [hV, Perm.smul_def]
      revert a b
      decide
    have hfree : ∀ n ∈ V, ∀ a : Fin 4, n • a = a → n = 1 := by
      intro n hn a
      rw [hV] at hn
      simp only [Perm.smul_def]
      revert hn
      revert n a
      decide
    have hcard : Nat.card V = 4 := by
      rw [Nat.card_congr (Equiv.ofBijective _ (bij_of_regular V (0 : Fin 4) ht hfree))]
      simp
    have hst : Nonempty (stabilizer (Perm (Fin 4)) (3 : Fin 4) ≃* Perm (Fin 3)) := by
      let e : Fin 3 ≃ {i : Fin 4 // i ≠ 3} :=
        (finSuccAboveEquiv (3 : Fin 4))
      let f : Perm (Fin 3) →* stabilizer (Perm (Fin 4)) (3 : Fin 4) :=
        (Perm.extendDomainHom e).codRestrict _ (fun σ => by
          rw [mem_stabilizer_iff, Perm.smul_def]
          exact Perm.extendDomain_apply_not_subtype _ _ (by simp))
      have hfinj : Function.Injective f := fun a b h =>
        Perm.extendDomainHom_injective e (congrArg Subtype.val h)
      have hc : Nat.card (stabilizer (Perm (Fin 4)) (3 : Fin 4)) = Nat.card (Perm (Fin 3)) := by
        have h1 := index_stabilizer_of_transitive (Perm (Fin 4)) (3 : Fin 4)
        have h2 := (stabilizer (Perm (Fin 4)) (3 : Fin 4)).card_mul_index
        rw [h1, Nat.card_perm, Nat.card_fin] at h2
        rw [Nat.card_perm, Nat.card_fin]
        change _ = 6
        have : Nat.factorial 4 = 24 := by decide
        omega
      exact ⟨(MulEquiv.ofBijective f
        ((Nat.bijective_iff_injective_and_card f).2 ⟨hfinj, hc.symm⟩)).symm⟩
    have : V.Normal := hnorm
    have hsd := (semidirect_of_regular (Perm (Fin 4)) (Fin 4) V (3 : Fin 4) ht hfree).2.2.2.1
    have hm : ∀ i, m i ∈ V ∧ m i ≠ 1 ∧ m i 3 = i.castSucc := by
      intro i
      simp only [hV, m]
      revert i
      decide
    have hrel : ∀ s : Perm (Fin 4), s 3 = 3 → ∀ i j : Fin 3, s i.castSucc = j.castSucc →
        s * m i * s⁻¹ = m j := by
      simp only [m]
      decide
    exact ⟨V, hnorm, hcard, ht, hfree, hst, hsd, m, rfl, hm, by simp only [m]; decide, hrel⟩
  · have ht := tr_trans (ZMod 5)
    have hfree := tr_free (ZMod 5)
    have hT : Nat.card (Tr (ZMod 5)) = 5 := by
      rw [Nat.card_congr (Equiv.ofBijective _ (bij_of_regular _ (0 : ZMod 5) ht hfree))]
      simp
    have hmem : ∀ g : Aff (ZMod 5), g ∈ stabilizer (Aff (ZMod 5)) (0 : ZMod 5) ↔
        ∃ c : ZMod 5, c ≠ 0 ∧ ∀ x, (g : Perm (ZMod 5)) x = c * x := by
      intro g
      rw [mem_stabilizer_iff]
      change (g : Perm (ZMod 5)) 0 = 0 ↔ _
      constructor
      · intro h
        obtain ⟨c, k, hc, hg⟩ := g.2
        rw [hg, mul_zero, zero_add] at h
        exact ⟨c, hc, fun x => by rw [hg, h, add_zero]⟩
      · rintro ⟨c, _, h⟩
        rw [h, mul_zero]
    have h2 : (2 : ZMod 5) ≠ 0 := by decide
    let d : stabilizer (Aff (ZMod 5)) (0 : ZMod 5) :=
      ⟨aff (ZMod 5) 2 0 h2, (hmem _).2 ⟨2, h2, fun x => by rw [aff_apply, add_zero]⟩⟩
    have hS : Nat.card (stabilizer (Aff (ZMod 5)) (0 : ZMod 5)) = 4 := by
      have e : (ZMod 5)ˣ ≃ stabilizer (Aff (ZMod 5)) (0 : ZMod 5) := by
        refine Equiv.ofBijective (fun c => ⟨aff (ZMod 5) c 0 c.ne_zero,
          (hmem _).2 ⟨c, c.ne_zero, fun x => by rw [aff_apply, add_zero]⟩⟩) ⟨?_, ?_⟩
        · intro a b h
          have := congrArg (fun g : stabilizer (Aff (ZMod 5)) (0 : ZMod 5) =>
            ((g : Aff (ZMod 5)) : Perm (ZMod 5)) 1) h
          exact Units.ext (by simpa [aff_apply] using this)
        · rintro ⟨g, hg⟩
          obtain ⟨c, hc, h⟩ := (hmem g).1 hg
          refine ⟨Units.mk0 c hc, Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))⟩
          change c * x + 0 = _
          rw [h, add_zero]
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card_units]
    have hcyc : IsCyclic (stabilizer (Aff (ZMod 5)) (0 : ZMod 5)) := by
      have hd2 : d ^ 2 ≠ 1 := by
        intro h
        have := congrArg (fun g : stabilizer (Aff (ZMod 5)) (0 : ZMod 5) =>
          ((g : Aff (ZMod 5)) : Perm (ZMod 5)) 1) h
        rw [pow_two] at this
        exact absurd this (by change ¬ (2 : ZMod 5) * (2 * 1 + 0) + 0 = 1; decide)
      have hd4 : d ^ 2 ^ 2 = 1 := by
        rw [show (2 : ℕ) ^ 2 = Nat.card (stabilizer (Aff (ZMod 5)) (0 : ZMod 5)) by rw [hS]; rfl]
        exact pow_card_eq_one'
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have ho : orderOf d = 2 ^ (1 + 1) := orderOf_eq_prime_pow (by simpa using hd2) hd4
      have : Finite (stabilizer (Aff (ZMod 5)) (0 : ZMod 5)) :=
        Nat.finite_of_card_ne_zero (by rw [hS]; decide)
      exact isCyclic_of_orderOf_eq_card d (by rw [ho, hS]; rfl)
    have hsd := (semidirect_of_regular (Aff (ZMod 5)) (ZMod 5) (Tr (ZMod 5)) (0 : ZMod 5) ht hfree).2.2.2.1
    refine ⟨ht, hfree, inferInstance, hT, isCyclic_of_prime_card hT, hmem, hS, hcyc, hsd, ?_⟩
    intro s t c k hs htk x
    obtain ⟨y, rfl⟩ := (s : Perm (ZMod 5)).surjective x
    have : ((s * t * s⁻¹ : Aff (ZMod 5)) : Perm (ZMod 5)) ((s : Perm (ZMod 5)) y)
        = (s : Perm (ZMod 5)) ((t : Perm (ZMod 5)) y) := by
      simp [Perm.mul_apply]
    rw [this, htk, hs, hs]; ring

/-! ### Exercise 9 -/

theorem coset_action (G : Type*) [Group G] [IsSimpleGroup G] (H : Subgroup G) (hH : H ≠ ⊤)
    (hi : H.index ≠ 0) :
    Nat.card (G ⧸ H) = H.index ∧ IsPretransitive G (G ⧸ H) ∧ FaithfulSMul G (G ⧸ H) ∧
    Finite G ∧ Nat.card G ∣ H.index.factorial := by
  have hcard : Nat.card (G ⧸ H) = H.index := rfl
  have hfin : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (hcard ▸ hi)
  have hker : (toPermHom G (G ⧸ H)).ker = ⊥ := by
    refine (MonoidHom.normal_ker (toPermHom G (G ⧸ H))).eq_bot_or_eq_top.resolve_right fun h => hH ?_
    rw [eq_top_iff]
    intro g _
    have hg : g ∈ (toPermHom G (G ⧸ H)).ker := h ▸ Subgroup.mem_top g
    have := Equiv.ext_iff.1 (MonoidHom.mem_ker.1 hg) ((1 : G) : G ⧸ H)
    have h1 : g ∈ stabilizer G ((1 : G) : G ⧸ H) := this
    rwa [stabilizer_quotient] at h1
  have hinj : Function.Injective (toPermHom G (G ⧸ H)) := (MonoidHom.ker_eq_bot_iff _).1 hker
  have hG : Finite G := Finite.of_injective _ hinj
  refine ⟨hcard, inferInstance, ⟨fun h => hinj (Equiv.ext h)⟩, hG, ?_⟩
  have := Subgroup.card_dvd_of_injective (toPermHom G (G ⧸ H)) hinj
  rwa [Nat.card_perm, hcard] at this

theorem two_le_index (G : Type*) [Group G] (H : Subgroup G) (hH : H ≠ ⊤) (hi : H.index ≠ 0) :
    2 ≤ H.index := by
  have : H.index ≠ 1 := fun h => hH (Subgroup.index_eq_one.1 h)
  omega

/-- x.grp.linear.iwasawa.09.solution -/
theorem maximalOfSimple :
    (∀ (G : Type*) [Group G] [IsSimpleGroup G] (H : Subgroup G), IsCoatom H → H.index ≠ 0 →
      Nat.card (G ⧸ H) = H.index ∧ 2 ≤ H.index ∧ FaithfulSMul G (G ⧸ H) ∧
      IsPreprimitive G (G ⧸ H)) ∧
    (∀ (G : Type*) [Group G] [IsSimpleGroup G] (H : Subgroup G), H ≠ ⊤ → H.index ≠ 0 →
      Nat.card (G ⧸ H) = H.index ∧ IsPretransitive G (G ⧸ H) ∧ FaithfulSMul G (G ⧸ H) ∧
      Finite G ∧ Nat.card G ∣ H.index.factorial) ∧
    (∀ H : Subgroup (alternatingGroup (Fin 5)), IsCoatom H →
      H.index ≠ 2 ∧ H.index ≠ 3 ∧ H.index ≠ 4) := by
  refine ⟨?_, fun G _ _ H => coset_action G H, ?_⟩
  · intro G _ _ H hH hi
    obtain ⟨h1, _, h3, _, _⟩ := coset_action G H hH.1 hi
    have h2 := two_le_index G H hH.1 hi
    refine ⟨h1, h2, h3, ?_⟩
    have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (h1 ▸ hi)
    have : Nontrivial (G ⧸ H) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    rw [← isCoatom_stabilizer_iff_preprimitive G ((1 : G) : G ⧸ H), stabilizer_quotient]
    exact hH
  · intro H hH
    have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
      alternatingGroup.isSimpleGroup (by simp)
    have h60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      rw [nat_card_alternatingGroup]; simp; decide
    have key : ∀ n, H.index = n → n ≠ 0 → ¬ 60 ∣ n.factorial → False := by
      intro n hn h0 hd
      have := (coset_action _ H hH.1 (hn ▸ h0)).2.2.2.2
      rw [h60, hn] at this
      exact hd this
    refine ⟨fun h => key 2 h (by decide) (by decide), fun h => key 3 h (by decide) (by decide),
      fun h => key 4 h (by decide) (by decide)⟩

/-! ### Exercise 10 -/

/-- x.grp.linear.iwasawa.10.solution -/
theorem abelianStabiliser (G X : Type*) [Group G] [MulAction G X] [FaithfulSMul G X]
    [IsPreprimitive G X] [Nontrivial X] (x : X)
    (hab : ∀ a ∈ stabilizer G x, ∀ b ∈ stabilizer G x, a * b = b * a) :
    (stabilizer G x = ⊥ ∧ IsCyclic G ∧ (Nat.card G).Prime) ∨
    (commutator G ≠ ⊥ ∧ (commutator G).Normal ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → commutator G ≤ N) := by
  have hco : IsCoatom (stabilizer G x) := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x
  by_cases h : stabilizer G x = ⊥
  · left
    rw [h] at hco
    have : Nontrivial G := Subgroup.nontrivial_iff.1 ⟨⊥, ⊤, hco.1⟩
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hz : Subgroup.zpowers g = ⊤ :=
      hco.2 _ (bot_lt_iff_ne_bot.2 (by simpa [Subgroup.zpowers_eq_bot] using hg))
    have hc : IsCyclic G := ⟨g, fun a => by
      change a ∈ Subgroup.zpowers g
      rw [hz]; trivial⟩
    let _ : CommGroup G := IsCyclic.commGroup
    have : IsSimpleGroup G := ⟨fun H _ => by
      rcases eq_or_ne H ⊥ with e | e
      · exact Or.inl e
      · exact Or.inr (hco.2 H (bot_lt_iff_ne_bot.2 e))⟩
    exact ⟨h, hc, IsSimpleGroup.prime_card⟩
  · right
    have hcontra : (stabilizer G x).Normal → False := by
      intro hn
      apply h
      rw [Subgroup.eq_bot_iff_forall]
      intro s hs
      apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
      intro y
      obtain ⟨g, rfl⟩ := exists_smul_eq G x y
      have := hn.conj_mem s hs g⁻¹
      rw [inv_inv, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at this
      rw [one_smul, this]
    refine ⟨?_, inferInstance, ?_⟩
    · intro hc
      apply hcontra
      have comm : ∀ a b : G, a * b = b * a := by
        intro a b
        rw [← commutatorElement_eq_one_iff_mul_comm, ← Subgroup.mem_bot, ← hc]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      exact ⟨fun s hs g => by rw [comm g s, mul_inv_cancel_right]; exact hs⟩
    · intro N _ hN
      have ht := trans_of_not_le N (not_le_ker (X := X) N hN)
      rw [_root_.commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' N ⁅a, b⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      have red : ∀ g : G, ∃ s ∈ stabilizer G x, QuotientGroup.mk' N g = QuotientGroup.mk' N s := by
        intro g
        obtain ⟨n, hn, s, hs, rfl⟩ := factor N ht x g
        refine ⟨s, hs, ?_⟩
        rw [map_mul, show QuotientGroup.mk' N n = 1 from (QuotientGroup.eq_one_iff n).2 hn, one_mul]
      obtain ⟨s, hs, es⟩ := red a
      obtain ⟨t, hu, et⟩ := red b
      rw [es, et, ← map_mul, ← map_mul, hab s hs t hu]

/-! ### Exercise 11 -/

theorem parts_ab (G X : Type*) [Group G] [MulAction G X] [FaithfulSMul G X]
    [IsPreprimitive G X] (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (hc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) :
    ((∀ a b : X, ∃ n ∈ N, n • a = b) ∧ (∀ n ∈ N, ∀ a : X, n • a = a → n = 1) ∧
      (∀ x : X, Function.Bijective (fun n : N => (n : G) • x))) ∧
    (∀ L : Subgroup G, L.Normal → L ≠ ⊥ → L ≤ N → L = N) := by
  have ht := trans_of_not_le N (not_le_ker (X := X) N hN)
  have hf := free_of_comm N ht hc
  refine ⟨⟨ht, hf, fun x => bij_of_regular N x ht hf⟩, fun L _ hL hle => le_antisymm hle ?_⟩
  intro n hn
  have hLt := trans_of_not_le L (not_le_ker (X := X) L hL)
  obtain ⟨g, hg⟩ := not_forall.1 (fun h : ∀ g, g ∈ L → g = 1 => hL (L.eq_bot_iff_forall.2 h))
  obtain ⟨hgL, hg1⟩ := Classical.not_imp.1 hg
  obtain ⟨y, hy⟩ : ∃ y : X, g • y ≠ y := by
    by_contra h
    push Not at h
    exact hg1 (hf g (hle hgL) (Classical.choice (by
      by_contra he
      rw [not_nonempty_iff] at he
      exact hg1 (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun a => (he.false a).elim))) (h _))
  obtain ⟨l, hl, e⟩ := hLt y (n • y)
  have h1 : (l⁻¹ * n) • y = y := by rw [mul_smul, ← e, inv_smul_smul]
  have := hf _ (N.mul_mem (N.inv_mem (hle hl)) hn) y h1
  rwa [inv_mul_eq_one.1 this] at hl

theorem part_c (G X : Type*) [Group G] [MulAction G X] [FaithfulSMul G X]
    [IsPreprimitive G X] [Finite G] [Nontrivial X] (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (hc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) :
    ∃ p : ℕ, p.Prime ∧ (∀ n ∈ N, n ≠ 1 → orderOf n = p) ∧ ∃ k : ℕ, Nat.card X = p ^ k := by
  obtain ⟨⟨_, _, hbij⟩, hmin⟩ := parts_ab G X N hN hc
  have hN1 : Nat.card N ≠ 1 := fun h => hN (Subgroup.card_eq_one.1 h)
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hN1
  have : Fact p.Prime := ⟨hp⟩
  let L : Subgroup G :=
    { carrier := {n | n ∈ N ∧ n ^ p = 1}
      one_mem' := ⟨one_mem _, one_pow _⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [(show Commute a b from hc a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hLn : L.Normal := ⟨fun n hn g => ⟨(inferInstance : N.Normal).conj_mem n hn.1 g, by
    rw [conj_pow, hn.2, mul_one, mul_inv_cancel]⟩⟩
  have hLbot : L ≠ ⊥ := by
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := N) p hdvd
    intro h
    have : (a : G) ∈ L := ⟨a.2, by
      rw [← SubmonoidClass.coe_pow, ← ha, pow_orderOf_eq_one, OneMemClass.coe_one]⟩
    rw [h, Subgroup.mem_bot, OneMemClass.coe_eq_one] at this
    rw [this, orderOf_one] at ha
    exact hp.one_lt.ne ha
  have hL : L = N := hmin L hLn hLbot fun n hn => hn.1
  have hexp : ∀ n ∈ N, n ^ p = 1 := fun n hn => (show n ∈ L from hL.symm ▸ hn).2
  refine ⟨p, hp, fun n hn h1 => orderOf_eq_prime (hexp n hn) h1, ?_⟩
  have hpg : IsPGroup p N := fun a => ⟨1, Subtype.ext (by simpa using hexp a a.2)⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hpg
  obtain ⟨x⟩ : Nonempty X := inferInstance
  exact ⟨k, by rw [← Nat.card_congr (Equiv.ofBijective _ (hbij x)), hk]⟩

theorem part_d (G X : Type*) [Group G] [MulAction G X] [FaithfulSMul G X]
    [IsPreprimitive G X] [Finite G] [Nontrivial X] [Group.IsSolvable G] :
    ∃ p k : ℕ, p.Prime ∧ Nat.card X = p ^ k := by
  have hG : Nontrivial G := by
    obtain ⟨a, b, h⟩ := exists_pair_ne X
    obtain ⟨g, hg⟩ := exists_smul_eq G a b
    exact ⟨g, 1, fun e => h (by rw [← hg, e, one_smul])⟩
  let S : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊥}
  have hS : S.Nonempty := ⟨⊤, inferInstance, top_ne_bot⟩
  obtain ⟨N, ⟨hNn, hN⟩, hmin⟩ :=
    Set.exists_min_image S (fun N => Nat.card N) (Set.toFinite S) hS
  have hlt : ⁅N, N⁆ < N := Group.IsSolvable.commutator_lt_of_ne_bot hN
  have hbot : ⁅N, N⁆ = ⊥ := by
    by_contra h
    have h1 := hmin ⁅N, N⁆ ⟨inferInstance, h⟩
    exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le h1)
  have hc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
    intro a ha b hb
    rw [← commutatorElement_eq_one_iff_mul_comm, ← Subgroup.mem_bot, ← hbot]
    exact Subgroup.commutator_mem_commutator ha hb
  obtain ⟨p, hp, _, k, hk⟩ := part_c G X N hN hc
  exact ⟨p, k, hp, hk⟩

/-- x.grp.linear.iwasawa.11.solution -/
theorem abelianNormal :
    (∀ (G X : Type*) [Group G] [MulAction G X] [FaithfulSMul G X] [IsPreprimitive G X]
      (N : Subgroup G) [N.Normal], N ≠ ⊥ → (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) →
      ((∀ a b : X, ∃ n ∈ N, n • a = b) ∧ (∀ n ∈ N, ∀ a : X, n • a = a → n = 1) ∧
        (∀ x : X, Function.Bijective (fun n : N => (n : G) • x))) ∧
      (∀ L : Subgroup G, L.Normal → L ≠ ⊥ → L ≤ N → L = N)) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] [FaithfulSMul G X] [IsPreprimitive G X] [Finite G]
      [Nontrivial X] (N : Subgroup G) [N.Normal], N ≠ ⊥ → (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) →
      Nat.card X = Nat.card N ∧
      ∃ p : ℕ, p.Prime ∧ (∀ n ∈ N, n ≠ 1 → orderOf n = p) ∧ ∃ k : ℕ, Nat.card X = p ^ k) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] [FaithfulSMul G X] [IsPreprimitive G X] [Finite G]
      [Nontrivial X] [Group.IsSolvable G], ∃ p k : ℕ, p.Prime ∧ Nat.card X = p ^ k) ∧
    (FaithfulSMul (Aff ℚ) ℚ ∧ IsPreprimitive (Aff ℚ) ℚ ∧ (Tr ℚ).Normal ∧ Tr ℚ ≠ ⊥ ∧
      (∀ a ∈ Tr ℚ, ∀ b ∈ Tr ℚ, a * b = b * a) ∧
      Nonempty (Tr ℚ ≃* Multiplicative ℚ) ∧
      (∀ t ∈ Tr ℚ, t ≠ 1 → ¬ IsOfFinOrder t) ∧
      (∀ p : ℕ, p.Prime → ∀ t ∈ Tr ℚ, t ^ p = 1 → t = 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G X _ _ _ _ N _ hN hc
    exact parts_ab G X N hN hc
  · intro G X _ _ _ _ _ _ N _ hN hc
    obtain ⟨x⟩ : Nonempty X := inferInstance
    exact ⟨(Nat.card_congr (Equiv.ofBijective _ ((parts_ab G X N hN hc).1.2.2 x))).symm,
      part_c G X N hN hc⟩
  · intro G X _ _ _ _ _ _ _
    exact part_d G X
  · have e : Multiplicative ℚ ≃* Tr ℚ := by
      let f : Multiplicative ℚ →* Tr ℚ :=
        { toFun := fun k => ⟨aff ℚ 1 k.toAdd one_ne_zero, k.toAdd, fun x => by
            rw [aff_apply, one_mul]⟩
          map_one' := by
            refine Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))
            change 1 * x + 0 = x
            ring
          map_mul' := fun a b => by
            refine Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))
            change 1 * x + (a.toAdd + b.toAdd) = 1 * (1 * x + b.toAdd) + a.toAdd
            ring }
      refine MulEquiv.ofBijective f ⟨fun a b h => ?_, ?_⟩
      · have := congrArg (fun t : Tr ℚ => ((t : Aff ℚ) : Perm ℚ) 0) h
        change 1 * 0 + a.toAdd = 1 * 0 + b.toAdd at this
        simp only [mul_zero, zero_add] at this
        exact this
      · rintro ⟨t, k, h⟩
        refine ⟨Multiplicative.ofAdd k, Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))⟩
        change 1 * x + k = _
        rw [h, one_mul]
    have htor : ∀ t ∈ Tr ℚ, t ≠ 1 → ¬ IsOfFinOrder t := by
      intro t ht h1 hfin
      obtain ⟨n, hn, htn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      have : (e.symm ⟨t, ht⟩) ^ n = 1 := by
        rw [← map_pow]
        have : (⟨t, ht⟩ : Tr ℚ) ^ n = 1 := Subtype.ext htn
        rw [this, map_one]
      have h0 := congrArg Multiplicative.toAdd this
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at h0
      have h2 : (e.symm ⟨t, ht⟩).toAdd = 0 :=
        (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hn.ne')
      have h3 : e.symm ⟨t, ht⟩ = 1 := h2
      have h4 := congrArg e h3
      rw [e.apply_symm_apply, map_one] at h4
      exact h1 (congrArg Subtype.val h4)
    have hfaith : FaithfulSMul (Aff ℚ) ℚ := ⟨fun h => Subtype.ext (Equiv.ext h)⟩
    refine ⟨hfaith, aff_primitive ℚ, inferInstance, ?_, tr_comm ℚ, ⟨e.symm⟩, htor, ?_⟩
    · intro h
      obtain ⟨t, ht, h01⟩ := tr_trans ℚ 0 1
      rw [h, Subgroup.mem_bot] at ht
      rw [ht, one_smul] at h01
      exact zero_ne_one h01
    · intro p hp t ht htp
      by_contra h
      exact htor t ht h (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.pos, htp⟩)

/-! ### Exercise 12 -/

/-- x.grp.linear.iwasawa.12.solution -/
theorem regularNormalOfTwoTransitive (G X : Type*) [Group G] [MulAction G X] [Finite G]
    [Nontrivial X]
    (h2 : ∀ a b c d : X, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d)
    (N : Subgroup G) [N.Normal] (ht : ∀ a b : X, ∃ n ∈ N, n • a = b)
    (hf : ∀ n ∈ N, ∀ a : X, n • a = a → n = 1) :
    (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧
    ∃ p k : ℕ, p.Prime ∧ (∀ n ∈ N, n ≠ 1 → orderOf n = p) ∧ Nat.card N = p ^ k ∧
      Nat.card X = p ^ k := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hbij := bij_of_regular N x ht hf
  have hcard : Nat.card N = Nat.card X := Nat.card_congr (Equiv.ofBijective _ hbij)
  have hconj : ∀ m ∈ N, ∀ n ∈ N, m ≠ 1 → n ≠ 1 → ∃ s ∈ stabilizer G x, s * m * s⁻¹ = n := by
    intro m hm n hn m1 n1
    have hx : ∀ n ∈ N, n ≠ 1 → x ≠ n • x := fun n hn h1 e => h1 (hf n hn x e.symm)
    obtain ⟨s, hs, hsm⟩ := h2 x (m • x) x (n • x) (hx m hm m1) (hx n hn n1)
    refine ⟨s, hs, ?_⟩
    have hmem : s * m * s⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem m hm s
    have := hbij.1 (a₁ := ⟨_, hmem⟩) (a₂ := ⟨n, hn⟩) (by
      change (s * m * s⁻¹) • x = n • x
      rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hs.symm, hsm])
    exact congrArg Subtype.val this
  have : Finite X := Finite.of_surjective _ hbij.2
  have hN1 : Nat.card N ≠ 1 := by
    rw [hcard]
    have := Finite.one_lt_card (α := X)
    omega
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hN1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := N) p hdvd
  have ha1 : (a : G) ≠ 1 := by
    rw [Ne, OneMemClass.coe_eq_one]
    rintro rfl
    rw [orderOf_one] at ha
    exact hp.one_lt.ne ha
  have hord : ∀ n ∈ N, n ≠ 1 → orderOf n = p := by
    intro n hn n1
    obtain ⟨s, _, e⟩ := hconj a a.2 n hn ha1 n1
    rw [← e, ← MulAut.conj_apply, MulEquiv.orderOf_eq, Subgroup.orderOf_coe, ha]
  have hpg : IsPGroup p N := fun b => ⟨1, by
    rw [pow_one]
    by_cases h : (b : G) = 1
    · rw [OneMemClass.coe_eq_one] at h; rw [h, one_pow]
    · apply Subtype.ext
      rw [SubmonoidClass.coe_pow, ← hord b b.2 h, pow_orderOf_eq_one, OneMemClass.coe_one]⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hpg
  have : Nontrivial N := by
    refine ⟨a, 1, fun e => ha1 (by rw [e, OneMemClass.coe_one])⟩
  have hZ := hpg.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center N)
  have hz1 : ((z : N) : G) ≠ 1 := by
    rw [Ne, OneMemClass.coe_eq_one, OneMemClass.coe_eq_one]; exact hz
  have hcen : ∀ n ∈ N, ∀ m ∈ N, n * m = m * n := by
    intro n hn m hm
    by_cases n1 : n = 1
    · rw [n1, one_mul, mul_one]
    obtain ⟨s, _, e⟩ := hconj _ (z : N).2 n hn hz1 n1
    have hm' : s⁻¹ * m * s ∈ N := (inferInstance : N.Normal).conj_mem' m hm s
    have hc := Subgroup.mem_center_iff.1 z.2 ⟨_, hm'⟩
    have hc' : (s⁻¹ * m * s) * ((z : N) : G) = ((z : N) : G) * (s⁻¹ * m * s) :=
      congrArg Subtype.val hc
    have := congrArg (fun g => s * g * s⁻¹) hc'
    rw [← e]
    simpa [mul_assoc] using this.symm
  exact ⟨hcen, p, k, hp, hord, hk, hcard ▸ hk⟩

end Arche.Lessons.Sol.L4.B25
