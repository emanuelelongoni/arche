import Arche.Lessons.Astra.ExtensionsSplitExtensions1.Shared
import Arche.Lessons.Astra.ExtensionsSplitExtensions1.Section
import Arche.Lessons.Astra.ExtensionsSplitExtensions1.Examples


namespace Arche.Lessons.Astra.ExtensionsSplitExtensions1.Retractions

open scoped Pointwise

variable {N G Q : Type*} [Group N] [Group G] [Group Q] (S : GroupExtension N G Q)

def Direct : Prop :=
  ∃ e : G ≃* N × Q, (∀ n, e (S.inl n) = (n, 1)) ∧ ∀ g, (e g).2 = S.rightHom g

def HasRetraction : Prop := ∃ r : G →* N, ∀ n, r (S.inl n) = n

def HasNormal : Prop := ∃ K : Subgroup G, S.inl.range.IsComplement' K ∧ K.Normal

def Conclusion : Prop :=
  (HasRetraction S ↔ Direct S) ∧ (Direct S ↔ HasNormal S) ∧ (HasNormal S ↔ HasRetraction S) ∧
  Set.BijOn (fun r : G →* N => r.ker) {r | ∀ n, r (S.inl n) = n}
    {K | S.inl.range.IsComplement' K ∧ K.Normal} ∧
  (HasNormal S → Nonempty S.Splitting)

theorem components (r : G →* N) (hr : ∀ n, r (S.inl n) = n) :
    ∃ e : G ≃* N × Q, (∀ n, e (S.inl n) = (n, 1)) ∧ ∀ g, e g = (r g, S.rightHom g) := by
  let f := r.prod S.rightHom
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_one f).2
    intro g hg
    have hg₁ : r g = 1 := congrArg Prod.fst hg
    have hg₂ : g ∈ S.rightHom.ker := show S.rightHom g = 1 from congrArg Prod.snd hg
    rw [← S.range_inl_eq_ker_rightHom] at hg₂
    obtain ⟨n, rfl⟩ := hg₂
    rw [hr] at hg₁
    rw [hg₁, map_one]
  have hs : Function.Surjective f := by
    rintro ⟨n,x⟩
    obtain ⟨g,hg⟩ := S.rightHom_surjective x
    refine ⟨S.inl (n * (r g)⁻¹) * g, Prod.ext ?_ ?_⟩
    · change r _ = n
      rw [map_mul, hr, inv_mul_cancel_right]
    · change S.rightHom _ = x
      rw [map_mul, S.rightHom_inl, one_mul, hg]
  refine ⟨MulEquiv.ofBijective f ⟨hi,hs⟩, fun n => ?_, fun _ => rfl⟩
  exact Prod.ext (hr n) (S.rightHom_inl n)

-- Pull the second factor back along the equivalence.
theorem pullback (e : G ≃* N × Q) (he : ∀ n, e (S.inl n) = (n, 1)) :
    let k := (MonoidHom.fst N Q).comp e.toMonoidHom
    S.inl.range.IsComplement' k.ker ∧ k.ker.Normal := by
  intro k
  refine ⟨Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_, inferInstance⟩
  · apply Subgroup.disjoint_def.mpr
    rintro _ ⟨n, rfl⟩ hn
    change (e (S.inl n)).1 = 1 at hn
    rw [he] at hn
    exact (congrArg S.inl (show n = 1 from hn)).trans (map_one _)
  · apply Set.eq_univ_of_forall
    intro g
    refine ⟨S.inl (e g).1, ⟨_,rfl⟩, e.symm (1, (e g).2), ?_, ?_⟩
    · change (e (e.symm _)).1 = 1
      rw [e.apply_symm_apply]
    · apply e.injective
      rw [map_mul, he, e.apply_symm_apply]
      simp

theorem standard (K : Subgroup G) (hc : S.inl.range.IsComplement' K) (hn : K.Normal) :
    Direct S := by
  let s := Section.split S hc
  have h : ∀ x n, s.conjAct x n = n := by
    intro x n
    have hx : s x ∈ K := by
      rw [← Section.range_split S hc]
      exact ⟨x, rfl⟩
    have hcomm : S.inl n * s x = s x * S.inl n :=
      Shared.commute S K hc hn n ⟨_,hx⟩
    apply S.inl_injective
    change S.inl (S.conjAct (s x) n) = _
    rw [S.inl_conjAct_comm, ← hcomm, mul_inv_cancel_right]
  let e : SemidirectProduct N Q s.conjAct ≃* N × Q :=
    { SemidirectProduct.equivProd with
      map_mul' := by
        intro a b
        exact Prod.ext (congrArg (a.left * ·) (h a.right b.left)) rfl }
  let f := s.semidirectProductMulEquiv
  refine ⟨f.symm.trans e, fun n => ?_, fun g => ?_⟩
  · have hin : f ⟨n,1⟩ = S.inl n := by
      change S.inl n * s 1 = S.inl n
      rw [map_one, mul_one]
    rw [← hin, MulEquiv.trans_apply, f.symm_apply_apply]
    rfl
  · obtain ⟨⟨n,x⟩,rfl⟩ := f.surjective g
    rw [MulEquiv.trans_apply, f.symm_apply_apply]
    change x = S.rightHom (S.inl n * s x)
    rw [map_mul, S.rightHom_inl, one_mul, s.rightHom_splitting]

theorem finish (h : ∀ r : G →* N, (∀ n, r (S.inl n) = n) → S.inl.range.IsComplement' r.ker) :
    Set.BijOn (fun r : G →* N => r.ker) {r | ∀ n, r (S.inl n) = n}
      {K | S.inl.range.IsComplement' K ∧ K.Normal} ∧
    (HasNormal S → Nonempty S.Splitting) := by
  refine ⟨⟨fun r hr => ⟨h r hr, inferInstance⟩,
    fun r hr t ht => Shared.ker_inj S r t hr ht, ?_⟩, ?_⟩
  · intro K hK
    exact Shared.project S K hK.1 hK.2
  · rintro ⟨K,hK,_⟩
    exact ⟨Section.split S hK⟩

theorem retract (h : HasNormal S) : HasRetraction S := by
  obtain ⟨K,hK,hn⟩ := h
  obtain ⟨r,hr,_⟩ := Shared.project S K hK hn
  exact ⟨r,hr⟩

open Examples

def Counterexample : Prop :=
  ∃ E : GroupExtension C3 (C3 ⋊[inversion] C2) C2,
    Nonempty E.Splitting ∧ ¬ Nonempty ((C3 ⋊[inversion] C2) ≃* C3 × C2)

theorem byKernel : Conclusion S ∧ Counterexample := by
  have ac : HasRetraction S → HasNormal S := by
    rintro ⟨r,hr⟩
    exact ⟨r.ker, Shared.ker_complement S r hr, inferInstance⟩
  have cb : HasNormal S → Direct S := by
    rintro ⟨K,hc,hn⟩
    exact standard S K hc hn
  have ba : Direct S → HasRetraction S := by
    rintro ⟨e,he,_⟩
    exact ⟨(MonoidHom.fst N Q).comp e.toMonoidHom, fun n => congrArg Prod.fst (he n)⟩
  have ca := retract S
  exact ⟨⟨⟨cb ∘ ac, ba⟩, ⟨ac ∘ ba, cb⟩, ⟨ca, ac⟩, finish S (Shared.ker_complement S)⟩, converse⟩

theorem byComponents : Conclusion S ∧ Counterexample := by
  have ab : HasRetraction S → Direct S := by
    rintro ⟨r,hr⟩
    obtain ⟨e,he,h⟩ := components S r hr
    exact ⟨e,he,fun g => congrArg Prod.snd (h g)⟩
  have bc : Direct S → HasNormal S := by
    rintro ⟨e,he,_⟩
    exact ⟨_,pullback S e he⟩
  have ca := retract S
  refine ⟨⟨⟨ab, ca ∘ bc⟩, ⟨bc, ab ∘ ca⟩, ⟨ca, bc ∘ ab⟩, finish S ?_⟩, converse⟩
  intro r hr
  obtain ⟨e,he,h⟩ := components S r hr
  have eq : (MonoidHom.fst N Q).comp e.toMonoidHom = r :=
    MonoidHom.ext fun g => congrArg Prod.fst (h g)
  have hc := (pullback S e he).1
  rw [eq] at hc
  exact hc

end Arche.Lessons.Astra.ExtensionsSplitExtensions1.Retractions
