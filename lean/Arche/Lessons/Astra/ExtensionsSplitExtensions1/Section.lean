import Arche.Lessons.Astra.ExtensionsSplitExtensions1.Examples
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.Complement

noncomputable section
namespace Arche.Lessons.Astra.ExtensionsSplitExtensions1.Section

variable {N G Q : Type*} [Group N] [Group G] [Group Q]
  (S : GroupExtension N G Q) {K : Subgroup G}

/-- A section gives a complement by factoring g as (g s(πg)⁻¹) s(πg). -/
theorem image (s : S.Splitting) : S.inl.range.IsComplement' s.toMonoidHom.range := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [S.range_inl_eq_ker_rightHom]
    refine Subgroup.disjoint_def.mpr ?_
    rintro _ hg ⟨x,rfl⟩
    have he : x = 1 := (s.rightHom_splitting x).symm.trans (MonoidHom.mem_ker.mp hg)
    rw [he,map_one]
  · refine Set.eq_univ_iff_forall.mpr fun g => ⟨g * (s (S.rightHom g))⁻¹, ?_,
      s (S.rightHom g), ⟨S.rightHom g,rfl⟩, inv_mul_cancel_right _ _⟩
    rw [S.range_inl_eq_ker_rightHom]
    change S.rightHom _ = 1
    rw [map_mul,map_inv,s.rightHom_splitting,mul_inv_cancel]

/-- Restricting the projection to any complement gives an isomorphism. -/
def restrict (h : S.inl.range.IsComplement' K) : K ≃* Q :=
  MulEquiv.ofBijective (S.rightHom.comp K.subtype) (by
    constructor
    · rw [injective_iff_map_eq_one]
      intro k hk
      apply Subtype.ext
      apply Subgroup.disjoint_def.mp h.disjoint _ k.property
      rw [S.range_inl_eq_ker_rightHom]
      exact hk
    · intro x
      obtain ⟨g,rfl⟩ := S.rightHom_surjective x
      obtain ⟨⟨n,k⟩,he⟩ := h.2 g
      change n.val * k.val = g at he
      obtain ⟨a,ha⟩ := n.property
      have hn : S.rightHom n.val = 1 := by rw [← ha,S.rightHom_inl]
      exact ⟨k,by rw [← he,map_mul,hn,one_mul]; rfl⟩)

def split (h : S.inl.range.IsComplement' K) : S.Splitting :=
  ⟨K.subtype.comp (restrict S h).symm.toMonoidHom,fun x => (restrict S h).apply_symm_apply x⟩

theorem range_split (h : S.inl.range.IsComplement' K) :
    (split S h).toMonoidHom.range = K := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact ((restrict S h).symm x).property
  · intro hg
    refine ⟨restrict S h ⟨g,hg⟩,?_⟩
    exact congrArg Subtype.val ((restrict S h).symm_apply_apply ⟨g,hg⟩)

def correspondence : S.Splitting ≃ {K : Subgroup G // S.inl.range.IsComplement' K} where
  toFun s := ⟨s.toMonoidHom.range,image S s⟩
  invFun k := split S k.2
  left_inv s := by
    apply DFunLike.ext
    intro x
    let k : s.toMonoidHom.range := ⟨s x,x,rfl⟩
    have hk : restrict S (image S s) k = x := s.rightHom_splitting x
    exact congrArg Subtype.val ((restrict S (image S s)).symm_apply_eq.mpr hk.symm)
  right_inv k := Subtype.ext (range_split S k.2)

def fromStandard {φ : Q →* MulAut N} (e : S.Equiv (SemidirectProduct.toGroupExtension φ)) :
    S.Splitting :=
  ⟨e.symm.toMulEquiv.toMonoidHom.comp SemidirectProduct.inr,
    fun x => e.symm.rightHom_map (SemidirectProduct.inr x)⟩

/-- All lifts induce the same action if the kernel is abelian. -/
theorem lifts (h : ∀ a b : N, a * b = b * a) (s : S.Splitting) (g : G) :
    S.conjAct g = s.conjAct (S.rightHom g) := by
  have hh : (s (S.rightHom g))⁻¹ * g ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom,MonoidHom.mem_ker,map_mul,map_inv,
      s.rightHom_splitting,inv_mul_cancel]
  obtain ⟨m,hm⟩ := hh
  have he : g = s (S.rightHom g) * S.inl m := (eq_inv_mul_iff_mul_eq.mp hm).symm
  apply DFunLike.ext
  intro n
  apply S.inl_injective
  change S.inl (S.conjAct g n) = S.inl (S.conjAct (s (S.rightHom g)) n)
  rw [S.inl_conjAct_comm,S.inl_conjAct_comm]
  have hc : S.inl m * S.inl n = S.inl n * S.inl m := by rw [← map_mul,h, map_mul]
  conv_lhs => rw [he, mul_inv_rev, mul_assoc _ (S.inl m),hc]
  group

theorem independence (h : ∀ a b : N, a * b = b * a) (s t : S.Splitting) :
    s.conjAct = t.conjAct := by
  apply MonoidHom.ext
  intro x
  have he := lifts S h t (s x)
  rw [s.rightHom_splitting] at he
  exact he

theorem certificate :
    (Nonempty S.Splitting ↔ ∃ K : Subgroup G, S.inl.range.IsComplement' K) ∧
    ((∃ K : Subgroup G, S.inl.range.IsComplement' K) ↔
      ∃ φ : Q →* MulAut N, Nonempty (S.Equiv (SemidirectProduct.toGroupExtension φ))) ∧
    (∃ e : S.Splitting ≃ {K : Subgroup G // S.inl.range.IsComplement' K},
      (∀ s, (e s).val = s.toMonoidHom.range) ∧
      ∀ k x, e.symm k x = ((restrict S k.property).symm x).val) ∧
    (∀ K : Subgroup G, ∀ h : S.inl.range.IsComplement' K,
      (∀ k : K, restrict S h k = S.rightHom k) ∧ (split S h).toMonoidHom.range = K ∧
      (∀ x n, S.inl ((split S h).conjAct x n) = split S h x * S.inl n * (split S h x)⁻¹) ∧
      ∃ θ : (SemidirectProduct.toGroupExtension (split S h).conjAct).Equiv S,
        ∀ n x, θ ⟨n,x⟩ = S.inl n * split S h x) ∧
    ((∀ a b : N, a * b = b * a) →
      (∀ (s : S.Splitting) (g : G), S.conjAct g = s.conjAct (S.rightHom g)) ∧
      ∀ s t : S.Splitting, s.conjAct = t.conjAct) ∧
    ∃ T : GroupExtension Examples.S3 (Examples.S3 × Examples.C2) Examples.C2,
      ∃ s t : T.Splitting, s.toMonoidHom.range ≠ t.toMonoidHom.range ∧
        s.conjAct = 1 ∧ s.conjAct ≠ t.conjAct := by
  refine ⟨⟨fun ⟨s⟩ => ⟨_,image S s⟩,fun ⟨_,h⟩ => ⟨split S h⟩⟩,
    ⟨fun ⟨_,h⟩ => ⟨_,⟨(split S h).semidirectProductToGroupExtensionEquiv.symm⟩⟩,
      fun ⟨_,⟨e⟩⟩ => ⟨_,image S (fromStandard S e)⟩⟩,
    ⟨correspondence S, fun _ => rfl, fun _ _ => rfl⟩,fun K h =>
      ⟨fun _ => rfl,range_split S h,fun _ _ => S.inl_conjAct_comm,
       (split S h).semidirectProductToGroupExtensionEquiv,fun _ _ => rfl⟩,
    (fun h => ⟨lifts S h,independence S h⟩),?_⟩
  obtain ⟨T,s,t,hs,hne⟩ := Examples.dependence
  refine ⟨T,s,t,?_,hs,hne⟩
  intro he
  exact hne (congrArg GroupExtension.Splitting.conjAct ((correspondence T).injective (Subtype.ext he)))

end Arche.Lessons.Astra.ExtensionsSplitExtensions1.Section
