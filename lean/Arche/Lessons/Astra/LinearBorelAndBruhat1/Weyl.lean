import Arche.Lessons.Astra.LinearBorelAndBruhat1.Shared

noncomputable section

namespace Arche.Lessons.Astra.LinearBorelAndBruhat1.Weyl
open Equiv Arche.Lessons.CertFour.LinEuclidean.Monomial
open Arche.Lessons.CertFour.PermSign.Shared Arche.Lessons.CertFour.PermSign.AdjacentLength
open Arche.Lessons.Catalogue.Sylow.SharedS08Flags
variable {n : ℕ} {F : Type*} [Field F]

abbrev torus (F : Type*) [Field F] (n : ℕ) := (T n F).subgroupOf (N n F)

instance normal : (torus F n).Normal where
  conj_mem _ hg x := conj_mem x.property hg

def liftP (F : Type*) [Field F] : Perm (Fin n) →* N n F :=
  P.codRestrict _ (fun w => W_le_N ⟨w,rfl⟩)

def imageP (F : Type*) [Field F] : Perm (Fin n) →* (N n F ⧸ torus F n) :=
  (QuotientGroup.mk' _).comp (liftP F)

lemma bij : Function.Bijective (imageP (n := n) F) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro w h
    have ht : P w ∈ T n F := (QuotientGroup.eq_one_iff (liftP F w)).mp h
    have hi : P w ∈ T n F ⊓ W n F := ⟨ht, ⟨w,rfl⟩⟩
    rw [T_inf_W, Subgroup.mem_bot] at hi
    exact P_injective (hi.trans (map_one P).symm)
  · intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨t,w,h⟩ := (mem_N _).mp g.property
    let d : N n F := ⟨D t, T_le_N ⟨t,rfl⟩⟩
    have hd : (QuotientGroup.mk' (torus F n)) d = 1 :=
      (QuotientGroup.eq_one_iff d).mpr (show D t ∈ T n F from ⟨t,rfl⟩)
    have he : g = d * liftP F w := Subtype.ext h
    refine ⟨w, ?_⟩
    change imageP F w = (QuotientGroup.mk' (torus F n)) g
    rw [he, map_mul, hd, one_mul]
    rfl

def Weyl (F : Type*) [Field F] (n : ℕ) : Prop :=
  B F n ⊓ N n F = T n F ∧ (torus F n).Normal ∧
  (∃ e : (N n F ⧸ torus F n) ≃* Perm (Fin n), ∀ w, e (imageP F w) = w) ∧
  Subgroup.closure (imageP F '' {s : Perm (Fin n) | Adjacent s}) = ⊤ ∧
  (∀ s : Perm (Fin n), Adjacent s → orderOf (imageP F s) = 2)

theorem weyl (F : Type*) [Field F] (n : ℕ) : Weyl F n := by
  let e := MulEquiv.ofBijective (imageP (n := n) F) bij
  refine ⟨?_, normal, ⟨e.symm, e.symm_apply_apply⟩, ?_, ?_⟩
  · ext g
    rw [Subgroup.mem_inf, mem_B, and_comm]
    exact upper g
  · apply eq_top_iff.mpr
    intro x _
    obtain ⟨w,rfl⟩ := e.surjective x
    obtain ⟨l,h,rfl,_⟩ := exists_word w
    change imageP F l.prod ∈ _
    rw [map_list_prod]
    apply Subgroup.list_prod_mem
    intro y hy
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
    exact Subgroup.subset_closure ⟨s,h s hs,rfl⟩
  · intro s hs
    rw [orderOf_injective _ bij.1, hs.isSwap.orderOf]

end Arche.Lessons.Astra.LinearBorelAndBruhat1.Weyl
