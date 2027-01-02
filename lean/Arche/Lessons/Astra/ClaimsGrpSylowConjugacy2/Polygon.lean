import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Classes
import Arche.Lessons.Catalogue.Sylow.DihedralGroups

namespace Arche.Lessons.Astra.ClaimsGrpSylowConjugacy2.Polygon

open DihedralGroup
open scoped Matrix
open Arche.Lessons.Astra.ZooDihedralGroups1.Geometry
open Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Classes
open Arche.Lessons.GroupProofs.ProductsSemidirect2.Polygon hiding r
open Arche.Lessons.Next.N11Portraits.PolygonGroup
open Arche.Lessons.Catalogue.Sylow.DihedralGroups

noncomputable section

variable {n : ℕ} [NeZero n]

theorem mirrors (hn : 3 ≤ n) :
    Function.Injective (plane n) ∧ (plane n).range = D n ∧
    Nat.card (D n) = 2*n ∧ (Set.range (plane n ∘ sr)).ncard = n ∧
    (∀ k : ZMod n, AngleFacts n k.val ∧
      ∀ z, xy (plane n (sr k) z) = mirrorMat (theta n k.val) *ᵥ xy z) ∧
    (Odd n → ∀ i j : ZMod n, ∃ t, r t * sr i * (r t)⁻¹ = sr j) ∧
    (Even n →
      (∀ i j : ZMod n, IsConj (sr i) (sr j) ↔ j.val % 2 = i.val % 2) ∧
      (∀ e : ℕ, e ≤ 1 → {g : DihedralGroup n | ∃ j, g = sr j ∧ j.val % 2 = e}.ncard = n/2) ∧
      ∀ k : ZMod n,
        (Even k.val → (fixedVerts k).ncard = 2 ∧ swaps k = ∅) ∧
        (Odd k.val → fixedVerts k = ∅ ∧ (swaps k).ncard = 2)) := by
  refine ⟨plane_injective,plane_range hn,?_,?_,?_,?_,?_⟩
  · rw [← plane_range hn, ← Nat.card_congr (MonoidHom.ofInjective (plane_injective (n := n))).toEquiv,
      DihedralGroup.nat_card]
  · rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofInjective (plane n ∘ sr)
      (plane_injective.comp (fun _ _ => sr.inj))),Nat.card_zmod]
  · intro k
    refine ⟨facts _,fun z => ?_⟩
    simpa [σ,ρ] using (matrices (n := n) k.val z).2
  · intro ho i j
    obtain ⟨t,rfl⟩ := (covers i j).mpr (fun he => (Nat.not_even_iff_odd.mpr ho he).elim)
    exact ⟨t,by simp only [r_mul_sr,inv_r,sr_mul_r,sr.injEq];ring⟩
  · intro he
    refine ⟨?_, half_count he, ?_⟩
    · intro i j
      change sr j ∈ conjugatesOf (sr i) ↔ _
      rw [direct_orbit]
      simp [orbit,he]
    · intro k
      obtain ⟨a,b⟩ := even_axes hn he k
      constructor
      · intro h
        obtain ⟨x,hx,f,s⟩ := a h
        exact ⟨Set.ncard_eq_two.mpr ⟨_,_,hx,f⟩,s⟩
      · intro h
        obtain ⟨x,hx,s,f⟩ := b h
        exact ⟨f,Set.ncard_eq_two.mpr ⟨_,_,hx,s⟩⟩

abbrev G := DihedralGroup 6
abbrev P := Sylow 2 G
private abbrev cast3 := ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)

private theorem model (S : P) : ∃ c : ZMod 3, S.toSubgroup = X (by decide : 3 ∣ 6) c := by
  obtain ⟨⟨i,h⟩,he⟩ := eq_X_of_reflection (a := 1) (k := 3) rfl (by decide) (by decide) S
  exact ⟨_,he i h⟩

private theorem shape (S : P) :
    ∃ i : ZMod 6, Even i.val ∧ Odd (i+3).val ∧
      (S : Set G) = {1,r 3,sr i,sr (i+3)} := by
  obtain ⟨c,hc⟩ := model S
  have aux : ∀ d : ZMod 3, ∃ i : ZMod 6, i.val % 2 = 0 ∧ (i+3).val % 2 = 1 ∧
      ∀ j : ZMod 6, cast3 j = d ↔ j = i ∨ j = i+3 := by decide
  obtain ⟨i,he,ho,hm⟩ := aux c
  refine ⟨i,Nat.even_iff.mpr he,Nat.odd_iff.mpr ho,?_⟩
  ext g
  change g ∈ S.toSubgroup ↔ _
  rw [hc]
  cases g with
  | r j =>
    rw [r_mem]
    simpa [one_def,-r_zero] using (show ∀ j : ZMod 6, cast3 j = 0 ↔ j = 0 ∨ j = 3 by decide) j
  | sr j =>
    rw [sr_mem]
    simpa [one_def,-r_zero] using hm j

private theorem perpendicular (i : ZMod 6) :
    u (theta 6 i.val / 2) ⬝ᵥ u (theta 6 (i+3).val / 2) = 0 := by
  have hx : ∀ j : ZMod 6, (j+3).val = j.val + 3 ∨ j.val = (j+3).val + 3 := by decide
  have aux (a b : ℕ) (h : a = b + 3) :
      u (theta 6 a / 2) ⬝ᵥ u (theta 6 b / 2) = 0 := by
    have he : theta 6 a / 2 - theta 6 b / 2 = Real.pi / 2 := by
      rw [h]
      simp only [theta]
      push_cast
      ring
    have eq := congrArg Real.cos he
    rw [Real.cos_sub,Real.cos_pi_div_two] at eq
    simp [u,dotProduct,Fin.sum_univ_two]
    linarith
  rcases hx i with h|h
  · rw [dotProduct_comm]
    exact aux _ _ h
  · exact aux _ _ h

theorem crosses :
    Nat.card P = 3 ∧
    (∀ S : P, ∃ i : ZMod 6,
      (S : Set G) = {1,r 3,sr i,sr (i+3)} ∧ sr i * sr (i+3) = r 3 ∧
      (fixedVerts i).ncard = 2 ∧ fixedVerts (i+3) = ∅ ∧ (swaps (i+3)).ncard = 2 ∧
      (∀ x ∈ swaps (i+3), onAxis (i+3) ((1/2 : ℝ) • (xy (v x) + xy (v (x+1))))) ∧
      u (theta 6 i.val / 2) ⬝ᵥ u (theta 6 (i+3).val / 2) = 0) ∧
    (∀ S : P, ρ 6 • S ≠ S) ∧
    (∀ S T : P, ∃ j : ℕ, j < 3 ∧ ρ 6 ^ j • S = T) := by
  refine ⟨(dihedral_sylow_two_enumeration (n := 6) (a := 1) (k := 3) rfl
    (by decide)).2.2.1,?_,?_,?_⟩
  · intro S
    obtain ⟨i,he,ho,h⟩ := shape S
    obtain ⟨x,hx,hf,_⟩ := (even_axes (by decide) (by decide) i).1 he
    obtain ⟨y,hy,hs,hz⟩ := (even_axes (by decide) (by decide) (i+3)).2 ho
    exact ⟨i,h,by rw [sr_mul_sr,add_sub_cancel_left],Set.ncard_eq_two.mpr ⟨_,_,hx,hf⟩,
      hz,Set.ncard_eq_two.mpr ⟨_,_,hy,hs⟩,fun j => (axis_points _ j).2,perpendicular i⟩
  · intro S h
    obtain ⟨c,hc⟩ := model S
    have H : S.toSubgroup.map (MulAut.conj (r 1)).toMonoidHom = S.toSubgroup :=
      congrArg Sylow.toSubgroup h
    rw [hc,conj_r] at H
    obtain ⟨i,hi⟩ := ZMod.castHom_surjective (by decide : 3 ∣ 6) c
    have hm : sr i ∈ X (by decide : 3 ∣ 6) c := sr_mem.mpr hi
    rw [← H,sr_mem,hi,map_one] at hm
    exact (show ∀ a : ZMod 3, a ≠ a - 2 * 1 by decide) c hm
  · intro S T
    obtain ⟨c,hc⟩ := model S
    obtain ⟨d,hd⟩ := model T
    have aux : ∀ a b : ZMod 3, ∃ j : Fin 3, a - 2 * cast3 j.val = b := by decide
    obtain ⟨j,hj⟩ := aux c d
    refine ⟨j.val,j.isLt,Sylow.ext ?_⟩
    rw [ρ,r_one_pow]
    change S.toSubgroup.map (MulAut.conj (r (j.val : ZMod 6))).toMonoidHom = T.toSubgroup
    rw [hc,hd,conj_r,hj]

abbrev Cosets (S : P) := G ⧸ S.toSubgroup

theorem hexagon_cosets (S T : P) (hne : S ≠ T) :
    let a : Cosets S := (1 : G)
    Nat.card (Cosets S) = 3 ∧
    ∃ b c : Cosets S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Set.univ = ({a,b,c} : Set (Cosets S)) ∧
      (∀ x : Cosets S, (∀ t ∈ T, t • x = x) ↔ x = c) ∧
      (∃ t ∈ T, t • a = b ∧ t • b = a) ∧
      (∀ t ∈ T, (t • a = a ∧ t • b = b) ∨ (t • a = b ∧ t • b = a)) := by
  intro a
  have card : Nat.card (Cosets S) = 3 := by
    obtain ⟨d,h⟩ := model S
    change S.toSubgroup.index = 3
    rw [h,Subgroup.index_eq_card_div,card_X (by decide : 3 ∣ 6) (q := 2) rfl d,G,DihedralGroup.nat_card]
  have notle : ¬ T.toSubgroup ≤ S.toSubgroup :=
    fun le => hne (Sylow.ext (T.maximal_isPGroup.eq_of_ge S.isPGroup le))
  obtain ⟨t,ht,hts⟩ := Set.not_subset.mp notle
  let b := t • a
  have ab : a ≠ b := by
    change (↑(1 : G) : Cosets S) ≠ ↑(t * 1)
    simp only [ne_eq,QuotientGroup.eq,inv_one,one_mul,mul_one]
    exact hts
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G S T
  let c : Cosets S := ↑g
  have fixed (u : G) (hu : u ∈ T) : u • c = c := by
    rw [← hg] at hu
    change u ∈ S.toSubgroup.map (MulAut.conj g).toMonoidHom at hu
    rw [mem_map_conj] at hu
    change (↑(u * g) : Cosets S) = ↑g
    symm
    rw [QuotientGroup.eq,← mul_assoc]
    exact hu
  have ac : a ≠ c := fun h => ab (by change a = t • a; rw [h,fixed t ht])
  have bc : b ≠ c := fun h => ac (MulAction.injective t (h.trans (fixed t ht).symm))
  have all : Set.univ = ({a,b,c} : Set (Cosets S)) := by
    symm
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ,card,Set.ncard_eq_three.mpr ⟨_,_,_,ab,ac,bc,rfl⟩]
  have acts (u : G) (hu : u ∈ T) :
      (u • a = a ∧ u • b = b) ∨ (u • a = b ∧ u • b = a) := by
    have two (x : Cosets S) (hx : x ≠ c) : u • x = a ∨ u • x = b := by
      have mem := Set.mem_univ (u • x)
      rw [all] at mem
      rcases mem with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hx (MulAction.injective u ((show u • x = c from h).trans
          (fixed u hu).symm))).elim
    have dif := (MulAction.injective u).ne ab
    rcases two a ac with h|h <;> rcases two b bc with k|k
    · exact (dif (h.trans k.symm)).elim
    · exact Or.inl ⟨h,k⟩
    · exact Or.inr ⟨h,k⟩
    · exact (dif (h.trans k.symm)).elim
  have ba : t • b = a := ((acts t ht).resolve_left (fun h => ab h.1.symm)).2
  refine ⟨card,b,c,ab,ac,bc,all,?_,⟨t,ht,rfl,ba⟩,acts⟩
  intro x
  refine ⟨fun h => ?_,by rintro rfl; exact fixed⟩
  have mem := Set.mem_univ x
  rw [all] at mem
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
  rcases mem with rfl|rfl|h'
  · exact (ab (h t ht).symm).elim
  · exact (ab (ba.symm.trans (h t ht))).elim
  · exact h'

end
end Arche.Lessons.Astra.ClaimsGrpSylowConjugacy2.Polygon
