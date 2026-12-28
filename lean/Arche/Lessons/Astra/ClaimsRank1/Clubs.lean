import Mathlib

namespace Arche.Lessons.Astra.ClaimsRank1.Clubs
open Finset Matrix Module
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

variable {I : Type} [Fintype I]

def rows (K : Type) [Field K] (A : I → Finset V) : Matrix I V K :=
  Matrix.of fun i v => if v ∈ A i then 1 else 0

lemma overlap (K : Type) [Field K] (A : I → Finset V) (i j : I) :
    (rows K A * (rows K A)ᵀ) i j = ((A i ∩ A j).card : K) := by
  have e : ((A i ∩ A j).card : K) = ∑ v ∈ A i ∩ A j, (1 : K) := by simp
  rw [e,Matrix.mul_apply,← Finset.sum_filter_of_ne (p := fun v => v ∈ A i ∩ A j)]
  · have eq : univ.filter (fun v => v ∈ A i ∩ A j) = A i ∩ A j := by ext; simp
    rw [eq]
    exact sum_congr rfl fun v h => by simp [rows,(mem_inter.mp h).1,(mem_inter.mp h).2]
  · intro v _ h
    by_cases h₁ : v ∈ A i <;> by_cases h₂ : v ∈ A j <;> simp_all [rows]

theorem oddClubs (S : Finset (Finset V)) (ho : ∀ s ∈ S, Odd s.card)
    (he : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Even (s ∩ t).card) :
    S.card ≤ Fintype.card V := by
  classical
  let M := rows (ZMod 2) (fun i : S => i.val)
  have gram : M * Mᵀ = 1 := by
    ext i j
    rw [Matrix.one_apply]
    unfold M
    rw [overlap]
    by_cases eq : i = j
    · subst j; simpa using (ho i i.property).natCast_zmod_two
    rw [ite_eq_right eq]
    exact (he _ i.property _ j.property (mt Subtype.ext eq)).natCast_zmod_two
  have bound := (rank_mul_le_left M Mᵀ).trans M.rank_le_card_width
  simpa [gram] using bound

lemma shared (A : I → Finset V) (hn : 1 ≤ Fintype.card V) (k : ℕ) (hk : 1 ≤ k)
    (inj : Function.Injective A) (h : ∀ i j, i ≠ j → (A i ∩ A j).card = k) :
    Fintype.card I ≤ Fintype.card V := by
  classical
  by_cases sm : Fintype.card I ≤ 1
  · exact sm.trans hn
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have lower (i) : k ≤ (A i).card := by
    obtain ⟨j,hj⟩ := exists_ne i
    rw [← h i j hj.symm]
    exact card_le_card inter_subset_left
  by_cases small : ∃ i, (A i).card = k
  · obtain ⟨i,hi⟩ := small
    have common (j) : A i ⊆ A j := by
      by_cases e : i = j
      · rw [e]
      exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by rw [hi,h i j e]))
    have pick (j) : ∃ v ∈ A j, i = j ∨ v ∉ A i := by
      by_cases e : i = j
      · obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (lower j))
        exact ⟨v,hv,Or.inl e⟩
      have ns : ¬ A j ⊆ A i := fun hs => e (inj (Subset.antisymm (common j) hs))
      obtain ⟨v,hv,hnv⟩ := not_subset.mp ns
      exact ⟨v,hv,Or.inr hnv⟩
    choose f hf ef using pick
    apply Fintype.card_le_of_injective f
    intro x y he
    by_contra ne
    have eq : A i = A x ∩ A y :=
      eq_of_subset_of_card_le (subset_inter (common x) (common y)) (by rw [h x y ne,hi])
    have hx : f x ∈ A i := by rw [eq]; exact mem_inter.mpr ⟨hf x,he.symm ▸ hf y⟩
    have hy : f y ∈ A i := he ▸ hx
    exact ne (((ef x).resolve_right (not_not.mpr hx)).symm.trans
      ((ef y).resolve_right (not_not.mpr hy)))
  let M := rows ℝ A
  let d (i) : ℝ := ((A i).card : ℝ) - k
  have pos (i) : 0 < d i := sub_pos.mpr (by exact_mod_cast
    (show k < (A i).card from (lower i).lt_of_ne (fun e => small ⟨i,e.symm⟩)))
  have entry (i j) : (M*Mᵀ) i j = k + if i = j then d i else 0 := by
    unfold M
    rw [overlap]
    by_cases e : i = j
    · subst j; simp [d]
    simp [e,h i j e]
  have independent : Function.Injective (M*Mᵀ).mulVec := by
    intro x y he
    let z := x-y
    have hz : (M*Mᵀ) *ᵥ z = 0 := by unfold z; rw [mulVec_sub,he,sub_self]
    have row (i) : (k : ℝ) * (∑ j, z j) + d i * z i = 0 := by
      simpa [mulVec,dotProduct,entry,add_mul,sum_add_distrib,ite_mul,mul_sum] using congrFun hz i
    have sum : (∑ i, d i * z i ^ 2) = - (k : ℝ) * (∑ j, z j)^2 := by
      calc
        _ = ∑ i, (-(k : ℝ) * (∑ j, z j)) * z i := by
          apply sum_congr rfl
          intro i _
          linear_combination z i * row i
        _ = _ := by rw [← Finset.mul_sum]; ring
    have hn' (i) (_ : i ∈ (univ : Finset I)) := mul_nonneg (pos i).le (sq_nonneg (z i))
    have zero := (sum_eq_zero_iff_of_nonneg hn').mp (le_antisymm
      (sum.trans_le (mul_nonpos_of_nonpos_of_nonneg (by simp) (sq_nonneg _))) (sum_nonneg hn'))
    funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (zero i (mem_univ i))).resolve_left (pos i).ne'))
  have bound := (rank_mul_le_left M Mᵀ).trans M.rank_le_card_width
  rwa [rank_of_isUnit _ (mulVec_injective_iff_isUnit.mp independent)] at bound

theorem sameOverlap (S : Finset (Finset V)) (hn : 1 ≤ Fintype.card V)
    (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (s ∩ t).card = k) :
    S.card ≤ Fintype.card V := by
  simpa using shared (fun i : S => i.val) hn k hk Subtype.val_injective
    (fun i j ne => h _ i.property _ j.property (mt Subtype.ext ne))

theorem evenClubs (hv : Fintype.card V = 32) :
    (∀ S : Finset (Finset V), (∀ s ∈ S, ∀ t ∈ S, Even (s ∩ t).card) → S.card ≤ 2^16) ∧
    ∃ S : Finset (Finset V), S.card = 2^16 ∧ ∀ s ∈ S, ∀ t ∈ S, Even (s ∩ t).card := by
  constructor
  · intro S h
    classical
    let M := rows (ZMod 2) (fun i : S => i.val)
    have gram : M * Mᵀ = 0 := by
      ext i j
      unfold M
      rw [overlap]
      exact (h _ i.property _ j.property).natCast_zmod_two
    let W := LinearMap.range Mᵀ.mulVecLin
    have le : W ≤ LinearMap.ker M.mulVecLin := by
      rintro _ ⟨x,rfl⟩
      change M *ᵥ (Mᵀ *ᵥ x) = 0
      rw [mulVec_mulVec,gram,zero_mulVec]
    have dim : finrank (ZMod 2) W ≤ 16 := by
      have rank := M.mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_pi,hv,Matrix.finrank_range_mulVecLin] at rank
      have b := Submodule.finrank_mono le
      unfold W at b ⊢
      rw [Matrix.finrank_range_mulVecLin,rank_transpose] at b ⊢
      omega
    let g : S → W := fun i => ⟨Mᵀ *ᵥ Pi.single i 1,Pi.single i 1,rfl⟩
    have ig : Function.Injective g := by
      intro i j eq
      apply Subtype.ext
      ext x
      have h' := congrFun (congrArg (fun w : W => w.val) eq) x
      by_cases a : x ∈ i.val <;> by_cases b : x ∈ j.val <;>
        simp [g,M,rows,Matrix.mulVec_single_one,a,b] at h' ⊢
    have b := Fintype.card_le_of_injective g ig
    rw [Fintype.card_coe,Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥W),ZMod.card] at b
    exact b.trans (Nat.pow_le_pow_right (by decide) dim)
  let e := (Fintype.equivOfCardEq (α := Fin 16 × Bool) (β := V) (by simp [hv])).toEmbedding
  let f (s : Finset (Fin 16)) := (s ×ˢ (univ : Finset Bool)).map e
  have inj : Function.Injective f := by
    intro s t h
    ext i
    simpa [f] using (show e (i,true) ∈ f s ↔ e (i,true) ∈ f t by rw [h])
  refine ⟨univ.image f,by rw [card_image_of_injective _ inj]; simp,?_⟩
  intro s hs t ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp hs
  obtain ⟨b,_,rfl⟩ := mem_image.mp ht
  have eq : f a ∩ f b = f (a ∩ b) := by
    unfold f
    rw [← map_inter]
    congr 1
    ext x; simp
  rw [eq]
  simp [f]

open scoped Classical
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The affine lines spanned by distinct pairs, counting each line once. -/
def joins (S : Finset Plane) : Finset (AffineSubspace ℝ Plane) :=
  S.offDiag.image fun p => line[ℝ,p.1,p.2]

theorem pointsLines (S : Finset Plane) (h : ¬ Collinear ℝ (S : Set Plane)) :
    S.card ≤ (joins S).card := by
  let L := joins S
  let D := fun l : L => (univ : Finset S).filter fun p => p.val ∈ l.val
  have data (l : L) : ∃ a b : S, a ≠ b ∧ l.val = line[ℝ,a.val,b.val] := by
    obtain ⟨⟨a,b⟩,hp,e⟩ := mem_image.mp l.property
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hp
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,fun eq => ne (congrArg Subtype.val eq),e.symm⟩
  have proper (l : L) : ∃ p, p ∉ D l := by
    obtain ⟨a,b,_,e⟩ := data l
    by_contra! all
    apply h
    rw [collinear_iff_of_mem (k := ℝ) (show a.val ∈ (S : Set Plane) from a.property)]
    refine ⟨b.val -ᵥ a.val,fun p hp => ?_⟩
    have he : p ∈ l.val := (mem_filter.mp (all ⟨p,hp⟩)).2
    rw [e,← vsub_vadd p a.val,vadd_left_mem_affineSpan_pair] at he
    obtain ⟨r,hr⟩ := he
    exact ⟨r,by rw [hr,vsub_vadd]⟩
  have join (a b : S) (ne : a ≠ b) : ∃! l, a ∈ D l ∧ b ∈ D l := by
    have d := mt Subtype.ext ne
    let l : L := ⟨line[ℝ,a.val,b.val],mem_image.mpr
      ⟨(a.val,b.val),mem_offDiag.mpr ⟨a.property,b.property,d⟩,rfl⟩⟩
    refine ⟨l,⟨mem_filter.mpr ⟨mem_univ _,left_mem_affineSpan_pair _ _ _⟩,
      mem_filter.mpr ⟨mem_univ _,right_mem_affineSpan_pair _ _ _⟩⟩,?_⟩
    rintro k ⟨hk,hk'⟩
    have a' : a.val ∈ k.val := (mem_filter.mp hk).2
    have b' : b.val ∈ k.val := (mem_filter.mp hk').2
    obtain ⟨p,q,_,e⟩ := data k
    rw [e] at a' b'
    exact Subtype.ext (e.trans (affineSpan_pair_eq_of_mem_of_mem_of_ne a' b' d).symm)
  have hn : 2 ≤ Fintype.card S := by
    rw [Fintype.card_coe]
    by_contra! small
    have sub := card_le_one.mp (show S.card ≤ 1 by omega)
    by_cases hs : S.Nonempty
    · obtain ⟨p,hp⟩ := hs
      exact h ((collinear_singleton ℝ p).subset (fun x hx => sub _ hx _ hp))
    rw [not_nonempty_iff_eq_empty.mp hs] at h
    exact h (by simpa using (collinear_empty ℝ (P := Plane)))
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨a,b,ne⟩ := exists_pair_ne S
  obtain ⟨l,_,_⟩ := join a b ne
  let A (p : S) := (univ : Finset L).filter fun r => p ∈ D r
  have common (p q : S) (ne : p ≠ q) : (A p ∩ A q).card = 1 := by
    obtain ⟨r,hr,uniq⟩ := join p q ne
    apply card_eq_one.mpr
    refine ⟨r,?_⟩
    ext t
    simp only [A,mem_inter,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨uniq t,fun he => he.symm ▸ hr⟩
  have inj : Function.Injective A := by
    intro p q eq
    by_contra ne
    obtain ⟨r,hr,uniq⟩ := join p q ne
    obtain ⟨z,hz⟩ := proper r
    obtain ⟨t,ht,_⟩ := join p z (fun e => hz (e ▸ hr.1))
    have h : t ∈ A q := eq ▸ (show t ∈ A p from mem_filter.mpr ⟨mem_univ _,ht.1⟩)
    exact hz ((uniq t ⟨ht.1,(mem_filter.mp h).2⟩) ▸ ht.2)
  simpa [L] using shared A (Fintype.card_pos_iff.mpr ⟨l⟩) 1 le_rfl inj common

end
end Arche.Lessons.Astra.ClaimsRank1.Clubs
