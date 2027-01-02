import Arche.Lessons.Astra.ZooDihedralGroups1.Presentation

namespace Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Subgroups
open DihedralGroup Subgroup
open Arche.Lessons.Astra.ZooDihedralGroups1.Presentation

def R (n d : ℕ) := Subgroup.zpowers (r (d : ZMod n))
def H (n d : ℕ) (k : ZMod n) := Subgroup.closure {r (d : ZMod n),sr k}

variable {n d e : ℕ}
abbrev red (hd : d ∣ n) := ZMod.castHom hd (ZMod d)

lemma no_sr (n d : ℕ) (k : ZMod n) : sr k ∉ R n d := by
  rintro ⟨j,hj⟩
  simp only [r_zpow] at hj
  contradiction

variable [NeZero n]

lemma order (hd : d ∣ n) : orderOf (r (d : ZMod n)) = n/d := by
  rw [← r_one_pow,orderOf_pow,orderOf_r_one,Nat.gcd_eq_right hd]

lemma card_R (hd : d ∣ n) : Nat.card (R n d) = n/d := by
  rw [R,Nat.card_zpowers,order hd]

omit [NeZero n] in
lemma r_mem_R (hd : d ∣ n) (i : ZMod n) : r i ∈ R n d ↔ red hd i = 0 := by
  constructor
  · rintro ⟨j,hj⟩
    simp only [r_zpow] at hj
    rw [← r.inj hj,map_mul,map_natCast,ZMod.natCast_self,zero_mul]
  · obtain ⟨j,rfl⟩ := ZMod.intCast_surjective i
    rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨t,rfl⟩
    exact ⟨t,by simp only [r_zpow,Int.cast_mul,Int.cast_natCast]⟩

private def K (hd : d ∣ n) (k : ZMod n) : Subgroup (DihedralGroup n) where
  carrier := {x | match x with
    | r i => red hd i = 0
    | sr i => red hd i = red hd k}
  one_mem' := map_zero _
  mul_mem' := by
    rintro (i|i) (j|j) hi hj <;>
      simp only [Set.mem_ofPred_eq,r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr] at * <;>
      simp only [map_add,map_sub,hi,hj,add_zero,sub_zero,sub_self]
  inv_mem' := by
    rintro (i|i) hi <;> simp only [Set.mem_ofPred_eq,inv_r,inv_sr] at * <;> simp only [map_neg,hi,neg_zero]

lemma R_le_H (n d : ℕ) (k : ZMod n) : R n d ≤ H n d k :=
  zpowers_le.mpr (subset_closure (by simp))

lemma sr_self (n d : ℕ) (k : ZMod n) : sr k ∈ H n d k :=
  subset_closure (by simp)

omit [NeZero n] in
private lemma description (hd : d ∣ n) (k : ZMod n) : H n d k = K hd k := by
  refine le_antisymm ((closure_le _).mpr ?_) ?_
  · rintro _ (rfl|rfl)
    · change red hd d = 0
      rw [map_natCast,ZMod.natCast_self]
    · exact rfl
  · rintro (i|i) hi
    · exact R_le_H n d k ((r_mem_R hd _).mpr hi)
    · change red hd i = red hd k at hi
      have hr : r (i-k) ∈ R n d := (r_mem_R hd _).mpr (by rw [map_sub,hi,sub_self])
      simpa using (H n d k).mul_mem (sr_self n d k) (R_le_H n d k hr)

omit [NeZero n] in
lemma r_mem_H (hd : d ∣ n) (k i : ZMod n) : r i ∈ H n d k ↔ red hd i = 0 := by
  rw [description hd]; rfl

omit [NeZero n] in
lemma sr_mem_H (hd : d ∣ n) (k i : ZMod n) : sr i ∈ H n d k ↔ red hd i = red hd k := by
  rw [description hd]; rfl


lemma R_elements (hd : d ∣ n) (g : DihedralGroup n) :
    g ∈ R n d ↔ ∃ j : ℕ, j < n/d ∧ r ((d : ZMod n) * (j : ZMod n)) = g := by
  classical
  rw [R,mem_zpowers_iff_mem_range_orderOf,Finset.mem_image,order hd]
  simp only [Finset.mem_range,r_pow]

omit [NeZero n] in
lemma rot (i : ZMod n) : r i ∈ R n 1 :=
  (r_mem_R (one_dvd n) _).mpr (Subsingleton.elim _ _)

omit [NeZero n] in
lemma meet (hd : d ∣ n) (k : ZMod n) : H n d k ⊓ R n 1 = R n d := by
  ext x
  cases x with
  | r i => rw [mem_inf,r_mem_H hd,r_mem_R hd,and_iff_left (rot _)]
  | sr i => simp [no_sr]

omit [NeZero n] in
lemma H_eq (hd : d ∣ n) (k l : ZMod n) :
    H n d k = H n d l ↔ red hd k = red hd l := by
  constructor
  · intro h
    exact (sr_mem_H hd l k).mp (h ▸ sr_self n d k)
  · intro h
    ext x
    cases x with
    | r i => rw [r_mem_H hd,r_mem_H hd]
    | sr i => rw [sr_mem_H hd,sr_mem_H hd,h]

omit [NeZero n] in
lemma coset (hd : d ∣ n) (k : ZMod n) :
    (H n d k : Set (DihedralGroup n)) =
      (R n d : Set (DihedralGroup n)) ∪ (sr k * ·) '' (R n d : Set (DihedralGroup n)) ∧
    Disjoint (R n d : Set (DihedralGroup n)) ((sr k * ·) '' (R n d : Set (DihedralGroup n))) := by
  constructor
  · ext x
    constructor
    · intro h
      cases x with
      | r i => exact .inl ((r_mem_R hd _).mpr ((r_mem_H hd k _).mp h))
      | sr i =>
        have hi := (sr_mem_H hd k i).mp h
        exact .inr ⟨r (i-k),(r_mem_R hd _).mpr (by rw [map_sub,hi,sub_self]),by simp⟩
    · rintro (h | ⟨g,h,rfl⟩)
      · exact R_le_H n d k h
      · exact (H n d k).mul_mem (sr_self n d k) (R_le_H n d k h)
  · rw [Set.disjoint_left]
    rintro _ hx ⟨g,hg,rfl⟩
    cases g with
    | r i => exact no_sr n d (k+i) hx
    | sr i => exact no_sr n d _ hg

lemma card_H (hd : d ∣ n) (k : ZMod n) : Nat.card (H n d k) = 2*(n/d) := by
  obtain ⟨he,hdj⟩ := coset hd k
  change Nat.card ↥(H n d k : Set (DihedralGroup n)) = _
  rw [Nat.card_coe_set_eq,he,Set.ncard_union_eq hdj,
    Set.ncard_image_of_injective _ (mul_right_injective _),
    ← Nat.card_coe_set_eq,two_mul]
  exact congrArg₂ (· + ·) (card_R hd) (card_R hd)


lemma iso (hd : d ∣ n) (k : ZMod n) : Nonempty (H n d k ≃* DihedralGroup (n/d)) := by
  have hn := NeZero.pos n
  have : NeZero (n/d) := ⟨(Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)).ne'⟩
  have rel : Laws (n/d) (r (d : ZMod n)) (sr k) := by
    refine ⟨?_,by rw [sq,sr_mul_self],?_⟩
    · rw [← order hd,pow_orderOf_eq_one]
    · rw [sr_mul_r,sr_mul_sr,inv_r]; simp
  let f := direct rel
  have hr : f.range = H n d k := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      cases x with
      | r i =>
        obtain ⟨j,rfl⟩ := ZMod.intCast_surjective i
        rw [← r_one_zpow,map_zpow,(direct_values rel).1]
        exact R_le_H n d k (zpow_mem (mem_zpowers _) _)
      | sr i =>
        obtain ⟨j,rfl⟩ := ZMod.intCast_surjective i
        rw [show sr (j : ZMod (n/d)) = sr 0 * r (j : ZMod (n/d)) by simp,
          ← r_one_zpow,map_mul,map_zpow,(direct_values rel).1,(direct_values rel).2]
        exact (H n d k).mul_mem (sr_self n d k) (R_le_H n d k (zpow_mem (mem_zpowers _) _))
    · rw [H,closure_le]
      rintro _ (rfl|rfl)
      · exact ⟨_,(direct_values rel).1⟩
      · exact ⟨_,(direct_values rel).2⟩
  have hf : Function.Bijective f.rangeRestrict := by
    rw [Nat.bijective_iff_surjective_and_card]
    exact ⟨f.rangeRestrict_surjective,by rw [hr,DihedralGroup.nat_card,card_H hd]⟩
  exact ⟨(MulEquiv.subgroupCongr hr.symm).trans (MulEquiv.ofBijective _ hf).symm⟩

lemma two_sr (n d : ℕ) (k : ZMod n) :
    H n d k = closure {sr k,sr (k+(d : ZMod n))} := by
  let S := closure {sr k,sr (k+(d : ZMod n))}
  have h₁ : sr k ∈ S := subset_closure (by simp)
  have h₂ : sr (k+(d : ZMod n)) ∈ S := subset_closure (by simp)
  apply le_antisymm
  · rw [H,closure_le]
    rintro _ (rfl|rfl)
    · simpa using S.mul_mem h₁ h₂
    · exact h₁
  · rw [closure_le]
    rintro _ (rfl|rfl)
    · exact sr_self n d k
    · exact (H n d k).mul_mem (sr_self n d k) (R_le_H n d k (mem_zpowers _))

lemma R_eq (hd : d ∣ n) (he : e ∣ n) (h : R n d = R n e) : d = e := by
  have eq := congrArg (fun T : Subgroup (DihedralGroup n) => Nat.card T) h
  rw [card_R hd,card_R he] at eq
  exact (Nat.div_div_self hd (NeZero.ne n)).symm.trans
    ((congrArg (n / ·) eq).trans (Nat.div_div_self he (NeZero.ne n)))

lemma rotation_part (S : Subgroup (DihedralGroup n)) :
    ∃ d : ℕ, d ∣ n ∧ S ⊓ R n 1 = R n d := by
  let T := R n 1
  let U := S ⊓ T
  have hT : Nat.card T = n := (card_R (one_dvd n)).trans (Nat.div_one n)
  have hU : U ≤ T := inf_le_right
  have dvd : Nat.card U ∣ n := (card_dvd_of_le hU).trans (dvd_of_eq hT)
  let d := n / Nat.card U
  have hd : d ∣ n := Nat.div_dvd_of_dvd dvd
  have hR : R n d ≤ T := zpowers_le.mpr (rot _)
  have ht : IsCyclic T := isCyclic_zpowers _
  have eq : U.subgroupOf T = (R n d).subgroupOf T := by
    rw [IsCyclic.subgroup_eq_iff_card_eq,
      Nat.card_congr (subgroupOfEquivOfLe hU).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hR).toEquiv,card_R hd]
    exact (Nat.div_div_self dvd (NeZero.ne n)).symm
  refine ⟨d,hd,le_antisymm ?_ ?_⟩
  · intro g hg
    have mem : (⟨g,hU hg⟩ : T) ∈ U.subgroupOf T := hg
    rw [eq] at mem
    exact mem
  · intro g hg
    have mem : (⟨g,hR hg⟩ : T) ∈ (R n d).subgroupOf T := hg
    rw [← eq] at mem
    exact mem

lemma classify (S : Subgroup (DihedralGroup n)) :
    ∃ d : ℕ, d ∣ n ∧ (S = R n d ∨ ∃ k : ℕ, k < d ∧ S = H n d k) := by
  obtain ⟨d,hd,h⟩ := rotation_part S
  have hpos := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have : NeZero d := ⟨hpos.ne'⟩
  refine ⟨d,hd,?_⟩
  by_cases hs : ∃ k, sr k ∈ S
  · obtain ⟨k,hk⟩ := hs
    right
    refine ⟨(red hd k).val,(red hd k).val_lt,?_⟩
    have hk' : H n d (↑(red hd k).val) = H n d k :=
      (H_eq hd _ _).mpr (by rw [map_natCast,ZMod.natCast_zmod_val])
    rw [hk']
    apply le_antisymm
    · rintro (i|i) hi
      · apply R_le_H
        rw [← h]
        exact ⟨hi,rot i⟩
      · have hsub : r (i-k) ∈ R n d := by
          rw [← h]
          exact ⟨S.mul_mem hk hi,rot _⟩
        have eq := (r_mem_R hd _).mp hsub
        rw [map_sub,sub_eq_zero] at eq
        exact (sr_mem_H hd _ _).mpr eq
    · rw [H,closure_le]
      rintro _ (rfl|rfl)
      · have hR : R n d ≤ S := by rw [← h]; exact inf_le_left
        exact hR (mem_zpowers _)
      · exact hk
  · left
    rw [← h,eq_comm,inf_eq_left]
    rintro (i|i) hi
    · exact rot i
    · exact (hs ⟨i,hi⟩).elim

lemma distinct (hd : d ∣ n) (he : e ∣ n) {k l : ℕ} (hk : k < d) (hl : l < e)
    (h : H n d k = H n e l) : d = e ∧ k = l := by
  have hde : d = e := R_eq hd he (by rw [← meet hd k,← meet he l,h])
  subst e
  have eq := (H_eq hd _ _).mp h
  rw [map_natCast,map_natCast] at eq
  have hkl := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt hk,ZMod.val_natCast_of_lt hl] at hkl
  exact ⟨rfl,hkl⟩

omit [NeZero n] in
lemma R_bot : R n n = ⊥ := by rw [R,ZMod.natCast_self,r_zero,zpowers_one_eq_bot]
omit [NeZero n] in
lemma H_top : H n 1 0 = ⊤ := by
  apply top_unique
  rintro (i|i) _
  · exact R_le_H _ _ _ (rot _)
  · exact (sr_mem_H (one_dvd n) _ _).mpr (Subsingleton.elim _ _)
omit [NeZero n] in
lemma H_last (k : ZMod n) :
    (H n n k : Set (DihedralGroup n)) = {1,sr k} := by
  rw [(coset (dvd_refl n) k).1,R_bot]
  simp [Set.pair_comm]

lemma reflections (hd : d ∣ n) (k : ZMod n) :
    {g : DihedralGroup n | g ∈ H n d k ∧ ∃ i, g = sr i}.ncard = n/d := by
  have he : {g : DihedralGroup n | g ∈ H n d k ∧ ∃ i, g = sr i} =
      (sr k * ·) '' (R n d : Set (DihedralGroup n)) := by
    ext g
    constructor
    · rintro ⟨h,⟨i,rfl⟩⟩
      change sr i ∈ (H n d k : Set (DihedralGroup n)) at h
      rw [(coset hd k).1] at h
      exact h.resolve_left (no_sr n d i)
    · rintro ⟨x,hx,rfl⟩
      refine ⟨(H n d k).mul_mem (sr_self _ _ _) (R_le_H n d k hx),?_⟩
      cases x with
      | r i => exact ⟨k+i,rfl⟩
      | sr i => exact (no_sr n d i hx).elim
  rw [he,Set.ncard_image_of_injective _ (mul_right_injective _),← Nat.card_coe_set_eq]
  exact card_R hd

lemma by_order (hd : d ∣ n) (S : Subgroup (DihedralGroup n)) :
    (S ≤ R n 1 ∧ Nat.card S = d ↔ S = R n (n/d)) ∧
    ((∃ i, sr i ∈ S) ∧ Nat.card S = 2*d ↔ ∃ k : ℕ, k < n/d ∧ S = H n (n/d) k) := by
  have hd' := Nat.div_dvd_of_dvd hd
  constructor
  · constructor
    · rintro ⟨hS,hc⟩
      obtain ⟨e,he,h⟩ := rotation_part S
      rw [inf_eq_left.mpr hS] at h
      rw [h,card_R he] at hc
      rw [h,← hc,Nat.div_div_self he (NeZero.ne n)]
    · rintro rfl
      exact ⟨zpowers_le.mpr (rot _),(card_R hd').trans (Nat.div_div_self hd (NeZero.ne n))⟩
  · constructor
    · rintro ⟨⟨i,hi⟩,hc⟩
      obtain ⟨e,he,h|⟨k,hk,h⟩⟩ := classify S
      · exact (no_sr n e i (h ▸ hi)).elim
      rw [h,card_H he] at hc
      have eq : n/e = d := by omega
      rw [← eq,Nat.div_div_self he (NeZero.ne n)]
      exact ⟨k,hk,h⟩
    · rintro ⟨k,_,rfl⟩
      exact ⟨⟨_,sr_self _ _ _⟩,by rw [card_H hd',Nat.div_div_self hd (NeZero.ne n)]⟩

lemma general {G : Type*} [Group G] (T S : Subgroup G) (hi : T.index = 2) :
    S ≤ T ∨ ((T.subgroupOf S).index = 2 ∧ ∀ h ∈ S, h ∉ T →
      (S : Set G) \ (T : Set G) = (h * ·) '' ((S ⊓ T : Subgroup G) : Set G)) := by
  by_cases h : S ≤ T
  · exact .inl h
  obtain ⟨g,hg,hg'⟩ := not_le_iff_exists_mem_notMem.mp h
  right
  constructor
  · apply Subgroup.index_eq_two_iff_exists_notMem_and.mpr
    refine ⟨⟨g,hg⟩,hg',fun x => ?_⟩
    by_cases hx : x.val ∈ T
    · exact .inr hx
    · exact .inl ((mul_mem_iff_of_index_two hi).mpr (iff_of_false hx hg'))
  · intro a ha hat
    ext x
    constructor
    · rintro ⟨hx,hxt⟩
      exact ⟨a⁻¹*x,⟨S.mul_mem (S.inv_mem ha) hx,(mul_mem_iff_of_index_two hi).mpr
        (iff_of_false (by simpa using hat) hxt)⟩,mul_inv_cancel_left _ _⟩
    · rintro ⟨y,⟨hy,hyt⟩,rfl⟩
      exact ⟨S.mul_mem ha hy,fun h => hat ((mul_mem_iff_of_index_two hi).mp h |>.mpr hyt)⟩

theorem certificate (n : ℕ) [NeZero n] :
    (∀ d : ℕ, ∀ hd : d ∣ n,
      IsCyclic (R n d) ∧ Nat.card (R n d) = n/d ∧
      (∀ g, g ∈ R n d ↔ ∃ j : ℕ, j < n/d ∧ r ((d : ZMod n) * (j : ZMod n)) = g) ∧
      (∀ k : ZMod n, Nat.card (H n d k) = 2*(n/d) ∧
        (∀ i, r i ∈ H n d k ↔ r i ∈ R n d) ∧
        (∀ i, sr i ∈ H n d k ↔ red hd i = red hd k) ∧
        {g : DihedralGroup n | g ∈ H n d k ∧ ∃ i, g = sr i}.ncard = n/d ∧
        (∀ l, H n d k = H n d l ↔ red hd k = red hd l) ∧
        H n d k ⊓ R n 1 = R n d ∧ Nonempty (H n d k ≃* DihedralGroup (n/d)) ∧
        H n d k = closure {sr k,sr (k+(d : ZMod n))}) ∧
      (∀ S : Subgroup (DihedralGroup n),
        (S ≤ R n 1 ∧ Nat.card S = d ↔ S = R n (n/d)) ∧
        ((∃ i, sr i ∈ S) ∧ Nat.card S = 2*d ↔ ∃ k : ℕ, k < n/d ∧ S = H n (n/d) k))) ∧
    (∀ S : Subgroup (DihedralGroup n),
      ∃ d : ℕ, d ∣ n ∧ (S = R n d ∨ ∃ k : ℕ, k < d ∧ S = H n d k)) ∧
    (∀ d e : ℕ, d ∣ n → e ∣ n → (R n d = R n e → d = e) ∧
      (∀ k : ZMod n, R n d ≠ H n e k) ∧
      (∀ k l : ℕ, k < d → l < e → H n d k = H n e l → d = e ∧ k = l)) ∧
    R n n = ⊥ ∧ H n 1 0 = ⊤ ∧ (∀ k : ZMod n, (H n n k : Set (DihedralGroup n)) = {1,sr k}) := by
  refine ⟨fun d hd => ⟨isCyclic_zpowers _,card_R hd,R_elements hd,fun k =>
    ⟨card_H hd k,fun i => (r_mem_H hd k i).trans (r_mem_R hd i).symm,
    sr_mem_H hd k,reflections hd k,H_eq hd k,meet hd k,iso hd k,two_sr n d k⟩,
    by_order hd⟩,classify,fun d e hd he =>
    ⟨R_eq hd he,fun k eq => no_sr n d k ?_,fun _ _ hk hl => distinct hd he hk hl⟩,
    R_bot,H_top,H_last⟩
  rw [eq]
  exact sr_self _ _ _

end Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Subgroups
