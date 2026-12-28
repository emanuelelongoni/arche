import Arche.Lessons.Astra.ClaimsHomology1.Shared
import Arche.Lessons.Astra.ClaimsHomology1.Arc
import Arche.Lessons.Astra.ClaimsHomology1.Degree

namespace Arche.Lessons.Astra.ClaimsHomology1.Separation

open Arche.Lessons.Singular
open Pairs Chains Subdivision Arche.Lessons.Singular.Small Shared
noncomputable section
variable {R : Type} [CommRing R]


open Set Degree

lemma narrow {A B : Set Space3} (h : A ⊆ B) {k : ℕ} {z : Chain R Space3 k}
    (hz : z ∈ region R Bᶜ k) : z ∈ region R Aᶜ k :=
  within_mono (compl_subset_compl.mpr h) _ hz

lemma full {k : ℕ} {z : Chain R Space3 (k+1)} (hc : bd R Space3 k z = 0) :
    Fills univ z := by
  have h : Subsingleton (HRed R Space3 (k+1)) :=
    Excision.zero_of_convex (convex_univ : Convex ℝ whole) ⟨0,trivial⟩
      (Homeomorph.Set.univ _).symm _
  have cyc : z ∈ Z (Pairs.all (Sing R Space3)) (Pairs.none _) (k+1) :=
    ⟨trivial,mem_none.mpr hc⟩
  obtain ⟨a,_,q,hq,e⟩ := mem_B.mp ((cls_zero cyc).mp (Subsingleton.elim _ _))
  rw [mem_none.mp hq,add_zero] at e
  exact ⟨a,(Arc.carrier_le.mpr (subset_univ _)),e⟩

theorem cut {A B : Set Space3} (ha : IsClosed A) (hb : IsClosed B)
    {k : ℕ} {z : Chain R Space3 (k+1)} (hz : z ∈ region R (A ∩ B)ᶜ (k+1))
    (hc : bd R Space3 k z = 0) :
    ∃ a ∈ region R Aᶜ (k+1), ∃ b ∈ region R Bᶜ (k+1),
      bd R Space3 k a = bd R Space3 k b ∧ Fills (A ∩ B)ᶜ (z-(a-b)) := by

  have cov : ∀ x ∈ (A ∩ B)ᶜ, ∃ V ∈ ({Aᶜ,Bᶜ} : Set (Set Space3)), x ∈ interior V := by
    rw [compl_inter]
    rintro x (h|h)
    · exact ⟨_,.inl rfl,ha.isOpen_compl.interior_eq.symm ▸ h⟩
    · exact ⟨_,.inr rfl,hb.isOpen_compl.interior_eq.symm ▸ h⟩
  obtain ⟨n,hn⟩ := refineInside cov z hz
  induction n generalizing z with
  | zero =>
    rw [Function.iterate_zero_apply,tiny_pair] at hn
    obtain ⟨a,ha',b,hb',rfl⟩ := Submodule.mem_sup.mp hn
    rw [map_add] at hc
    exact ⟨a,ha',-b,Submodule.neg_mem _ hb',by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hc,
      0,Submodule.zero_mem _,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha',b,hb',e,c,hc',ec⟩ := ih (z := sS R Space3 (k+1) z)
      (S_within _ _ _ hz) (by rw [sS_bd,hc,map_zero]) hn
    refine ⟨a,ha',b,hb',e,sT R Space3 (k+1) z + c,
      Submodule.add_mem _ (T_within _ _ _ hz) hc',?_⟩
    have eg := sT_bd k z
    rw [hc,map_zero,add_zero] at eg
    rw [map_add,eg,ec]; abel

lemma atPoint {p : Space3} {A : Set Space3} (hp : p ∈ A) {k : ℕ}
    {z : Chain R Space3 k} (hz : z ∈ region R Aᶜ k) : z ∈ region R {p}ᶜ k :=
  narrow (singleton_subset_iff.mpr hp) hz

lemma degBd {p : Space3} {A : Set Space3} (hp : p ∈ A)
    {z : Chain R Space3 3} (hz : Fills Aᶜ z) : deg p z = 0 := by
  obtain ⟨c,hc,rfl⟩ := hz
  have h := atPoint hp hc
  exact (deg_zero p ((within R {p}ᶜ).cl _ _ h) (bdd 2 c)).mpr ⟨c,h,rfl⟩

theorem separator {A B : Set Space3} (ha : IsCompact A) (hb : IsCompact B)
    (hd : Disjoint A B) {p q : Space3} (hp : p ∈ A) (hq : q ∈ B) :
    ∃ z ∈ region R (A ∪ B)ᶜ 3, bd R Space3 2 z = 0 ∧ deg p z = 1 ∧ deg q z = 0 := by
  obtain ⟨x,hx,cx,ex⟩ := unitCycle (R := R) p
  obtain ⟨y,hy,cy,hf⟩ := Point.move p ha.isBounded hx cx
  have ey : deg p y = 1 := by
    have eq := degBd (mem_singleton p) hf
    rw [map_sub,ex,sub_eq_zero] at eq
    exact eq.symm
  obtain ⟨u,hu,eu⟩ := full cy

  have cov : ∀ x ∈ (univ : Set Space3), ∃ V ∈ ({Aᶜ,Bᶜ} : Set (Set Space3)), x ∈ interior V := by
    intro x _
    by_cases h : x ∈ A
    · exact ⟨Bᶜ,.inr rfl,by rw [hb.isClosed.isOpen_compl.interior_eq]; exact fun g => Set.disjoint_left.mp hd h g⟩
    · exact ⟨Aᶜ,.inl rfl,by rwa [ha.isClosed.isOpen_compl.interior_eq]⟩
  obtain ⟨n,hn⟩ := refineInside cov u hu
  obtain ⟨v,hv,ev⟩ := restore n u (by rw [eu,tiny_pair]; exact Submodule.mem_sup_left hy) hn
  rw [tiny_pair] at hv
  obtain ⟨a,ha',b,hb',rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add,eu] at ev
  refine ⟨bd R Space3 3 b,?_,bdd _ _,?_,degBd hq ⟨b,hb',rfl⟩⟩
  · rw [compl_union,reg_inter]
    refine ⟨?_,(within R Bᶜ).cl _ _ hb'⟩
    rw [eq_sub_of_add_eq' ev]
    exact Submodule.sub_mem _ hy ((within R Aᶜ).cl _ _ ha')
  · rw [← ev,map_add,degBd hp (z := bd R Space3 3 a) ⟨a,ha',rfl⟩,zero_add] at ey
    exact ey

end
end Arche.Lessons.Astra.ClaimsHomology1.Separation
