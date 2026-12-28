import Arche.Lessons.Singular.Excision

namespace Arche.Lessons.Astra.ClaimsHomology1.Shared

open Arche.Lessons.Singular
open Pairs Chains Subdivision Arche.Lessons.Singular.Small
open Function
noncomputable section
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
abbrev Chain (R X : Type) [Zero R] [TopologicalSpace X] (k : ℕ) := C(Δ k,X) →₀ R

abbrev region (R : Type) [CommRing R] (U : Set X) (k : ℕ) : Submodule R (Chain R X k) :=
  (within R U).S k
abbrev tiny (R : Type) [CommRing R] (𝒰 : Set (Set X)) (k : ℕ) : Submodule R (Chain R X k) :=
  (small R 𝒰).S k

lemma tiny_pair (U V : Set X) (k : ℕ) :
    tiny R {U,V} k = region R U k ⊔ region R V k := Small.small_pair U V k
lemma reg_inter (U V : Set X) (k : ℕ) :
    region R (U ∩ V) k = region R U k ⊓ region R V k := within_inter U V k

/-- The index counts vertices, including the augmentation at zero. -/
def Fills {k : ℕ} (U : Set X) (z : Chain R X k) :=
  ∃ a ∈ region R U (k+1), bd R X k a = z

theorem refineInside {𝒰 : Set (Set X)} {U : Set X}
    (h : ∀ x ∈ U, ∃ V ∈ 𝒰, x ∈ interior V) {k : ℕ}
    (c : Chain R X k) (hc : c ∈ region R U k) :
    ∃ n, (sS R X k)^[n] c ∈ tiny R 𝒰 k := by
  let f := Chains.val U
  let cover := (fun V => f ⁻¹' V) '' 𝒰
  have hcover (x : U) : ∃ W ∈ cover, x ∈ interior W := by
    obtain ⟨V,hV,hx⟩ := h x x.property
    exact ⟨_,⟨V,hV,rfl⟩,preimage_interior_subset_interior_preimage f.continuous hx⟩
  obtain ⟨u,_,hu⟩ := val_onto k c hc
  change psh R f k u = c at hu
  obtain ⟨n,hn⟩ := Small.eventually hcover k u
  have com : Semiconj (psh R f k) (sS R U k) (sS R X k) :=
    fun x => (sS_psh f k x).symm
  refine ⟨n,?_⟩
  rw [← hu, ← com.iterate_right n u]
  refine supported_into (f := psh R f k) (fun σ hσ => ?_) _ hn
  rw [psh_single]
  apply Finsupp.single_mem_supported
  rcases hσ with hk|⟨_,⟨V,hV,rfl⟩,hs⟩
  · exact Or.inl hk
  · exact Or.inr ⟨V,hV,hs⟩

/-- Undo subdivision on the prescribed boundary by the chain homotopy. -/
theorem restore {𝒰 : Set (Set X)} {k : ℕ} (n : ℕ) (c : Chain R X (k+2))
    (hz : bd R X (k+1) c ∈ tiny R 𝒰 (k+1))
    (hn : (sS R X (k+2))^[n] c ∈ tiny R 𝒰 (k+2)) :
    ∃ u ∈ tiny R 𝒰 (k+2), bd R X (k+1) u = bd R X (k+1) c := by
  induction n generalizing c with
  | zero => exact ⟨c,hn,rfl⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih (sS R X (k+2) c)
      (by rw [sS_bd]; exact S_small 𝒰 _ _ hz) hn
    refine ⟨u + sT R X (k+1) (bd R X (k+1) c),
      Submodule.add_mem _ hu (T_small 𝒰 _ _ hz), ?_⟩
    have e := sT_bd k (bd R X (k+1) c)
    rw [bdd, map_zero, add_zero] at e
    rw [map_add, he, sS_bd, e, add_sub_cancel]

theorem glue {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) {k : ℕ}
    {z : Chain R X k} {a b : Chain R X (k+1)}
    (ha : a ∈ region R U (k+1)) (hb : b ∈ region R V (k+1))
    (ea : bd R X k a = z) (hc : Fills (U ∪ V) (a-b)) : Fills (U ∩ V) z := by
  obtain ⟨c,hc,ec⟩ := hc
  have cover : ∀ x ∈ U ∪ V, ∃ W ∈ ({U,V} : Set (Set X)), x ∈ interior W := by
    rintro x (h|h)
    · exact ⟨U,.inl rfl,hu.interior_eq.symm ▸ h⟩
    · exact ⟨V,.inr rfl,hv.interior_eq.symm ▸ h⟩
  obtain ⟨n,hn⟩ := refineInside cover c hc
  obtain ⟨u,hu',e⟩ := restore n c (by
    rw [ec, tiny_pair]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)) hn
  rw [tiny_pair] at hu'
  obtain ⟨v,hv',w,hw,rfl⟩ := Submodule.mem_sup.mp hu'
  rw [ec,map_add] at e
  refine ⟨a - bd R X (k+1) v, ?_, by rw [map_sub,bdd,sub_zero,ea]⟩
  rw [reg_inter]
  refine ⟨Submodule.sub_mem _ ha ((within R U).cl _ _ hv'), ?_⟩
  rw [show a - bd R X (k+1) v = b + bd R X (k+1) w by calc
    _ = a - (bd R X (k+1) v + bd R X (k+1) w) + bd R X (k+1) w := by abel
    _ = _ := by rw [e]; abel]
  exact Submodule.add_mem _ hb ((within R V).cl _ _ hw)

end
end Arche.Lessons.Astra.ClaimsHomology1.Shared
