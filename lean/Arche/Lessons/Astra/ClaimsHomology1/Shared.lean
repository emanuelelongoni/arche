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
abbrev Space3 := Excision.Eu 3

abbrev whole := (Set.univ : Set Space3)
def coords {k : ℕ} (σ : C(Δ k,Space3)) (i : Fin k) : whole := ⟨σ (corner i),trivial⟩
def plane {k : ℕ} (w : Fin k → whole) : C(Δ k,Space3) :=
  (Chains.val whole).comp (aff (convex_univ : Convex ℝ whole) w)

def realize (R : Type) [CommRing R] (k : ℕ) :=
  (psh R (Chains.val whole) k) ∘ₗ (real R (convex_univ : Convex ℝ whole) k)

def straight (R : Type) [CommRing R] (k : ℕ) :=
  (realize R k) ∘ₗ (Finsupp.lmapDomain R R (coords (k := k)))

def Flat {k : ℕ} (z : Chain R Space3 k) := z ∈ LinearMap.range (realize R k)

lemma realize_one {k : ℕ} (w : Fin k → whole) :
    realize R k (Finsupp.single w 1) = Finsupp.single (plane w) 1 := by
  simp only [realize, LinearMap.comp_apply, real_single, psh_single, plane]

lemma straight_one {k : ℕ} (σ : C(Δ k,Space3)) :
    straight R k (Finsupp.single σ 1) = Finsupp.single (plane (coords σ)) 1 := by
  simp [straight, realize_one]

lemma fixed {k : ℕ} {z : Chain R Space3 k} (h : Flat z) : straight R k z = z := by
  obtain ⟨x,rfl⟩ := h
  refine hom_ext (f := straight R k ∘ₗ realize R k) (g := realize R k) (fun w => ?_) x
  have e : coords (plane w) = w := by
    funext i
    apply Subtype.ext
    exact congrArg Subtype.val (aff_corner (convex_univ : Convex ℝ whole) w i)
  simp only [LinearMap.comp_apply, realize_one, straight_one, e]

lemma commute (k : ℕ) (z : Chain R Space3 (k+1)) :
    bd R Space3 k (straight R (k+1) z) = straight R k (bd R Space3 k z) := by
  refine hom_ext (f := bd R Space3 k ∘ₗ straight R (k+1))
    (g := straight R k ∘ₗ bd R Space3 k) (fun σ => ?_) z
  simp only [LinearMap.comp_apply,straight_one,bd_single,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : coords (σ.comp (face i)) = coords σ ∘ i.succAbove := by
    funext j
    apply Subtype.ext
    exact congrArg σ (aff_corner (convex_splx _) (fun a => corner (i.succAbove a)) j)
  rw [e]
  simp only [plane,ContinuousMap.comp_assoc,aff_face]

lemma flatS {k : ℕ} {z : Chain R Space3 k} (h : Flat z) : Flat (sS R Space3 k z) := by
  obtain ⟨x,rfl⟩ := h
  refine ⟨S R (convex_univ : Convex ℝ whole) k x,?_⟩
  simp only [realize, LinearMap.comp_apply,sS_psh,sS_real]

lemma flatT {k : ℕ} {z : Chain R Space3 k} (h : Flat z) : Flat (sT R Space3 k z) := by
  obtain ⟨x,rfl⟩ := h
  refine ⟨T R (convex_univ : Convex ℝ whole) k x,?_⟩
  simp only [realize, LinearMap.comp_apply,sT_psh,sT_real]

def FlatFills {k : ℕ} (U : Set Space3) (z : Chain R Space3 k) :=
  ∃ c ∈ region R U (k+1), Flat c ∧ bd R Space3 k c = z

theorem affine {U : Set Space3} (hu : IsOpen U) {k : ℕ} {z : Chain R Space3 (k+1)}
    (hz : Flat z) (h : Fills U z) : FlatFills U z := by
  obtain ⟨c,hc,rfl⟩ := h
  let cover := {V : Set Space3 | V ⊆ U ∧ Convex ℝ V}
  have cov : ∀ x ∈ U, ∃ V ∈ cover, x ∈ interior V := by
    intro x hx
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hu x hx
    exact ⟨_,⟨hs,convex_ball x r⟩,by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hr⟩
  obtain ⟨n,hn⟩ := refineInside cov c hc
  induction n generalizing c with
  | zero =>
    refine ⟨straight R (k+2) c, ?_, ⟨_,rfl⟩, (commute _ c).trans (fixed hz)⟩
    refine supported_into (f := straight R (k+2)) (fun σ hσ => ?_) c hn
    rw [straight_one]
    apply Finsupp.single_mem_supported
    rcases hσ with h|⟨V,⟨hs,hv⟩,hw⟩
    · omega
    intro t
    exact hs (hv.sum_mem (fun i _ => t.2.1 i) t.2.2 (fun i _ => hw (corner i)))
  | succ n ih =>
    obtain ⟨u,hu',hf,e⟩ := ih (sS R Space3 (k+2) c)
      (S_within U _ c hc) (by rw [sS_bd]; exact flatS hz) hn
    refine ⟨u + sT R Space3 (k+1) (bd R Space3 (k+1) c),
      Submodule.add_mem _ hu' (T_within U _ _ ((within R U).cl _ _ hc)),
      Submodule.add_mem _ hf (flatT hz), ?_⟩
    have a := sT_bd k (bd R Space3 (k+1) c)
    rw [bdd, map_zero, add_zero] at a
    rw [map_add, e, sS_bd, a, add_sub_cancel]

end
end Arche.Lessons.Astra.ClaimsHomology1.Shared
