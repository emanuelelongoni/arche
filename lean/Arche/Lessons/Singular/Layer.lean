import Mathlib
import Arche.Lessons.Singular.Dual

/-! The filtration of `C(K')` by the dual pieces
(top.cohomology.duality-all-dimensions.proof, Steps 3 and 4). -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Layer
open Pairs Theta Space Arche.Lessons.Singular.Simplicial Arche.Lessons.Singular.Barycentric
open Arche.Lessons.Singular.Link Arche.Lessons.Singular.Local Arche.Lessons.Singular.Contract
open Arche.Lessons.Singular.Dual Function
open Arche.Lessons.Simplicial.Chains (Complex simplex E d word vtx basis canonical d_join d_one
  d_mem join_mem IsMap ordered ordered_set oriented word_zero)
open Arche.Lessons.Simplicial.Boundary (onWord)
variable {R : Type} [CommRing R] {V : Type} [Fintype V] [LinearOrder V]
local notation "SC" => Arche.Lessons.Simplicial.Chains.C

/-! ### The piece `Ḋ(σ)` and the link -/
/-- The simplices of `K'` with all vertices above `σ` and different from it. -/
def rim (K : Complex V) (σ : Finset V) : Complex (Fl V) where
  faces := {c | c ∈ (bar K).faces ∧ ∀ τ ∈ c, σ ⊂ un τ}
  empty := ⟨(bar K).empty,by simp⟩
  down := fun h g => ⟨(bar K).down h.1 g,fun σ hσ => h.2 σ (g hσ)⟩

/-- Two inverse maps of complexes give isomorphisms on reduced homology. -/
lemma relabel {W W' : Type} [Fintype W] [LinearOrder W] [Fintype W'] [LinearOrder W']
    {K : Complex W} {L : Complex W'} {f : W → W'} {g : W' → W} (hf : IsMap K L f)
    (hg : IsMap L K g) (h₁ : ∀ t ∈ K.faces, ∀ v ∈ t, g (f v) = v)
    (h₂ : ∀ t ∈ L.faces, ∀ v ∈ t, f (g v) = v) (i : ℕ) :
    Nonempty (H (sc R K) (none _) i ≃ₗ[R] H (sc R L) (none _) i) := by
  have io {W W' : Type} [Fintype W] [LinearOrder W] [Fintype W'] [LinearOrder W']
      (f : W → W') : Into (star R f) (none _) (none _) := fun k x hx => by
    rw [show x = 0 from (Submodule.mem_bot R).mp hx]
    exact (congrArg (· ∈ _) (map_zero ((star R f).f k))).mpr (Submodule.zero_mem _)
  have key {W W' : Type} [Fintype W] [LinearOrder W] [Fintype W'] [LinearOrder W']
      {K : Complex W} {f : W → W'} {g : W' → W} (h : ∀ t ∈ K.faces, ∀ v ∈ t, g (f v) = v) (k : ℕ) :
      ∀ x : E R W, x ∈ SC R K k → (star R g).f k ((star R f).f k x) = x := by
    refine sc_eq (f := (star R g).f k ∘ₗ (star R f).f k) (g := LinearMap.id) fun t ht _ => ?_
    change Arche.Lessons.Simplicial.Chains.push R g
      (Arche.Lessons.Simplicial.Chains.push R f (basis R t)) = basis R t
    rw [canonical,onWord,onWord,List.map_map]
    congr 1
    refine (List.map_congr_left fun v hv => ?_).trans (List.map_id _)
    exact h t ht v (by rwa [← List.mem_toFinset,ordered_set] at hv)
  refine ⟨LinearEquiv.ofBijective (map (star R f) (star_into hf) (io f) i)
    (bijective_iff_has_inverse.mpr ⟨map (star R g) (star_into hg) (io g) i,fun x => ?_,fun x => ?_⟩)⟩
  · obtain ⟨z,hz,rfl⟩ := repE x
    exact Small.cls_congr _ _ (key h₁ i z (Z_le hz))
  · obtain ⟨z,hz,rfl⟩ := repE x
    exact Small.cls_congr _ _ (key h₂ i z (Z_le hz))

/-- `τ ↦ τ ∖ σ` identifies `Ḋ(σ)` with the subdivision of the link of `σ`. -/
lemma rim_iso {K : Complex V} {σ : Finset V} (hσ : σ ∈ K.faces) (i : ℕ) :
    Nonempty (H (sc R (rim K σ)) (none _) i ≃ₗ[R] H (sc R (bar (lk K σ))) (none _) i) := by
  refine relabel (f := fun τ => mk (un τ \ σ)) (g := fun ρ => mk (σ ∪ un ρ)) ?_ ?_ ?_ ?_ i
  · intro c hc
    refine ⟨fun ρ hρ => ?_,fun ρ hρ ρ' hρ' => ?_⟩
    · obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hρ
      refine ⟨(lk_iff hσ _).mpr ⟨Finset.disjoint_sdiff,?_⟩,?_⟩
      · change σ ∪ (un τ \ σ) ∈ _
        rw [Finset.union_sdiff_of_subset (hc.2 τ hτ).1]; exact (hc.1.1 τ hτ).1
      · exact Finset.sdiff_nonempty.mpr (hc.2 τ hτ).2
    · obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hρ
      obtain ⟨τ',hτ',rfl⟩ := Finset.mem_image.mp hρ'
      exact (hc.1.2 τ hτ τ' hτ').imp (fun h => Finset.sdiff_subset_sdiff h (Finset.Subset.refl _))
        (fun h => Finset.sdiff_subset_sdiff h (Finset.Subset.refl _))
  · intro c hc
    refine ⟨⟨fun ρ hρ => ?_,fun ρ hρ ρ' hρ' => ?_⟩,fun ρ hρ => ?_⟩
    · obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hρ
      exact ⟨((lk_iff hσ _).mp (hc.1 τ hτ).1).2,(hc.1 τ hτ).2.mono Finset.subset_union_right⟩
    · obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hρ
      obtain ⟨τ',hτ',rfl⟩ := Finset.mem_image.mp hρ'
      exact (hc.2 τ hτ τ' hτ').imp (fun h => Finset.union_subset_union_right h)
        (fun h => Finset.union_subset_union_right h)
    · obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hρ
      refine ⟨Finset.subset_union_left,fun h => ?_⟩
      obtain ⟨v,hv⟩ := (hc.1 τ hτ).2
      exact Finset.disjoint_left.mp ((lk_iff hσ _).mp (hc.1 τ hτ).1).1
        (h (Finset.mem_union_right _ hv)) hv
  · intro c hc τ hτ
    exact congrArg mk (Finset.union_sdiff_of_subset (hc.2 τ hτ).1)
  · intro c hc τ hτ
    refine congrArg mk ?_
    change (σ ∪ un τ) \ σ = un τ
    rw [Finset.union_sdiff_left]
    exact ((lk_iff hσ _).mp (hc.1 τ hτ).1).1.symm.sdiff_eq_left

/-! ### The filtration, one simplex at a time -/
/-- A set of nonempty simplices of `K` that contains the larger simplices of its members. -/
structure Up (K : Complex V) (U : Set (Finset V)) : Prop where
  ne : ∀ s ∈ U, s.Nonempty
  up : ∀ s ∈ U, ∀ t ∈ K.faces, s ⊆ t → t ∈ U

/-- The simplices of `K'` that begin with a member of `U`: the union of the pieces `D(σ)`. -/
def ch (K : Complex V) (U : Set (Finset V)) : Complex (Fl V) where
  faces := {c | c ∈ (bar K).faces ∧ ∀ σ ∈ c, un σ ∈ U}
  empty := ⟨(bar K).empty,by simp⟩
  down := fun h g => ⟨(bar K).down h.1 g,fun σ hσ => h.2 σ (g hσ)⟩
lemma ch_mono {K : Complex V} {U U' : Set (Finset V)} (h : U ⊆ U') :
    (ch K U).faces ⊆ (ch K U').faces := fun _ g => ⟨g.1,fun σ hσ => h (g.2 σ hσ)⟩

variable (R) in
/-- The chains of a complex, without the augmentation. -/
def sA (L : Complex (Fl V)) : Sub (Am R V) :=
  ⟨fun k => SC R L k,fun | 0,_,_ => Submodule.zero_mem _ | _+1,_,h => d_mem R h⟩
variable (R) in
/-- The cochains that vanish on the simplices of `K` outside `U`. -/
def co (K : Complex V) (n : ℕ) {U : Set (Finset V)} (hU : Up K U) : Sub (Co R V) where
  S := fun j => ({
    carrier := {a | ∀ s ∈ K.faces, s.card + j = n+2 → s ∉ U → a (basis R s) = 0}
    zero_mem' := fun _ _ _ _ => rfl
    add_mem' := fun ha hb s h₁ h₂ h₃ => by
      rw [LinearMap.add_apply,ha s h₁ h₂ h₃,hb s h₁ h₂ h₃,add_zero]
    smul_mem' := fun r a ha s h₁ h₂ h₃ => by
      rw [LinearMap.smul_apply,ha s h₁ h₂ h₃,smul_zero] } : Submodule R (E R V →ₗ[R] R))
  cl := fun j (a : E R V →ₗ[R] R) ha s h₁ h₂ h₃ => by
    change a (dt R V (basis R s)) = 0
    rw [dt_sum,map_sum]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [map_smul,ha _ (K.down h₁ (Finset.erase_subset w s)) ?_ ?_,smul_zero]
    · have := Finset.card_pos.mpr ⟨w,hw⟩
      rw [Finset.card_erase_of_mem hw]; omega
    · exact fun g => h₃ (hU.up _ g s h₁ (Finset.erase_subset w s))

lemma co_mono {K : Complex V} {n : ℕ} {U U' : Set (Finset V)} {hU : Up K U} {hU' : Up K U'}
    (h : U ⊆ U') : co R K n hU ≤ co R K n hU' := fun _ _ ha s h₁ h₂ h₃ => ha s h₁ h₂ fun g => h₃ (h g)
lemma sA_mono {L L' : Complex (Fl V)} (h : L.faces ⊆ L'.faces) : sA R L ≤ sA R L' :=
  fun k => sc_mono h k

lemma none_left {C : Cx.{0} R} {P Q : Sub C} {k : ℕ} (h : P.S k ≤ Q.S k) :
    Subsingleton (H P Q k) := by
  suffices ∀ x : H P Q k, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨z,hz,rfl⟩ := rep x
  exact (cls_zero _).mpr (Submodule.mem_sup_right (h (Z_le hz)))

section filtration
variable {K : Complex V} {n : ℕ} {c : E R V} (hc : d R c = 0) (hK : c ∈ SC R K (n+1))

include hK in
lemma cs_in {m : ℕ} {s : Finset V} (hs : s ∈ K.faces) (hm : s.card + m = n+1) :
    cs c (basis R s) ∈ SC R (lk K s) m := cs_link hs (by
  rw [show m + s.card = n+1 by omega]; exact hK)

include hK in
lemma theta_in {U : Set (Finset V)} (hU : Up K U) : Into (Tht n hc) (co R K n hU) (sA R (ch K U)) := by
  intro k (a : E R V →ₗ[R] R) ha
  cases k with
  | zero => exact Submodule.zero_mem _
  | succ m =>
    change theta n c m a ∈ SC R (ch K U) (m+1)
    rw [theta_apply]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hm := (Finset.mem_filter.mp hs).2
    by_cases h : s ∈ K.faces
    · by_cases g : s ∈ U
      · refine Submodule.smul_mem _ _ (Arche.Lessons.Simplicial.Boundary.monoC ?_
          (G_in m h (hU.ne s g) (cs_in hK h hm)))
        exact fun e he => ⟨he.1,fun σ hσ => hU.up s g _ (he.1.1 σ hσ).1 (he.2 σ hσ)⟩
      · rw [ha s h (by omega) g,zero_smul]; exact Submodule.zero_mem _
    · rw [cs_off h hK,map_zero,smul_zero]; exact Submodule.zero_mem _

variable (M : Manifold (sp K) n)
  (cards : ∀ s ∈ K.faces, s.card ≤ n+1)
  (tops : ∀ s ∈ K.faces, s.Nonempty → ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n+1)
  (units : ∀ t ∈ K.faces, t.card = n+1 → IsUnit ((basis R).repr c t))
  {U : Set (Finset V)} (hU : Up K U) {σ : Finset V} (hσ : σ ∈ K.faces) (hn : σ ∉ U)
  (hU' : Up K (insert σ U))

include M hU hσ hn hU' in
/-- Step 3: the homology of a layer. -/
lemma layer {k : ℕ} (hk : σ.card = k+1) (i : ℕ) :
    (i+k = n → Nonempty (H (sA R (ch K (insert σ U))) (sA R (ch K U)) (i+1) ≃ₗ[R] R)) ∧
    (i+k ≠ n → Subsingleton (H (sA R (ch K (insert σ U))) (sA R (ch K U)) (i+1))) := by
  have ne := hU'.ne σ (.inl rfl)
  have : Nonempty V := ⟨ne.choose⟩
  have p₁ (c : Finset (Fl V)) : c ∈ (ch K U).faces ↔
      c ∈ (ch K (insert σ U)).faces ∧ ¬ {mk σ} ⊆ c := by
    constructor
    · exact fun h => ⟨ch_mono (Set.subset_insert _ _) h,fun g => hn (h.2 (mk σ) (g (Finset.mem_singleton_self _)))⟩
    · refine fun h => ⟨h.1.1,fun τ hτ => (h.1.2 τ hτ).resolve_left fun e => h.2 ?_⟩
      rw [Finset.singleton_subset_iff,← e]; exact hτ
  have p₂ (c : Finset (Fl V)) : c ∈ (rim K σ).faces ↔
      Disjoint {mk σ} c ∧ {mk σ} ∪ c ∈ (ch K (insert σ U)).faces := by
    constructor
    · intro h
      refine ⟨Finset.disjoint_singleton_left.mpr fun g => (h.2 _ g).2 (Finset.Subset.refl _),?_,?_⟩
      · rw [← Finset.insert_eq]
        exact (cov_insert hσ ne ⟨h.1,fun τ hτ => (h.2 τ hτ).1⟩).1
      · intro τ hτ
        rcases Finset.mem_union.mp hτ with g|g
        · exact .inl (by rw [Finset.mem_singleton.mp g]; rfl)
        · exact hU'.up σ (.inl rfl) _ (h.1.1 τ g).1 (h.2 τ g).1
    · rintro ⟨h,g⟩
      refine ⟨(bar K).down g.1 Finset.subset_union_right,fun τ hτ => ?_⟩
      have τ' := Finset.mem_union_right {mk σ} hτ
      have a : un τ ≠ σ := fun e => Finset.disjoint_singleton_left.mp h (by rw [← e]; exact hτ)
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,a.symm⟩
      refine (g.1.2 τ τ' (mk σ) (by simp)).resolve_left fun q => hn ?_
      exact hU.up _ ((g.2 τ τ').resolve_left a) σ hσ q
  obtain ⟨e₁,_⟩ := link_iso (R := R) p₁ p₂ (k := 0) (Finset.card_singleton _) i
  obtain ⟨e₂⟩ := rim_iso (R := R) hσ i
  let e₃ := LinearEquiv.ofBijective _ (last_bij (R := R) (lk K σ) (none _) (none _)
    (.inl ⟨rfl,rfl⟩) (fun k x hx => by
      rw [show x = 0 from (Submodule.mem_bot R).mp hx]
      exact (congrArg (· ∈ _) (map_zero ((star R last).f k))).mpr (Submodule.zero_mem _)) i)
  -- Without the augmentation nothing changes in the quotient.
  have e₄ : Nonempty (H (sc R (ch K (insert σ U))) (sc R (ch K U)) (i+1) ≃ₗ[R]
      H (sA R (ch K (insert σ U))) (sA R (ch K U)) (i+1)) := by
    have gen : ∀ (Z₁ Z₂ B₁ B₂ : Submodule R (E R (Fl V))), Z₁ = Z₂ → B₁ = B₂ →
        Nonempty ((Z₁ ⧸ B₁.comap Z₁.subtype) ≃ₗ[R] (Z₂ ⧸ B₂.comap Z₂.subtype)) := by
      rintro Z₁ _ B₁ _ rfl rfl; exact ⟨LinearEquiv.refl _ _⟩
    refine gen _ _ _ _ ?_ rfl
    ext x
    refine and_congr_right fun hx => ?_
    cases i with
    | zero =>
      refine ⟨fun _ => Submodule.zero_mem ((sA R (ch K U)).S 0),fun _ => ?_⟩
      have := (sc R (ch K (insert σ U))).cl 0 x hx
      rw [← pt_low] at this
      exact sc_mono (pt_le _) 0 this
    | succ i => exact Iff.rfl
  let f := ((e₁.symm.trans e₂).trans e₃)
  obtain ⟨a,b⟩ := link (R := R) M hσ hk i
  constructor
  · intro h; exact ⟨(e₄.some.symm.trans f).trans (a h).some⟩
  · intro h; have := b h; exact (e₄.some.symm.trans f).injective.subsingleton

include M cards tops units hU hσ hn hU' in
/-- Steps 3 and 4: `z_σ` generates the homology of the layer, so `Θ` is an isomorphism there. -/
theorem step (j : ℕ) :
    Bijective (map (Tht n hc) (theta_in hc hK hU') (theta_in hc hK hU) j) := by
  have ne := hU'.ne σ (.inl rfl)
  obtain ⟨k,hk⟩ : ∃ k, σ.card = k+1 := ⟨σ.card-1,by have := ne.card_pos; omega⟩
  have triv {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      (f : A →ₗ[R] B) (h : Subsingleton A) (h' : Subsingleton B) : Bijective f :=
    ⟨fun _ _ _ => h.elim _ _,fun y => ⟨0,h'.elim _ _⟩⟩
  cases j with
  | zero =>
    refine triv _ (none_left fun a ha s h₁ h₂ _ => ?_) (none_left ?_)
    · have := cards s h₁; omega
    · exact fun x hx => sc_mono (pt_le _) 0 ((pt_low (ch K (insert σ U))).symm.le hx)
  | succ m =>
  by_cases hm : m+k = n
  swap
  · refine triv _ (none_left fun a ha s h₁ h₂ h₃ => ha s h₁ h₂ ?_)
      ((layer M hU hσ hn hU' hk m).2 hm)
    rintro (rfl|g)
    · omega
    · exact h₃ g
  have hcard : σ.card + m = n+1 := by omega
  let z : E R (Fl V) := G m σ (cs c (basis R σ))
  let a₀ : E R V →ₗ[R] R := (basis R).coord σ
  have a₀z : theta n c m a₀ = z := by
    rw [theta_apply,Finset.sum_eq_single σ]
    · simp [a₀,z]
    · intro s _ h; simp [a₀,Ne.symm h]
    · intro h; exact absurd (by simpa using hcard) h
  have ha₀ : a₀ ∈ Z (co R K n hU') (co R K n hU) (m+1) := by
    refine ⟨fun s h₁ _ h₃ => ?_,fun s h₁ h₂ h₃ => ?_⟩
    · have : s ≠ σ := fun e => h₃ (.inl e)
      simp [a₀,this]
    · change a₀ (dt R V (basis R s)) = 0
      rw [dt_sum,map_sum]
      refine Finset.sum_eq_zero fun w hw => ?_
      have : s.erase w ≠ σ := fun e => by
        rcases hU'.up σ (.inl rfl) s h₁ (e ▸ Finset.erase_subset w s) with g|g
        · rw [g] at h₂; omega
        · exact h₃ g
      simp [a₀,this]
  have hz : z ∈ Z (sA R (ch K (insert σ U))) (sA R (ch K U)) (m+1) :=
    a₀z ▸ (theta_in hc hK hU').Z (theta_in hc hK hU) ha₀
  have rel (a : E R V →ₗ[R] R) (ha : a ∈ (co R K n hU').S (m+1)) :
      theta n c m a - a (basis R σ) • z ∈ SC R (ch K U) (m+1) := by
    rw [theta_apply,← Finset.add_sum_erase _ _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ σ,hcard⟩),add_sub_cancel_left]
    refine Submodule.sum_mem _ fun s hs => ?_
    obtain ⟨hs',hs⟩ := Finset.mem_erase.mp hs
    have hm := (Finset.mem_filter.mp hs).2
    by_cases h : s ∈ K.faces
    · by_cases g : s ∈ U
      · refine Submodule.smul_mem _ _ (Arche.Lessons.Simplicial.Boundary.monoC ?_
          (G_in m h (hU.ne s g) (cs_in hK h hm)))
        exact fun e he => ⟨he.1,fun σ hσ => hU.up s g _ (he.1.1 σ hσ).1 (he.2 σ hσ)⟩
      · rw [ha s h (by omega) (fun q => q.elim hs' g),zero_smul]; exact Submodule.zero_mem _
    · rw [cs_off h hK,map_zero,smul_zero]; exact Submodule.zero_mem _
  -- There are no simplices of dimension greater than `n - p` in `D(σ)`.
  have none_above : SC R (ch K (insert σ U)) (m+2) ≤ SC R (ch K U) (m+2) := by
    refine sc_into (f := LinearMap.id) fun e he hc => basis_sc ⟨he.1,fun τ hτ => ?_⟩ hc
    refine (he.2 τ hτ).resolve_left fun q => ?_
    have inj : Set.InjOn (fun τ : Fl V => (un τ).card) e := fun ρ hρ ρ' hρ' h => by
      rcases he.1.2 ρ hρ ρ' hρ' with g|g
      · exact congrArg mk (Finset.eq_of_subset_of_card_le g (le_of_eq h.symm))
      · exact (congrArg mk (Finset.eq_of_subset_of_card_le g (le_of_eq h))).symm
    have : e.card ≤ (Finset.Icc (k+1) (n+1)).card := by
      refine Finset.card_le_card_of_injOn _ (fun ρ hρ => ?_) inj
      refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_,cards _ (he.1.1 ρ hρ).1⟩)
      rw [← hk]
      rcases he.1.2 τ hτ ρ hρ with g|g
      · rw [q] at g; exact Finset.card_le_card g
      · rcases he.2 ρ hρ with h|h
        · exact (congrArg Finset.card h).symm.le
        · rw [q] at g; exact absurd (hU.up _ h σ hσ g) hn
    rw [Nat.card_Icc] at this
    omega
  -- The coefficient of one simplex of `D(σ)`.
  obtain ⟨t,ht,st,tc⟩ := tops σ hσ ne
  let l := ordered (t \ σ)
  have ll : l.length = m := by
    rw [ordered_length,Finset.card_sdiff_of_subset st]; omega
  obtain ⟨f,hf⟩ := cs_lin (R := R) (word R (flag σ l))
  let φ : E R (Fl V) →ₗ[R] R := aug R (Fl V) ∘ₗ f
  have φz : IsUnit (φ z) := by
    have := G_coef (R := R) l hσ ne (ordered_nodup _) (fun v hv g => by
      rw [← List.mem_toFinset,ordered_set] at hv
      exact (Finset.mem_sdiff.mp hv).2 g) (by
        rwa [ordered_set,Finset.union_sdiff_of_subset st]) (x := cs c (basis R σ))
        (by rw [ll]; exact cs_in hK hσ hcard)
    rw [ll,← cs_mul,← canonical,(sgn_spec (R := R) st).2,map_smul,map_smul,top_coef hK tc] at this
    change IsUnit (aug R (Fl V) (f z))
    rw [← hf,this]
    exact (IsUnit.of_mul_eq_one _ (sgn_spec (R := R) st).1).mul (units t ht tc)
  have φQ (y : E R (Fl V)) (hy : y ∈ SC R (ch K U) (m+1)) : φ y = 0 := by
    change aug R (Fl V) (f y) = 0
    rw [← hf]
    obtain ⟨w,hw⟩ : ∃ w, word R (flag σ l) = vtx R (mk σ) * w := by cases l <;> exact ⟨_,rfl⟩
    obtain ⟨g,hg⟩ := cs_lin (R := R) w
    rw [hw,cs_mul,cs_vtx,ct_miss (v := mk σ) (K := ch K U) (fun e he q => hn (he.2 _ q)) hy,hg,map_zero,map_zero]
  have φB (y : E R (Fl V)) (hy : y ∈ B (sA R (ch K (insert σ U))) (sA R (ch K U)) (m+1)) :
      φ y = 0 := by
    obtain ⟨(x : E R (Fl V)),hx,(q : E R (Fl V)),hq,e⟩ := mem_B.mp hy
    replace e : d R x + q = y := e
    rw [← e,map_add,φQ q hq,add_zero]
    exact φQ _ (d_mem R (none_above hx))
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨(a : E R V →ₗ[R] R),ha,rfl⟩ := rep x
    have h := φB (theta n c m a) ((cls_zero _).mp hx)
    have h' := φQ _ (rel a (Z_le ha))
    rw [map_sub,h,map_smul,zero_sub,neg_eq_zero,smul_eq_mul] at h'
    have h₀ : a (basis R σ) = 0 := φz.mul_left_eq_zero.mp h'
    refine (cls_zero _).mpr (Submodule.mem_sup_right fun s h₁ h₂ h₃ => ?_)
    by_cases g : s = σ
    · rw [g]; exact h₀
    · exact Z_le ha s h₁ h₂ fun q => q.elim g h₃
  · intro y
    obtain ⟨e⟩ := (layer (R := R) M hU hσ hn hU' hk m).1 hm
    obtain ⟨(g : E R (Fl V)),hg,hg'⟩ := rep (e.symm 1)
    let u := e (cls (C := Am R V) hz)
    have hu : cls (C := Am R V) hz = u • cls (C := Am R V) hg := by
      rw [← hg',← map_smul,smul_eq_mul,mul_one,LinearEquiv.symm_apply_apply]
    have hu' : φ z = u * φ g := by
      have q : (z - u • g : E R (Fl V)) ∈ B (sA R (ch K (insert σ U))) (sA R (ch K U)) (m+1) :=
        (cls_eq (C := Am R V) hz (Submodule.smul_mem _ u hg)).mp hu
      have := φB _ q
      rwa [map_sub,map_smul,sub_eq_zero] at this
    have unit : IsUnit u := isUnit_of_mul_isUnit_left (hu' ▸ φz)
    obtain ⟨v,hv⟩ := unit.exists_left_inv
    refine ⟨(e y * v) • cls (C := Co R V) ha₀,?_⟩
    have im : map (Tht n hc) (theta_in hc hK hU') (theta_in hc hK hU) (m+1)
        (cls (C := Co R V) ha₀) = cls (C := Am R V) hz := Small.cls_congr _ _ a₀z
    rw [map_smul,im]
    apply e.injective
    rw [map_smul,smul_eq_mul,mul_assoc]
    change e y * (v * u) = e y
    rw [hv,mul_one]
end filtration
end Arche.Lessons.Singular.Layer
