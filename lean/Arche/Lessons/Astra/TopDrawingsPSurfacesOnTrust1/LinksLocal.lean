import Arche.Lessons.Singular.Simplicial

/-! Local homology and the border of the closed star. The augmented chain
complexes use index k for reduced degree k-1. -/
noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.LinksLocal

open Arche.Lessons.Singular
open Chains Pairs Space Theta Function
open Arche.Lessons.Simplicial.Chains (Complex)
open scoped ContinuousMap
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable (R : Type) [Field R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Local (x : X) (k : ℕ) := HRel R X {x}ᶜ k

lemma transport (e : X ≃ₜ Y) (x : X) (y : Y) (he : e x = y) (k : ℕ) :
    Nonempty (Local R x k ≃ₗ[R] Local R y k) := by
  let f := e.toContinuousMap
  let g := e.symm.toContinuousMap
  have hf : Set.MapsTo f {x}ᶜ {y}ᶜ := fun a ha h => ha (e.injective ((show e a = y from h).trans he.symm))
  have hg : Set.MapsTo g {y}ᶜ {x}ᶜ := fun a ha h => ha ((e.apply_symm_apply a).symm.trans
    ((congrArg e (show e.symm a = x from h)).trans he))
  refine ⟨LinearEquiv.ofBijective _ (show Bijective (mapRel R f hf k) from ?_)⟩
  have h₁ : g.comp f = ContinuousMap.id X := ContinuousMap.ext fun a => e.symm_apply_apply a
  have h₂ : f.comp g = ContinuousMap.id Y := ContinuousMap.ext fun a => e.apply_symm_apply a
  exact bijective_iff_has_inverse.mpr ⟨mapRel R g hg k,
    fun z => by rw [Homotopy.mapRel_comp]; simp only [h₁,Homotopy.mapRel_id],
    fun z => by rw [Homotopy.mapRel_comp]; simp only [h₂,Homotopy.mapRel_id]⟩

lemma restrict [T1Space X] (x : X) {U : Set X} (hx : x ∈ interior U) (k : ℕ) :
    Nonempty (Local R x k ≃ₗ[R] Local R (⟨x,interior_subset hx⟩ : U) k) := by
  have cut : closure Uᶜ ⊆ interior ({x}ᶜ : Set X) := by
    rw [closure_compl,isClosed_singleton.isOpen_compl.interior_eq]
    exact Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)
  have e := Small.partC (R := R) cut k
  rw [compl_compl] at e
  have eq : Subtype.val ⁻¹' ({x}ᶜ : Set X) = ({⟨x,interior_subset hx⟩}ᶜ : Set U) := by
    ext a
    exact not_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val (show a = ⟨x,interior_subset hx⟩ from h)⟩
  have i : Nonempty (Local R x k ≃ₗ[R] HRel R U (Subtype.val ⁻¹' {x}ᶜ) k) :=
    ⟨(LinearEquiv.ofBijective _ e).symm⟩
  rwa [eq] at i

def Plane (X : Type) [TopologicalSpace X] :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ Excision.Eu 2)

lemma chart [T1Space X] (h : Plane X) (x : X) (k : ℕ) :
    Nonempty (Local R x k ≃ₗ[R] Local R (0 : Excision.Eu 2) k) := by
  obtain ⟨U,hU,hx,⟨e⟩⟩ := h x
  let z : U := ⟨x,hx⟩
  let g := e.trans (Homeomorph.addRight (-(e z)))
  have hg : g z = 0 := add_neg_cancel _
  exact ⟨(restrict R x (U := U) (hU.interior_eq.symm ▸ hx) k).some.trans
    (transport R g z 0 hg k).some⟩

theorem step1 [T1Space X] (h : Plane X) (x : X) :
    Nonempty (Local R x 2 ≃ₗ[R] R) ∧ ∀ k, k ≠ 2 → Subsingleton (Local R x k) := by
  have m := Excision.space_pair (R := R) 2
  refine ⟨⟨(chart R h x 2).some.trans m.1.some⟩,fun k hk => ?_⟩
  let _ := m.2 k hk
  exact (chart R h x k).some.injective.subsingleton

variable {V : Type} [Fintype V] [LinearOrder V] {K : Complex V} {s : Finset V}

def star (hs : s ∈ K.faces) : Complex V where
  faces := {t | s ∪ t ∈ K.faces}
  empty := by simpa using hs
  down h g := K.down h (Finset.union_subset_union (Finset.Subset.refl _) g)

def border (hs : s ∈ K.faces) (hn : s.Nonempty) : Complex V where
  faces := {t | t ∈ (star hs).faces ∧ ¬ s ⊆ t}
  empty := ⟨(star hs).empty,fun h => hn.ne_empty (Finset.subset_empty.mp h)⟩
  down h g := ⟨(star hs).down h.1 g,fun e => h.2 (e.trans g)⟩

lemma star_sub (hs : s ∈ K.faces) : (star hs).faces ⊆ K.faces :=
  fun _ h => K.down h Finset.subset_union_right

def centre (hs : s ∈ K.faces) (hn : s.Nonempty) : sp K :=
  ⟨mid hn,show supp (mid hn) ∈ K.faces by rwa [supp_mid]⟩

lemma star_local (hs : s ∈ K.faces) (hn : s.Nonempty) (k : ℕ) :
    Nonempty (Local R (centre hs hn) k ≃ₗ[R]
      H (within R (sp (star hs))) (within R (pun (star hs) hn)) (k+1)) := by
  let U : Set (sp K) := Subtype.val ⁻¹' sp (star hs)
  let x := centre hs hn
  have hx : x ∈ interior U := by
    let T : Set (sp K) := {y | 0 < low hn y.val}
    have hT : IsOpen T := isOpen_lt continuous_const ((continuous_low hn).comp continuous_subtypeVal)
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hT.mem_nhds ?_) ?_)
    · exact (low_pos hn x.val).mpr (by simp [x,centre,supp_mid])
    · intro y hy
      change s ∪ supp y.val ∈ K.faces
      rw [Finset.union_eq_right.mpr ((low_pos hn y.val).mp hy)]
      exact y.property
  let e : U ≃ₜ sp (star hs) := {
    toFun := fun y => ⟨y.val.val,y.property⟩
    invFun := fun y => ⟨⟨y.val,sp_mono (star_sub hs) y.property⟩,y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let u : U := ⟨x,interior_subset hx⟩
  have i := (restrict R x hx k).some.trans (transport R e u (e u) rfl k).some
  have b := sub_bij (R := R) (S := sp (star hs)) (A := {e u}ᶜ) (B := pun (star hs) hn)
    (fun y hy => ⟨y.property,fun a => hy (Subtype.ext a)⟩)
    (fun y hy => ⟨hy.1,fun a => hy.2 (congrArg Subtype.val (show (⟨y,hy.1⟩ : sp (star hs)) = e u from a))⟩)
    (k+1)
  exact ⟨i.trans (LinearEquiv.ofBijective _ b)⟩

abbrev Red (K : Complex V) (k : ℕ) := H (sc R K) (none _) k

lemma shift {P A : Sub (Amb R V)} (g : A ≤ P) (k : ℕ)
    (lo : Subsingleton (H P (none _) k)) (hi : Subsingleton (H P (none _) (k+1))) :
    Bijective (con g (none_le _) k) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (exact_right g (none_le _) k x).mp hx
    rw [Subsingleton.elim y 0,map_zero]
  · exact fun y => (exact_left g (none_le _) k y).mp (Subsingleton.elim _ _)

lemma local_border (hs : s ∈ K.faces) (hn : s.Nonempty) (k : ℕ) :
    Nonempty (Local R (centre hs hn) k ≃ₗ[R] Red R (border hs hn) k) := by
  have b : (border hs hn).faces ⊆ (star hs).faces := fun _ h => h.1
  have apex (i : ℕ) : Subsingleton (Red R (star hs) i) := by
    obtain ⟨v,hv⟩ := hn
    refine Simplicial.apex_zero (a := v) (fun t ht => ?_) _
    change s ∪ insert v t ∈ K.faces
    rw [Finset.union_insert,Finset.insert_eq_of_mem (Finset.mem_union_left _ hv)]
    exact ht
  have e := LinearEquiv.ofBijective _ (shift R (sc_mono b) k (apex _) (apex _))
  have a := LinearEquiv.ofBijective _ (Simplicial.partA (R := R) b (k+1))
  have c := LinearEquiv.ofBijective _ (to_pun R (K := star hs) (L := border hs hn)
    hn (fun _ => Iff.rfl) (k+1))
  exact ⟨(star_local R hs hn k).some.trans ((a.trans c).symm.trans e)⟩


/-- Positive diagonal rescaling, followed by normalization, carries any
point of an open simplex to any other without changing any support. -/
def mass (a : V → ℝ) (x : sp K) : ℝ := ∑ v, a v * x.val.val v

lemma mass_pos {a : V → ℝ} (ha : ∀ v, 0 < a v) (x : sp K) : 0 < mass a x := by
  obtain ⟨v,hv⟩ := supp_ne x.val
  exact Finset.sum_pos' (fun w _ => mul_nonneg (ha w).le (x.val.property.1 w))
    ⟨v,Finset.mem_univ _,mul_pos (ha v) (mem_supp.mp hv)⟩

def rescale {a : V → ℝ} (ha : ∀ v, 0 < a v) (x : sp K) : sp K := by
  let y : full V := ⟨fun v => a v * x.val.val v / mass a x,
    fun v => div_nonneg (mul_nonneg (ha v).le (x.val.property.1 v)) (mass_pos ha x).le,
    by rw [← Finset.sum_div]; exact div_self (mass_pos ha x).ne'⟩
  have eq : supp y = supp x.val := by
    ext v
    rw [mem_supp,mem_supp]
    change 0 < a v * x.val.val v / mass a x ↔ _
    rw [lt_div_iff₀ (mass_pos ha x),zero_mul,mul_pos_iff_of_pos_left (ha v)]
  exact ⟨y,show supp y ∈ K.faces by rw [eq]; exact x.property⟩

lemma continuous_rescale {a : V → ℝ} (ha : ∀ v, 0 < a v) :
    Continuous (rescale (K := K) ha) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  change Continuous (fun x : sp K => fun v => a v * x.val.val v / mass a x)
  have c (v) : Continuous (fun x : sp K => a v * x.val.val v) :=
    continuous_const.mul ((continuous_apply v).comp (continuous_subtypeVal.comp continuous_subtypeVal))
  refine continuous_pi fun v => Continuous.div (f := fun x : sp K => a v * x.val.val v)
    (g := fun x => mass a x) (c v) ?_ (fun x => (mass_pos ha x).ne')
  exact continuous_finsetSum _ (fun i _ => c i)

lemma undo {a b : V → ℝ} (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v)
    (inv : ∀ v, b v * a v = 1) (x : sp K) : rescale hb (rescale ha x) = x := by
  have eq (v) : b v * (rescale ha x).val.val v = x.val.val v / mass a x := by
    change b v * (a v * x.val.val v / mass a x) = _
    rw [← mul_div_assoc,← mul_assoc,inv,one_mul]
  have den : mass b (rescale ha x) = 1 / mass a x := by
    change (∑ v, b v * (rescale ha x).val.val v) = _
    simp_rw [eq]
    rw [← Finset.sum_div, x.val.property.2]
  apply Subtype.ext
  apply Subtype.ext
  funext v
  change b v * (rescale ha x).val.val v / mass b (rescale ha x) = _
  rw [eq,den]
  have := (mass_pos ha x).ne'
  field_simp

lemma moving (x y : sp K) (h : supp x.val = supp y.val) :
    ∃ e : sp K ≃ₜ sp K, e x = y := by
  let a := fun v => if v ∈ supp x.val then y.val.val v / x.val.val v else 1
  have ha (v) : 0 < a v := by
    unfold a
    split_ifs with hv
    · exact div_pos (mem_supp.mp (h ▸ hv)) (mem_supp.mp hv)
    · exact one_pos
  have hb (v) : 0 < (a v)⁻¹ := inv_pos.mpr (ha v)
  have f (v) : a v * x.val.val v = y.val.val v := by
    unfold a
    split_ifs with hv
    · exact div_mul_cancel₀ _ (mem_supp.mp hv).ne'
    · rw [not_supp.mp hv,not_supp.mp (show v ∉ supp y.val by rwa [← h]),mul_zero]
  have den : mass a x = 1 := by unfold mass; simp_rw [f]; exact y.val.property.2
  refine ⟨⟨⟨rescale ha,rescale hb,undo ha hb (fun v => inv_mul_cancel₀ (ha v).ne'),
    undo hb ha (fun v => mul_inv_cancel₀ (ha v).ne')⟩,continuous_rescale ha,continuous_rescale hb⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext v
  change a v * x.val.val v / mass a x = _
  rw [den,div_one,f]

theorem step2 (x : sp K) (k : ℕ) :
    Nonempty (Local R x k ≃ₗ[R] Red R (border (s := supp x.val) (K := K) x.property
      (supp_ne x.val)) k) := by
  let hs : supp x.val ∈ K.faces := x.property
  obtain ⟨e,he⟩ := moving x (centre hs (supp_ne x.val)) (supp_mid (supp_ne x.val)).symm
  exact ⟨(transport R e x _ he k).some.trans (local_border R hs (supp_ne x.val) k).some⟩

lemma circle (h : Plane (sp K)) (hs : s ∈ K.faces) (hn : s.Nonempty) :
    Nonempty (Red R (border hs hn) 2 ≃ₗ[R] R) ∧
    ∀ k, k ≠ 2 → Subsingleton (Red R (border hs hn) k) := by
  have m := step1 R h (centre hs hn)
  refine ⟨⟨(local_border R hs hn 2).some.symm.trans m.1.some⟩,fun k hk => ?_⟩
  let _ := m.2 k hk
  exact (local_border R hs hn k).some.surjective.subsingleton

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.LinksLocal
