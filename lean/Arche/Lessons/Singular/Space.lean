import Mathlib
import Arche.Lessons.Singular.Excision
import Arche.Lessons.Simplicial.Cone

/-! The space `|K|` of a finite simplicial complex, and the topological half of Step 1 of
top.singular.simplicial.proof: one simplex `s` that is contained in no other one is pushed off its
centre and then cut out. As in `Arche.Lessons.Simplicial.Chains` a complex contains the empty face. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Space
open Pairs Chains Arche.Lessons.Singular.Small Arche.Lessons.Singular.Homotopy Function
open Arche.Lessons.Simplicial.Chains (Complex simplex)
open scoped ContinuousMap
universe v
variable {R : Type v} [CommRing R] {V : Type} [Fintype V] [LinearOrder V]

/-- All functions `x : V → ℝ` with `x ≥ 0` and the sum `1`. -/
def full (V : Type) [Fintype V] : Set (V → ℝ) := {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1}

lemma convex_full : Convex ℝ (full V) := by
  intro s hs t ht a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hs.1 i)) (mul_nonneg hb (ht.1 i)),?_⟩
  simp [Finset.sum_add_distrib,← Finset.mul_sum,hs.2,ht.2,hab]

/-- The set where `x` is positive. -/
def supp (x : full V) : Finset V := Finset.univ.filter fun v => 0 < x.1 v
@[simp] lemma mem_supp {x : full V} {v : V} : v ∈ supp x ↔ 0 < x.1 v := by simp [supp]
lemma not_supp {x : full V} {v : V} : v ∉ supp x ↔ x.1 v = 0 := by
  rw [mem_supp,not_lt]; exact ⟨fun h => le_antisymm h (x.2.1 v),fun h => h.le⟩

lemma supp_ne (x : full V) : (supp x).Nonempty := by
  by_contra h
  have : ∀ v, x.1 v = 0 := fun v => not_supp.mp fun hv => h ⟨v,hv⟩
  have := x.2.2
  simp_all

/-- The space `|K|`. -/
def sp (K : Complex V) : Set (full V) := {x | supp x ∈ K.faces}

lemma sp_mono {K L : Complex V} (h : L.faces ⊆ K.faces) : sp L ⊆ sp K := fun _ g => h g

/-- `|K|` without its simplices in general position is closed. -/
lemma closed_sp (K : Complex V) : IsClosed (sp K) := by
  have : sp K = ⋃ t ∈ K.faces, {x : full V | ∀ v ∉ t, x.1 v = 0} := by
    ext x
    simp only [sp,Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨_,h,fun v hv => not_supp.mp hv⟩
    · rintro ⟨t,ht,h⟩
      exact K.down ht fun v hv => by
        by_contra g
        exact (mem_supp.mp hv).ne' (h v g)
  rw [this]
  refine (Set.toFinite K.faces).isClosed_biUnion fun t _ => ?_
  have : {x : full V | ∀ v ∉ t, x.1 v = 0} = ⋂ v, ⋂ (_ : v ∉ t), {x : full V | x.1 v = 0} := by
    ext; simp
  rw [this]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply v).comp continuous_subtypeVal) continuous_const

/-! ### The complex without one maximal simplex -/
variable {K : Complex V} {s : Finset V}

/-- `s` is a simplex that is contained in no other one. -/
structure Top (K : Complex V) (s : Finset V) : Prop where
  ne : s.Nonempty
  mem : s ∈ K.faces
  max : ∀ t ∈ K.faces, s ⊆ t → t = s

/-- `L = K \ {s}`. -/
def drop (h : Top K s) : Complex V where
  faces := {t | t ∈ K.faces ∧ t ≠ s}
  empty := ⟨K.empty,h.ne.ne_empty.symm⟩
  down := fun {t _} ht hu => ⟨K.down ht.1 hu,fun e => ht.2 (h.max t ht.1 (e ▸ hu))⟩

/-- The smallest coordinate at the corners of `s`. -/
def low (h : s.Nonempty) (x : full V) : ℝ := s.inf' h x.1
lemma low_le (h : s.Nonempty) (x : full V) {v : V} (hv : v ∈ s) : low h x ≤ x.1 v :=
  Finset.inf'_le _ hv
lemma low_nonneg (h : s.Nonempty) (x : full V) : 0 ≤ low h x :=
  Finset.le_inf' _ _ fun v _ => x.2.1 v
lemma low_attained (h : s.Nonempty) (x : full V) : ∃ v ∈ s, x.1 v = low h x := by
  obtain ⟨v,hv,e⟩ := Finset.exists_mem_eq_inf' h x.1
  exact ⟨v,hv,e.symm⟩
lemma low_pos (h : s.Nonempty) (x : full V) : 0 < low h x ↔ s ⊆ supp x := by
  rw [low,Finset.lt_inf'_iff]
  exact ⟨fun g v hv => mem_supp.mpr (g v hv),fun g v hv => mem_supp.mp (g hv)⟩
lemma continuous_low (h : s.Nonempty) : Continuous (low h) := by
  unfold low
  exact Continuous.finset_inf'_apply h fun v _ => (continuous_apply v).comp continuous_subtypeVal

/-- The centre `b` of the simplex `s`. -/
def mid (h : s.Nonempty) : full V := ⟨fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0,
  fun v => by dsimp only; split_ifs <;> positivity,by
    have : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.card_ne_zero
    simp [this]⟩

lemma supp_mid (h : s.Nonempty) : supp (mid h) = s := by
  ext v
  have : 0 < (s.card : ℝ) := Nat.cast_pos.mpr h.card_pos
  rw [mem_supp]
  by_cases hv : v ∈ s <;> simp [mid,hv,this]

/-- `1 - (n+1)m` is positive except at the centre. -/
lemma room (h : s.Nonempty) (x : full V) (hx : x ≠ mid h) : 0 < 1 - s.card * low h x := by
  have c : 0 < (s.card : ℝ) := Nat.cast_pos.mpr h.card_pos
  have h₁ : s.card * low h x ≤ ∑ v ∈ s, x.1 v := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun v hv => low_le h x hv
  have h₂ : ∑ v ∈ s, x.1 v ≤ 1 := by
    rw [← x.2.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun v _ _ => x.2.1 v
  refine lt_of_le_of_ne (by linarith) fun e => hx ?_
  -- In the case of equality all coordinates agree.
  have e₁ : ∑ v ∈ s, (x.1 v - low h x) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]; linarith
  have e₂ := (Finset.sum_eq_zero_iff_of_nonneg fun v hv => sub_nonneg.mpr (low_le h x hv)).mp e₁
  have e₃ : ∑ v ∈ sᶜ, x.1 v = 0 := by
    have := Finset.sum_add_sum_compl s x.1
    rw [x.2.2] at this; linarith
  have e₄ := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => x.2.1 v).mp e₃
  apply Subtype.ext
  funext v
  change x.1 v = if v ∈ s then _ else _
  split_ifs with hv
  · rw [sub_eq_zero.mp (e₂ v hv)]
    exact eq_inv_of_mul_eq_one_right (a := (s.card:ℝ)) (by linarith)
  · exact e₄ v (by simpa using hv)

/-- The point of the border on the ray from the centre through `x`. -/
def out (h : s.Nonempty) (x : {x : full V // x ≠ mid h}) : full V :=
  ⟨fun v => (x.1.1 v - if v ∈ s then low h x.1 else 0) / (1 - s.card * low h x.1),
    fun v => div_nonneg (by
      split_ifs with hv
      · exact sub_nonneg.mpr (low_le h x.1 hv)
      · simpa using x.1.2.1 v) (room h x.1 x.2).le,by
    rw [← Finset.sum_div,Finset.sum_sub_distrib,x.1.2.2]
    simp [(room h x.1 x.2).ne']⟩

lemma continuous_out (h : s.Nonempty) : Continuous (out h) := by
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  have l : Continuous fun x : {x : full V // x ≠ mid h} => low h x.1 :=
    (continuous_low h).comp continuous_subtypeVal
  have q : Continuous fun x : {x : full V // x ≠ mid h} => if v ∈ s then low h x.1 else 0 := by
    split_ifs
    · exact l
    · exact continuous_const
  refine Continuous.div ?_ (continuous_const.sub (continuous_const.mul l)) fun x => (room h x.1 x.2).ne'
  refine Continuous.sub ((continuous_apply v).comp
    (continuous_subtypeVal.comp continuous_subtypeVal)) ?_
  exact q

lemma out_zero (h : s.Nonempty) (x) : ∃ v ∈ s, (out h x).1 v = 0 := by
  obtain ⟨v,hv,e⟩ := low_attained h x.1
  exact ⟨v,hv,by simp [out,hv,e]⟩

lemma out_supp (h : s.Nonempty) (x) : supp (out h x) ⊆ supp x.1 := by
  intro v hv
  rw [mem_supp] at hv ⊢
  have := (div_pos_iff_of_pos_right (room h x.1 x.2)).mp hv
  have hl := low_nonneg h x.1
  split_ifs at this <;> linarith

lemma out_fix (h : s.Nonempty) (x) (g : ¬ s ⊆ supp x.1) : out h x = x.1 := by
  have : low h x.1 = 0 := le_antisymm (not_lt.mp fun p => g ((low_pos h x.1).mp p))
    (low_nonneg h x.1)
  apply Subtype.ext
  funext v
  simp [out,this]

/-- The segment from `x` to `y`. -/
def seg (a : unitInterval) (x y : full V) : full V :=
  ⟨(1 - (a:ℝ)) • x.1 + (a:ℝ) • y.1,
    convex_full x.2 y.2 (sub_nonneg.mpr a.2.2) a.2.1 (by ring)⟩
lemma supp_seg (a) (x y : full V) (h : supp y ⊆ supp x) : supp (seg a x y) ⊆ supp x := by
  intro v hv
  by_contra g
  have e : x.1 v = 0 := not_supp.mp g
  have e' : y.1 v = 0 := not_supp.mp fun q => g (h q)
  rw [mem_supp] at hv
  simp [seg,e,e'] at hv

/-- On the segment from `x` to the border the centre is not met: `x` is a combination of the
centre and of the border point. -/
lemma seg_ne (h : s.Nonempty) (a) (x) : seg a x.1 (out h x) ≠ mid h := by
  intro e
  obtain ⟨v,hv,hz⟩ := out_zero h x
  -- Compare the values at `v`, where the border point is `0`, with the smallest coordinate.
  have c : 0 < (s.card : ℝ) := Nat.cast_pos.mpr h.card_pos
  have r := room h x.1 x.2
  have ev := congrFun (congrArg Subtype.val e) v
  have l : x.1.1 v = low h x.1 := by
    simp only [out,hv,ite_true] at hz
    have := (div_eq_zero_iff.mp hz).resolve_right r.ne'
    linarith
  simp only [seg,mid,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz,hv,ite_true,l,mul_zero,
    add_zero] at ev
  have : (1 - (a:ℝ)) * (s.card * low h x.1) = 1 := by
    rw [mul_left_comm,ev,mul_inv_cancel₀ c.ne']
  nlinarith [a.2.1,a.2.2,low_nonneg h x.1,mul_nonneg c.le (low_nonneg h x.1)]

/-! ### Step 1 -/

/-- `|K|` without the centre of `s`. -/
def pun (K : Complex V) (h : s.Nonempty) : Set (full V) := sp K \ {mid h}

section away
variable {L : Complex V} (hs : s.Nonempty) (hL : ∀ t, t ∈ L.faces ↔ t ∈ K.faces ∧ ¬ s ⊆ t)
include hL

lemma away_pun : sp L ⊆ pun K hs := fun x hx =>
  ⟨((hL _).mp hx).1,fun e => ((hL _).mp hx).2 (by
    rw [Set.mem_singleton_iff.mp e]; exact (supp_mid hs).symm.subset)⟩

lemma out_mem (x : ↥(pun K hs)) : out hs ⟨x.1,x.2.2⟩ ∈ sp L := by
  refine (hL _).mpr ⟨K.down x.2.1 (out_supp _ _),fun e => ?_⟩
  obtain ⟨v,hv,hz⟩ := out_zero hs ⟨x.1,x.2.2⟩
  exact not_supp.mpr hz (e hv)

/-- `|K| \ {b}` is deformed along the rays from `b` to the space of the simplices that do not
contain `s`; this space is held fixed. -/
def push_out : ↥(sp L) ≃ₕ ↥(pun K hs) where
  toFun := incl (away_pun hs hL)
  invFun := ⟨fun x => ⟨out hs ⟨x.1,x.2.2⟩,out_mem hs hL x⟩,
    Continuous.subtype_mk ((continuous_out hs).comp (by fun_prop)) _⟩
  left_inv := by
    convert ContinuousMap.Homotopic.refl _
    ext x : 1
    exact Subtype.ext (out_fix hs ⟨x.1,_⟩ ((hL _).mp x.2).2).symm
  right_inv := ⟨{
      toFun := fun p => ⟨seg (unitInterval.symm p.1) p.2.1 (out hs ⟨p.2.1,p.2.2.2⟩),
        K.down p.2.2.1 (supp_seg _ _ _ (out_supp _ _)),seg_ne _ _ ⟨p.2.1,p.2.2.2⟩⟩
      continuous_toFun := by
        have o : Continuous fun p : unitInterval × ↥(pun K hs) =>
            (out hs ⟨p.2.1,p.2.2.2⟩).1 :=
          continuous_subtypeVal.comp ((continuous_out hs).comp (by fun_prop))
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        fun_prop
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext v; simp [seg]
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext v; simp [seg] }⟩

variable (R) in
/-- The inclusion of `(|K|,|L|)` into `(|K|,|K| \ {b})` gives isomorphisms. -/
lemma to_pun (k : ℕ) : Bijective (inc (le_refl (within R (sp K)))
    (within_mono (R := R) (away_pun hs hL)) k) := by
  have hp : pun K hs ⊆ sp K := Set.sdiff_subset
  have h₁ (k) : Bijective (inc (within_mono (R := R) (away_pun hs hL)) (le_refl (none _)) k) := by
    have a := sub_bij_red (R := R) (sp L) k
    have b := sub_bij_red (R := R) (pun K hs) k
    have c := partB_red (R := R) (push_out hs hL) k
    refine (Bijective.of_comp_iff _ a).mp ?_
    convert b.comp c using 1
    funext x
    obtain ⟨z,hz,rfl⟩ := rep x
    exact cls_congr _ _ (push_comp (val (pun K hs)) (incl (away_pun hs hL)) k z).symm
  exact five_rel (Hom.id (Sing R (full V))) (P := within R (sp K)) (P' := within R (sp K))
    (Q := none _) (Q' := none _) (into_id (le_refl _)) (into_id (within_mono (away_pun hs hL)))
    (into_id (le_refl _)) (within_mono (sp_mono fun t g => ((hL t).mp g).1)) (none_le _)
    (within_mono hp) (none_le _) h₁ (inc_id _ _) k
end away

lemma drop_iff (h : Top K s) (t : Finset V) : t ∈ (drop h).faces ↔ t ∈ K.faces ∧ ¬ s ⊆ t :=
  and_congr_right fun ht => not_congr ⟨fun e => e.symm.subset,h.max t ht⟩
lemma drop_pun (h : Top K s) : sp (drop h) ⊆ pun K h.ne := away_pun h.ne (drop_iff h)

/-- The points of the open simplex. -/
def inner (s : Finset V) : Set (full V) := {x | supp x = s}
lemma inner_sp (h : Top K s) : inner s ⊆ sp K := fun x hx => by
  change supp x ∈ K.faces
  rw [show supp x = s from hx]; exact h.mem
lemma inner_pun (h : Top K s) : inner s \ {mid h.ne} ⊆ pun K h.ne :=
  fun _ hx => ⟨inner_sp h hx.1,hx.2⟩

variable (R) in
/-- Cutting out `|L|` leaves the open simplex and the same set without `b`. -/
lemma cut_out (h : Top K s) (k : ℕ) : Bijective (inc
    (within_mono (R := R) (inner_sp h)) (within_mono (R := R) (inner_pun h)) k) := by
  let P := sp K
  let Z : Set P := val P ⁻¹' sp (drop h)
  let A : Set P := val P ⁻¹' pun K h.ne
  have hZ : closure Z ⊆ interior A := by
    have cz : IsClosed Z := (closed_sp _).preimage continuous_subtypeVal
    rw [cz.closure_eq]
    have : A = (val P ⁻¹' {mid h.ne})ᶜ := by
      ext x; exact ⟨fun g => g.2,fun g => ⟨x.2,g⟩⟩
    have co : IsClosed (val P ⁻¹' {mid h.ne}) := isClosed_singleton.preimage continuous_subtypeVal
    rw [this,co.isOpen_compl.interior_eq,← this]
    exact Set.preimage_mono (drop_pun h)
  -- Compare the space `|K|` with the subcomplexes of the chains in the surrounding space.
  have e := excise (R := R) hZ k
  have onto {B : Set P} {B' : Set (full V)} (g : ∀ x ∈ B', ∃ q : x ∈ P, (⟨x,q⟩ : P) ∈ B) (k) :=
    val_surj (R := R) g k
  have a : Bijective (map (push R (val P)) (P := within R Zᶜ) (Q := within R (Zᶜ ∩ A))
      (P' := within R (inner s)) (Q' := within R (inner s \ {mid h.ne}))
      (push_into _ fun x hx => by
        by_contra g; exact hx ⟨x.2,g⟩)
      (push_into _ fun x hx => ⟨by by_contra g; exact hx.1 ⟨x.2,g⟩,hx.2.2⟩) k) :=
    bij_of_image _ _ _ (val_inj P)
      (onto (B := Zᶜ) (B' := inner s) fun x hx => ⟨inner_sp h hx,fun g => g.2 hx⟩)
      (onto (B := Zᶜ ∩ A) (B' := inner s \ {mid h.ne}) fun x hx => ⟨inner_sp h hx.1,fun g => g.2 hx.1,inner_pun h hx⟩) k
  have b := sub_bij (R := R) (S := P) (A := A) (B := pun K h.ne) (fun _ g => g)
    (fun x g => ⟨g.1,g⟩) k
  refine (Bijective.of_comp_iff _ a).mp ?_
  convert b.comp e using 1
  funext x
  obtain ⟨z,hz,rfl⟩ := rep x
  rfl

lemma top_simplex (h : s.Nonempty) : Top (simplex s) s :=
  ⟨h,Finset.Subset.refl s,fun _ g f => Finset.Subset.antisymm g f⟩

lemma pun_mono (h : Top K s) : pun (simplex s) h.ne ⊆ pun K h.ne :=
  fun _ hx => ⟨K.down h.mem hx.1,hx.2⟩

variable (R) in
/-- Step 1: `H(|s|,|∂s|) → H(|K|,|L|)` is an isomorphism. -/
theorem one_simplex (h : Top K s) (k : ℕ) : Bijective (inc
    (within_mono (R := R) (sp_mono (K := K) (L := simplex s) fun _ g => K.down h.mem g))
    (within_mono (R := R) (sp_mono (K := drop h) (L := drop (top_simplex h.ne))
      fun _ g => ⟨K.down h.mem g.1,g.2⟩)) k) := by
  have a := cut_out R h k
  have b := cut_out R (top_simplex h.ne) k
  -- `(|s|,|s| \ {b}) → (|K|,|K| \ {b})`
  have c : Bijective (inc
      (within_mono (R := R) (sp_mono (K := K) (L := simplex s) fun _ g => K.down h.mem g))
      (within_mono (R := R) (pun_mono h)) k) := by
    refine (Bijective.of_comp_iff _ b).mp ?_
    convert a using 1
    funext x
    obtain ⟨z,hz,rfl⟩ := rep x
    rfl
  refine (Bijective.of_comp_iff' (to_pun R h.ne (drop_iff h) k) _).mp ?_
  convert c.comp (to_pun R h.ne (drop_iff (top_simplex h.ne)) k) using 1
  funext x
  obtain ⟨z,hz,rfl⟩ := rep x
  rfl

/-- The space of all faces of a nonempty `s` is convex, so it has no reduced homology. -/
theorem flat (h : s.Nonempty) (k : ℕ) :
    Subsingleton (H (within R (sp (simplex s))) (none _) k) := by
  let Q : Set (V → ℝ) := {x | x ∈ full V ∧ ∀ v ∉ s, x v = 0}
  have hQ : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    exact ⟨convex_full hx.1 hy.1 ha hb hab,fun v hv => by simp [hx.2 v hv,hy.2 v hv]⟩
  have mem (x : full V) : x ∈ sp (simplex s) ↔ ∀ v ∉ s, x.1 v = 0 := by
    change supp x ⊆ s ↔ _
    exact ⟨fun g v hv => not_supp.mp fun q => hv (g q),
      fun g v hv => by by_contra q; exact (mem_supp.mp hv).ne' (g v q)⟩
  let e : ↥(sp (simplex s)) ≃ₜ Q := {
    toFun := fun x => ⟨x.1.1,x.1.2,(mem _).mp x.2⟩
    invFun := fun x => ⟨⟨x.1,x.2.1⟩,(mem _).mpr x.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have := Excision.zero_of_convex (R := R) hQ
    (e ⟨mid h,(supp_mid h).subset⟩) e k
  exact (sub_bij_red (R := R) (sp (simplex s)) k).2.subsingleton
end Arche.Lessons.Singular.Space
