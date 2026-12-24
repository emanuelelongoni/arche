import Mathlib
import Arche.Lessons.Singular.Layer

/-! Consequences of Step 1 of top.cohomology.duality-all-dimensions.proof: the dimensions of the
simplices and the cycle modulo two; and the induction of Step 4. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Fundamental
open Pairs Theta Space Arche.Lessons.Singular.Simplicial Arche.Lessons.Singular.Barycentric
open Arche.Lessons.Singular.Link Arche.Lessons.Singular.Local Arche.Lessons.Singular.Contract
open Arche.Lessons.Singular.Dual Arche.Lessons.Singular.Layer Function
open Arche.Lessons.Simplicial.Chains (Complex simplex E d word vtx basis canonical d_join d_one
  d_mem join_mem IsMap ordered ordered_set oriented word_zero Face faceBasis)
variable {V : Type} [Fintype V] [LinearOrder V] {K : Complex V} {n : ℕ}
local notation "SC" => Arche.Lessons.Simplicial.Chains.C
local notation "F₂" => ZMod 2

lemma sc_none {R : Type} [CommRing R] {L : Complex V} {k : ℕ} (h : ∀ t ∈ L.faces, t.card ≠ k) :
    ∀ x : E R V, x ∈ SC R L k → x = 0 :=
  sc_eq (f := LinearMap.id) (g := 0) fun t ht hk => absurd hk (h t ht)

lemma none_eq {R : Type} [CommRing R] {k : ℕ} {q : E R V} (h : q ∈ (none (Amb R V)).S k) : q = 0 :=
  (Submodule.mem_bot R).mp h

/-- A simplex that is contained in no larger simplex has the dimension `n`. -/
lemma maximal (M : Manifold (sp K) n) {s : Finset V} (hs : s ∈ K.faces) (ne : s.Nonempty)
    (hm : ∀ t ∈ K.faces, s ⊆ t → t = s) : s.card = n+1 := by
  obtain ⟨k,hk⟩ : ∃ k, s.card = k+1 := ⟨s.card-1,by have := ne.card_pos; omega⟩
  by_contra h
  have sub := (link (R := F₂) M hs hk 0).2 (by omega)
  have lk0 (t) (ht : t ∈ (lk K s).faces) : t = ∅ := by
    obtain ⟨a,b⟩ := (lk_iff hs t).mp ht
    have := hm _ b Finset.subset_union_left
    exact Finset.disjoint_self_iff_empty t |>.mp
      (Finset.disjoint_of_subset_left (this ▸ Finset.subset_union_right) a)
  have h1 : (basis F₂ (∅ : Finset V)) ∈ Z (sc F₂ (lk K s)) (none _) 0 :=
    basis_sc (lk K s).empty rfl
  have := (cls_zero (C := Amb F₂ V) h1).mp (sub.elim _ _)
  obtain ⟨y,hy,q,hq,e⟩ := memB.mp this
  rw [sc_none (fun t ht => by rw [lk0 t ht]; simp) y hy,none_eq hq,map_zero,
    add_zero] at e
  exact (basis F₂).ne_zero _ e.symm

theorem tops (M : Manifold (sp K) n) {s : Finset V} (hs : s ∈ K.faces) (ne : s.Nonempty) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n+1 := by
  obtain ⟨t,ht,hm⟩ := Set.exists_max_image {t | t ∈ K.faces ∧ s ⊆ t} Finset.card (Set.toFinite _)
    ⟨s,hs,Finset.Subset.refl s⟩
  exact ⟨t,ht.1,ht.2,maximal M ht.1 (ne.mono ht.2) fun u hu g =>
    (Finset.eq_of_subset_of_card_le g (hm u ⟨hu,ht.2.trans g⟩)).symm⟩

theorem cards (M : Manifold (sp K) n) (s : Finset V) (hs : s ∈ K.faces) : s.card ≤ n+1 := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp
  · obtain ⟨t,_,g,h⟩ := tops M hs ne
    exact h ▸ Finset.card_le_card g

/-- Each simplex of dimension `n - 1` lies in exactly two of dimension `n`. -/
theorem two (M : Manifold (sp K) n) {s : Finset V} (hs : s ∈ K.faces) (hn : 1 ≤ n)
    (hk : s.card = n) : {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = n+1}.ncard = 2 := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  obtain ⟨e⟩ := (link (R := F₂) M hs hk 1).1 (by omega)
  let L := lk K s
  have none2 : ∀ x : E F₂ V, x ∈ SC F₂ L 2 → x = 0 := sc_none fun t ht h => by
    obtain ⟨a,b⟩ := (lk_iff hs t).mp ht
    have := cards M _ b
    rw [Finset.card_union_of_disjoint a] at this
    omega
  let f : SC F₂ L 1 →ₗ[F₂] E F₂ V := (d F₂).domRestrict _
  -- The homology of the link in degree `0` is the module of the cycles.
  have hker : Module.finrank F₂ (LinearMap.ker f) = 1 := by
    let g : LinearMap.ker f →ₗ[F₂] H (sc F₂ L) (none _) 1 :=
      { toFun := fun x => cls (C := Amb F₂ V) (z := x.1.1) (zero_cycle x.1.2 x.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hg : Bijective g := by
      constructor
      · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
        obtain ⟨y,hy,q,hq,h⟩ := memB.mp ((cls_zero (C := Amb F₂ V) _).mp hx)
        rw [none2 y hy,none_eq hq,map_zero,add_zero] at h
        exact Subtype.ext (Subtype.ext h.symm)
      · intro y
        obtain ⟨z,hz,rfl⟩ := repE y
        exact ⟨⟨⟨z,Z_le hz⟩,cycle_zero hz⟩,rfl⟩
    rw [((LinearEquiv.ofBijective g hg).trans e).finrank_eq,Module.finrank_self]
  have hfin : Module.Finite F₂ (SC F₂ L 1) := Module.Finite.of_basis (faceBasis F₂ L 1)
  have hd1 (v : V) : d F₂ (basis F₂ {v}) = 1 := by
    have := d_join F₂ v (1 : E F₂ V)
    rwa [d_one,mul_zero,sub_zero,mul_one,← basis_one] at this
  have hran : Module.finrank F₂ (LinearMap.range f) = 1 := by
    have : LinearMap.range f = Submodule.span F₂ {(1 : E F₂ V)} := by
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        refine sc_into (f := d F₂) (fun t ht h => ?_) x.1 x.2
        obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp h
        rw [hd1]; exact Submodule.mem_span_singleton_self _
      · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
        by_contra h
        have h0 : ∀ t ∈ L.faces, t.card ≠ 1 := fun t ht g => h (by
          obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp g
          exact ⟨⟨basis F₂ {v},basis_sc ht g⟩,hd1 v⟩)
        have : Subsingleton (LinearMap.ker f) := ⟨fun x y => Subtype.ext (Subtype.ext
          ((sc_none h0 _ x.1.2).trans (sc_none h0 _ y.1.2).symm))⟩
        rw [Module.finrank_zero_of_subsingleton] at hker
        exact zero_ne_one hker
    rw [this]
    exact finrank_span_singleton (by rw [← basis_empty]; exact (basis F₂).ne_zero _)
  have tot := LinearMap.finrank_range_add_finrank_ker f
  rw [hker,hran,Module.finrank_eq_nat_card_basis (faceBasis F₂ L 1)] at tot
  rw [show (2 : ℕ) = Nat.card (Face L 1) from tot]
  refine (Nat.card_congr ?_ : Nat.card {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = k+1+1} = _)
  exact {
    toFun := fun t => ⟨t.1 \ s,(lk_iff hs _).mpr ⟨Finset.disjoint_sdiff,by
        rw [Finset.union_sdiff_of_subset t.2.2.1]; exact t.2.1⟩,by
        rw [Finset.card_sdiff_of_subset t.2.2.1,t.2.2.2,hk]; omega⟩
    invFun := fun u => ⟨s ∪ u.1,((lk_iff hs _).mp u.2.1).2,Finset.subset_union_left,by
        rw [Finset.card_union_of_disjoint ((lk_iff hs _).mp u.2.1).1,hk,u.2.2]⟩
    left_inv := fun t => Subtype.ext (Finset.union_sdiff_of_subset t.2.2.1)
    right_inv := fun u => Subtype.ext (by
      change (s ∪ u.1) \ s = u.1
      rw [Finset.union_sdiff_left]
      exact ((lk_iff hs _).mp u.2.1).1.symm.sdiff_eq_left) }

/-- The sum of all simplices of dimension `n`. -/
def total (K : Complex V) (n : ℕ) : E F₂ V := by
  classical exact ∑ t ∈ Finset.univ.filter (fun t : Finset V => t ∈ K.faces ∧ t.card = n+1), basis F₂ t

lemma total_mem : total K n ∈ SC F₂ K (n+1) := by
  classical
  refine Submodule.sum_mem _ fun t ht => ?_
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp ht).2
  exact basis_sc a b
lemma total_coef {t : Finset V} (ht : t ∈ K.faces) (hc : t.card = n+1) :
    (basis F₂).repr (total K n) t = 1 := by
  classical
  simp [total,Finsupp.single_apply,ht,hc]

/-- Modulo two the sum of all simplices of dimension `n` is a cycle. -/
theorem total_cycle (M : Manifold (sp K) n) (hn : 1 ≤ n) : d F₂ (total K n) = 0 := by
  classical
  apply (basis F₂).repr.injective
  ext s
  rw [map_zero,zero_apply]
  have one (t : Finset V) (hc : t.card = n+1) : (basis F₂).repr (d F₂ (basis F₂ t)) s =
      if s ⊆ t ∧ s.card = n then 1 else 0 := by
    have : d F₂ (basis F₂ t) = ∑ w ∈ t, basis F₂ (t.erase w) := by
      have h : d F₂ (basis F₂ t) = dt F₂ V (basis F₂ t) := by
        rw [dt_basis,show (-1 : F₂) = 1 by decide,one_pow,one_smul]
      rw [h,dt_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have := (kap_spec (R := F₂) hw).1
      have k1 : kap F₂ t w = 1 := by revert this; generalize kap F₂ t w = x; revert x; decide
      rw [k1,one_smul]
    rw [this,map_sum,sum_apply]
    simp only [Module.Basis.repr_self,Finsupp.single_apply]
    split_ifs with h
    · obtain ⟨w,hw⟩ : ∃ w, t \ s = {w} := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset h.1]; omega)
      have wt : w ∈ t \ s := by rw [hw]; simp
      have e : t.erase w = s := by rw [Finset.erase_eq,← hw,Finset.sdiff_sdiff_eq_self h.1]
      rw [Finset.sum_eq_single w,ite_eq_left e.symm]
      · intro v hv hne
        refine ite_eq_right fun g => hne ?_
        have : v ∈ t \ s := Finset.mem_sdiff.mpr ⟨hv,g.symm ▸ Finset.notMem_erase v t⟩
        rw [hw] at this; exact Finset.mem_singleton.mp this
      · exact fun g => absurd (Finset.mem_sdiff.mp wt).1 g
    · refine Finset.sum_eq_zero fun w hw => ite_eq_right fun g => h ?_
      rw [g]
      exact ⟨Finset.erase_subset w t,by rw [Finset.card_erase_of_mem hw]; omega⟩
  rw [total,map_sum,map_sum,sum_apply,
    Finset.sum_congr rfl fun t ht => one t (Finset.mem_filter.mp ht).2.2,← Finset.sum_filter,
    Finset.sum_const,nsmul_one]
  by_cases h : s ∈ K.faces ∧ s.card = n
  · have := two M h.1 hn h.2
    rw [Set.ncard_eq_toFinset_card'] at this
    convert (show ((2 : ℕ) : F₂) = 0 by decide) using 2
    rw [← this]
    congr 1; ext t; simp [h.2]; tauto
  · rw [Finset.filter_eq_empty_iff.mpr]
    · simp
    · intro t ht g
      exact h ⟨K.down (Finset.mem_filter.mp ht).2.1 g.1,g.2⟩

/-! ### Step 4: the induction over the filtration -/
variable {R : Type} [CommRing R] {c : E R V}
/-- `Θ` gives isomorphisms for each stage of the filtration. -/
theorem stages (hc : d R c = 0) (hK : c ∈ SC R K (n+1)) (M : Manifold (sp K) n)
    (units : ∀ t ∈ K.faces, t.card = n+1 → IsUnit ((basis R).repr c t))
    (h₀ : Up K ∅) (U : Set (Finset V)) (hU : Up K U) (sub : U ⊆ K.faces) (j : ℕ) :
    Bijective (map (Tht n hc) (theta_in hc hK hU) (theta_in hc hK h₀) j) := by
  induction hN : U.ncard generalizing U j with
  | zero =>
    obtain rfl := (Set.ncard_eq_zero (Set.toFinite U)).mp hN
    have a := none_left (C := Co R V) (P := co R K n h₀) (Q := co R K n h₀) (k := j) le_rfl
    have b := none_left (C := Am R V) (P := sA R (ch K ∅)) (Q := sA R (ch K ∅)) (k := j) le_rfl
    exact ⟨fun _ _ _ => a.elim _ _,fun y => ⟨0,b.elim _ _⟩⟩
  | succ N ih =>
    have ne : U.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨σ,hσ,hm⟩ := Set.exists_min_image U Finset.card (Set.toFinite U) ne
    have hU₀ : Up K (U \ {σ}) := ⟨fun s hs => hU.ne s hs.1,fun s hs t ht g =>
      ⟨hU.up s hs.1 t ht g,fun e => hs.2 (by
        rw [Set.mem_singleton_iff.mp e] at g
        exact Finset.eq_of_subset_of_card_le g (hm s hs.1))⟩⟩
    obtain ⟨U₀,rfl⟩ : ∃ U₀, U₀ = U \ {σ} := ⟨_,rfl⟩
    have e : insert σ (U \ {σ}) = U := by simp [hσ]
    have hU' : Up K (insert σ (U \ {σ})) := by rwa [e]
    have st := step hc hK M (cards M) (fun s h g => tops M h g) units hU₀ (sub hσ)
      (fun g => g.2 rfl) hU'
    have key : ∀ j, Bijective (map (Tht n hc) (theta_in hc hK hU') (theta_in hc hK h₀) j) :=
      five_mid (Tht n hc) (theta_in hc hK hU') (theta_in hc hK hU₀) (theta_in hc hK h₀)
        (co_mono (Set.subset_insert _ _)) (co_mono (Set.empty_subset _))
        (sA_mono (ch_mono (Set.subset_insert _ _))) (sA_mono (ch_mono (Set.empty_subset _)))
        (fun j => ih _ hU₀ (Set.sdiff_subset.trans sub) j (by
          rw [Set.ncard_sdiff_singleton_of_mem hσ,hN]; rfl)) st
    have go : ∀ (U' : Set (Finset V)) (h : Up K U') (h' : Up K U), U' = U →
        Bijective (map (Tht n hc) (theta_in hc hK h) (theta_in hc hK h₀) j) →
        Bijective (map (Tht n hc) (theta_in hc hK h') (theta_in hc hK h₀) j) := by
      rintro _ h h' rfl g; exact g
    exact go _ hU' hU e (key j)
end Arche.Lessons.Singular.Fundamental
