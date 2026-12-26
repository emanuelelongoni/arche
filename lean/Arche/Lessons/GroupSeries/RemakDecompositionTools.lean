import Arche.Lessons.GroupSeries.NormalEndomorphisms
import Arche.Lessons.GroupSeries.NormalEndomorphismDichotomy
import Mathlib.Order.SupIndep

/-!
Remak decompositions of a group, the projections that belong to them, sums of several normal
endomorphisms, and the exchange property: in a group with Max-n and Min-n the factors of one Remak
decomposition can be replaced, one at a time, by factors of another.
-/

namespace Arche.Lessons.GroupSeries.RemakDecompositionTools

open Arche.Lessons.GroupSeries.Defs
open scoped Pointwise

universe u

section Projection

variable {G : Type u} [Group G] {H L : Subgroup G}

theorem exists_mul (h : IsDirectProduct H L) (x : G) : ∃ a ∈ H, ∃ b ∈ L, a * b = x := by
  obtain ⟨_, _, hs, _⟩ := h
  have hx : x ∈ ((H ⊔ L : Subgroup G) : Set G) := hs ▸ Set.mem_univ x
  rwa [Subgroup.mul_normal] at hx

theorem factors_commute (h : IsDirectProduct H L) {a b : G} (ha : a ∈ H) (hb : b ∈ L) :
    a * b = b * a :=
  Subgroup.commute_of_normal_of_disjoint H L h.1 h.2.1 (disjoint_iff.2 h.2.2.2) a b ha hb

theorem eq_of_components (h : IsDirectProduct H L) {x a b : G} (ha : a ∈ H) (hb : b ∈ H)
    (ha' : a⁻¹ * x ∈ L) (hb' : b⁻¹ * x ∈ L) : a = b := by
  have hm : a⁻¹ * b ∈ H ⊓ L := Subgroup.mem_inf.2 ⟨mul_mem (inv_mem ha) hb, by
    have := L.mul_mem ha' (L.inv_mem hb')
    simpa [mul_assoc] using this⟩
  rw [h.2.2.2, Subgroup.mem_bot] at hm
  exact inv_mul_eq_one.1 hm

theorem exists_projection (h : IsDirectProduct H L) :
    ∃ p : G →* G, ∀ x, p x ∈ H ∧ (p x)⁻¹ * x ∈ L := by
  choose a ha b hb hab using exists_mul h
  have key : ∀ x, a x ∈ H ∧ (a x)⁻¹ * x ∈ L := fun x =>
    ⟨ha x, by rw [← eq_inv_mul_of_mul_eq (hab x)]; exact hb x⟩
  refine ⟨MonoidHom.mk' a fun x y => ?_, key⟩
  refine eq_of_components h (x := x * y) (ha _) (mul_mem (ha x) (ha y)) (key _).2 ?_
  have e : (a x * a y)⁻¹ * (x * y) = (a y)⁻¹ * ((a x)⁻¹ * x) * a y * ((a y)⁻¹ * y) := by group
  rw [e]
  refine mul_mem ?_ (key y).2
  have := h.2.1.conj_mem _ (key x).2 (a y)⁻¹
  rwa [inv_inv] at this

open Classical in
/-- The projection `hl ↦ h` onto `H` that belongs to `G = H × L`. -/
noncomputable def proj (H L : Subgroup G) : G →* G :=
  if h : IsDirectProduct H L then (exists_projection h).choose else 1

theorem proj_spec (h : IsDirectProduct H L) (x : G) :
    proj H L x ∈ H ∧ (proj H L x)⁻¹ * x ∈ L := by
  rw [proj, dite_eq_left h]; exact (exists_projection h).choose_spec x

theorem proj_unique (h : IsDirectProduct H L) {x a : G} (ha : a ∈ H) (ha' : a⁻¹ * x ∈ L) :
    proj H L x = a :=
  eq_of_components h (proj_spec h x).1 ha (proj_spec h x).2 ha'

theorem proj_left (h : IsDirectProduct H L) {x : G} (hx : x ∈ H) : proj H L x = x :=
  proj_unique h hx (by simp [one_mem])

theorem proj_eq_one (h : IsDirectProduct H L) {x : G} : proj H L x = 1 ↔ x ∈ L :=
  ⟨fun e => by simpa [e] using (proj_spec h x).2, fun hx => proj_unique h (one_mem _) (by simpa)⟩

theorem proj_normal (h : IsDirectProduct H L) : NormalEnd (proj H L) := fun g x =>
  proj_unique h (h.1.conj_mem _ (proj_spec h x).1 g) (by
    have := h.2.1.conj_mem _ (proj_spec h x).2 g
    simpa [mul_assoc] using this)

end Projection

section Remak

variable {G : Type u} [Group G]

/-- grp.series.indecomposable-group: the subgroups `H i` form a Remak decomposition of `G`. They are
normal and indecomposable, and `G` is their internal direct product. -/
structure IsRemak {ι : Type*} (H : ι → Subgroup G) : Prop where
  normal : ∀ i, (H i).Normal
  indecomposable : ∀ i, Indecomposable (H i)
  independent : iSupIndep H
  generate : ⨆ i, H i = ⊤

/-- The join of the members other than `H i`. -/
def others {ι : Type*} (H : ι → Subgroup G) (i : ι) : Subgroup G := ⨆ j, ⨆ _ : j ≠ i, H j

/-- The projection onto `H i` that belongs to the decomposition. -/
noncomputable def pr {ι : Type*} (H : ι → Subgroup G) (i : ι) : G →* G := proj (H i) (others H i)

variable {ι κ : Type*} {H : ι → Subgroup G}

theorem le_others {i j : ι} (h : j ≠ i) : H j ≤ others H i :=
  le_iSup₂_of_le j h le_rfl

theorem others_normal (h : ∀ i, (H i).Normal) (i : ι) : (others H i).Normal := by
  have := fun j => h j
  have := fun j => Subgroup.iSup_normal fun _ : j ≠ i => H j
  exact Subgroup.iSup_normal fun j => ⨆ _ : j ≠ i, H j

theorem IsRemak.isDirectProduct (h : IsRemak H) (i : ι) : IsDirectProduct (H i) (others H i) := by
  refine ⟨h.normal i, others_normal h.normal i, eq_top_iff.2 ?_, disjoint_iff.1 (h.independent i)⟩
  rw [← h.generate]
  refine iSup_le fun j => ?_
  by_cases e : j = i
  · exact e ▸ le_sup_left
  · exact (le_others e).trans le_sup_right

theorem IsRemak.ne_bot (h : IsRemak H) (i : ι) : H i ≠ ⊥ := fun e => by
  have := (h.indecomposable i).1
  exact (Subgroup.nontrivial_iff_ne_bot (H i)).1 this e

theorem IsRemak.pr_mem (h : IsRemak H) (i : ι) (x : G) : pr H i x ∈ H i :=
  (proj_spec (h.isDirectProduct i) x).1

theorem IsRemak.pr_self (h : IsRemak H) {i : ι} {x : G} (hx : x ∈ H i) : pr H i x = x :=
  proj_left (h.isDirectProduct i) hx

theorem IsRemak.pr_other (h : IsRemak H) {i j : ι} (hij : j ≠ i) {x : G} (hx : x ∈ H j) :
    pr H i x = 1 :=
  (proj_eq_one (h.isDirectProduct i)).2 (le_others hij hx)

theorem IsRemak.pr_normal (h : IsRemak H) (i : ι) : NormalEnd (pr H i) :=
  proj_normal (h.isDirectProduct i)

theorem IsRemak.commute (h : IsRemak H) {i j : ι} (hij : i ≠ j) {x y : G} (hx : x ∈ H i)
    (hy : y ∈ H j) : x * y = y * x :=
  factors_commute (h.isDirectProduct i) hx (le_others hij.symm hy)

theorem others_comp (H : ι → Subgroup G) (e : κ ≃ ι) (k : κ) :
    others (H ∘ e) k = others H (e k) := by
  refine le_antisymm (iSup₂_le fun j hj => ?_) (iSup₂_le fun i hi => ?_)
  · have h : e j ≠ e k := fun h => hj (e.injective h)
    exact le_others (H := H) h
  · obtain ⟨j, rfl⟩ := e.surjective i
    have h : j ≠ k := fun h => hi (congrArg e h)
    exact le_others (H := H ∘ e) h

theorem pr_comp (H : ι → Subgroup G) (e : κ ≃ ι) (k : κ) : pr (H ∘ e) k = pr H (e k) :=
  congrArg (proj (H (e k))) (others_comp H e k)

theorem IsRemak.comp (h : IsRemak H) (e : κ ≃ ι) : IsRemak (H ∘ e) :=
  ⟨fun _ => h.normal _, fun _ => h.indecomposable _, h.independent.comp e.injective,
    (e.iSup_comp (g := H)).trans h.generate⟩

/-- Two homomorphisms that agree on every member are equal. -/
theorem IsRemak.hom_ext (h : IsRemak H) {f g : G →* G} (hfg : ∀ i, ∀ x ∈ H i, f x = g x) :
    f = g := by
  have : (⊤ : Subgroup G) ≤ f.eqLocus g := h.generate ▸ iSup_le fun i x hx => hfg i x hx
  exact MonoidHom.ext fun x => this (Subgroup.mem_top x)

end Remak

section Sum

variable {X : Type u} [Group X]

theorem prod_ofFn_eq {s : ℕ} (i : Fin s) (g : Fin s → X) (h : ∀ j ≠ i, g j = 1) :
    (List.ofFn g).prod = g i := by
  induction s with
  | zero => exact i.elim0
  | succ s ih =>
    rw [List.ofFn_succ, List.prod_cons]
    induction i using Fin.cases with
    | zero =>
      rw [List.prod_eq_one fun x hx => ?_, mul_one]
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact h _ (Fin.succ_ne_zero j)
    | succ i =>
      rw [h 0 (Fin.succ_ne_zero i).symm, one_mul]
      exact ih i (fun j => g j.succ) fun j hj => h _ ((Fin.succ_injective _).ne hj)

/-- grp.series.sum-of-several-normal-endomorphisms, part 1: endomorphisms whose images commute in
pairs have a sum `f₁ + ⋯ + fₛ`, which is normal if they all are. -/
theorem exists_sum {s : ℕ} (f : Fin s → X →* X)
    (hc : ∀ i j, i ≠ j → ∀ x y, f i x * f j y = f j y * f i x) :
    ∃ g : X →* X, (∀ x, g x = (List.ofFn fun i => f i x).prod) ∧
      ((∀ i, NormalEnd (f i)) → NormalEnd g) := by
  induction s with
  | zero => exact ⟨1, fun x => by simp, fun _ g x => by simp⟩
  | succ s ih =>
    obtain ⟨g, hg, hn⟩ := ih (fun i => f i.succ)
      fun i j hij => hc _ _ ((Fin.succ_injective _).ne hij)
    have hcg : ∀ x y, f 0 x * g y = g y * f 0 x := fun x y => by
      rw [hg]
      refine (Commute.list_prod_right _ _ fun z hz => ?_ : Commute (f 0 x) _)
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hz
      exact hc _ _ (Fin.succ_ne_zero i).symm x y
    refine ⟨MonoidHom.mk' (fun x => f 0 x * g x) fun x y => ?_, fun x => ?_, fun h a x => ?_⟩
    · rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (f 0 y), hcg y x, mul_assoc]
    · change f 0 x * g x = _
      rw [hg, List.ofFn_succ, List.prod_cons]
    · change f 0 _ * g _ = a * (f 0 x * g x) * a⁻¹
      rw [h 0, hn fun i => h i.succ]; group

/-- grp.series.sum-of-nilpotent-normal-endomorphisms, in the form in which it is used: if a sum of
two normal endomorphisms of an indecomposable group is an automorphism, one of them is one. -/
theorem bijective_of_add (hX : Indecomposable X) (hmax : MaxOn X fun N => N.Normal)
    (hmin : MinOn X fun N => N.Normal) {f g h : X →* X} (hf : NormalEnd f) (hg : NormalEnd g)
    (hh : NormalEnd h) (e : ∀ x, h x = f x * g x) (hb : Function.Bijective h) :
    Function.Bijective f ∨ Function.Bijective g := by
  by_contra hc
  rw [not_or] at hc
  have hn := NormalEndomorphisms.inverse hh hb
  let k := MulEquiv.ofBijective h hb
  have hk : ∀ x, h (k.symm x) = x := k.apply_symm_apply
  -- `a = f ∘ h⁻¹` and `b = g ∘ h⁻¹` are nilpotent, and `a + b = id`
  have nil : ∀ {f : X →* X}, NormalEnd f → ¬ Function.Bijective f →
      NilpotentEnd (f.comp k.symm.toMonoidHom) := fun {f} hf hb' =>
    (NormalEndomorphismDichotomy.dichotomy hX hmax hmin _
      (NormalEndomorphisms.comp hf hn)).1.or.resolve_right fun h' => hb' (by
        have : ⇑f = ⇑(f.comp k.symm.toMonoidHom) ∘ k := funext fun x =>
          congrArg f (k.symm_apply_apply x).symm
        rw [this]
        exact h'.comp k.bijective)
  obtain ⟨m, _, hm⟩ := nil hf hc.1
  have hb := nil hg hc.2
  have := hX.1
  refine NormalEndomorphismDichotomy.not_injective_of_nilpotent hb
    ((injective_iff_map_eq_one _).2 fun x hx => ?_)
  -- an element of `ker b` is fixed by `a`
  have hx : g (k.symm x) = 1 := hx
  have fix : (f.comp k.symm.toMonoidHom) x = x := by
    have := e (k.symm x)
    rw [hk, hx, mul_one] at this
    exact this.symm
  exact (Function.iterate_fixed fix m).symm.trans (hm x)

/-- grp.series.sum-of-several-normal-endomorphisms, part 2. -/
theorem exists_bijective (hX : Indecomposable X) (hmax : MaxOn X fun N => N.Normal)
    (hmin : MinOn X fun N => N.Normal) {s : ℕ} (f : Fin s → X →* X)
    (hc : ∀ i j, i ≠ j → ∀ x y, f i x * f j y = f j y * f i x) (hf : ∀ i, NormalEnd (f i))
    (hb : Function.Bijective fun x => (List.ofFn fun i => f i x).prod) :
    ∃ i, Function.Bijective (f i) := by
  have := hX.1
  induction s with
  | zero =>
    obtain ⟨x, hx⟩ := exists_ne (1 : X)
    exact absurd (hb.1 (by simp)) hx
  | succ s ih =>
    have hc' : ∀ i j : Fin s, i ≠ j → ∀ x y, f i.succ x * f j.succ y = f j.succ y * f i.succ x :=
      fun i j hij => hc _ _ ((Fin.succ_injective _).ne hij)
    obtain ⟨g, hg, hgn⟩ := exists_sum (fun i => f i.succ) hc'
    obtain ⟨h, hh, hhn⟩ := exists_sum f hc
    have e : ⇑h = fun x => (List.ofFn fun i => f i x).prod := funext hh
    rcases bijective_of_add hX hmax hmin (hf 0) (hgn fun i => hf _) (hhn hf)
      (fun x => by rw [hh, hg, List.ofFn_succ, List.prod_cons]) (e ▸ hb) with h' | h'
    · exact ⟨0, h'⟩
    · obtain ⟨i, hi⟩ := ih (fun i => f i.succ) hc' (fun i => hf _)
        (by rw [show ⇑g = _ from funext hg] at h'; exact h')
      exact ⟨_, hi⟩

end Sum

section Exchange

variable {G : Type u} [Group G]

/-- An element is the product of its components. -/
theorem IsRemak.prod_components {s : ℕ} {K : Fin s → Subgroup G} (hK : IsRemak K) (x : G) :
    (List.ofFn fun i => pr K i x).prod = x := by
  obtain ⟨t, ht, _⟩ := exists_sum (pr K) fun i j hij x y =>
    hK.commute hij (hK.pr_mem i x) (hK.pr_mem j y)
  have hid : t = MonoidHom.id G := hK.hom_ext fun i y hy => by
    rw [ht, prod_ofFn_eq i _ fun j hj => hK.pr_other hj.symm hy]
    exact hK.pr_self hy
  rw [← ht, hid, MonoidHom.id_apply]

/-- A normal subgroup of a direct factor is normal in the group. -/
theorem normal_of_factor {H L : Subgroup G} (h : IsDirectProduct H L) {N : Subgroup H}
    (hN : N.Normal) : (N.map H.subtype).Normal := ⟨by
  rintro _ ⟨x, hx, rfl⟩ g
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul h g
  refine ⟨⟨a, ha⟩ * x * ⟨a, ha⟩⁻¹, hN.conj_mem x hx _, ?_⟩
  have e : (x : G) * b⁻¹ = b⁻¹ * x := factors_commute h x.2 (inv_mem hb)
  change a * x * a⁻¹ = a * b * x * (a * b)⁻¹
  rw [mul_inv_rev, mul_assoc (a * b), ← mul_assoc (x : G), e]
  group⟩

/-- A direct factor inherits the chain conditions. -/
theorem conditions_of_factor {H L : Subgroup G} (h : IsDirectProduct H L)
    (hmax : MaxOn G fun N => N.Normal) (hmin : MinOn G fun N => N.Normal) :
    (MaxOn H fun N => N.Normal) ∧ MinOn H fun N => N.Normal := by
  constructor <;> intro N hN hm
  · obtain ⟨n, hn⟩ := hmax (fun i => (N i).map H.subtype) (fun i => normal_of_factor h (hN i))
      fun _ _ hij => Subgroup.map_mono (hm hij)
    exact ⟨n, fun i hi => Subgroup.map_injective H.subtype_injective (hn i hi)⟩
  · obtain ⟨n, hn⟩ := hmin (fun i => (N i).map H.subtype) (fun i => normal_of_factor h (hN i))
      fun _ _ hij => Subgroup.map_mono (hm hij)
    exact ⟨n, fun i hi => Subgroup.map_injective H.subtype_injective (hn i hi)⟩

/-- grp.series.exchange-property, part 1: if `G = H × L`, where `H` is indecomposable with Max-n and
Min-n, and the `K j` form a Remak decomposition, then for some `j` the projection onto `K j` maps
`H` isomorphically onto `K j`, and `G = K j × L`. -/
theorem exchange_one {H L : Subgroup G} (h : IsDirectProduct H L) (hH : Indecomposable H)
    (hmax : MaxOn G fun N => N.Normal) (hmin : MinOn G fun N => N.Normal) {s : ℕ}
    {K : Fin s → Subgroup G} (hK : IsRemak K) :
    ∃ j, Set.BijOn (pr K j) H (K j) ∧ IsDirectProduct (K j) L := by
  obtain ⟨hmax, hmin⟩ := conditions_of_factor h hmax hmin
  -- (a) the round trips `f j`, normal endomorphisms of `H` with sum `id`
  let f : Fin s → H →* H := fun j =>
    (((proj H L).comp (pr K j)).comp H.subtype).codRestrict H fun x => (proj_spec h _).1
  have fval : ∀ j (x : H), ((f j x : H) : G) = proj H L (pr K j x) := fun _ _ => rfl
  have hsum : ∀ x : H, (List.ofFn fun j => f j x).prod = x := fun x => by
    have h1 := congrArg (proj H L) (hK.prod_components (x : G))
    rw [map_list_prod, List.map_ofFn] at h1
    refine Subtype.ext ?_
    change H.subtype _ = _
    rw [map_list_prod, List.map_ofFn]
    exact h1.trans (proj_left h x.2)
  -- (b) one of them is an automorphism
  obtain ⟨j, hj⟩ := exists_bijective hH hmax hmin f
    (fun i j hij x y => Subtype.ext (by
      change proj H L _ * proj H L _ = proj H L _ * proj H L _
      rw [← map_mul, ← map_mul, hK.commute hij (hK.pr_mem i _) (hK.pr_mem j _)]))
    (fun j g x => Subtype.ext (by
      change proj H L (pr K j (g * x * (g : G)⁻¹)) = g * proj H L (pr K j x) * (g : G)⁻¹
      rw [hK.pr_normal, proj_normal h]))
    (by rw [show (fun x => (List.ofFn fun i => f i x).prod) = id from funext hsum]
        exact Function.bijective_id)
  -- (c) for that `j`, `K j` can stand where `H` stood
  have inj : ∀ x ∈ H, proj H L (pr K j x) = 1 → x = 1 := fun x hx e =>
    congrArg Subtype.val (hj.1 (a₁ := ⟨x, hx⟩) (a₂ := 1) (Subtype.ext (by
      rw [fval, map_one]; exact e)))
  have surj : ∀ y ∈ H, ∃ x ∈ H, proj H L (pr K j x) = y := fun y hy => by
    obtain ⟨x, hx⟩ := hj.2 ⟨y, hy⟩
    exact ⟨x, x.2, congrArg Subtype.val hx⟩
  have hle : H.map (pr K j) ≤ K j := by rintro _ ⟨x, _, rfl⟩; exact hK.pr_mem j x
  have hd : IsDirectProduct ((H.map (pr K j)).subgroupOf (K j)) (L.subgroupOf (K j)) := by
    refine ⟨(NormalEndomorphisms.map_normal (hK.pr_normal j) h.1).subgroupOf _,
      h.2.1.subgroupOf _, eq_top_iff.2 fun k _ => ?_, (Subgroup.eq_bot_iff_forall _).2 ?_⟩
    · obtain ⟨x, hx, e⟩ := surj _ (proj_spec h k).1
      have h1 : (⟨pr K j x, hK.pr_mem j x⟩ : K j) ∈ (H.map (pr K j)).subgroupOf (K j) :=
        ⟨x, hx, rfl⟩
      have h2 : (⟨pr K j x, hK.pr_mem j x⟩ : K j)⁻¹ * k ∈ L.subgroupOf (K j) := by
        change (pr K j x)⁻¹ * (k : G) ∈ L
        rw [← proj_eq_one h, map_mul, map_inv, e, inv_mul_cancel]
      have := mul_mem (Subgroup.mem_sup_left h1) (Subgroup.mem_sup_right h2)
      rwa [mul_inv_cancel_left] at this
    · rintro ⟨_, hk⟩ ⟨⟨x, hx, rfl⟩, hl⟩
      refine Subtype.ext ?_
      change pr K j x = 1
      rw [inj x hx ((proj_eq_one h).2 hl), map_one]
  have hne : (H.map (pr K j)).subgroupOf (K j) ≠ ⊥ := fun e => by
    have := hH.1
    obtain ⟨x, hx⟩ := exists_ne (1 : H)
    have hm : (⟨pr K j x, hK.pr_mem j x⟩ : K j) ∈ (H.map (pr K j)).subgroupOf (K j) :=
      ⟨x, x.2, rfl⟩
    rw [e, Subgroup.mem_bot] at hm
    exact hx (Subtype.ext (inj x x.2 (by
      rw [show pr K j x = 1 from congrArg Subtype.val hm, map_one])))
  have hbot : L.subgroupOf (K j) = ⊥ := by
    by_contra hc
    exact (hK.indecomposable j).2 ⟨_, _, hne, hc, hd⟩
  have htop : (H.map (pr K j)).subgroupOf (K j) = ⊤ := by
    have := hd.2.2.1; rwa [hbot, sup_bot_eq] at this
  refine ⟨j, ⟨fun x _ => hK.pr_mem j x, fun x hx y hy e => ?_, fun k hk => ?_⟩,
    hK.normal j, h.2.1, eq_top_iff.2 fun g _ => ?_, ?_⟩
  · have := inj (x * y⁻¹) (mul_mem hx (inv_mem hy)) (by
      rw [map_mul, map_inv, e, mul_inv_cancel, map_one])
    exact mul_inv_eq_one.1 this
  · exact Subgroup.subgroupOf_eq_top.1 htop hk
  · obtain ⟨x, _, e⟩ := surj _ (proj_spec h g).1
    have h2 : (pr K j x)⁻¹ * g ∈ L := by
      rw [← proj_eq_one h, map_mul, map_inv, e, inv_mul_cancel]
    have := mul_mem (Subgroup.mem_sup_left (hK.pr_mem j x)) (Subgroup.mem_sup_right h2)
    rwa [mul_inv_cancel_left] at this
  · rw [inf_comm]; exact disjoint_iff.1 (Subgroup.subgroupOf_eq_bot.1 hbot)

/-- If `N` can stand where `M t` stood, the decomposition with `N` in place of `M t` is one. -/
theorem IsRemak.update {ι : Type*} [DecidableEq ι] {M : ι → Subgroup G} (hM : IsRemak M) {t : ι}
    {N : Subgroup G} (hN : Indecomposable N) (h : IsDirectProduct N (others M t)) :
    IsRemak (Function.update M t N) := by
  have eN : Function.update M t N t = N := Function.update_self ..
  have eM : ∀ {i}, i ≠ t → Function.update M t N i = M i := fun hi => Function.update_of_ne hi ..
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, eq_top_iff.2 ?_⟩
  · by_cases hi : i = t
    · rw [hi, eN]; exact h.1
    · rw [eM hi]; exact hM.normal i
  · by_cases hi : i = t
    · rw [hi, eN]; exact hN
    · rw [eM hi]; exact hM.indecomposable i
  · change Disjoint _ (others _ i)
    by_cases hi : i = t
    · rw [hi, eN]
      exact (disjoint_iff.2 h.2.2.2).mono_right (iSup₂_le fun j hj => eM hj ▸ le_others hj)
    · rw [eM hi, disjoint_iff, Subgroup.eq_bot_iff_forall]
      rintro x ⟨hx, hx'⟩
      -- the join of the members other than `N` and `M i`
      let R : Subgroup G := ⨆ j, ⨆ _ : j ≠ t ∧ j ≠ i, M j
      have hR : R ≤ others M t := iSup₂_le fun j hj => le_others hj.1
      have hR' : R ≤ others M i := iSup₂_le fun j hj => le_others hj.2
      have hle : others (Function.update M t N) i ≤ N ⊔ R := iSup₂_le fun j hj => by
        by_cases hjt : j = t
        · rw [hjt, eN]; exact le_sup_left
        · rw [eM hjt]; exact (le_iSup₂ (f := fun j (_ : j ≠ t ∧ j ≠ i) => M j) j ⟨hjt, hj⟩).trans le_sup_right
      have := h.1
      have hx' : x ∈ ((N ⊔ R : Subgroup G) : Set G) := hle hx'
      rw [Subgroup.normal_mul] at hx'
      obtain ⟨n, hn, r, hr, rfl⟩ := hx'
      have hn' : n ∈ N ⊓ others M t := Subgroup.mem_inf.2 ⟨hn, by
        have := (others M t).mul_mem (le_others hi hx) ((others M t).inv_mem (hR hr))
        simpa using this⟩
      rw [h.2.2.2, Subgroup.mem_bot] at hn'
      subst hn'
      have hx : (1 : G) * r ∈ M i := hx
      rw [one_mul] at hx
      have hm : r ∈ M i ⊓ others M i := Subgroup.mem_inf.2 ⟨hx, hR' hr⟩
      rw [(hM.isDirectProduct i).2.2.2, Subgroup.mem_bot] at hm
      simpa using hm
  · rw [← h.2.2.1]
    refine sup_le (eN.symm.le.trans (le_iSup (Function.update M t N) t)) (iSup₂_le fun j hj => ?_)
    exact (eM hj).symm.le.trans (le_iSup (Function.update M t N) j)

/-- grp.series.exchange-property, part 2: the `K i` are numbered so that the first `t` of the `H i`
can be replaced by the first `t` of the `K i`, for each `t`, and the projection onto `K i` maps `H i`
isomorphically onto `K i`, for each `i`. -/
def Numbered {r : ℕ} (H K : Fin r → Subgroup G) : Prop :=
  (∀ t ≤ r, IsRemak fun i : Fin r => if (i : ℕ) < t then K i else H i) ∧
    ∀ i, Set.BijOn (pr K i) (H i) (K i)

/-- grp.series.exchange-property, part 2: two Remak decompositions have the same number of members,
and those of the second can be numbered as above. -/
theorem exchange (hmax : MaxOn G fun N => N.Normal) (hmin : MinOn G fun N => N.Normal) {r s : ℕ}
    {H : Fin r → Subgroup G} {K : Fin s → Subgroup G} (hH : IsRemak H) (hK : IsRemak K) :
    ∃ e : Fin r ≃ Fin s, Numbered H (K ∘ e) := by
  classical
  have key : ∀ t ≤ r, ∃ σ : Fin r → Fin s,
      (∀ i j : Fin r, (i : ℕ) < t → (j : ℕ) < t → σ i = σ j → i = j) ∧
      (∀ t' ≤ t, IsRemak fun i : Fin r => if (i : ℕ) < t' then K (σ i) else H i) ∧
      ∀ i : Fin r, (i : ℕ) < t → Set.BijOn (pr K (σ i)) (H i) (K (σ i)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hs : 0 < r → 0 < s := fun hr => by
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · refine absurd (eq_bot_iff.2 (le_top.trans ?_)) (hH.ne_bot ⟨0, hr⟩)
          rw [← hK.generate, iSup_of_empty]
        · exact hs
      refine ⟨fun i => ⟨0, hs i.pos⟩, fun i j hi => absurd hi (by omega), fun t' ht' => ?_,
        fun i hi => absurd hi (by omega)⟩
      obtain rfl : t' = 0 := by omega
      simpa using hH
    | succ t ih =>
      intro ht
      obtain ⟨σ, hinj, hdec, hbij⟩ := ih (by omega)
      let c : Fin r := ⟨t, ht⟩
      have hM := hdec t le_rfl
      set M : Fin r → Subgroup G := fun i => if (i : ℕ) < t then K (σ i) else H i with hMdef
      have hMc : M c = H c := ite_eq_right (lt_irrefl t)
      have hMlt : ∀ i : Fin r, (i : ℕ) < t → M i = K (σ i) := fun i hi => ite_eq_left hi
      have hd := hM.isDirectProduct c
      rw [hMc] at hd
      obtain ⟨j, hj, hj'⟩ := exchange_one hd (hH.indecomposable c) hmax hmin hK
      -- `K j` is not among the members used already
      have hnew : ∀ i : Fin r, (i : ℕ) < t → σ i ≠ j := fun i hi e => by
        have hle : K j ≤ others M c := by
          rw [← e, ← hMlt i hi]; exact le_others fun h => by rw [h] at hi; exact lt_irrefl t hi
        exact hK.ne_bot j (by rw [← hj'.2.2.2, inf_eq_left.2 hle])
      have eσ : ∀ i : Fin r, (i : ℕ) < t → Function.update σ c j i = σ i := fun i hi =>
        Function.update_of_ne (fun h => by rw [h] at hi; exact lt_irrefl t hi) ..
      have ec : Function.update σ c j c = j := Function.update_self ..
      have hlt : ∀ i : Fin r, (i : ℕ) < t + 1 → (i : ℕ) < t ∨ i = c := fun i hi =>
        (Nat.lt_succ_iff_lt_or_eq.1 hi).imp id fun h => Fin.ext h
      refine ⟨Function.update σ c j, fun a b ha hb e => ?_, fun t' ht' => ?_, fun i hi => ?_⟩
      · rcases hlt a ha with ha | rfl <;> rcases hlt b hb with hb | rfl
        · rw [eσ a ha, eσ b hb] at e; exact hinj a b ha hb e
        · rw [eσ a ha, ec] at e; exact absurd e (hnew a ha)
        · rw [eσ b hb, ec] at e; exact absurd e.symm (hnew b hb)
        · rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le ht') with ht' | rfl
        · convert hdec t' (by omega) using 2 with i
          split_ifs with hi
          · rw [eσ i (by omega)]
          · rfl
        · convert hM.update (hK.indecomposable j) hj' using 1
          funext i
          change (if (i : ℕ) < t + 1 then K (Function.update σ c j i) else H i) = _
          by_cases hi : i = c
          · rw [hi, ec, Function.update_self]; exact ite_eq_left (Nat.lt_succ_self t)
          · rw [Function.update_of_ne hi, Function.update_of_ne hi]
            have hne : (i : ℕ) ≠ t := fun h => hi (Fin.ext h)
            by_cases hi' : (i : ℕ) < t
            · rw [ite_eq_left (by omega), hMlt i hi']
            · rw [ite_eq_right (by omega)]; exact (ite_eq_right (c := (i : ℕ) < t) hi').symm
      · rcases hlt i hi with hi | rfl
        · rw [eσ i hi]; exact hbij i hi
        · rw [ec]; exact hj
  obtain ⟨σ, hinj, hdec, hbij⟩ := key r le_rfl
  have hσ : Function.Bijective σ := by
    refine ⟨fun a b e => hinj a b a.2 b.2 e, fun k => ?_⟩
    by_contra hc
    push Not at hc
    -- a member that is not used lies in the join of the others
    have hg := (hdec r le_rfl).generate
    have hle : K k ≤ others K k := by
      refine le_top.trans (hg ▸ iSup_le fun i => ?_)
      rw [ite_eq_left i.2]; exact le_others (hc i)
    exact hK.ne_bot k (by rw [← (hK.isDirectProduct k).2.2.2, inf_eq_left.2 hle])
  exact ⟨Equiv.ofBijective σ hσ, hdec, fun i => by rw [pr_comp]; exact hbij i i.2⟩

end Exchange

end Arche.Lessons.GroupSeries.RemakDecompositionTools
