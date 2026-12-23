import Mathlib.Analysis.Convex.Radon
import Mathlib.Order.PiLex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Option
import Mathlib.Tactic

namespace Arche.Lessons.DiscreteGeometry.HellyVariants
open Finset Module

variable {d : ℕ}

/-- `w` is the least point of `K` when the points are ordered like words in a dictionary. -/
def IsLow (K : Set (Fin d → ℝ)) (w : Fin d → ℝ) : Prop := w ∈ K ∧ ∀ x ∈ K, toLex w ≤ toLex x

lemma IsLow.unique {K : Set (Fin d → ℝ)} {w w' : Fin d → ℝ} (h : IsLow K w) (h' : IsLow K w') :
    w = w' := toLex.injective (le_antisymm (h.2 _ h'.1) (h'.2 _ h.1))

lemma lex_lt {x w : Fin d → ℝ} :
    toLex x < toLex w ↔ ∃ i, (∀ j < i, x j = w j) ∧ x i < w i := Iff.rfl

/-- The set of all `x < w` is convex. -/
lemma convex_below (w : Fin d → ℝ) : Convex ℝ {x : Fin d → ℝ | toLex x < toLex w} := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · have : b = 1 := by linarith
    subst this; simpa using hy
  rcases hb.eq_or_lt with rfl | hb
  · have : a = 1 := by linarith
    subst this; simpa using hx
  obtain ⟨i, hi, hi'⟩ := lex_lt.1 hx
  obtain ⟨j, hj, hj'⟩ := lex_lt.1 hy
  have e : ∀ k, w k = a * w k + b * w k := fun k => by rw [← add_mul, hab, one_mul]
  refine lex_lt.2 ⟨min i j, fun k hk => ?_, ?_⟩
  · have h1 := hi k (hk.trans_le (min_le_left _ _))
    have h2 := hj k (hk.trans_le (min_le_right _ _))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1, h2, ← e]
  · have h1 : x (min i j) ≤ w (min i j) := by
      rcases (min_le_left i j).eq_or_lt with h | h
      · rw [h]; exact hi'.le
      · exact (hi _ h).le
    have h2 : y (min i j) ≤ w (min i j) := by
      rcases (min_le_right i j).eq_or_lt with h | h
      · rw [h]; exact hj'.le
      · exact (hj _ h).le
    have h3 : x (min i j) < w (min i j) ∨ y (min i j) < w (min i j) := by
      rcases min_choice i j with h | h
      · left; rw [h]; exact hi'
      · right; rw [h]; exact hj'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e (min i j)]
    have g1 := mul_le_mul_of_nonneg_left h1 ha.le
    have g2 := mul_le_mul_of_nonneg_left h2 hb.le
    rcases h3 with h3 | h3
    · have := mul_lt_mul_of_pos_left h3 ha; linarith
    · have := mul_lt_mul_of_pos_left h3 hb; linarith

/-- Each nonempty compact set has a least point: minimise one coordinate after the other. -/
lemma exists_low {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ w, IsLow K w := by
  have step : ∀ k ≤ d, ∃ K' ⊆ K, IsCompact K' ∧ K'.Nonempty ∧
      (∀ x ∈ K', ∀ y ∈ K', ∀ i : Fin d, (i : ℕ) < k → x i = y i) ∧
      ∀ x ∈ K, x ∉ K' → ∀ y ∈ K', toLex y < toLex x := by
    intro k
    induction k with
    | zero =>
      exact fun _ => ⟨K, subset_rfl, hK, hne, fun _ _ _ _ i hi => absurd hi (by omega),
        fun x hx h => absurd hx h⟩
    | succ k ih =>
      intro hk
      obtain ⟨K', hsub, hc, hne', hag, hlow⟩ := ih (by omega)
      let c : Fin d := ⟨k, hk⟩
      obtain ⟨y₀, hy₀, hmin⟩ := hc.exists_isMinOn hne' (continuous_apply c).continuousOn
      refine ⟨K' ∩ {y | y c = y₀ c}, Set.inter_subset_left.trans hsub,
        hc.inter_right (isClosed_eq (continuous_apply c) continuous_const), ⟨y₀, hy₀, rfl⟩, ?_, ?_⟩
      · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact hag x hx y hy i h
        · have : i = c := Fin.ext h
          rw [this]; exact Eq.trans hx' (Eq.symm hy')
      · intro x hx hx' y hy
        by_cases h : x ∈ K'
        · have hne : x c ≠ y₀ c := fun e => hx' ⟨h, e⟩
          have hlt : y₀ c < x c := lt_of_le_of_ne (hmin h) hne.symm
          exact lex_lt.2 ⟨c, fun j hj => hag y hy.1 x h j hj, lt_of_eq_of_lt hy.2 hlt⟩
        · exact hlow x hx h y hy.1
  obtain ⟨K', hsub, -, ⟨w, hw⟩, hag, hlow⟩ := step d le_rfl
  refine ⟨w, hsub hw, fun x hx => ?_⟩
  by_cases h : x ∈ K'
  · exact le_of_eq (congrArg toLex (funext fun i => hag w hw x h i i.2))
  · exact (hlow x hx h w hw).le

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma compact_inter {K : ι → Set (Fin d → ℝ)} {s : Finset ι} (hs : d ≤ #s)
    (hK : ∀ i ∈ s, IsCompact (K i)) : IsCompact (⋂ i ∈ s, K i) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · have : d = 0 := by simpa using hs
    subst this
    exact (Set.toFinite _).isCompact
  · exact (hK i hi).of_isClosed_subset (isClosed_biInter fun j hj => (hK j hj).isClosed)
      (Set.biInter_subset_of_mem hi)

/-- Step 1: the least common point of `d + 1` convex sets is the least common point of some `d`
of them. -/
lemma low_of_erase {K : ι → Set (Fin d → ℝ)} {s : Finset ι} (hs : #s = d + 1)
    (hK : ∀ i ∈ s, Convex ℝ (K i)) {w : Fin d → ℝ} (hw : IsLow (⋂ i ∈ s, K i) w) :
    ∃ i ∈ s, IsLow (⋂ j ∈ s.erase i, K j) w := by
  -- the `d + 2` convex sets `H, K₁, …, K_{d+1}`
  let F : Option ι → Set (Fin d → ℝ) := fun o => o.elim {x | toLex x < toLex w} K
  have hempty : ¬ (⋂ o ∈ insertNone s, F o).Nonempty := by
    rintro ⟨x, hx⟩
    rw [Set.mem_iInter₂] at hx
    have h1 : toLex x < toLex w := hx none (none_mem_insertNone)
    have h2 : x ∈ ⋂ i ∈ s, K i := Set.mem_iInter₂.2 fun i hi => hx (some i) (some_mem_insertNone.2 hi)
    exact absurd (hw.2 x h2) (not_le.2 h1)
  have helly : ∃ I ⊆ insertNone s, #I = d + 1 ∧ ¬ (⋂ o ∈ I, F o).Nonempty := by
    by_contra hno
    push Not at hno
    refine hempty (Convex.helly_theorem (𝕜 := ℝ) ?_ ?_ fun I hI hc => ?_)
    · rw [card_insertNone, hs]; simp
    · intro o ho
      cases o with
      | none => exact convex_below w
      | some i => exact hK i (some_mem_insertNone.1 ho)
    · exact Set.ne_empty_iff_nonempty.1 (by simpa using hno I hI (by simpa using hc))
  obtain ⟨I, hI, hc, hemp⟩ := helly
  -- `H` is among the `d + 1` sets without a common point
  have hnone : none ∈ I := by
    by_contra h
    refine hemp ⟨w, Set.mem_iInter₂.2 fun o ho => ?_⟩
    cases o with
    | none => exact absurd ho h
    | some i => exact Set.mem_iInter₂.1 hw.1 i (some_mem_insertNone.1 (hI ho))
  have hsub : eraseNone I ⊆ s := fun i hi => some_mem_insertNone.1 (hI (mem_eraseNone.1 hi))
  have hcard : #(eraseNone I) = d := by
    have : I = insertNone (eraseNone I) := by rw [insertNone_eraseNone, insert_eq_of_mem hnone]
    rw [this, card_insertNone] at hc; omega
  obtain ⟨i, hi⟩ := card_eq_one.1
    (show #(s \ eraseNone I) = 1 by rw [card_sdiff_of_subset hsub]; omega)
  have his : i ∈ s := (mem_sdiff.1 (hi ▸ mem_singleton_self i : i ∈ s \ eraseNone I)).1
  have he : s.erase i = eraseNone I := by
    rw [← sdiff_singleton_eq_erase, ← hi, Finset.sdiff_sdiff_eq_self hsub]
  refine ⟨i, his, ?_, fun x hx => ?_⟩
  · exact Set.biInter_mono (fun j hj => mem_of_mem_erase hj) (fun _ _ => subset_rfl) hw.1
  · by_contra hlt
    refine hemp ⟨x, Set.mem_iInter₂.2 fun o ho => ?_⟩
    cases o with
    | none => exact not_le.1 hlt
    | some j => exact Set.mem_iInter₂.1 hx j (he ▸ mem_eraseNone.2 ho)

/-- Step 2, part (a). -/
lemma lovasz (𝓕 : Fin (d + 1) → Finset (Set (Fin d → ℝ))) (hne : ∀ i, (𝓕 i).Nonempty)
    (hc : ∀ i, ∀ L ∈ 𝓕 i, IsCompact L) (hv : ∀ i, ∀ L ∈ 𝓕 i, Convex ℝ L)
    (h : ∀ K : Fin (d + 1) → Set (Fin d → ℝ), (∀ i, K i ∈ 𝓕 i) → (⋂ i, K i).Nonempty) :
    ∃ i, (⋂ L ∈ 𝓕 i, L).Nonempty := by
  classical
  -- the least common point for each choice of `d` sets
  have low : ∀ (i : Fin (d + 1)) (K : Fin (d + 1) → Set (Fin d → ℝ)), (∀ i, K i ∈ 𝓕 i) →
      ∃ w, IsLow (⋂ j ∈ univ.erase i, K j) w := fun i K hK =>
    exists_low (compact_inter (by simp) fun j _ => hc j _ (hK j))
      ((h K hK).mono fun x hx => Set.mem_iInter₂.2 fun j _ => Set.mem_iInter.1 hx j)
  choose! m hm using low
  obtain ⟨⟨i, K⟩, hp, hmax⟩ := exists_max_image
    ((univ : Finset (Fin (d + 1))) ×ˢ Fintype.piFinset 𝓕) (fun p => toLex (m p.1 p.2))
    (univ_nonempty.product (Fintype.piFinset_nonempty.2 hne))
  have hK : ∀ j, K j ∈ 𝓕 j := Fintype.mem_piFinset.1 (mem_product.1 hp).2
  have hvlow := hm i K hK
  refine ⟨i, m i K, Set.mem_iInter₂.2 fun L hL => ?_⟩
  by_contra hvL
  let K' := Function.update K i L
  have hK' : ∀ j, K' j ∈ 𝓕 j := fun j => by
    by_cases e : j = i
    · subst e; simpa [K'] using hL
    · simpa [K', Function.update_of_ne e] using hK j
  have huniv : (⋂ j ∈ (univ : Finset (Fin (d + 1))), K' j) = ⋂ j, K' j := by simp
  obtain ⟨w, hw⟩ := exists_low (K := ⋂ j ∈ (univ : Finset (Fin (d + 1))), K' j)
    (compact_inter (by simp) fun j _ => hc j _ (hK' j)) (huniv ▸ h K' hK')
  have hwL : w ∈ L := by
    have := Set.mem_iInter₂.1 hw.1 i (mem_univ i)
    simpa [K'] using this
  have hle : toLex (m i K) ≤ toLex w := hvlow.2 w (Set.mem_iInter₂.2 fun j hj => by
    have := Set.mem_iInter₂.1 hw.1 j (mem_univ j)
    simpa [K', Function.update_of_ne (ne_of_mem_erase hj)] using this)
  have hlt : toLex (m i K) < toLex w := lt_of_le_of_ne hle fun e => hvL (by
    rw [toLex.injective e]; exact hwL)
  obtain ⟨i', -, hi'⟩ := low_of_erase (by simp) (fun j _ => hv j _ (hK' j)) hw
  have e : m i' K' = w := (hm i' K' hK').unique hi'
  have := hmax (i', K') (mem_product.2 ⟨mem_univ _, Fintype.mem_piFinset.2 hK'⟩)
  simp only [e] at this
  exact absurd this (not_le.2 hlt)

open scoped Classical in
/-- Step 3, part (b). -/
lemma katchalski_liu {n : ℕ} (hn : d + 1 ≤ n) (K : Fin n → Set (Fin d → ℝ))
    (hc : ∀ i, IsCompact (K i)) (hv : ∀ i, Convex ℝ (K i)) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (h : α * (n.choose (d + 1) : ℝ) ≤
      #{I ∈ powersetCard (d + 1) (univ : Finset (Fin n)) | (⋂ i ∈ I, K i).Nonempty}) :
    ∃ v : Fin d → ℝ, α / (d + 1) * n ≤ #{i | v ∈ K i} := by
  classical
  set G : Finset (Finset (Fin n)) :=
    {I ∈ powersetCard (d + 1) (univ : Finset (Fin n)) | (⋂ i ∈ I, K i).Nonempty}
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hnd : ((n - d : ℕ) : ℝ) = n - d := Nat.cast_sub (by omega)
  have hnd0 : (0 : ℝ) < n - d := by rw [← hnd]; exact_mod_cast (by omega : 0 < n - d)
  -- `d` of the `d + 1` sets have the same least point
  have sel : ∀ I ∈ G, ∃ (i : Fin n) (w : Fin d → ℝ), i ∈ I ∧ IsLow (⋂ j ∈ I, K j) w ∧
      IsLow (⋂ j ∈ I.erase i, K j) w := by
    intro I hI
    obtain ⟨hI, hne⟩ := mem_filter.1 hI
    have hcard := (mem_powersetCard.1 hI).2
    obtain ⟨w, hw⟩ := exists_low (compact_inter (by omega) fun j _ => hc j) hne
    obtain ⟨i, hi, hi'⟩ := low_of_erase hcard (fun j _ => hv j) hw
    exact ⟨i, w, hi, hw, hi'⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  choose! e w he hw hw' using sel
  -- some choice of `d` sets is obtained often
  obtain ⟨J, hJ, hcount⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := G) (t := powersetCard d univ) (f := fun I => I.erase (e I))
    (b := α * ((n : ℝ) - d) / (d + 1)) (fun I hI => by
      have hcard := (mem_powersetCard.1 (mem_filter.1 hI).1).2
      exact mem_powersetCard.2 ⟨subset_univ _, by rw [card_erase_of_mem (he I hI), hcard]; rfl⟩)
    (powersetCard_nonempty.2 (by simp; omega)) (by
      refine le_trans (le_of_eq ?_) h
      rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := Nat.choose_succ_right_eq n d
      have : (n.choose (d + 1) : ℝ) * (d + 1) = n.choose d * (n - d) := by
        rw [← hnd]; exact_mod_cast this
      field_simp
      linarith)
  have hJc := (mem_powersetCard.1 hJ).2
  obtain ⟨I₀, hI₀⟩ : ({I ∈ G | I.erase (e I) = J} : Finset _).Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < α * ((n : ℝ) - d) / (d + 1) := by positivity
    exact_mod_cast this.trans_le hcount
  obtain ⟨hI₀, hJ₀⟩ := mem_filter.1 hI₀
  have hvJ : IsLow (⋂ j ∈ J, K j) (w I₀) := hJ₀ ▸ hw' I₀ hI₀
  refine ⟨w I₀, ?_⟩
  -- each of them has one more set, and it contains the point
  have hsub : ({I ∈ G | I.erase (e I) = J} : Finset _) ⊆
      ({i | w I₀ ∈ K i ∧ i ∉ J} : Finset (Fin n)).image fun i => insert i J := by
    intro I hI
    obtain ⟨hI, hIJ⟩ := mem_filter.1 hI
    refine mem_image.2 ⟨e I, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · have : w I₀ = w I := hvJ.unique (hIJ ▸ hw' I hI)
      rw [this]; exact Set.mem_iInter₂.1 (hw I hI).1 _ (he I hI)
    · rw [← hIJ]; exact notMem_erase _ _
    · rw [← hIJ]; exact insert_erase (he I hI)
  have hle := (card_le_card hsub).trans card_image_le
  have hsplit : #({i | w I₀ ∈ K i} : Finset (Fin n)) =
      #J + #({i | w I₀ ∈ K i ∧ i ∉ J} : Finset (Fin n)) := by
    rw [← card_union_of_disjoint (by
      rw [disjoint_left]; intro i hi hi'; exact (mem_filter.1 hi').2.2 hi)]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro hi; by_cases hiJ : i ∈ J; exacts [Or.inl hiJ, Or.inr ⟨hi, hiJ⟩]
    · rintro (hi | hi)
      · exact Set.mem_iInter₂.1 hvJ.1 i hi
      · exact hi.1
  rw [hsplit, hJc]
  push_cast
  have h2 : α * ((n : ℝ) - d) / (d + 1) ≤ #({i | w I₀ ∈ K i ∧ i ∉ J} : Finset (Fin n)) :=
    hcount.trans (by exact_mod_cast hle)
  have h3 : α / (d + 1) * n = α * ((n : ℝ) - d) / (d + 1) + α * d / (d + 1) := by
    field_simp; ring
  have h4 : α * d / (d + 1) ≤ d := by
    rw [div_le_iff₀ hd]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  linarith

/-- `geo.discrete.helly-variants.proof`. (a) If each choice of one set from each of `d + 1` finite
nonempty families of compact convex sets in `ℝᵈ` has a common point, then so has one whole family.
(b) If at least `α (n choose d+1)` of the choices of `d + 1` of `n ≥ d + 1` compact convex sets have
a common point, some point lies in at least `α n / (d+1)` of the sets. -/
theorem helly_variants (d : ℕ) :
    (∀ 𝓕 : Fin (d + 1) → Finset (Set (Fin d → ℝ)), (∀ i, (𝓕 i).Nonempty) →
      (∀ i, ∀ L ∈ 𝓕 i, IsCompact L ∧ Convex ℝ L) →
      (∀ K : Fin (d + 1) → Set (Fin d → ℝ), (∀ i, K i ∈ 𝓕 i) → (⋂ i, K i).Nonempty) →
      ∃ i, (⋂ L ∈ 𝓕 i, L).Nonempty) ∧
    ∀ (n : ℕ) (K : Fin n → Set (Fin d → ℝ)) (α : ℝ), d + 1 ≤ n →
      (∀ i, IsCompact (K i) ∧ Convex ℝ (K i)) → 0 < α → α ≤ 1 →
      α * (n.choose (d + 1) : ℝ) ≤ Set.ncard {I : Finset (Fin n) | #I = d + 1 ∧
        (⋂ i ∈ I, K i).Nonempty} →
      ∃ v : Fin d → ℝ, α / (d + 1) * n ≤ Set.ncard {i | v ∈ K i} := by
  classical
  refine ⟨fun 𝓕 hne hK h => lovasz 𝓕 hne (fun i L hL => (hK i L hL).1)
    (fun i L hL => (hK i L hL).2) h, fun n K α hn hK h0 h1 h => ?_⟩
  have e : {I : Finset (Fin n) | #I = d + 1 ∧ (⋂ i ∈ I, K i).Nonempty} =
      (({I ∈ powersetCard (d + 1) (univ : Finset (Fin n)) | (⋂ i ∈ I, K i).Nonempty} :
        Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    ext I; simp
  rw [e, Set.ncard_coe_finset] at h
  obtain ⟨v, hv⟩ := katchalski_liu hn K (fun i => (hK i).1) (fun i => (hK i).2) h0 h1 h
  refine ⟨v, hv.trans (le_of_eq ?_)⟩
  rw [← Set.ncard_coe_finset]; congr 2; ext i; simp

end Arche.Lessons.DiscreteGeometry.HellyVariants
