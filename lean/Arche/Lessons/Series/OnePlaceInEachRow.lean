import Mathlib

/-!
# One place in each row

`grp.series.jordan-holder.proof-one-place-in-each-row`, a proof of the theorem of Jordan and Hölder
`grp.series.jordan-holder`. The intersections of the two series form a table. Each row and each column
has exactly one place with a quotient that is not trivial, and these places are the bijection.
-/

namespace Arche.Lessons.Series.OnePlaceInEachRow

open Subgroup

variable {G : Type*} [Group G]

/-- `B` lies in `A`, is normal in it, and the quotient `A / B` is simple. -/
structure SimpleStep (A B : Subgroup G) : Prop where
  le : B ≤ A
  normal : (B.subgroupOf A).Normal
  simple : IsSimpleGroup (A ⧸ B.subgroupOf A)

/-- `G = S 0 ≥ S 1 ≥ ⋯ ≥ S n = 1`, each term normal in the one before it, with simple quotients. -/
structure CompositionSeries (G : Type*) [Group G] (n : ℕ) where
  term : Fin (n + 1) → Subgroup G
  first : term 0 = ⊤
  last : term (Fin.last n) = ⊥
  step : ∀ i : Fin n, SimpleStep (term i.castSucc) (term i.succ)

/-- The factor `S i / S (i + 1)`. -/
abbrev CompositionSeries.Factor {n : ℕ} (S : CompositionSeries G n) (i : Fin n) : Type _ :=
  S.term i.castSucc ⧸ (S.term i.succ).subgroupOf (S.term i.castSucc)

instance {n : ℕ} (S : CompositionSeries G n) (i : Fin n) :
    ((S.term i.succ).subgroupOf (S.term i.castSucc)).Normal := (S.step i).normal

/-- The product `D (i+1) j * D i (j+1)` by which the quotient at a place of the table is taken. -/
def below (A A' C C' : Subgroup G) : Subgroup G := (A' ⊓ C) ⊔ (A ⊓ C')

/-- The definition does not change if the two series are exchanged. -/
lemma below_swap (A A' C C' : Subgroup G) : below A A' C C' = below C C' A A' := by
  rw [below, below, sup_comm, inf_comm A C', inf_comm A' C]

lemma below_le {A A' C C' : Subgroup G} (hA : A' ≤ A) (hC : C' ≤ C) :
    below A A' C C' ≤ A ⊓ C :=
  sup_le (inf_le_inf_right _ hA) (inf_le_inf_left _ hC)

/-- `B j`: the image of `A ∩ C` in `A / A'`. -/
def image (A A' : Subgroup G) [(A'.subgroupOf A).Normal] (C : Subgroup G) :
    Subgroup (A ⧸ A'.subgroupOf A) :=
  (C.subgroupOf A).map (QuotientGroup.mk' (A'.subgroupOf A))

section Row

variable {A A' : Subgroup G} [(A'.subgroupOf A).Normal]

/-- The kernel in Step 1: an element `x` of `A ∩ C` goes into `B (j+1)` exactly if it lies in the
product `(A' ∩ C)(A ∩ C')`. If `x = d g` with `d ∈ A ∩ C'` and `g ∈ A'`, then `g = d⁻¹ x ∈ C`. -/
lemma mk_mem_image_iff {C C' : Subgroup G} (hA : A' ≤ A) (hC : C' ≤ C) {x : G} (hxA : x ∈ A)
    (hxC : x ∈ C) :
    QuotientGroup.mk' (A'.subgroupOf A) ⟨x, hxA⟩ ∈ image A A' C' ↔ x ∈ below A A' C C' := by
  constructor
  · rintro ⟨d, hd, hdx⟩
    have hdC : (d : G) ∈ C' := hd
    have hg : (d : G)⁻¹ * x ∈ A' :=
      (QuotientGroup.eq (s := A'.subgroupOf A) (a := d) (b := ⟨x, hxA⟩)).mp hdx
    have hgC : (d : G)⁻¹ * x ∈ C := C.mul_mem (C.inv_mem (hC hdC)) hxC
    have := mul_mem_sup (S := A ⊓ C') (T := A' ⊓ C) ⟨d.2, hdC⟩ ⟨hg, hgC⟩
    rwa [mul_inv_cancel_left, sup_comm] at this
  · intro hx
    have key : below A A' C C' ≤
        ((image A A' C').comap (QuotientGroup.mk' (A'.subgroupOf A))).map A.subtype := by
      refine sup_le ?_ ?_
      · intro g hg
        refine ⟨⟨g, hA hg.1⟩, ?_, rfl⟩
        have h1 : QuotientGroup.mk' (A'.subgroupOf A) ⟨g, hA hg.1⟩ = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hg.1
        change QuotientGroup.mk' (A'.subgroupOf A) ⟨g, hA hg.1⟩ ∈ image A A' C'
        rw [h1]
        exact one_mem _
      · intro d hd
        exact ⟨⟨d, hd.1⟩, ⟨⟨d, hd.1⟩, hd.2, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := key hx
    have : y = ⟨x, hxA⟩ := Subtype.ext hyx
    exact this ▸ hy

/-- Step 1, first claim: `B (j+1)` is normal in `B j`. -/
lemma image_normal {C C' : Subgroup G} (hC : C' ≤ C) (hn : (C'.subgroupOf C).Normal) :
    ((image A A' C').subgroupOf (image A A' C)).Normal := by
  refine ⟨?_⟩
  rintro ⟨_, ⟨x, hx, rfl⟩⟩ ⟨z, hz, hzx⟩ ⟨_, ⟨y, hy, rfl⟩⟩
  refine ⟨y * z * y⁻¹, hn.conj_mem ⟨z, hC hz⟩ hz ⟨y, hy⟩, ?_⟩
  rw [map_mul, map_mul, map_inv, hzx]
  rfl

/-- Step 1, second claim: the product is normal in `A ∩ C`, and the quotient `Q i j` is
isomorphic to `B j / B (j+1)`. -/
lemma place_equiv {C C' : Subgroup G} (hA : A' ≤ A) (hC : C' ≤ C)
    [((image A A' C').subgroupOf (image A A' C)).Normal] :
    ∃ _ : ((below A A' C C').subgroupOf (A ⊓ C)).Normal,
      Nonempty ((↥(A ⊓ C) ⧸ (below A A' C C').subgroupOf (A ⊓ C)) ≃*
        (↥(image A A' C) ⧸ (image A A' C').subgroupOf (image A A' C))) := by
  let φ : ↥(A ⊓ C) →* ↥(image A A' C) :=
    ((QuotientGroup.mk' (A'.subgroupOf A)).comp (inclusion inf_le_left)).codRestrict _
      fun x => ⟨⟨x, x.2.1⟩, x.2.2, rfl⟩
  let f := (QuotientGroup.mk' ((image A A' C').subgroupOf (image A A' C))).comp φ
  have hf : Function.Surjective f := by
    refine (QuotientGroup.mk'_surjective _).comp ?_
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, x.2, hx⟩, rfl⟩
  have hk : f.ker = (below A A' C C').subgroupOf (A ⊓ C) := by
    ext x
    exact (QuotientGroup.eq_one_iff (φ x)).trans (mk_mem_image_iff hA hC x.2.1 x.2.2)
  have hn : ((below A A' C C').subgroupOf (A ⊓ C)).Normal := hk ▸ f.normal_ker
  exact ⟨hn, ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)⟩⟩

/-- `Q i j` is trivial exactly if `B j = B (j+1)`. -/
lemma below_eq_iff {C C' : Subgroup G} (hA : A' ≤ A) (hC : C' ≤ C) :
    below A A' C C' = A ⊓ C ↔ image A A' C = image A A' C' := by
  constructor
  · intro h
    refine le_antisymm ?_ (Subgroup.map_mono (Subgroup.comap_mono hC))
    rintro _ ⟨x, hx, rfl⟩
    exact (mk_mem_image_iff hA hC x.2 hx).mpr (h ▸ ⟨x.2, hx⟩)
  · intro h
    refine le_antisymm (below_le hA hC) fun x hx => ?_
    exact (mk_mem_image_iff hA hC hx.1 hx.2).mp (h ▸ ⟨⟨x, hx.1⟩, hx.2, rfl⟩)

end Row

/-- The heart of Step 2: a series in a simple group, each term normal in the one before it, drops
exactly once, from everything to nothing. As in the prose, `j` is the largest index with
`B j` equal to the whole group. -/
lemma drops_once {S : Type*} [Group S] [IsSimpleGroup S] {m : ℕ} (B : Fin (m + 1) → Subgroup S)
    (first : B 0 = ⊤) (last : B (Fin.last m) = ⊥) (le : ∀ j : Fin m, B j.succ ≤ B j.castSucc)
    (normal : ∀ j : Fin m, ((B j.succ).subgroupOf (B j.castSucc)).Normal) :
    ∃ j : Fin m, B j.castSucc = ⊤ ∧ B j.succ = ⊥ ∧ ∀ k, B k.castSucc ≠ B k.succ → k = j := by
  classical
  have anti : Antitone B := Fin.antitone_iff_succ_le.mpr le
  let T := Finset.univ.filter fun k => B k = ⊤
  have hT : T.Nonempty := ⟨0, by simp [T, first]⟩
  have hmem : B (T.max' hT) = ⊤ := (Finset.mem_filter.mp (T.max'_mem hT)).2
  have hmax : ∀ k, B k = ⊤ → k ≤ T.max' hT := fun k hk => T.le_max' k (by simp [T, hk])
  have hne : T.max' hT ≠ Fin.last m := fun h => by
    rw [h, last] at hmem
    exact bot_ne_top hmem
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne
  rw [← hj] at hmem hmax
  have hnot : B j.succ ≠ ⊤ := fun h => absurd (hmax _ h) (not_le.mpr j.castSucc_lt_succ)
  have hnorm : (B j.succ).Normal := by
    refine ⟨fun x hx g => ?_⟩
    have hg : ∀ g : S, g ∈ B j.castSucc := fun g => hmem ▸ mem_top g
    exact (normal j).conj_mem ⟨x, hg x⟩ hx ⟨g, hg g⟩
  have hbot : B j.succ = ⊥ := hnorm.eq_bot_or_eq_top.resolve_right hnot
  refine ⟨j, hmem, hbot, fun k hk => ?_⟩
  rcases lt_trichotomy k j with h | h | h
  · have h1 : B k.succ = ⊤ := top_unique (hmem ▸ anti (Fin.succ_le_castSucc_iff.mpr h))
    exact absurd ((top_unique (h1 ▸ le k)).trans h1.symm) hk
  · exact h
  · have h1 : B k.castSucc = ⊥ := bot_unique (hbot ▸ anti (Fin.succ_le_castSucc_iff.mpr h))
    exact absurd (h1.trans (bot_unique (h1 ▸ le k)).symm) hk

/-- The quotient of everything by nothing. -/
lemma top_quot_bot {S : Type*} [Group S] {B B' : Subgroup S} [(B'.subgroupOf B).Normal]
    (h : B = ⊤) (h' : B' = ⊥) : Nonempty ((B ⧸ B'.subgroupOf B) ≃* S) := by
  subst h h'
  exact ⟨((QuotientGroup.quotientMulEquivOfEq (bot_subgroupOf _)).trans
    QuotientGroup.quotientBot).trans topEquiv⟩

/-- A place `D` with the subgroup `K` is marked if something is left, that is `D / K ≠ 1`. If it
belongs to the row or column with the factor `F`, then `D / K` is isomorphic to `F`. -/
def Leaves (D K : Subgroup G) (F : Type*) [Group F] : Prop :=
  ∃ _ : (K.subgroupOf D).Normal, Nonempty ((D ⧸ K.subgroupOf D) ≃* F)

/-- Step 2. In the row of the step `A > A'` there is exactly one `j` with `Q i j ≠ 1`, and for this
`j` the group `Q i j` is isomorphic to `A / A'`. -/
lemma row {A A' : Subgroup G} (hA : SimpleStep A A') [(A'.subgroupOf A).Normal] {m : ℕ}
    (H : CompositionSeries G m) :
    ∃ j : Fin m, ∀ k : Fin m,
      (below A A' (H.term k.castSucc) (H.term k.succ) ≠ A ⊓ H.term k.castSucc ↔ k = j) ∧
      (k = j → Leaves (A ⊓ H.term k.castSucc) (below A A' (H.term k.castSucc) (H.term k.succ))
        (A ⧸ A'.subgroupOf A)) := by
  have := hA.simple
  have normal := fun j : Fin m => image_normal (A := A) (A' := A') (H.step j).le (H.step j).normal
  obtain ⟨j, htop, hbot, huniq⟩ := drops_once (fun k => image A A' (H.term k))
    (by simp only [image, H.first, top_subgroupOf, ← MonoidHom.range_eq_map]
        exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _))
    (by simp only [image, H.last, bot_subgroupOf, Subgroup.map_bot])
    (fun k => Subgroup.map_mono (Subgroup.comap_mono (H.step k).le)) normal
  refine ⟨j, fun k => ⟨?_, ?_⟩⟩
  · rw [Ne, below_eq_iff hA.le (H.step k).le]
    refine ⟨huniq k, ?_⟩
    rintro rfl h
    exact bot_ne_top (hbot.symm.trans (h.symm.trans htop))
  · rintro rfl
    have := normal k
    obtain ⟨hn, ⟨e⟩⟩ := place_equiv (A := A) (A' := A') hA.le (H.step k).le
    obtain ⟨e'⟩ := top_quot_bot htop hbot
    exact ⟨hn, ⟨e.trans e'⟩⟩

/-- The theorem of Jordan and Hölder for an arbitrary group, by the table: two composition series
have the same length, and a bijection of the places matches isomorphic factors. -/
theorem onePlaceInEachRow {n m : ℕ} (S : CompositionSeries G n) (T : CompositionSeries G m) :
    n = m ∧ ∃ σ : Fin n ≃ Fin m, ∀ i, Nonempty (S.Factor i ≃* T.Factor (σ i)) := by
  -- Step 2: the rows
  choose σ hσ using fun i => row (S.step i) T
  -- Step 3: the columns, which are the rows of the exchanged table
  choose τ hτ using fun j => row (T.step j) S
  -- the exchange does not change which places are marked
  have swap : ∀ i j, j = σ i ↔ i = τ j := fun i j => by
    rw [← (hσ i j).1, ← (hτ j i).1, below_swap, inf_comm]
  -- Step 4: the marked places are a bijection
  let e : Fin n ≃ Fin m :=
    ⟨σ, τ, fun i => ((swap i _).mp rfl).symm, fun j => ((swap _ j).mpr rfl).symm⟩
  refine ⟨by simpa using Fintype.card_congr e, e, fun i => ?_⟩
  obtain ⟨_, ⟨a⟩⟩ := (hσ i (σ i)).2 rfl
  have h := (hτ (σ i) i).2 ((swap i _).mp rfl)
  rw [below_swap, inf_comm] at h
  obtain ⟨_, ⟨b⟩⟩ := h
  exact ⟨a.symm.trans b⟩

end Arche.Lessons.Series.OnePlaceInEachRow
