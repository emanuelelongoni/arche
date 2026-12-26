import Arche.Lessons.Series.OnePlaceInEachRow

/-!
# Uniqueness of operator pieces by a table

`grp.series.operator-jordan-holder-equivalence.proof-one-place-in-each-row`, a proof of
`grp.series.operator-jordan-holder-equivalence`. The table is the one of the proof without operators
(`Arche.Lessons.Series.OnePlaceInEachRow`), whose lemmas on single elements are imported. Here every
subgroup in the table is shown to be admissible, and every isomorphism to respect the operators.
-/

namespace Arche.Lessons.Next.N2Pieces.Operator

open Subgroup
open Arche.Lessons.Series.OnePlaceInEachRow
  (below below_swap below_le image mk_mem_image_iff image_normal below_eq_iff)

variable {W G : Type*} [Group G]

/-- A `W`-subgroup: each operator maps it into itself. The operators are any family of
endomorphisms, `op : W → G →* G`. -/
def Admissible (op : W → G →* G) (H : Subgroup G) : Prop := ∀ w, ∀ x ∈ H, op w x ∈ H

/-- The operators of a `W`-subgroup. -/
def restrictOp (op : W → G →* G) {A : Subgroup G} (hA : Admissible op A) (w : W) : A →* A :=
  ((op w).comp A.subtype).codRestrict A fun x => hA w x x.2

/-- The operators of the quotient `A / B`: `w (x B) = w(x) B`. -/
def quotOp (op : W → G →* G) {A B : Subgroup G} [(B.subgroupOf A).Normal] (hA : Admissible op A)
    (hB : Admissible op B) (w : W) : A ⧸ B.subgroupOf A →* A ⧸ B.subgroupOf A :=
  QuotientGroup.map _ _ (restrictOp op hA w) fun x hx => hB w x hx

/-- `G` is `W`-simple: not trivial, and `1` and `G` are the only normal `W`-subgroups. -/
def WSimple (op : W → G →* G) : Prop :=
  Nontrivial G ∧ ∀ N : Subgroup G, N.Normal → Admissible op N → N = ⊥ ∨ N = ⊤

/-- The two `W`-groups are `W`-isomorphic. -/
def WIso {H : Type*} [Group H] (op : W → G →* G) (op' : W → H →* H) : Prop :=
  ∃ e : G ≃* H, ∀ w x, e (op w x) = op' w (e x)

lemma WIso.symm {H : Type*} [Group H] {op : W → G →* G} {op' : W → H →* H} (h : WIso op op') :
    WIso op' op := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun w y => by rw [MulEquiv.symm_apply_eq, he, e.apply_symm_apply]⟩

lemma WIso.trans {H K : Type*} [Group H] [Group K] {op : W → G →* G} {op' : W → H →* H}
    {op'' : W → K →* K} (h : WIso op op') (h' : WIso op' op'') : WIso op op'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, fun w x => by simp [he, hf]⟩

/-- A `W`-composition series `G = S 0 ≥ S 1 ≥ ⋯ ≥ S n = 1`: all terms are `W`-subgroups, each is
normal in the one before it, and the quotients are `W`-simple. -/
structure CompositionSeries (op : W → G →* G) (n : ℕ) where
  term : Fin (n + 1) → Subgroup G
  first : term 0 = ⊤
  last : term (Fin.last n) = ⊥
  le : ∀ i : Fin n, term i.succ ≤ term i.castSucc
  normal : ∀ i : Fin n, ((term i.succ).subgroupOf (term i.castSucc)).Normal
  admissible : ∀ i, Admissible op (term i)
  simple : ∀ i : Fin n, WSimple (quotOp op (admissible i.castSucc) (admissible i.succ))

instance {op : W → G →* G} {n : ℕ} (S : CompositionSeries op n) (i : Fin n) :
    ((S.term i.succ).subgroupOf (S.term i.castSucc)).Normal := S.normal i

/-- The operators on the factor `S i / S (i + 1)`. -/
abbrev CompositionSeries.factorOp {op : W → G →* G} {n : ℕ} (S : CompositionSeries op n)
    (i : Fin n) := quotOp op (S.admissible i.castSucc) (S.admissible i.succ)

/-! ### The subgroups of the table are admissible -/

section Admissible

variable {op : W → G →* G} {A A' C C' : Subgroup G}

lemma Admissible.inf (hA : Admissible op A) (hC : Admissible op C) : Admissible op (A ⊓ C) :=
  fun w x hx => ⟨hA w x hx.1, hC w x hx.2⟩

lemma Admissible.sup (hA : Admissible op A) (hC : Admissible op C) : Admissible op (A ⊔ C) :=
  fun w => show A ⊔ C ≤ (A ⊔ C).comap (op w) from
    sup_le (fun x hx => Subgroup.mem_sup_left (hA w x hx)) fun x hx => Subgroup.mem_sup_right (hC w x hx)

lemma below_admissible (hA : Admissible op A) (hA' : Admissible op A') (hC : Admissible op C)
    (hC' : Admissible op C') : Admissible op (below A A' C C') :=
  (hA'.inf hC).sup (hA.inf hC')

/-- `B j`, the image of `D i j` in `A / A'`, is a `W`-subgroup. -/
lemma image_admissible [(A'.subgroupOf A).Normal] (hA : Admissible op A) (hA' : Admissible op A')
    (hC : Admissible op C) : Admissible (quotOp op hA hA') (image A A' C) := by
  rintro w _ ⟨x, hx, rfl⟩
  exact ⟨restrictOp op hA w x, hC w x hx, rfl⟩

/-- Step 1: `B j / B (j+1)` and `Q i j` are isomorphic as `W`-groups. The map is the restriction of
the projection of `A` onto `A / A'`, followed by a projection. -/
lemma place_wIso [(A'.subgroupOf A).Normal] (hA : Admissible op A) (hA' : Admissible op A')
    (hC : Admissible op C) (hC' : Admissible op C') (le : A' ≤ A) (le' : C' ≤ C)
    [((image A A' C').subgroupOf (image A A' C)).Normal] :
    ∃ _ : ((below A A' C C').subgroupOf (A ⊓ C)).Normal,
      WIso (quotOp op (hA.inf hC) (below_admissible hA hA' hC hC'))
        (quotOp (quotOp op hA hA') (image_admissible hA hA' hC)
          (image_admissible hA hA' hC')) := by
  let φ : ↥(A ⊓ C) →* ↥(image A A' C) :=
    ((QuotientGroup.mk' (A'.subgroupOf A)).comp (inclusion inf_le_left)).codRestrict _
      fun x => ⟨⟨x, x.2.1⟩, x.2.2, rfl⟩
  let f := (QuotientGroup.mk' ((image A A' C').subgroupOf (image A A' C))).comp φ
  have onto : Function.Surjective f := by
    refine (QuotientGroup.mk'_surjective _).comp ?_
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, x.2, hx⟩, rfl⟩
  have ker : f.ker = (below A A' C C').subgroupOf (A ⊓ C) := by
    ext x
    exact (QuotientGroup.eq_one_iff (φ x)).trans (mk_mem_image_iff le le' x.2.1 x.2.2)
  have hn : ((below A A' C C').subgroupOf (A ⊓ C)).Normal := ker ▸ f.normal_ker
  refine ⟨hn, (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f onto), fun w q => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ q
  rfl

end Admissible

/-- Step 2, the one drop: `W`-subgroups of a `W`-simple group, each normal in the one before it,
from everything to nothing. The place `j` is the last index with `B j` equal to the whole group. -/
lemma drops_once {S : Type*} [Group S] {op : W → S →* S} (hS : WSimple op) {m : ℕ}
    (B : Fin (m + 1) → Subgroup S) (first : B 0 = ⊤) (last : B (Fin.last m) = ⊥)
    (le : ∀ j : Fin m, B j.succ ≤ B j.castSucc)
    (normal : ∀ j : Fin m, ((B j.succ).subgroupOf (B j.castSucc)).Normal)
    (adm : ∀ j, Admissible op (B j)) :
    ∃ j : Fin m, B j.castSucc = ⊤ ∧ B j.succ = ⊥ ∧ ∀ k, B k.castSucc ≠ B k.succ → k = j := by
  classical
  have := hS.1
  have anti : Antitone B := Fin.antitone_iff_succ_le.mpr le
  obtain ⟨l, hl, hmax⟩ := (Finset.univ.filter fun k => B k = ⊤).exists_max_image id
    ⟨0, by simp [first]⟩
  replace hl : B l = ⊤ := (Finset.mem_filter.mp hl).2
  replace hmax : ∀ k, B k = ⊤ → k ≤ l := fun k hk => hmax k (by simp [hk])
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr fun h : l = Fin.last m =>
    bot_ne_top (last.symm.trans (h ▸ hl))
  have hnot : B j.succ ≠ ⊤ := fun h => absurd (hmax _ h) (not_le.mpr j.castSucc_lt_succ)
  have hnorm : (B j.succ).Normal := by
    have all : ∀ g : S, g ∈ B j.castSucc := fun g => hl ▸ mem_top g
    exact ⟨fun x hx g => (normal j).conj_mem ⟨x, all x⟩ hx ⟨g, all g⟩⟩
  have hbot : B j.succ = ⊥ := (hS.2 _ hnorm (adm _)).resolve_right hnot
  refine ⟨j, hl, hbot, fun k hk => ?_⟩
  rcases lt_trichotomy k j with h | h | h
  · have h1 : B k.succ = ⊤ := top_unique (hl ▸ anti (Fin.succ_le_castSucc_iff.mpr h))
    exact absurd ((top_unique (h1 ▸ le k)).trans h1.symm) hk
  · exact h
  · have h1 : B k.castSucc = ⊥ := bot_unique (hbot ▸ anti (Fin.succ_le_castSucc_iff.mpr h))
    exact absurd (h1.trans (bot_unique (h1 ▸ le k)).symm) hk

/-- The quotient of everything by nothing, with its operators. -/
lemma top_quot_bot {S : Type*} [Group S] {op : W → S →* S} {B B' : Subgroup S}
    [(B'.subgroupOf B).Normal] (hB : Admissible op B) (hB' : Admissible op B')
    (h : B = ⊤) (h' : B' = ⊥) : WIso (quotOp op hB hB') op := by
  subst h h'
  refine ⟨((QuotientGroup.quotientMulEquivOfEq (bot_subgroupOf _)).trans
    QuotientGroup.quotientBot).trans topEquiv, fun w q => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ q
  rfl

/-- `D / K`, with the operators of `D`, is `W`-isomorphic to the `W`-group with operators `f`. -/
def Leaves (op : W → G →* G) (D K : Subgroup G) {F : Type*} [Group F] (f : W → F →* F) : Prop :=
  ∃ (_ : (K.subgroupOf D).Normal) (hD : Admissible op D) (hK : Admissible op K),
    WIso (quotOp op hD hK) f

/-- Step 2. In the row of the step `A > A'` there is exactly one `j` with `Q i j ≠ 1`, and for this
`j` the group `Q i j` is `W`-isomorphic to `A / A'`. -/
lemma row {op : W → G →* G} {A A' : Subgroup G} [(A'.subgroupOf A).Normal] (le : A' ≤ A)
    (hA : Admissible op A) (hA' : Admissible op A') (hs : WSimple (quotOp op hA hA')) {m : ℕ}
    (H : CompositionSeries op m) :
    ∃ j : Fin m, ∀ k : Fin m,
      (below A A' (H.term k.castSucc) (H.term k.succ) ≠ A ⊓ H.term k.castSucc ↔ k = j) ∧
      (k = j → Leaves op (A ⊓ H.term k.castSucc)
        (below A A' (H.term k.castSucc) (H.term k.succ)) (quotOp op hA hA')) := by
  have := hs.1
  have normal := fun j : Fin m => image_normal (A := A) (A' := A') (H.le j) (H.normal j)
  have adm := fun k => image_admissible hA hA' (H.admissible k)
  obtain ⟨j, htop, hbot, huniq⟩ := drops_once hs (fun k => image A A' (H.term k))
    (by simp only [image, H.first, top_subgroupOf, ← MonoidHom.range_eq_map]
        exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _))
    (by simp only [image, H.last, bot_subgroupOf, Subgroup.map_bot])
    (fun k => Subgroup.map_mono (Subgroup.comap_mono (H.le k))) normal adm
  refine ⟨j, fun k => ⟨?_, ?_⟩⟩
  · rw [Ne, below_eq_iff le (H.le k)]
    refine ⟨huniq k, ?_⟩
    rintro rfl h
    exact bot_ne_top (hbot.symm.trans (h.symm.trans htop))
  · rintro rfl
    have := normal k
    obtain ⟨hn, e⟩ := place_wIso hA hA' (H.admissible k.castSucc) (H.admissible k.succ) le (H.le k)
    exact ⟨hn, _, _, e.trans (top_quot_bot _ _ htop hbot)⟩

/-- `grp.series.operator-jordan-holder-equivalence.proof-one-place-in-each-row`. Any two
`W`-composition series of a `W`-group are `W`-equivalent: they have the same length, and a bijection
of the places matches `W`-isomorphic factors. The set `W` and the group are arbitrary. -/
theorem onePlaceInEachRow (op : W → G →* G) {n m : ℕ} (S : CompositionSeries op n)
    (T : CompositionSeries op m) :
    n = m ∧ ∃ σ : Fin n ≃ Fin m, ∀ i, WIso (S.factorOp i) (T.factorOp (σ i)) := by
  -- Step 2: the rows
  choose σ hσ using fun i => row (S.le i) _ _ (S.simple i) T
  -- Step 3: the columns, which are the rows of the exchanged table
  choose τ hτ using fun j => row (T.le j) _ _ (T.simple j) S
  have swap : ∀ i j, j = σ i ↔ i = τ j := fun i j => by
    rw [← (hσ i j).1, ← (hτ j i).1, below_swap, inf_comm]
  -- Step 4: the marked places are a bijection
  let e : Fin n ≃ Fin m :=
    ⟨σ, τ, fun i => ((swap i _).mp rfl).symm, fun j => ((swap _ j).mpr rfl).symm⟩
  refine ⟨by simpa using Fintype.card_congr e, e, fun i => ?_⟩
  obtain ⟨_, _, _, a⟩ := (hσ i (σ i)).2 rfl
  have h := (hτ (σ i) i).2 ((swap i _).mp rfl)
  rw [below_swap, inf_comm] at h
  obtain ⟨_, _, _, b⟩ := h
  exact a.symm.trans b

/-- The extreme cases: the trivial group has a series of length `0`, for any operators, and so all
its `W`-composition series have length `0`. -/
example [Subsingleton G] (op : W → G →* G) {n : ℕ} (S : CompositionSeries op n) : n = 0 :=
  (onePlaceInEachRow op S (m := 0)
    ⟨fun _ => ⊤, rfl, Subsingleton.elim _ _, fun i => i.elim0, fun i => i.elim0,
      fun _ _ _ _ => mem_top _, fun i => i.elim0⟩).1

/-- No operators: every subgroup is admissible. -/
example [IsEmpty W] (op : W → G →* G) (H : Subgroup G) : Admissible op H := fun w => isEmptyElim w

end Arche.Lessons.Next.N2Pieces.Operator
