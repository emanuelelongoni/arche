import Arche.Lessons.Quivers.Barcode
import Arche.Lessons.Quivers.KrullSchmidt
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Prod.Lex.Basic

/-! The bar code of a function on the simplices of a complex, and its independence of the order
(`ring.quivers.stability`, part (a)). -/

namespace Arche.Lessons.Quivers.Levels

open Finset Rep Homology Reduction Ranks IntervalOrder Adapted

universe u
variable {W : Type} [LinearOrder W]

/-- A real function on the simplices of `X` that grows from faces to simplices. -/
def Grows (X : Finset (Finset W)) (f : Finset W → ℝ) : Prop :=
  ∀ s ∈ X, ∀ t ∈ X, s ⊆ t → f s ≤ f t

/-- An order of the simplices by growing values of `f`, with faces before the simplices that
contain them. -/
structure Fits (X : Finset (Finset W)) (f : Finset W → ℝ) {N : ℕ} (σ : Fin N → Finset W) : Prop where
  inj : Function.Injective σ
  mem : ∀ t, t ∈ X ↔ ∃ i, σ i = t
  mono : ∀ i j, i ≤ j → f (σ i) ≤ f (σ j)
  face : ∀ i j, σ i ⊆ σ j → i ≤ j

lemma Fits.filtration {X : Finset (Finset W)} (hX : IsComplex X) {f : Finset W → ℝ} {N : ℕ}
    {σ : Fin N → Finset W} (h : Fits X f σ) : Filtration σ := by
  refine ⟨h.inj, fun j t ht => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_stage.1 ht
  have h1 := hX (σ i) ((h.mem _).2 ⟨i, rfl⟩)
  refine ⟨h1.1, fun s hs hs' => ?_⟩
  obtain ⟨l, rfl⟩ := (h.mem s).1 (h1.2 s hs hs')
  exact mem_stage.2 ⟨l, (h.face _ _ hs).trans hi, rfl⟩

omit [LinearOrder W] in
/-- There is such an order. -/
lemma exists_fits {X : Finset (Finset W)} {f : Finset W → ℝ} (hf : Grows X f) :
    ∃ σ : Fin X.card → Finset W, Fits X f σ := by
  classical
  let e : Fin X.card ≃ X := X.equivFin.symm
  let key (i : Fin X.card) : ℝ ×ₗ ℕ := toLex (f (e i), (e i : Finset W).card)
  let p := Tuple.sort key
  have hp : ∀ i j, i ≤ j → key (p i) ≤ key (p j) := fun i j h => Tuple.monotone_sort key h
  refine ⟨fun i => e (p i), fun i j h => p.injective (e.injective (Subtype.ext h)),
    fun t => ⟨fun ht => ⟨p.symm (e.symm ⟨t, ht⟩), by simp⟩, ?_⟩, fun i j h => ?_, fun i j h => ?_⟩
  · rintro ⟨i, rfl⟩; exact (e (p i)).2
  · rcases Prod.Lex.toLex_le_toLex.1 (hp i j h) with h' | h'
    exacts [h'.le, h'.1.le]
  · by_contra hij
    have hij := not_le.1 hij
    have h1 := hf _ (e (p i)).2 _ (e (p j)).2 h
    have h2 : ((e (p i) : Finset W)).card < (e (p j) : Finset W).card := by
      refine card_lt_card (lt_of_le_of_ne h fun h' => ?_)
      exact hij.ne' (p.injective (e.injective (Subtype.ext h')))
    rcases Prod.Lex.toLex_le_toLex.1 (hp j i hij.le) with h' | h'
    · exact absurd h1 (not_le.2 h')
    · exact absurd h'.2 (not_le.2 h2)

/-- A bar `[b, d)` with `d ≤ ∞`. -/
abbrev Br := ℝ × WithTop ℝ

/-- The bar of the summand from the stage `lo` to the stage `hi`: it begins with the value at the
simplex `lo`, and it ends with the value at the simplex after `hi`, or at `∞` if there is none. -/
noncomputable def bar (f : Finset W → ℝ) {N : ℕ} (σ : Fin N → Finset W) (lo hi : Fin N) : Br :=
  (f (σ lo), if h : (hi : ℕ) + 1 < N then ((f (σ ⟨hi + 1, h⟩) : ℝ) : WithTop ℝ) else ⊤)

/-- The length is not `0`. -/
def Long (b : Br) : Prop := b.2 ≠ (b.1 : WithTop ℝ)

open Classical in
/-- `B` is the family of the bars of `f`: it comes from an order that fits to `f` and from a
decomposition of the homology of the stages, where the bars of length `0` are omitted. -/
def IsBarcode (K : Type u) [Field K] (X : Finset (Finset W)) (f : Finset W → ℝ) (B : Multiset Br) :
    Prop :=
  ∃ (N : ℕ) (σ : Fin N → Finset W) (r : ℕ) (lo hi : Fin r → Fin N), Fits X f σ ∧
    (∀ x, lo x ≤ hi x) ∧ (homRep K (stage σ) (stage_mono σ)).Iso
      (dsum fun x => interval (up N) (lo x) (hi x)) ∧
    B = ((univ : Finset (Fin r)).val.map fun x => bar f σ (lo x) (hi x)).filter Long

variable (K : Type u) [Field K]

lemma exists_barcode {X : Finset (Finset W)} {f : Finset W → ℝ} (hf : Grows X f) :
    ∃ B, IsBarcode K X f B := by
  obtain ⟨σ, hσ⟩ := exists_fits hf
  obtain ⟨r, lo, hi, h1, h2⟩ := (Interval.interval_decomposition up_line).2.2
    (homRep K (stage σ) (stage_mono σ))
  exact ⟨_, _, σ, r, lo, hi, hσ, h1, h2, rfl⟩

/-! ### The stages of the values -/

/-- The simplices with values `≤ s k`, where `s 0 < s 1 < ⋯` are the values of `f`. They do not
depend on an order of the simplices. -/
noncomputable def level (X : Finset (Finset W)) (f : Finset W → ℝ) (k : Fin (X.image f).card) :
    Finset (Finset W) := X.filter fun t => f t ≤ (X.image f).orderEmbOfFin rfl k

omit [LinearOrder W] in
lemma level_mono (X : Finset (Finset W)) (f : Finset W → ℝ) (i j) (h : i ≤ j) :
    level X f i ⊆ level X f j := by
  intro t ht
  rw [level, mem_filter] at ht ⊢
  exact ⟨ht.1, ht.2.trans (((X.image f).orderEmbOfFin rfl).monotone h)⟩

variable {K}

lemma Hmap_Hmap {X Y T : Finset (Finset W)} (h : X ⊆ Y) (h' : Y ⊆ T) (y : H K X) :
    Hmap h' (Hmap h y) = Hmap (h.trans h') y := by
  obtain ⟨z, hz, rfl⟩ := exists_cl y
  exact (congrArg _ (Hqmap_cl _ _ hz)).trans
    ((Hqmap_cl _ _ (Z_mono h hz)).trans (Hqmap_cl _ _ hz).symm)

lemma Hmap_bijective {X Y : Finset (Finset W)} (h : X = Y) :
    Function.Bijective (Hmap (K := K) h.subset) := by
  subst h
  have : ∀ y : H K X, Hmap (K := K) (Finset.Subset.refl X) y = y := by
    intro y
    obtain ⟨z, hz, rfl⟩ := exists_cl y
    exact Hqmap_cl _ _ hz
  exact ⟨fun x y e => by rw [← this x, ← this y]; exact e, fun y => ⟨y, this y⟩⟩

/-- The bars of positive length are the summands of the homology of the stages of the values. -/
lemma level_decomposition {X : Finset (Finset W)} {f : Finset W → ℝ} {B : Multiset Br}
    (hB : IsBarcode K X f B) :
    ∃ (κ : Type) (_ : Fintype κ) (l h : κ → Fin (X.image f).card), (∀ x, l x ≤ h x) ∧
      (homRep K (level X f) (level_mono X f)).Iso (dsum fun x => interval (up _) (l x) (h x)) ∧
      B = (univ : Finset κ).val.map fun x =>
        (((X.image f).orderEmbOfFin rfl (l x), if h' : (h x : ℕ) + 1 < (X.image f).card then
          (((X.image f).orderEmbOfFin rfl ⟨h x + 1, h'⟩ : ℝ) : WithTop ℝ) else ⊤) : Br) := by
  classical
  obtain ⟨N, σ, r, lo, hi, hσ, hlo, hiso, rfl⟩ := hB
  set s := (X.image f).orderEmbOfFin rfl with hs
  have hval (i : Fin N) : ∃ q, s q = f (σ i) := by
    have : f (σ i) ∈ Set.range s := by
      rw [hs, range_orderEmbOfFin]
      exact mem_coe.2 (mem_image_of_mem f ((hσ.mem _).2 ⟨i, rfl⟩))
    exact this
  -- the last simplex with a value `≤ s k`
  have hφ (k : Fin (X.image f).card) : ∃ i : Fin N, ∀ j, j ≤ i ↔ f (σ j) ≤ s k := by
    have h1 : s k ∈ X.image f := orderEmbOfFin_mem _ _ _
    obtain ⟨t, ht, e⟩ := mem_image.1 h1
    obtain ⟨i₀, rfl⟩ := (hσ.mem t).1 ht
    let A := univ.filter fun j => f (σ j) ≤ s k
    have hA : A.Nonempty := ⟨i₀, by simp [A, e]⟩
    refine ⟨A.max' hA, fun j => ⟨fun h => ?_, fun h => A.le_max' _ (by simp [A, h])⟩⟩
    exact (hσ.mono _ _ h).trans (mem_filter.1 (A.max'_mem hA)).2
  choose φ hφ using hφ
  have hlevel (k) : stage σ (φ k) = level X f k := by
    ext t
    rw [mem_stage, level, mem_filter, hσ.mem]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, (hφ k i).1 hi⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, (hφ k i).2 hi, rfl⟩
  obtain ⟨v, hv⟩ := of_iso hiso
  -- the maps of the first representation send the vector of a bar to that of the same bar
  have hcomp (x : Fin r) (i : Fin N) (hx : lo x ≤ i) : ∀ (j : ℕ) (hj : j < N) (hij : i ≤ ⟨j, hj⟩),
      Hmap (stage_mono σ i ⟨j, hj⟩ hij) (v x i) = v x ⟨j, hj⟩ := by
    intro j hj hij
    have hij' : (i : ℕ) ≤ j := hij
    induction j, hij' using Nat.le_induction with
    | base =>
      obtain ⟨z, hz, e⟩ := exists_cl (v x i)
      change Hmap _ (v x i) = v x i
      rw [← e]
      exact Hqmap_cl _ _ hz
    | succ j hij' ih =>
      have h1 := ih (by omega) hij'
      have h2 : stage σ ⟨j, by omega⟩ ⊆ stage σ ⟨j + 1, hj⟩ := stage_mono σ _ _ (Nat.le_succ j)
      rw [← Hmap_Hmap (stage_mono σ i ⟨j, by omega⟩ hij') h2, h1]
      by_cases hl : (⟨j, by omega⟩ : Fin N) ≤ hi x
      · exact hv.map ⟨j, by omega⟩ trivial trivial x ⟨hx.trans hij', hl⟩
      · rw [hv.dead x ⟨j, by omega⟩ fun h' => hl h'.2, map_zero, hv.dead x]
        intro h'
        exact hl (le_trans (Nat.le_succ j) h'.2)
  -- the bars of positive length, as intervals of values
  let P (x : Fin r) : Prop := Long (bar f σ (lo x) (hi x))
  have hq (x : {x // P x}) : ∃ l h : Fin (X.image f).card, l ≤ h ∧
      bar f σ (lo x) (hi x) = (s l, if h' : (h : ℕ) + 1 < (X.image f).card then
        ((s ⟨h + 1, h'⟩ : ℝ) : WithTop ℝ) else ⊤) ∧
      ∀ k, (l ≤ k ∧ k ≤ h) ↔ (lo x ≤ φ k ∧ φ k ≤ hi x) := by
    obtain ⟨x, hx⟩ := x
    dsimp only
    obtain ⟨l, hl⟩ := hval (lo x)
    have h1 (k) : l ≤ k ↔ lo x ≤ φ k := by rw [hφ, ← hl, s.le_iff_le]
    by_cases hN : (hi x : ℕ) + 1 < N
    · obtain ⟨q, hq⟩ := hval ⟨hi x + 1, hN⟩
      have h2 : f (σ (lo x)) ≠ f (σ ⟨hi x + 1, hN⟩) := by
        intro e
        apply hx
        simp only [bar, dite_eq_left hN, e]
      have h3 : l < q := by
        rw [← s.lt_iff_lt, hl, hq]
        refine lt_of_le_of_ne (hσ.mono _ _ ?_) h2
        have : (lo x : ℕ) ≤ hi x := hlo x
        rw [Fin.le_def]; change (lo x : ℕ) ≤ hi x + 1; omega
      have h3' : (l : ℕ) < q := h3
      have hq2 := q.2
      refine ⟨l, ⟨q - 1, by omega⟩, by rw [Fin.le_def]; change (l : ℕ) ≤ q - 1; omega, ?_,
        fun k => ?_⟩
      · have e : (q : ℕ) - 1 + 1 = q := by omega
        simp only [bar, dite_eq_left hN, e, dite_eq_left hq2, hl, Fin.eta, hq]
      · rw [h1]
        refine and_congr_right fun _ => ?_
        have h4 : k < q ↔ φ k < ⟨hi x + 1, hN⟩ := by
          rw [← not_le, ← not_le, hφ, ← hq, s.le_iff_le]
        rw [Fin.lt_def, Fin.lt_def] at h4
        rw [Fin.le_def, Fin.le_def]
        change (k : ℕ) ≤ q - 1 ↔ _
        change (k : ℕ) < q ↔ (φ k : ℕ) < hi x + 1 at h4
        omega
    · have hl2 := l.2
      refine ⟨l, ⟨(X.image f).card - 1, by omega⟩,
        by rw [Fin.le_def]; change (l : ℕ) ≤ (X.image f).card - 1; omega, ?_, fun k => ?_⟩
      · have e : ¬ (X.image f).card - 1 + 1 < (X.image f).card := by omega
        simp only [bar, dite_eq_right hN, dite_eq_right e, hl]
      · rw [h1]
        refine and_congr_right fun _ => ?_
        have := (φ k).2
        have := k.2
        rw [Fin.le_def, Fin.le_def]
        change (k : ℕ) ≤ (X.image f).card - 1 ↔ _
        omega
  choose l h hlh hbar hlive using hq
  -- bars of length `0` do not live at any stage of the values
  have hzero (x : Fin r) (hx : ¬ P x) (k) : ¬ (lo x ≤ φ k ∧ φ k ≤ hi x) := by
    rintro ⟨h1, h2⟩
    simp only [P, Long, not_not] at hx
    by_cases hN : (hi x : ℕ) + 1 < N
    · simp only [bar, dite_eq_left hN, WithTop.coe_inj] at hx
      rw [hφ, ← hx, ← hφ] at h1
      have h1' : (hi x : ℕ) + 1 ≤ φ k := h1
      have h2' : (φ k : ℕ) ≤ hi x := h2
      omega
    · simp only [bar, dite_eq_right hN] at hx
      exact WithTop.top_ne_coe hx
  have hsum {E : Type u} [AddCommMonoid E] (g : Fin r → E) (hg : ∀ x, ¬ P x → g x = 0) :
      ∑ x : {x // P x}, g x = ∑ x, g x := by
    rw [← Fintype.sum_subtype_add_sum_subtype P, sum_eq_zero
      (s := (univ : Finset {x // ¬ P x})) (fun x _ => hg x x.2), add_zero]
  let v' (x : {x // P x}) (k) : H K (level X f k) := Hmap (hlevel k).subset (v x (φ k))
  have hv' : Adapted (homRep K (level X f) (level_mono X f)) (fun _ => True)
      (fun (x : {x // P x}) k => l x ≤ k ∧ k ≤ h x) v' := by
    refine ⟨fun x k hx => ?_, fun k _ c hc x hx => ?_, fun k _ y => ?_, fun a _ _ x hx => ?_⟩
    · rw [hlive] at hx
      simp only [v']
      rw [hv.dead x _ hx, map_zero]
    · let c' (x : Fin r) : K := if hx : P x then c ⟨x, hx⟩ else 0
      have h1 : ∑ x, c' x • v x (φ k) = 0 := by
        apply (Hmap_bijective (hlevel k)).1
        rw [map_zero, ← hc, map_sum, ← hsum _ fun x hx => by simp [c', hx]]
        exact sum_congr rfl fun x _ => by simp [c', x.2, v']
      have := hv.indep _ trivial c' h1 x ((hlive x k).1 hx)
      simpa [c', x.2] using this
    · obtain ⟨y', rfl⟩ := (Hmap_bijective (hlevel k)).2 y
      obtain ⟨c, rfl⟩ := hv.span _ trivial y'
      refine ⟨fun x => c x, ?_⟩
      rw [map_sum, ← hsum _ fun x hx => by
        rw [hv.dead x _ (hzero x hx k), smul_zero, map_zero]]
      exact sum_congr rfl fun x _ => (map_smul _ _ _).symm
    · have h1 := (hlive x _).1 hx
      have hle : φ ((up _).src a) ≤ φ ((up _).tgt a) := by
        rw [hφ]
        exact ((hφ _ _).1 le_rfl).trans (s.monotone (Nat.le_succ a))
      have h2 := hcomp x _ h1.1 _ (φ ((up _).tgt a)).2 hle
      have p1 := (hlevel ((up _).src a)).subset
      have p2 : level X f ((up _).src a) ⊆ level X f ((up _).tgt a) :=
        level_mono X f _ _ (Nat.le_succ a)
      have q1 := stage_mono σ _ _ hle
      have q2 := (hlevel ((up _).tgt a)).subset
      exact (Hmap_Hmap p1 p2 _).trans ((Hmap_Hmap q1 q2 _).symm.trans (congrArg (Hmap q2) h2))
  refine ⟨{x // P x}, inferInstance, l, h, hlh, hv'.iso_dsum, ?_⟩
  rw [Multiset.filter_map, ← filter_val, ← univ_val_map_subtypeVal, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => hbar x

/-- `ring.quivers.stability.proof`, step 1: the family of the bars does not depend on the order
(nor on the decomposition). -/
theorem barcode_unique {X : Finset (Finset W)} {f : Finset W → ℝ} {B B' : Multiset Br}
    (hB : IsBarcode K X f B) (hB' : IsBarcode K X f B') : B = B' := by
  obtain ⟨κ, _, l, h, hlh, hiso, rfl⟩ := level_decomposition hB
  obtain ⟨κ', _, l', h', hlh', hiso', rfl⟩ := level_decomposition hB'
  -- the summands are determined, by the theorem of Krull, Remak and Schmidt
  obtain ⟨e, he⟩ := KrullSchmidt.unique_family _ _ (fun x => interval_indec up_line (hlh x))
    (fun x => interval_indec up_line (hlh' x)) (hiso.symm.trans hiso')
  have hl x : l x = l' (e x) := (interval_inj (hlh x) (hlh' (e x)) (he x)).1
  have hh x : h x = h' (e x) := (interval_inj (hlh x) (hlh' (e x)) (he x)).2
  rw [← map_univ_equiv e, map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp [hl, hh]

end Arche.Lessons.Quivers.Levels
