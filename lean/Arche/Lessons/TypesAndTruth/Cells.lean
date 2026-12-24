import Arche.Lessons.TypesAndTruth.Roots
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Cell decomposition

`logic.real.cells.proof`, steps 3 to 5, and the theorem.
-/

namespace Arche.Lessons.TypesAndTruth.Cells
open Set Polynomial Function Filter Topology TauCeti Semialgebraic Roots

/-! ### Step 3: the decomposition -/

section closed
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [TopologicalSpace R] [OrderTopology R] {n m : ℕ}

omit [TopologicalSpace R] [OrderTopology R] in
/-- Finitely many semialgebraic sets are described by the signs of finitely many polynomials in the
last variable, among which are all derivatives of these polynomials. -/
lemma description {ι : Type} [Finite ι] (A : ι → Set (Fin (n + 1) → R))
    (hA : ∀ i, Semialgebraic (A i)) :
    ∃ (N : ℕ) (P : Fin N → (MvPolynomial (Fin n) R)[X]),
      (∀ k, ∃ k', P k' = derivative (P k)) ∧
      ∀ i z w, (∀ k, SignType.sign ((sp (base z) (P k)).eval (top z)) =
        SignType.sign ((sp (base w) (P k)).eval (top w))) → z ∈ A i → w ∈ A i := by
  classical
  cases nonempty_fintype ι
  choose m p Φ h using fun i => (semialgebraic_iff.1 (hA i)).exists_eq_setOf_sign_eval
  -- the polynomials and their derivatives of all orders
  let S : Finset (MvPolynomial (Fin n) R)[X] := Finset.univ.biUnion fun i => Finset.univ.biUnion
    fun j => (Finset.range ((toP (p i j)).natDegree + 2)).image fun e => derivative^[e] (toP (p i j))
  have hS : ∀ q, q ∈ S ↔ ∃ i j, ∃ e < (toP (p i j)).natDegree + 2,
      derivative^[e] (toP (p i j)) = q := by intro q; simp [S]
  let e := S.equivFin
  refine ⟨S.card, fun k => (e.symm k).1, fun k => ?_, fun i z w hs hz => ?_⟩
  · suffices derivative (e.symm k).1 ∈ S from ⟨e ⟨_, this⟩, by simp⟩
    obtain ⟨i, j, d, hd, hq⟩ := (hS _).1 (e.symm k).2
    rw [hS]
    rcases Nat.lt_or_ge (d + 1) ((toP (p i j)).natDegree + 2) with h | h
    · exact ⟨i, j, d + 1, h, by rw [iterate_succ_apply', hq]⟩
    · refine ⟨i, j, d, hd, ?_⟩
      have : derivative^[d] (toP (p i j)) = 0 := iterate_derivative_eq_zero (by omega)
      rw [← hq, this, derivative_zero]
  · rw [h i, mem_ofPred_eq] at hz ⊢
    convert hz using 2 with j
    have : toP (p i j) ∈ S := (hS _).2 ⟨i, j, 0, by omega, rfl⟩
    have := hs (e ⟨_, this⟩)
    simp only [Equiv.symm_apply_apply, eval_toP] at this
    exact this.symm

/-- Part (a). -/
theorem decomposition : ∀ (n : ℕ) {ι : Type} [Finite ι] (A : ι → Set (Fin n → R)),
    (∀ i, Semialgebraic (A i)) → ∃ 𝒞, IsDecomp n 𝒞 ∧ ∀ i, ∃ 𝒰 ⊆ 𝒞, A i = ⋃₀ 𝒰
  | 0, ι, _, A, _ => by
    refine ⟨_, part_zero, fun i => ?_⟩
    rcases (A i).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨∅, empty_subset _, by rw [h, sUnion_empty]⟩
    · exact ⟨{univ}, Subset.rfl, by
        rw [sUnion_singleton]; exact eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx⟩
  | n + 1, ι, _, A, hA => by
    classical
    obtain ⟨N, P, closed, hP⟩ := description A hA
    -- the sets of the first step
    let B := ∑ i, (P i).natDegree
    let J : Type := Σ m : Fin (B + 1), Pat N m
    have fin : Finite J := inferInstance
    obtain ⟨𝒟, h𝒟, hU⟩ := decomposition n (fun π : J => D P π.1 π.2)
      fun π => semialgebraic_iff.2 (sa_D _)
    -- each cell lies in one of them
    have sub : ∀ C : 𝒟, ∃ π : J, C.1 ⊆ D P π.1 π.2 := by
      rintro ⟨C, hC⟩
      obtain ⟨y, hy⟩ := (h𝒟.toPart.cell C hC).nonempty
      obtain ⟨g, hg⟩ := exists_pattern (P := P) y
      let π : J := ⟨⟨_, Nat.lt_succ_of_le (card_Z y)⟩, g⟩
      obtain ⟨𝒰, h1, h2⟩ := hU π
      have hy' : y ∈ ⋃₀ 𝒰 := by rw [← h2]; exact hg
      obtain ⟨C', hC', hy'⟩ := hy'
      obtain ⟨E, _, hE⟩ := h𝒟.toPart.part.2 y
      have : C' = C := (hE _ ⟨h1 hC', hy'⟩).trans (hE _ ⟨hC, hy⟩).symm
      refine ⟨π, ?_⟩
      have h3 : C ⊆ ⋃₀ 𝒰 := this ▸ subset_sUnion_of_mem hC'
      exact h3.trans h2.symm.subset
    choose π hπ using sub
    have mono : ∀ C : 𝒟, ∀ y ∈ C.1, StrictMono fun j => rt P (π C).1 j y :=
      fun C y hy => rt_mono (hπ C hy).1
    -- the graphs and the strips over the cells
    have := h𝒟.toPart.finite.to_subtype
    obtain ⟨h, -⟩ := decomp_succ (D := fun C : 𝒟 => C.1) (ξ := fun C j => rt P (π C).1 j)
      Subtype.val_injective
      (by rw [Subtype.range_val]; exact h𝒟) (fun C j => ⟨(rt_cont closed j).mono fun y hy =>
        (hπ C hy).1, semialgebraic_iff.2 (by
          convert ((h𝒟.toPart.cell C.1 C.2).semialgebraic.preimage_comp Fin.castSucc).inter
            (sa_graph (P := P) (π C).2 j) using 1
          ext z
          exact ⟨fun h => ⟨h.1, hπ C h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩)⟩) mono
    refine ⟨_, h, fun i => ⟨{E | E ∈ range _ ∧ E ⊆ A i}, fun E h => h.1, ?_⟩⟩
    refine Subset.antisymm (fun z hz => ?_) (sUnion_subset fun E h => h.2)
    obtain ⟨E, ⟨⟨s, rfl⟩, hzE⟩, -⟩ := h.toPart.part.2 z
    refine mem_sUnion.2 ⟨_, ⟨⟨s, rfl⟩, fun w hw => hP i z w (fun k => ?_) hz⟩, hzE⟩
    -- the signs of the polynomials are constant on the piece
    have a := (mem_piece (mono s.1) _ _).1 hzE
    have b := (mem_piece (mono s.1) _ _).1 hw
    rw [(hπ s.1 a.1).2 k s.2 _ a.2, (hπ s.1 b.1).2 k s.2 _ b.2]

omit [IsRealClosed R] [OrderTopology R] in
/-- In `R¹` the cells are the points and the open intervals, which may be unbounded. -/
theorem cell_one {E : Set (Fin 1 → R)} : Cell E ↔ (∃ a, E = {z | z 0 = a}) ∨
    ∃ lo hi : Option R, (∀ a ∈ lo, ∀ b ∈ hi, a < b) ∧
      E = {z | (∀ a ∈ lo, a < z 0) ∧ ∀ b ∈ hi, z 0 < b} := by
  have uni : ∀ {C : Set (Fin 0 → R)}, Cell C → C = univ := fun h => by
    obtain ⟨x, hx⟩ := h.nonempty
    exact eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
  have b0 : ∀ z : Fin 1 → R, base z = default := fun z => Subsingleton.elim _ _
  have good : ∀ a : R, Good (univ : Set (Fin 0 → R)) fun _ => a := fun a => by
    refine ⟨continuousOn_const, ?_⟩
    let _ := FirstOrder.Ring.compatibleRingOfRing R
    let _ := FirstOrder.Language.orderStructure R
    have : (FirstOrder.Language.ring.sum FirstOrder.Language.order).OrderedStructure R :=
      ⟨fun x => Iff.rfl⟩
    have h := isSemialgebraic_eval_eq (R := R) (MvPolynomial.X (0 : Fin 1)) (MvPolynomial.C a)
    simp only [MvPolynomial.eval_X, MvPolynomial.eval_C] at h
    have e : Semialgebraic.graph (univ : Set (Fin 0 → R)) (fun _ => a) = {z | z 0 = a} := by
      ext z; simp [Semialgebraic.graph, top]
    rw [e]; exact h.definable
  constructor
  · intro h
    cases h with
    | @graph _ C ξ hC g =>
      left; refine ⟨ξ default, ?_⟩
      ext z; simp [Semialgebraic.graph, uni hC, b0, top]
    | @strip _ C lo hi hC h1 h2 h3 =>
      right; refine ⟨lo.map fun ξ => ξ default, hi.map fun ξ => ξ default, ?_, ?_⟩
      · intro a ha b hb
        obtain ⟨ξ, h4, rfl⟩ := Option.mem_map.1 ha
        obtain ⟨η, h5, rfl⟩ := Option.mem_map.1 hb
        exact h3 ξ h4 η h5 _ (by rw [uni hC]; trivial)
      · ext z; simp [Semialgebraic.strip, uni hC, b0, top]
  · rintro (⟨a, rfl⟩ | ⟨lo, hi, h, rfl⟩)
    · convert Cell.graph .point (good a) using 1
      ext z; simp [Semialgebraic.graph, top]
    · convert Cell.strip (lo := lo.map fun a _ => a) (hi := hi.map fun a _ => a) .point ?_ ?_ ?_
        using 1
      · ext z; simp [Semialgebraic.strip, top]
      · intro ξ hξ; obtain ⟨a, _, rfl⟩ := Option.mem_map.1 hξ; exact good a
      · intro ξ hξ; obtain ⟨a, _, rfl⟩ := Option.mem_map.1 hξ; exact good a
      · intro ξ hξ η hη y _
        obtain ⟨a, h4, rfl⟩ := Option.mem_map.1 hξ
        obtain ⟨b, h5, rfl⟩ := Option.mem_map.1 hη
        exact h a h4 b h5
end closed

/-! ### Step 4: cells over the real numbers -/

variable {n m : ℕ}

/-- An increasing function from the interval between `lo` and `hi` onto the line. -/
noncomputable def stretch : Option ℝ → Option ℝ → ℝ → ℝ
  | none, none, x => x
  | some a, none, x => x - 1 / (x - a)
  | none, some b, x => x + 1 / (b - x)
  | some a, some b, x => 1 / (b - x) - 1 / (x - a)

/-- `x` lies between `lo` and `hi`. -/
def Btw (lo hi : Option ℝ) (x : ℝ) : Prop := (∀ a ∈ lo, a < x) ∧ ∀ b ∈ hi, x < b

lemma stretch_mono {lo hi : Option ℝ} {x x' : ℝ} (h : Btw lo hi x) (h' : Btw lo hi x')
    (hx : x < x') : stretch lo hi x < stretch lo hi x' := by
  have l : ∀ a, lo = some a → 1 / (x' - a) < 1 / (x - a) := fun a ha =>
    one_div_lt_one_div_of_lt (sub_pos.2 (h.1 a ha)) (by linarith)
  have u : ∀ b, hi = some b → 1 / (b - x) < 1 / (b - x') := fun b hb =>
    one_div_lt_one_div_of_lt (sub_pos.2 (h'.2 b hb)) (by linarith)
  rcases lo with _ | a <;> rcases hi with _ | b <;> simp only [stretch]
  · exact hx
  · linarith [u b rfl]
  · linarith [l a rfl]
  · linarith [u b rfl, l a rfl]

/-- The function takes all values. -/
lemma stretch_surj {lo hi : Option ℝ} (h : ∀ a ∈ lo, ∀ b ∈ hi, a < b) (s : ℝ) :
    ∃ x, Btw lo hi x ∧ stretch lo hi x = s := by
  -- values on both sides of `s`
  have ex : ∃ x x', Btw lo hi x ∧ Btw lo hi x' ∧ stretch lo hi x ≤ s ∧ s ≤ stretch lo hi x' := by
    have inv : ∀ c : ℝ, 0 ≤ c → 0 < 1 / (1 + c) ∧ 1 / (1 + c) ≤ 1 := fun c hc =>
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    rcases lo with _ | a <;> rcases hi with _ | b
    · exact ⟨s, s, by simp [Btw], by simp [Btw], le_rfl, le_rfl⟩
    · have h0 := abs_nonneg (s - b); have h1 := neg_abs_le (s - b); have h2 := le_abs_self (s - b)
      obtain ⟨h3, h4⟩ := inv _ h0
      refine ⟨b - (1 + |s - b|), b - 1 / (1 + |s - b|), ?_, ?_, ?_, ?_⟩
      · simp only [Btw]; simp; linarith
      · simp only [Btw]; simp; simpa using h3
      · simp only [stretch, sub_sub_cancel]; linarith
      · simp only [stretch, sub_sub_cancel, one_div_one_div]; linarith
    · have h0 := abs_nonneg (s - a); have h1 := neg_abs_le (s - a); have h2 := le_abs_self (s - a)
      obtain ⟨h3, h4⟩ := inv _ h0
      refine ⟨a + 1 / (1 + |s - a|), a + (1 + |s - a|), ?_, ?_, ?_, ?_⟩
      · simp only [Btw]; simp; simpa using h3
      · simp only [Btw]; simp; linarith
      · simp only [stretch, add_sub_cancel_left, one_div_one_div]; linarith
      · simp only [stretch, add_sub_cancel_left]; linarith
    · have hab : 0 < b - a := sub_pos.2 (h a rfl b rfl)
      have h0 := abs_nonneg s; have h1 := neg_abs_le s; have h2 := le_abs_self s
      have h3 : 0 < 2 / (b - a) := by positivity
      set δ := 1 / (|s| + 2 / (b - a)) with hδ
      have h4 : 0 < δ := by positivity
      have h5 : 1 / δ = |s| + 2 / (b - a) := one_div_one_div _
      have h6 : δ ≤ (b - a) / 2 := by
        calc δ ≤ 1 / (2 / (b - a)) := one_div_le_one_div_of_le h3 (by linarith)
          _ = _ := one_div_div _ _
      have h7 : 1 / (b - a - δ) ≤ 2 / (b - a) := by
        calc _ ≤ 1 / ((b - a) / 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = _ := one_div_div _ _
      refine ⟨a + δ, b - δ, ?_, ?_, ?_, ?_⟩
      · exact ⟨fun c hc => by obtain rfl := Option.some.inj hc; linarith,
          fun c hc => by obtain rfl := Option.some.inj hc; linarith⟩
      · exact ⟨fun c hc => by obtain rfl := Option.some.inj hc; linarith,
          fun c hc => by obtain rfl := Option.some.inj hc; linarith⟩
      · simp only [stretch]
        rw [add_sub_cancel_left, h5, show b - (a + δ) = b - a - δ by ring]; linarith
      · simp only [stretch]
        rw [sub_sub_cancel, h5, show b - δ - a = b - a - δ by ring]; linarith
  obtain ⟨x, x', h1, h2, h3, h4⟩ := ex
  have hle : x ≤ x' := by
    by_contra hc
    exact absurd (stretch_mono h2 h1 (not_le.1 hc)) (not_lt.2 (h3.trans h4))
  have btw : ∀ u ∈ Icc x x', Btw lo hi u := fun u hu =>
    ⟨fun a ha => (h1.1 a ha).trans_le hu.1, fun b hb => hu.2.trans_lt (h2.2 b hb)⟩
  have c : ContinuousOn (stretch lo hi) (Icc x x') := by
    have l : ∀ a, lo = some a → ∀ u ∈ Icc x x', u - a ≠ 0 := fun a ha u hu =>
      (sub_pos.2 ((btw u hu).1 a ha)).ne'
    have u : ∀ b, hi = some b → ∀ u ∈ Icc x x', b - u ≠ 0 := fun b hb u hu =>
      (sub_pos.2 ((btw u hu).2 b hb)).ne'
    rcases lo with _ | a <;> rcases hi with _ | b <;> unfold stretch
    · fun_prop
    · have := u b rfl; fun_prop (disch := assumption)
    · have := l a rfl; fun_prop (disch := assumption)
    · have := l a rfl; have := u b rfl; fun_prop (disch := assumption)
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hle c ⟨h3, h4⟩
  exact ⟨u, btw u hu, rfl⟩

/-- A strip over `C` is homeomorphic to `C × ℝ`. -/
lemma strip_homeo {C : Set (Fin n → ℝ)} {lo hi : Option ((Fin n → ℝ) → ℝ)}
    (h1 : ∀ ξ ∈ lo, ContinuousOn ξ C) (h2 : ∀ η ∈ hi, ContinuousOn η C)
    (h : ∀ ξ ∈ lo, ∀ η ∈ hi, ∀ y ∈ C, ξ y < η y) : Nonempty (strip C lo hi ≃ₜ C × ℝ) := by
  classical
  let l : (Fin n → ℝ) → Option ℝ := fun y => lo.map fun ξ => ξ y
  let u : (Fin n → ℝ) → Option ℝ := fun y => hi.map fun ξ => ξ y
  have hb : ∀ z : Fin (n + 1) → ℝ, z ∈ strip C lo hi ↔ base z ∈ C ∧
      Btw (l (base z)) (u (base z)) (top z) := by
    intro z; simp [strip, Btw, l, u]
  have hlu : ∀ y ∈ C, ∀ a ∈ l y, ∀ b ∈ u y, a < b := by
    intro y hy a ha b hb
    obtain ⟨ξ, h3, rfl⟩ := Option.mem_map.1 ha
    obtain ⟨η, h4, rfl⟩ := Option.mem_map.1 hb
    exact h ξ h3 η h4 y hy
  choose g hg1 hg2 using fun p : C × ℝ => stretch_surj (hlu p.1.1 p.1.2) p.2
  -- the map depends continuously on `y` and `x`
  have cont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => stretch (l p.1) (u p.1) p.2)
      {p | p.1 ∈ C ∧ Btw (l p.1) (u p.1) p.2} := by
    have sub : MapsTo Prod.fst {p : (Fin n → ℝ) × ℝ | p.1 ∈ C ∧ Btw (l p.1) (u p.1) p.2} C :=
      fun p hp => hp.1
    have a1 : ∀ ξ ∈ lo, ContinuousOn (fun p : (Fin n → ℝ) × ℝ => 1 / (p.2 - ξ p.1))
        {p | p.1 ∈ C ∧ Btw (l p.1) (u p.1) p.2} := fun ξ hξ =>
      continuousOn_const.div (continuousOn_snd.sub ((h1 ξ hξ).comp continuousOn_fst sub))
        fun p hp => (sub_pos.2 (hp.2.1 _ (Option.mem_map_of_mem _ hξ))).ne'
    have a2 : ∀ ξ ∈ hi, ContinuousOn (fun p : (Fin n → ℝ) × ℝ => 1 / (ξ p.1 - p.2))
        {p | p.1 ∈ C ∧ Btw (l p.1) (u p.1) p.2} := fun ξ hξ =>
      continuousOn_const.div (((h2 ξ hξ).comp continuousOn_fst sub).sub continuousOn_snd)
        fun p hp => (sub_pos.2 (hp.2.2 _ (Option.mem_map_of_mem _ hξ))).ne'
    clear * - a1 a2
    rcases lo with _ | ξ <;> rcases hi with _ | η
    · exact continuousOn_snd
    · exact continuousOn_snd.add (a2 η rfl)
    · exact continuousOn_snd.sub (a1 ξ rfl)
    · exact (a2 η rfl).sub (a1 ξ rfl)
  refine ⟨{
    toFun := fun z => (⟨base z.1, ((hb _).1 z.2).1⟩, stretch (l (base z.1)) (u (base z.1)) (top z.1))
    invFun := fun p => ⟨pt p.1.1 (g p), (hb _).2 (by rw [base_pt, top_pt]; exact ⟨p.1.2, hg1 p⟩)⟩
    left_inv := fun z => ?_
    right_inv := fun p => ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · have hz := (hb _).1 z.2
    set p : C × ℝ := (⟨base z.1, hz.1⟩, stretch (l (base z.1)) (u (base z.1)) (top z.1))
    have : g p = top z.1 := by
      rcases lt_trichotomy (g p) (top z.1) with h | h | h
      · exact absurd (hg2 p) (stretch_mono (hg1 p) hz.2 h).ne
      · exact h
      · exact absurd (hg2 p) (stretch_mono hz.2 (hg1 p) h).ne'
    apply Subtype.ext
    change pt (base z.1) (g p) = z.1
    rw [this, pt_base_top]
  · refine Prod.ext (Subtype.ext (base_pt _ _)) ?_
    simpa using hg2 p
  · have cb : Continuous fun z : strip C lo hi => base z.1 :=
      continuous_pi fun i => (continuous_apply _).comp continuous_subtypeVal
    have ct : Continuous fun z : strip C lo hi => top z.1 :=
      (continuous_apply _).comp continuous_subtypeVal
    exact (cb.subtype_mk _).prodMk (cont.comp_continuous (cb.prodMk ct) fun z => (hb _).1 z.2)
  · -- the inverse map is continuous, because the functions increase
    have cg : Continuous g := by
      rw [continuous_iff_continuousAt]
      intro p₀
      -- values at a fixed `x` for all `y` near `y₀`
      have near : ∀ x, Btw (l p₀.1) (u p₀.1) x → ∀ᶠ p : C × ℝ in 𝓝 p₀, Btw (l p.1) (u p.1) x := by
        intro x hx
        refine Eventually.and ?_ ?_
        · rcases lo with _ | ξ
          · exact .of_forall fun p => by simp [l]
          · have c : Continuous fun p : C × ℝ => ξ p.1 :=
              (continuousOn_iff_continuous_domRestrict.1 (h1 ξ rfl)).comp continuous_fst
            filter_upwards [c.tendsto p₀ |>.eventually (gt_mem_nhds (hx.1 _ rfl))] with p hp
            simpa [l] using hp
        · rcases hi with _ | ξ
          · exact .of_forall fun p => by simp [u]
          · have c : Continuous fun p : C × ℝ => ξ p.1 :=
              (continuousOn_iff_continuous_domRestrict.1 (h2 ξ rfl)).comp continuous_fst
            filter_upwards [c.tendsto p₀ |>.eventually (lt_mem_nhds (hx.2 _ rfl))] with p hp
            simpa [u] using hp
      have val : ∀ x, Btw (l p₀.1) (u p₀.1) x →
          Tendsto (fun p : C × ℝ => p.2 - stretch (l p.1) (u p.1) x) (𝓝 p₀)
            (𝓝 (p₀.2 - stretch (l p₀.1) (u p₀.1) x)) := by
        intro x hx
        refine (continuous_snd.tendsto p₀).sub ?_
        have := cont (p₀.1.1, x) ⟨p₀.1.2, hx⟩
        refine this.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
          (f := fun p : C × ℝ => (p.1.1, x))
        · exact ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_const).tendsto p₀
        · filter_upwards [near x hx] with p hp; exact ⟨p.1.2, hp⟩
      have hp₀ := hg1 p₀
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
      · obtain ⟨x, h3, h4, h5⟩ : ∃ x, a < x ∧ x < g p₀ ∧ Btw (l p₀.1) (u p₀.1) x := by
          rcases hl : l p₀.1 with _ | c
          · obtain ⟨x, h3, h4⟩ := exists_between ha
            exact ⟨x, h3, h4, by simp, fun b hb => h4.trans (hp₀.2 b hb)⟩
          · obtain ⟨x, h3, h4⟩ := exists_between (max_lt ha (hp₀.1 c hl))
            exact ⟨x, (le_max_left _ _).trans_lt h3, h4,
              fun b hb => Option.some.inj hb ▸ (le_max_right _ _).trans_lt h3,
              fun b hb => h4.trans (hp₀.2 b hb)⟩
        have h6 := stretch_mono h5 hp₀ h4
        rw [hg2] at h6
        filter_upwards [near x h5, (val x h5).eventually (lt_mem_nhds (sub_pos.2 h6))] with p h7 h8
        refine h3.trans ?_
        by_contra h9
        rcases (not_lt.1 h9).lt_or_eq with h9 | h9
        · have := stretch_mono (hg1 p) h7 h9; rw [hg2] at this; linarith
        · rw [← h9, hg2] at h8; linarith
      · obtain ⟨x, h3, h4, h5⟩ : ∃ x, x < a ∧ g p₀ < x ∧ Btw (l p₀.1) (u p₀.1) x := by
          rcases hl : u p₀.1 with _ | c
          · obtain ⟨x, h3, h4⟩ := exists_between ha
            exact ⟨x, h4, h3, fun b hb => (hp₀.1 b hb).trans h3, by simp⟩
          · obtain ⟨x, h3, h4⟩ := exists_between (lt_min ha (hp₀.2 c hl))
            exact ⟨x, h4.trans_le (min_le_left _ _), h3, fun b hb => (hp₀.1 b hb).trans h3,
              fun b hb => Option.some.inj hb ▸ h4.trans_le (min_le_right _ _)⟩
        have h6 := stretch_mono hp₀ h5 h4
        rw [hg2] at h6
        filter_upwards [near x h5, (val x h5).eventually (gt_mem_nhds (sub_neg.2 h6))] with p h7 h8
        refine lt_trans ?_ h3
        by_contra h9
        rcases (not_lt.1 h9).lt_or_eq with h9 | h9
        · have := stretch_mono h7 (hg1 p) h9; rw [hg2] at this; linarith
        · rw [h9, hg2] at h8; linarith
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [pt] using cg
    · exact ((continuous_apply j).comp (continuous_subtypeVal.comp continuous_fst)).congr
        fun p => by simp [pt]

/-- `ℝᵈ × ℝ` is `ℝᵈ⁺¹`. -/
def ptHomeo (d : ℕ) : (Fin d → ℝ) × ℝ ≃ₜ (Fin (d + 1) → ℝ) where
  toFun p := pt p.1 p.2
  invFun z := (base z, top z)
  left_inv p := by simp
  right_inv z := pt_base_top z
  continuous_toFun := continuous_pi fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact continuous_snd.congr fun p => by simp [pt]
    · exact ((continuous_apply j).comp continuous_fst).congr fun p => by simp [pt]
  continuous_invFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
    (continuous_apply (Fin.last d))

/-- A cell in `ℝⁿ` is homeomorphic to some `ℝᵈ`. -/
theorem cell_homeo {C : Set (Fin n → ℝ)} (h : Cell C) :
    ∃ d : ℕ, Nonempty (C ≃ₜ (Fin d → ℝ)) := by
  induction h with
  | point => exact ⟨0, ⟨Homeomorph.Set.univ _⟩⟩
  | @graph n C ξ _ g ih =>
    obtain ⟨d, ⟨e⟩⟩ := ih
    -- the graph of a continuous function
    refine ⟨d, ⟨Homeomorph.trans {
      toFun := fun z => ⟨base z.1, z.2.1⟩
      invFun := fun y => ⟨pt y.1 (ξ y.1), by simp [Semialgebraic.graph]⟩
      left_inv := fun z => Subtype.ext (by
        have := z.2.2; simp only; rw [← this, pt_base_top])
      right_inv := fun y => Subtype.ext (base_pt _ _)
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        exact (continuous_apply i.castSucc).comp continuous_subtypeVal
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact (continuousOn_iff_continuous_domRestrict.1 g.cont).congr fun p => by simp [pt]
        · exact ((continuous_apply j).comp continuous_subtypeVal).congr fun p => by simp [pt] } e⟩⟩
  | @strip n C lo hi _ h1 h2 h ih =>
    obtain ⟨d, ⟨e⟩⟩ := ih
    obtain ⟨f⟩ := strip_homeo (fun ξ hξ => (h1 ξ hξ).cont) (fun ξ hξ => (h2 ξ hξ).cont) h
    exact ⟨d + 1, ⟨(f.trans (e.prodCongr (Homeomorph.refl ℝ))).trans (ptHomeo d)⟩⟩

lemma cell_connected {C : Set (Fin n → ℝ)} (h : Cell C) : IsConnected C := by
  obtain ⟨d, ⟨e⟩⟩ := cell_homeo h
  rw [← Subtype.range_coe (s := C), ← e.symm.surjective.range_comp]
  exact isConnected_range (continuous_subtypeVal.comp e.symm.continuous)

/-- The set of the connected components of `A`. -/
noncomputable def comps (A : Set (Fin n → ℝ)) : Set (Set (Fin n → ℝ)) := connectedComponentIn A '' A

/-- If `A` is a union of connected sets `U i`, each component is a union of some of them, and each
of them lies in one component. -/
lemma comps_le {ι : Type*} (U : ι → Set (Fin n → ℝ)) (hU : ∀ i, IsPreconnected (U i))
    {A : Set (Fin n → ℝ)} (hA : A = ⋃ i, U i) :
    (∀ K ∈ comps A, K = ⋃ i ∈ {i | U i ⊆ K}, U i) ∧
      ∃ f : ι → Set (Fin n → ℝ), comps A ⊆ range f := by
  have key : ∀ i x, x ∈ U i → U i ⊆ connectedComponentIn A x := fun i x hx =>
    (hU i).subset_connectedComponentIn hx (hA ▸ subset_iUnion U i)
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    refine Subset.antisymm (fun y hy => ?_) (iUnion₂_subset fun i hi => hi)
    have hyA : y ∈ A := connectedComponentIn_subset _ _ hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hA ▸ hyA)
    refine mem_iUnion₂.2 ⟨i, ?_, hi⟩
    rw [mem_ofPred_eq, connectedComponentIn_eq hy]; exact key i y hi
  · classical
    refine ⟨fun i => if h : (U i).Nonempty then connectedComponentIn A h.some else ∅, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hA ▸ hx)
    have h : (U i).Nonempty := ⟨x, hi⟩
    refine ⟨i, ?_⟩
    simp only [dite_eq_left h]
    exact (connectedComponentIn_eq (key i _ hi h.some_mem)).symm

/-! ### Step 5: the number of the components -/

/-- The point `(c, x)`. -/
def app (c : Fin m → ℝ) (x : Fin n → ℝ) : Fin (m + n) → ℝ := Fin.append c x

lemma app_pt (c : Fin m → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    app (n := n + 1) c (pt x t) = pt (n := m + n) (app c x) t := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · refine Eq.trans ?_ (Fin.snoc_last (α := fun _ => ℝ) t (app c x)).symm
    change Fin.append c (pt x t) (Fin.natAdd m (Fin.last n)) = t
    rw [Fin.append_right]; exact top_pt x t
  · simp only [pt, Fin.snoc_castSucc]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [show (Fin.castAdd n k).castSucc = Fin.castAdd (n + 1) k from rfl, app, app]
      rw [Fin.append_left, Fin.append_left]
    · rw [show (Fin.natAdd m k).castSucc = Fin.natAdd m k.castSucc from rfl, app, app]
      rw [Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

lemma pt_graph (C : Set (Fin n → ℝ)) (ξ y x) :
    pt y x ∈ Semialgebraic.graph C ξ ↔ y ∈ C ∧ x = ξ y := by simp [Semialgebraic.graph]
lemma pt_strip (C : Set (Fin n → ℝ)) (lo hi y x) :
    pt y x ∈ Semialgebraic.strip C lo hi ↔
      y ∈ C ∧ (∀ ξ ∈ lo, ξ y < x) ∧ ∀ η ∈ hi, x < η y := by simp [Semialgebraic.strip]

lemma app_cont (c : Fin m → ℝ) : Continuous fun x : Fin n → ℝ => app c x :=
  continuous_pi fun i => Fin.addCases (fun k => by simp [app, continuous_const])
    (fun k => by simpa [app] using continuous_apply k) i

/-- The part of a cell over a fixed `c` is empty or a cell. -/
lemma fibre_cell (c : Fin m → ℝ) : ∀ (n : ℕ) {C : Set (Fin (m + n) → ℝ)}, Cell C →
    {x : Fin n → ℝ | app c x ∈ C} = ∅ ∨ Cell {x : Fin n → ℝ | app c x ∈ C}
  | 0, C, _ => by
    rcases eq_empty_or_nonempty {x : Fin 0 → ℝ | app c x ∈ C} with h | ⟨x, hx⟩
    · exact .inl h
    · have : {x : Fin 0 → ℝ | app c x ∈ C} = univ :=
        eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
      rw [this]; exact .inr .point
  | n + 1, C, h => by
    have bt : ∀ x : Fin (n + 1) → ℝ, app c x = pt (n := m + n) (app c (base x)) (top x) :=
      fun x => by rw [← app_pt, pt_base_top]
    have good : ∀ {C : Set (Fin (m + n) → ℝ)} {ξ}, Good C ξ →
        Good {x : Fin n → ℝ | app c x ∈ C} fun x => ξ (app c x) := by
      intro C ξ g
      refine ⟨g.cont.comp (app_cont c).continuousOn fun x hx => hx, semialgebraic_iff.2 ?_⟩
      have := (semialgebraic_iff.1 g.sa).preimage_eval (σ := Fin (n + 1))
        (Fin.append (n := n + 1) (fun k => MvPolynomial.C (c k)) MvPolynomial.X)
      convert this using 1
      ext x
      have e : (fun i => MvPolynomial.eval x ((Fin.append (n := n + 1)
          (fun k => MvPolynomial.C (c k)) MvPolynomial.X : Fin (m + (n + 1)) → _) i)) =
          app c x := by
        funext i
        refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [app]
      rw [mem_preimage]; erw [e]; rw [bt x]
      simp [Semialgebraic.graph]
    cases h with
    | @graph _ C ξ hC g =>
      have e : {x : Fin (n + 1) → ℝ | app c x ∈ Semialgebraic.graph C ξ} =
          Semialgebraic.graph {x : Fin n → ℝ | app c x ∈ C} fun x => ξ (app c x) := by
        ext x; rw [mem_ofPred_eq, bt x]; exact pt_graph _ _ _ _
      rw [e]
      rcases fibre_cell c n hC with h | h
      · left; rw [h]; ext z; simp [Semialgebraic.graph]
      · right; exact .graph h (good g)
    | @strip _ C lo hi hC h1 h2 h3 =>
      have e : {x : Fin (n + 1) → ℝ | app c x ∈ Semialgebraic.strip C lo hi} =
          Semialgebraic.strip {x : Fin n → ℝ | app c x ∈ C}
            (lo.map fun ξ x => ξ (app c x)) (hi.map fun ξ x => ξ (app c x)) := by
        ext x; rw [mem_ofPred_eq, bt x]
        refine (pt_strip _ _ _ _ _).trans ?_
        refine and_congr Iff.rfl (and_congr ⟨fun h ξ hξ => ?_, fun h ξ hξ => ?_⟩
          ⟨fun h ξ hξ => ?_, fun h ξ hξ => ?_⟩)
        · obtain ⟨ξ, h4, rfl⟩ := Option.mem_map.1 hξ; exact h ξ h4
        · exact h _ (Option.mem_map_of_mem _ hξ)
        · obtain ⟨ξ, h4, rfl⟩ := Option.mem_map.1 hξ; exact h ξ h4
        · exact h _ (Option.mem_map_of_mem _ hξ)
      rw [e]
      rcases fibre_cell c n hC with h | h
      · left; rw [h]; ext z; simp [Semialgebraic.strip]
      · right
        refine .strip h ?_ ?_ ?_
        · intro ξ hξ; obtain ⟨ξ, h4, rfl⟩ := Option.mem_map.1 hξ; exact good (h1 ξ h4)
        · intro ξ hξ; obtain ⟨ξ, h4, rfl⟩ := Option.mem_map.1 hξ; exact good (h2 ξ h4)
        · intro ξ hξ η hη y hy
          obtain ⟨ξ, h4, rfl⟩ := Option.mem_map.1 hξ
          obtain ⟨η, h5, rfl⟩ := Option.mem_map.1 hη
          exact h3 ξ h4 η h5 _ hy

/-- `logic.real.cells.proof`: (a) for a real closed field finitely many semialgebraic sets are
unions of cells of one decomposition; (b) cells in `ℝⁿ` are connected, and a semialgebraic set in
`ℝⁿ` has finitely many components, which are semialgebraic; (c) the numbers of the components of
the sets `{x | (c, x) ∈ A}` are bounded. -/
theorem cells.{u} :
    (∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      [TopologicalSpace R] [OrderTopology R] (n k : ℕ) (A : Fin k → Set (Fin n → R)),
      (∀ i, Semialgebraic (A i)) → ∃ 𝒞, IsDecomp n 𝒞 ∧ ∀ i, ∃ 𝒰 ⊆ 𝒞, A i = ⋃₀ 𝒰) ∧
    (∀ (n : ℕ), (∀ C : Set (Fin n → ℝ), Cell C →
        (∃ d : ℕ, Nonempty (C ≃ₜ (Fin d → ℝ))) ∧ IsConnected C) ∧
      ∀ A : Set (Fin n → ℝ), Semialgebraic A →
        (comps A).Finite ∧ ∀ K ∈ comps A, Semialgebraic K) ∧
    ∀ (m n : ℕ) (A : Set (Fin (m + n) → ℝ)), Semialgebraic A →
      ∃ N : ℕ, ∀ c : Fin m → ℝ, (comps {x : Fin n → ℝ | app c x ∈ A}).encard ≤ N := by
  have one : ∀ (n : ℕ) (A : Set (Fin n → ℝ)), Semialgebraic A →
      ∃ 𝒰 : Set (Set (Fin n → ℝ)), 𝒰.Finite ∧ (∀ E ∈ 𝒰, Cell E) ∧ A = ⋃ E : 𝒰, E.1 := by
    intro n A hA
    obtain ⟨𝒞, h, hU⟩ := decomposition n (fun _ : Unit => A) fun _ => hA
    obtain ⟨𝒰, h1, h2⟩ := hU ()
    exact ⟨𝒰, h.toPart.finite.subset h1, fun E hE => h.toPart.cell E (h1 hE), by
      rw [h2, sUnion_eq_iUnion]⟩
  refine ⟨fun R _ _ _ _ _ _ n k A hA => decomposition n A hA,
    fun n => ⟨fun C h => ⟨cell_homeo h, cell_connected h⟩, fun A hA => ?_⟩, fun m n A hA => ?_⟩
  · obtain ⟨𝒰, hf, hc, h⟩ := one n A hA
    have := hf.to_subtype
    obtain ⟨h1, f, h2⟩ := comps_le (fun E : 𝒰 => E.1) (fun E => (cell_connected (hc _ E.2)).2) h
    refine ⟨(finite_range f).subset h2, fun K hK => ?_⟩
    rw [h1 K hK, semialgebraic_iff]
    exact .biUnion (toFinite _) fun E _ => (hc _ E.2).semialgebraic
  · obtain ⟨𝒰, hf, hc, h⟩ := one _ A hA
    have := hf.to_subtype
    refine ⟨Nat.card 𝒰, fun c => ?_⟩
    obtain ⟨-, f, h2⟩ := comps_le (fun E : 𝒰 => {x : Fin n → ℝ | app c x ∈ E.1}) (fun E => by
      rcases fibre_cell c n (hc _ E.2) with h | h
      · simp only [h]; exact isPreconnected_empty
      · exact (cell_connected h).2) (A := {x | app c x ∈ A}) (by ext x; rw [h]; simp)
    calc _ ≤ (range f).encard := encard_le_encard h2
      _ ≤ (univ : Set 𝒰).encard := by rw [← image_univ]; exact encard_image_le _ _
      _ = _ := by rw [encard_univ, ENat.card_eq_coe_natCard]

end Arche.Lessons.TypesAndTruth.Cells
