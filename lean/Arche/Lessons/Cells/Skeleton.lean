import Arche.Lessons.Cells.OneCell

/-! `top.cells.extension.proof`, steps 1, 2, 3 and 5: compact sets, the extension of homotopies,
and deformations into a skeleton. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.Skeleton
open Set Metric Topology ContinuousMap OneCell
open Arche.Lessons.Cells.Complex
open scoped unitInterval
universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]

/-- Step 1, part (a). Points in different open cells form a set all of whose subsets are closed. -/
theorem compact_cells (C : CW.{u, v} X) {K : Set X} (hK : IsCompact K) : (C.cell '' K).Finite := by
  obtain ⟨T, hTK, inj, hT⟩ := (surjOn_image C.cell K).exists_subset_injOn_image_eq
  have closed : ∀ T' ⊆ T, IsClosed T' := by
    intro T' hT'
    refine C.closed_of_step _ fun n e hs => ?_
    have one : {z : D n | ‖z.1‖ < 1 ∧ C.Φ e z ∈ T'}.Subsingleton := by
      rintro z ⟨hz, h⟩ z' ⟨hz', h'⟩
      have eq := inj (hT' h) (hT' h') (by rw [C.cell_eq e z hz, C.cell_eq e z' hz'])
      have := C.inj ⟨n, e⟩ ⟨n, e⟩ z z' hz hz' eq
      simpa using this
    convert hs.union one.isClosed using 1
    ext z
    rcases (D_le z).lt_or_eq with h | h
    · simp [h, h.ne]
    · simp [h]
  have disc : IsDiscrete T := by
    refine ⟨discreteTopology_iff_forall_isClosed.mpr fun B => ?_⟩
    convert (closed (Subtype.val '' B) (by rintro _ ⟨x, _, rfl⟩; exact x.2)).preimage
      continuous_subtypeVal using 1
    exact (preimage_image_eq _ Subtype.val_injective).symm
  rw [← hT]
  exact ((hK.of_isClosed_subset (closed T subset_rfl) hTK).finite disc).image _

/-- Step 1: a compact set lies in some skeleton. -/
theorem compact_skeleton (C : CW.{u, v} X) {K : Set X} (hK : IsCompact K) :
    ∃ n, K ⊆ C.sk (n + 1) := by
  obtain ⟨n, hn⟩ := ((compact_cells C hK).image Sigma.fst).bddAbove
  exact ⟨n, fun x hx => C.mem_sk.mpr (Nat.lt_succ_of_le (hn ⟨_, ⟨x, hx, rfl⟩, rfl⟩))⟩

/-- Step 2. The projection from the point `(0, 2)` to the bottom and the side of the cylinder. -/
theorem retraction (n : ℕ) : ∃ r : C(D n × I, D n × I),
    (∀ p, (r p).2 = 0 ∨ ‖(r p).1.1‖ = 1) ∧ ∀ p, (p.2 = 0 ∨ ‖p.1.1‖ = 1) → r p = p := by
  let m : D n × I → ℝ := fun p => max (2 * ‖p.1.1‖) (2 - p.2.1)
  have m1 : ∀ p, 1 ≤ m p := fun p => le_max_of_le_right (by linarith [p.2.2.2])
  have mc : Continuous m := by fun_prop
  have a1 : ∀ p : D n × I, ‖(2 / m p) • p.1.1‖ ≤ 1 := fun p => by
    have := m1 p
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one (by linarith)]
    exact le_max_left _ _
  have a2 : ∀ p : D n × I, 2 - 2 * (2 - p.2.1) / m p ∈ I := fun p => by
    have h1 := m1 p
    have h2 := p.2.2.1
    have h3 := p.2.2.2
    have h4 : m p ≤ 2 := max_le (by linarith [D_le p.1]) (by linarith)
    have h5 : 2 - p.2.1 ≤ m p := le_max_right _ _
    constructor
    · rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith
    · rw [sub_le_comm, le_div_iff₀ (by linarith)]; linarith
  refine ⟨⟨fun p => (⟨(2 / m p) • p.1.1, mem_closedBall_zero_iff.mpr (a1 p)⟩, ⟨_, a2 p⟩), ?_⟩, ?_, ?_⟩
  · have := fun p => (zero_lt_one.trans_le (m1 p)).ne'
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact (continuous_const.div mc this).smul (by fun_prop)
    · exact continuous_const.sub ((continuous_const.mul (continuous_const.sub
        (continuous_subtypeVal.comp continuous_snd))).div mc this)
  · intro p
    have h1 := m1 p
    rcases le_total (2 * ‖p.1.1‖) (2 - p.2.1) with h | h
    · left
      have : m p = 2 - p.2.1 := max_eq_right h
      refine Subtype.ext ?_
      change 2 - 2 * (2 - p.2.1) / m p = 0
      rw [← this, mul_div_cancel_right₀ _ (by linarith)]; ring
    · right
      have : m p = 2 * ‖p.1.1‖ := max_eq_left h
      change ‖(2 / m p) • p.1.1‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, ← this,
        div_self (by linarith)]
  · intro p hp
    have h : m p = 2 := by
      have := p.2.2.1
      rcases hp with h | h
      · have h' : p.2.1 = 0 := congrArg Subtype.val h
        simp only [m, h', sub_zero]
        exact max_eq_right (by linarith [D_le p.1])
      · simp only [m, h]
        rw [mul_one]; exact max_eq_left (by linarith)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (2 / m p) • p.1.1 = p.1.1
      rw [h]; simp
    · change 2 - 2 * (2 - p.2.1) / m p = p.2.1
      rw [h]; ring

/-- Step 3 on one ball: a map of the bottom and a homotopy of the border, composed with `r`. -/
theorem fill_ball {n : ℕ} (f : C(D n, Y)) (b : C(S n, C(I, Y))) (h : ∀ z, b z 0 = f z.1) :
    ∃ G : C(D n, C(I, Y)), (∀ z, G z.1 = b z) ∧ ∀ z, G z 0 = f z := by
  classical
  obtain ⟨r, r1, r2⟩ := retraction n
  let m : D n × I → Y := fun p => if hp : ‖p.1.1‖ = 1 then b ⟨p.1, hp⟩ p.2 else f p.1
  have mS : ∀ (z : S n) t, m (z.1, t) = b z t := fun z t => dite_eq_left z.2
  have m0 : ∀ z, m (z, 0) = f z := fun z => by
    by_cases hz : ‖z.1‖ = 1
    · exact (dite_eq_left hz).trans (h ⟨z, hz⟩)
    · exact dite_eq_right hz
  have c1 : ContinuousOn m {p | ‖p.1.1‖ = 1} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : {p : D n × I | ‖p.1.1‖ = 1}.domRestrict m =
        fun p => b ⟨p.1.1, p.2⟩ p.1.2 := funext fun p => mS ⟨p.1.1, p.2⟩ p.1.2
    rw [this]
    have hb : Continuous fun q : S n × I => b q.1 q.2 := continuous_uncurry_of_continuous b
    exact hb.comp (by fun_prop : Continuous fun p : {p : D n × I | ‖p.1.1‖ = 1} =>
      ((⟨p.1.1, p.2⟩ : S n), p.1.2))
  have c2 : ContinuousOn m {p | p.2 = 0} := by
    refine (ContinuousOn.congr (f := fun p => f p.1) (by fun_prop) ?_)
    rintro ⟨z, t⟩ (rfl : t = 0)
    exact m0 z
  have c := c1.union_of_isClosed c2 (isClosed_eq (by fun_prop) continuous_const)
    (isClosed_eq (by fun_prop) continuous_const)
  have cc : Continuous fun p => m (r p) := c.comp_continuous r.continuous fun p => (r1 p).symm
  clear_value m
  refine ⟨(⟨fun p => m (r p), cc⟩ : C(D n × I, Y)).curry, fun z => ?_, fun z => ?_⟩
  · exact ContinuousMap.ext fun t => (congrArg m (r2 (z.1, t) (.inr z.2))).trans (mS z t)
  · exact (congrArg m (r2 (z, 0) (.inl rfl))).trans (m0 z)

/-- Step 3, part (b): homotopies extend, by induction on the dimension of the cells. -/
theorem homotopy_extends (C : CW.{u, v} X) (A : C.Sub) (f : C(X, Y)) (h : C(A.carrier × I, Y))
    (h0 : ∀ a, h (a, 0) = f a.1) :
    ∃ H : C(X × I, Y), (∀ x, H (x, 0) = f x) ∧ ∀ (a : A.carrier) t, H (a.1, t) = h (a, t) := by
  classical
  let U : X → C(I, Y) := fun x => if hx : x ∈ A.carrier then h.curry ⟨x, hx⟩ else .const I (f x)
  have hU : ∀ a : A.carrier, U a.1 = h.curry a := fun a => dite_eq_left a.2
  obtain ⟨F, F1, F2⟩ := CW.cellwise (K := fun x => {γ : C(I, Y) | γ 0 = f x}) (A := A) (u := U)
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      exact h.curry.continuous.congr fun a => (hU a).symm)
    (fun x hx => by
      change U x 0 = f x
      rw [hU ⟨x, hx⟩]; exact h0 _)
    (fun n e _ b hb => fill_ball (f.comp (C.Φ e)) b hb)
  refine ⟨F.uncurry, F2, fun a t => ?_⟩
  change F a.1 t = _
  rw [F1 _ a.2, hU]; rfl

lemma rel_trans {T : Type*} [TopologicalSpace T] {g g₁ g₂ : C(T, X)} {Z Z' : Set X} (h : Z' ⊆ Z)
    (h₁ : g.HomotopicRel g₁ {x | g x ∈ Z}) (h₂ : g₁.HomotopicRel g₂ {x | g₁ x ∈ Z'}) :
    g.HomotopicRel g₂ {x | g x ∈ Z'} := by
  have e : ∀ x, g x ∈ Z' → g x = g₁ x := fun x hx => h₁.fst_eq_snd (h hx)
  obtain ⟨H⟩ := h₁
  obtain ⟨H'⟩ := h₂
  exact ContinuousMap.HomotopicRel.trans
    ⟨⟨H.toHomotopy, fun t x hx => H.prop' t x (h hx)⟩⟩
    ⟨⟨H'.toHomotopy, fun t x hx => H'.prop' t x (by
      change g₁ x ∈ Z'
      rw [← e x hx]; exact hx)⟩⟩

/-- A subcomplex with one cell more arises by attaching this cell. -/
theorem attach {C : CW.{u, v} X} (A B : C.Sub) (c : Σ n, C.Cell n) (hc : c ∉ A.cells)
    (hB : B.cells = insert c A.cells) :
    Attach (W := B.carrier) (Subtype.val ⁻¹' A.carrier)
      ⟨fun z => ⟨C.Φ c.2 z, B.closure c (hB ▸ mem_insert _ _) z⟩, by fun_prop⟩ where
  base := A.isClosed.preimage continuous_subtypeVal
  cover := by
    rintro ⟨x, hx⟩
    have hx' : C.cell x ∈ insert c A.cells := hB ▸ hx
    rcases hx' with rfl | h
    · exact .inr ⟨C.coord x, C.coord_lt x, Subtype.ext (C.Φ_coord x)⟩
    · exact .inl h
  inj z z' hz hz' h := by
    have := C.inj c c z z' hz hz' (congrArg Subtype.val h)
    simpa using this
  border z hz := by
    have h1 : C.cell (C.Φ c.2 z) ∈ insert c A.cells := hB ▸ B.closure c (hB ▸ mem_insert _ _) z
    refine h1.resolve_left fun h => ?_
    have := C.mem_sk.mp (C.border_sk c.2 z hz)
    rw [h] at this
    exact lt_irrefl _ this
  inner z hz h := hc (by
    have h : C.cell (C.Φ c.2 z) ∈ A.cells := h
    rwa [C.cell_eq c.2 z hz] at h)
  closed V h1 h2 := by
    have h3 := B.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ h1
    have h4 : IsClosed (Subtype.val '' V) := by
      refine C.closed_of_step _ fun n e hs => ?_
      by_cases ha : (⟨n, e⟩ : Σ n, C.Cell n) ∈ A.cells
      · convert h3.preimage (C.Φ e).continuous using 1
        ext z
        constructor
        · rintro ⟨x, hx, hxz⟩
          refine ⟨x, ⟨hx, ?_⟩, hxz⟩
          change x.1 ∈ A.carrier
          rw [hxz]; exact A.closure _ ha z
        · rintro ⟨x, hx, hxz⟩
          exact ⟨x, hx.1, hxz⟩
      · by_cases hec : (⟨n, e⟩ : Σ n, C.Cell n) = c
        · subst hec
          convert h2 using 1
          ext z
          constructor
          · rintro ⟨x, hx, hxz⟩
            have : x = ⟨C.Φ e z, B.closure ⟨n, e⟩ (hB ▸ mem_insert _ _) z⟩ := Subtype.ext hxz
            rw [this] at hx; exact hx
          · exact fun hz => ⟨_, hz, rfl⟩
        · convert hs using 1
          ext z
          refine ⟨fun hz => ⟨(D_le z).lt_or_eq.resolve_left fun h => ?_, hz⟩, fun hz => hz.2⟩
          obtain ⟨x, _, hxz⟩ := hz
          have : C.cell x.1 ∈ insert c A.cells := hB ▸ x.2
          rw [hxz, C.cell_eq e z h] at this
          exact this.elim hec ha
    convert h4.preimage continuous_subtypeVal using 1
    exact (preimage_image_eq _ Subtype.val_injective).symm

/-- The skeleton `X^(N-1)` with finitely many cells of dimension `N`. -/
def some_cells (C : CW.{u, v} X) (N : ℕ) (F : Set (C.Cell N)) : C.Sub where
  cells := {c | c.1 < N ∨ ∃ e ∈ F, c = ⟨N, e⟩}
  closure := by
    rintro c (hc | ⟨e, he, rfl⟩) z
    · exact .inl (C.mem_sk.mp (C.sk_mono hc (C.Φ_sk c.2 z)))
    · rcases (D_le z).lt_or_eq with h | h
      · exact .inr ⟨e, he, C.cell_eq e z h⟩
      · exact .inl (C.mem_sk.mp (C.border_sk e z h))

/-- Step 5, one dimension: finitely many uses of step 4. -/
theorem lower {i N : ℕ} (hi : i < N) (C : CW.{u, v} X) (F : Set (C.Cell N)) (hF : F.Finite) :
    ∀ g : C(D i, X), (∀ x, g x ∈ (some_cells C N F).carrier) →
      ∃ g₁ : C(D i, X), g.HomotopicRel g₁ {x | g x ∈ C.sk N} ∧ ∀ x, g₁ x ∈ C.sk N := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    intro g hg
    refine ⟨g, .refl g, fun x => C.mem_sk.mpr ?_⟩
    exact (hg x).resolve_right (by simp)
  | @insert e F he hF ih =>
    intro g hg
    have at' := attach (some_cells C N F) (some_cells C N (insert e F)) ⟨N, e⟩
      (by rintro (h | ⟨e', h, eq⟩)
          · exact lt_irrefl _ h
          · obtain rfl : e = e' := by simpa using eq
            exact he h)
      (by ext c; simp only [some_cells, mem_ofPred_eq, mem_insert_iff, exists_eq_or_imp]; tauto)
    obtain ⟨g₁, h1, h2⟩ := at'.one_cell hi ⟨fun x => ⟨g x, hg x⟩, by fun_prop⟩
    let g₁' : C(D i, X) := ⟨fun x => (g₁ x).1, by fun_prop⟩
    obtain ⟨g₂, h3, h4⟩ := ih g₁' h2
    refine ⟨g₂, rel_trans (Z := (some_cells C N F).carrier) (g₁ := g₁')
      (fun x hx => .inl (C.mem_sk.mp hx)) ?_ h3, h4⟩
    exact h1.comp_continuousMap ⟨Subtype.val, continuous_subtypeVal⟩

/-- Step 5 for one ball. -/
theorem ball_into_skeleton {i n : ℕ} (hi : i ≤ n) (C : CW.{u, v} X) (g : C(D i, X)) :
    ∃ g₁ : C(D i, X), g.HomotopicRel g₁ {x | g x ∈ C.sk (n + 1)} ∧ ∀ x, g₁ x ∈ C.sk (n + 1) := by
  have down : ∀ N, n + 1 ≤ N → ∀ g : C(D i, X), (∀ x, g x ∈ C.sk N) →
      ∃ g₁ : C(D i, X), g.HomotopicRel g₁ {x | g x ∈ C.sk (n + 1)} ∧ ∀ x, g₁ x ∈ C.sk (n + 1) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact fun g hg => ⟨g, .refl g, hg⟩
    | succ N hN ih =>
      intro g hg
      have fin : {e : C.Cell N | (⟨N, e⟩ : Σ n, C.Cell n) ∈ C.cell '' range g}.Finite :=
        (compact_cells C (isCompact_range g.continuous)).preimage
          (sigma_mk_injective (i := N)).injOn
      obtain ⟨g₁, h1, h2⟩ := lower (by omega) C _ fin g fun x => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (C.mem_sk.mp (hg x)) with h | h
        · exact .inl h
        · right
          rcases hc : C.cell (g x) with ⟨N', e⟩
          obtain rfl : N' = N := by rw [hc] at h; exact h
          exact ⟨e, ⟨g x, ⟨x, rfl⟩, hc⟩, rfl⟩
      obtain ⟨g₂, h3, h4⟩ := ih g₁ h2
      exact ⟨g₂, rel_trans (C.sk_mono hN) h1 h3, h4⟩
  obtain ⟨m, hm⟩ := compact_skeleton C (isCompact_range g.continuous)
  exact down (max (n + 1) (m + 1)) (le_max_left _ _) g fun x =>
    C.sk_mono (le_max_right _ _) (hm ⟨x, rfl⟩)

/-- Step 5, part (c): deform the cells of `P` in the order of the dimension. -/
theorem into_skeleton {P : Type w} [TopologicalSpace P] (B : CW.{w, v} P) (Q : B.Sub) {n : ℕ}
    (dim : ∀ c : (Σ n, B.Cell n), c.1 ≤ n) (C : CW.{u, v} X) (g : C(P, X))
    (hg : ∀ q ∈ Q.carrier, g q ∈ C.sk (n + 1)) :
    ∃ g₁ : C(P, X), g.HomotopicRel g₁ Q.carrier ∧ ∀ p, g₁ p ∈ C.sk (n + 1) := by
  have stage : ∀ i ≤ n + 1, ∃ g₁ : C(P, X), g.HomotopicRel g₁ Q.carrier ∧
      ∀ p ∈ (Q.join i).carrier, g₁ p ∈ C.sk (n + 1) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨g, .refl g, fun p hp => hg p ((CW.Sub.mem_join.mp hp).resolve_right fun h => ?_)⟩
      exact absurd (B.mem_sk.mp h) (Nat.not_lt_zero _)
    | succ i ih =>
      obtain ⟨k, h1, h2⟩ := ih (by omega)
      obtain ⟨F, F1, F2⟩ := CW.cellwise (A := Q.join i) (u := fun p => ContinuousMap.const I (k p))
        (K := fun p => {γ : C(I, X) | γ 0 = k p ∧
          (p ∈ (Q.join i).carrier → ∀ t, γ t = k p) ∧
          (p ∈ (Q.join (i + 1)).carrier → γ 1 ∈ C.sk (n + 1))})
        (ContinuousMap.continuous_const'.comp k.continuous).continuousOn
        (fun p hp => ⟨rfl, fun _ _ => rfl, fun _ => h2 p hp⟩)
        (fun m e he b hb => by
          have him : i ≤ m := by
            by_contra h
            exact he (.inr (not_le.mp h))
          rcases him.eq_or_lt with rfl | him
          · have onS : ∀ z : D i, ‖z.1‖ = 1 → B.Φ e z ∈ (Q.join i).carrier := fun z hz =>
              CW.Sub.mem_join.mpr (.inr (B.border_sk e z hz))
            obtain ⟨g₁, ⟨H⟩, h4⟩ := ball_into_skeleton (n := n) (by omega) C (k.comp (B.Φ e))
            refine ⟨(⟨fun p => H (p.2, p.1), by fun_prop⟩ : C(D i × I, X)).curry, fun z => ?_,
              fun z => ⟨H.map_zero_left z, fun hz t => ?_, fun _ => ?_⟩⟩
            · ext t
              refine (H.prop' t z.1 (h2 _ (onS _ z.2))).trans ?_
              exact ((hb z).2.1 (onS _ z.2) t).symm
            · exact H.prop' t z (h2 _ hz)
            · have e1 : H (1, z) = g₁ z := H.map_one_left z
              change H (1, z) ∈ _
              rw [e1]; exact h4 z
          · obtain ⟨G, G1, G2⟩ := fill_ball (k.comp (B.Φ e)) b fun z => (hb z).1
            refine ⟨G, G1, fun z => ⟨G2 z, fun hz => ?_, fun hz => ?_⟩⟩
            · rcases (D_le z).lt_or_eq with h | h
              · exact absurd (B.cell_eq e z h ▸ hz) he
              · rw [G1 ⟨z, h⟩]; exact (hb ⟨z, h⟩).2.1 hz
            rcases (D_le z).lt_or_eq with h | h
            · exfalso
              have hz : B.cell (B.Φ e z) ∈ (Q.join (i + 1)).cells := hz
              rw [B.cell_eq e z h] at hz
              rcases hz with hz | hz
              · exact he (.inl hz)
              · exact absurd hz (by change ¬ m < i + 1; omega)
            · rw [G1 ⟨z, h⟩]; exact (hb ⟨z, h⟩).2.2 hz)
      refine ⟨⟨fun p => F p 1, by fun_prop⟩, h1.trans ⟨⟨⟨⟨fun p => F p.2 p.1, ?_⟩,
        fun p => (F2 p).1, fun p => rfl⟩, fun t p hp => ?_⟩⟩, fun p hp => (F2 p).2.2 hp⟩
      · exact (continuous_uncurry_of_continuous F).comp continuous_swap
      · exact (F2 p).2.1 (.inl hp) t
  obtain ⟨g₁, h1, h2⟩ := stage (n + 1) le_rfl
  exact ⟨g₁, h1, fun p => h2 p (.inr (Nat.lt_succ_of_le (dim _)))⟩
end Arche.Lessons.Cells.Skeleton
