import Arche.Lessons.RootSystems.ClassificationGraph
import Arche.Lessons.RootSystems.CartanMatrix

/-!
Dynkin diagrams, the list of `grp.root-systems.classification`, and its part (a): the diagram of an
irreducible root system is on the list. The diagram determines the system up to isomorphism.
-/

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.RootSystems.Shared Arche.Lessons.RootSystems.Simple
open Arche.Lessons.RootSystems.CartanMatrix
namespace Arche.Lessons.RootSystems.ClassificationDiagram
open Dynkin ClassificationGraph

/-- A graph with multiple edges, with an arrow on some of them. -/
structure Diagram (V : Type*) where
  /-- the number of edges -/
  edges : V → V → ℕ
  /-- there is an arrow from the first vertex to the second one -/
  arrow : V → V → Prop

/-- A path with `N` vertices, `w` edges between `c` and `c + 1` and an arrow on them, which points
to `c + 1` if `up` is true and to `c` otherwise. The other edges are single. -/
def wdiag (N c w : ℕ) (up : Bool) : Diagram (Fin N) where
  edges := wp N c w
  arrow i j := if up then i.val = c ∧ j.val = c + 1 else i.val = c + 1 ∧ j.val = c

/-- The names in the list. `A k`, `B k`, `C k`, `D k` are usually called `A_{k+1}`, `B_{k+2}`,
`C_{k+3}`, `D_{k+4}`. -/
inductive Name | A (k : ℕ) | B (k : ℕ) | C (k : ℕ) | D (k : ℕ) | E6 | E7 | E8 | F4 | G2

namespace Name
/-- The vertices. -/
abbrev V : Name → Type
  | A k => Fin (k+1)
  | B k => Fin (k+2)
  | C k => Fin (k+3)
  | D k => S ![1,1,k+1]
  | E6 => S ![1,2,2]
  | E7 => S ![1,2,3]
  | E8 => S ![1,2,4]
  | F4 => Fin 4
  | G2 => Fin 2

/-- The diagrams of the list. -/
def diagram : (t : Name) → Diagram t.V
  | A k => ⟨path (k+1), fun _ _ => False⟩
  | B k => wdiag (k+2) k 2 true
  | C k => wdiag (k+3) (k+1) 2 false
  | D k => ⟨arms ![1,1,k+1], fun _ _ => False⟩
  | E6 => ⟨arms ![1,2,2], fun _ _ => False⟩
  | E7 => ⟨arms ![1,2,3], fun _ _ => False⟩
  | E8 => ⟨arms ![1,2,4], fun _ _ => False⟩
  | F4 => wdiag 4 1 2 true
  | G2 => wdiag 2 0 3 true
end Name

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : Set E} {v : E}

/-- `D` is the Dynkin diagram of `Φ` for the simple roots `a i`: the number of edges is
`n(α_i, α_j) n(α_j, α_i)`, and if it is `2` or `3`, there is an arrow to the shorter root. -/
def IsDiagram {V : Type*} (D : Diagram V) (a : V ≃ simple Φ v) : Prop :=
  (∀ i, D.edges i i = 0) ∧
  (∀ i j, i ≠ j → (D.edges i j : ℝ) = n (a i : E) (a j) * n (a j : E) (a i)) ∧
  ∀ i j, D.arrow i j ↔ 2 ≤ D.edges i j ∧ ‖(a j : E)‖ < ‖(a i : E)‖

section
variable (h : IsRootSystem Φ) (hv : Regular Φ v)
include h hv

/-- Two different simple roots: the two integers are not positive, and their product is one of
`0, 1, 2, 3`. -/
lemma pair {α β : E} (hα : α ∈ simple Φ v) (hβ : β ∈ simple Φ v) (hne : α ≠ β) :
    ∃ p q : ℤ, n α β = -p ∧ n β α = -q ∧ 0 ≤ p ∧ 0 ≤ q ∧ p * q ≤ 3 ∧ (p = 0 ↔ q = 0) := by
  have a0 := h.ne_zero (simple_subset hα)
  have b0 := h.ne_zero (simple_subset hβ)
  have h2 : β ≠ -α := by
    rintro rfl
    have h3 := hα.1.2
    have h4 := hβ.1.2
    rw [inner_neg_right] at h4
    linarith
  obtain ⟨p, q, hp, hq, h3, h4⟩ := Angles.product_range h (simple_subset hα) (simple_subset hβ)
    hne.symm h2
  have h5 := inner_nonpos h hv hα hβ hne
  have p0 : (p : ℝ) ≤ 0 := by rw [← hp]; exact not_lt.mp fun q => not_lt.mpr h5 ((n_pos_iff b0).mp q)
  have q0 : (q : ℝ) ≤ 0 := by
    rw [← hq]
    exact not_lt.mp fun q => not_lt.mpr h5 (by rw [real_inner_comm]; exact (n_pos_iff a0).mp q)
  have z : p = 0 ↔ q = 0 := by
    have e1 : p = 0 ↔ ⟪α, β⟫ = 0 := by rw [← n_eq_zero_iff b0, hp]; norm_cast
    have e2 : q = 0 ↔ ⟪β, α⟫ = 0 := by rw [← n_eq_zero_iff a0, hq]; norm_cast
    rw [e1, e2, real_inner_comm]
  refine ⟨-p, -q, by push_cast; rw [hp]; ring, by push_cast; rw [hq]; ring, ?_, ?_, by linarith,
    by simpa using z⟩
  · have : p ≤ 0 := by exact_mod_cast p0
    omega
  · have : q ≤ 0 := by exact_mod_cast q0
    omega

/-- The integer `n(α_i, α_j)` is determined by the diagram. -/
lemma entry {V : Type*} {D : Diagram V} {a : V ≃ simple Φ v} (hD : IsDiagram D a) (i j : V)
    (hij : i ≠ j) [Decidable (D.arrow i j)] : n (a i : E) (a j) =
      -((if D.arrow i j then D.edges i j else min (D.edges i j) 1 : ℕ) : ℝ) := by
  have hne : (a i : E) ≠ a j := fun q => hij (a.injective (Subtype.ext q))
  obtain ⟨p, q, hp, hq, p0, q0, pq, z⟩ := pair h hv (a i).2 (a j).2 hne
  have e := hD.2.1 i j hij
  have r := hD.2.2 i j
  have quo := Angles.quotient (a i : E) (a j)
  have ai : 0 < ‖(a i : E)‖ := norm_pos_iff.mpr (h.ne_zero (simple_subset (a i).2))
  have aj : 0 < ‖(a j : E)‖ := norm_pos_iff.mpr (h.ne_zero (simple_subset (a j).2))
  rw [hp, hq] at e quo
  have e : (D.edges i j : ℤ) = p * q := by
    have : (D.edges i j : ℝ) = p * q := by rw [e]; ring
    exact_mod_cast this
  rw [hp, neg_inj]
  generalize D.edges i j = m at *
  -- the longer root belongs to the larger integer
  have lt1 : ‖(a j : E)‖ < ‖(a i : E)‖ → p ≠ 0 → q < p := by
    intro hl hp0
    have hq0 : 0 < (q:ℝ) := by
      have : q ≠ 0 := fun x => hp0 (z.mpr x)
      exact_mod_cast lt_of_le_of_ne q0 this.symm
    have h1 : ‖(a j : E)‖ ^ 2 < ‖(a i : E)‖ ^ 2 := by gcongr
    have h2 : (q:ℝ) < p := by
      by_contra! h3
      nlinarith [mul_pos hq0 (pow_pos aj 2)]
    exact_mod_cast h2
  have lt2 : ¬ ‖(a j : E)‖ < ‖(a i : E)‖ → p ≤ q := by
    intro hl
    have h1 : ‖(a i : E)‖ ^ 2 ≤ ‖(a j : E)‖ ^ 2 := by gcongr; exact not_lt.mp hl
    have h2 : (p:ℝ) ≤ q := by
      by_contra! h3
      have : (0:ℝ) ≤ q := by exact_mod_cast q0
      nlinarith [pow_pos aj 2, pow_pos ai 2]
    exact_mod_cast h2
  have key : p = ((if D.arrow i j then m else min m 1 : ℕ) : ℤ) := by
    have hp3 : p ≤ 3 := by
      by_cases hq0 : q = 0
      · rw [z.mpr hq0]; omega
      · nlinarith [show 1 ≤ q by omega]
    have hq3 : q ≤ 3 := by
      by_cases hp0 : p = 0
      · rw [z.mp hp0]; omega
      · nlinarith [show 1 ≤ p by omega]
    split_ifs with ha
    · obtain ⟨m2, hl⟩ := r.mp ha
      have := lt1 hl (by rintro rfl; simp at e; omega)
      interval_cases p <;> interval_cases q <;> omega
    · have hh : 2 ≤ m → p ≤ q := fun m2 => lt2 fun hl => ha (r.mpr ⟨m2, hl⟩)
      interval_cases p <;> interval_cases q <;> omega
  exact_mod_cast key

/-- The lengths of two roots that are joined by two or three edges are different. -/
lemma norm_ne {α β : E} (hα : α ∈ simple Φ v) (hβ : β ∈ simple Φ v) (hne : α ≠ β) {k : ℕ}
    (hk : (k : ℝ) = n α β * n β α) (h2 : 2 ≤ k) : ‖α‖ ≠ ‖β‖ := by
  intro hl
  obtain ⟨p, q, hp, hq, p0, q0, pq, z⟩ := pair h hv hα hβ hne
  have quo := Angles.quotient α β
  have aj : 0 < ‖β‖ := norm_pos_iff.mpr (h.ne_zero (simple_subset hβ))
  rw [hl, hp, hq] at quo
  have e : p = q := by
    have := mul_right_cancel₀ (pow_pos aj 2).ne' quo
    exact_mod_cast neg_injective this
  have e2 : (k : ℤ) = p * q := by
    have : (k : ℝ) = p * q := by rw [hk, hp, hq]; ring
    exact_mod_cast this
  subst e
  have : p ≤ 1 := by nlinarith
  interval_cases p <;> omega

/-- A diagram of a path with one multiple edge. -/
lemma isDiagram_wp {N c w : ℕ} (hw : 2 ≤ w) (hc : c + 1 < N) (a : Fin N ≃ simple Φ v)
    (hm : ∀ i j, i ≠ j → (wp N c w i j : ℝ) = n (a i : E) (a j) * n (a j : E) (a i)) (up : Bool)
    (hl : if up then ‖(a ⟨c+1, hc⟩ : E)‖ < ‖(a ⟨c, by omega⟩ : E)‖ else
      ‖(a ⟨c, by omega⟩ : E)‖ < ‖(a ⟨c+1, hc⟩ : E)‖) : IsDiagram (wdiag N c w up) a := by
  refine ⟨fun i => by simp [wdiag, wp], hm, fun i j => ?_⟩
  have two : 2 ≤ wp N c w i j → (i.val = c ∧ j.val = c+1) ∨ (i.val = c+1 ∧ j.val = c) := by
    unfold wp; split_ifs <;> omega
  have e1 : ∀ i : Fin N, i.val = c → i = ⟨c, by omega⟩ := fun i hi => Fin.ext hi
  have e2 : ∀ i : Fin N, i.val = c+1 → i = ⟨c+1, hc⟩ := fun i hi => Fin.ext hi
  have w1 : wp N c w ⟨c, by omega⟩ ⟨c+1, hc⟩ = w := by simp [wp]
  have w2 : wp N c w ⟨c+1, hc⟩ ⟨c, by omega⟩ = w := by simp [wp]; omega
  cases up
  · simp only [wdiag, Bool.false_eq_true, ite_false] at hl ⊢
    constructor
    · rintro ⟨h1, h2⟩
      rw [e2 i h1, e1 j h2, w2]; exact ⟨hw, hl⟩
    · rintro ⟨h1, h2⟩
      rcases two h1 with ⟨h3, h4⟩ | h3
      · rw [e1 i h3, e2 j h4] at h2; exact absurd h2 (lt_asymm hl)
      · exact h3
  · simp only [wdiag, ite_true] at hl ⊢
    constructor
    · rintro ⟨h1, h2⟩
      rw [e1 i h1, e2 j h2, w1]; exact ⟨hw, hl⟩
    · rintro ⟨h1, h2⟩
      rcases two h1 with h3 | ⟨h3, h4⟩
      · exact h3
      · rw [e2 i h3, e1 j h4] at h2; exact absurd h2 (lt_asymm hl)

omit h hv in
lemma wp_rev {N c w : ℕ} (hc : c + 1 < N) (i j : Fin N) :
    wp N c w i.rev j.rev = wp N (N-2-c) w i j := by
  unfold wp
  simp only [Fin.val_rev]
  have := i.2
  have := j.2
  split_ifs <;> omega

/-- `grp.root-systems.classification.proof`, part (a): the diagram of an irreducible root system
of rank at least `1` is on the list. -/
theorem part_a [Nontrivial E] (hi : Irreducible Φ) :
    ∃ (t : Name) (a : t.V ≃ simple Φ v), IsDiagram t.diagram a := by
  classical
  have := (finite_simple (v := v) h).fintype
  -- the number of edges
  have ex : ∀ i j : simple Φ v, ∃ k : ℕ, k ≤ 3 ∧ (i = j → k = 0) ∧
      (i ≠ j → (k : ℝ) = n (i : E) j * n (j : E) i) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, by omega, fun _ => rfl, fun q => absurd hij q⟩
    · obtain ⟨p, q, hp, hq, p0, q0, pq, -⟩ := pair h hv i.2 j.2 (fun q => hij (Subtype.ext q))
      refine ⟨(p*q).toNat, by omega, fun q => absurd q hij, fun _ => ?_⟩
      have : (((p*q).toNat : ℤ) : ℝ) = p * q := by
        rw [Int.toNat_of_nonneg (by positivity)]; push_cast; ring
      rw [hp, hq, ← Int.cast_natCast, this]; ring
  choose m m3 m0 hm using ex
  have nz : ∀ i : simple Φ v, (i : E) ≠ 0 := fun i => h.ne_zero (simple_subset i.2)
  have np : ∀ i : simple Φ v, 0 < ‖(i : E)‖ := fun i => norm_pos_iff.mpr (nz i)
  -- the unit vectors
  let u : simple Φ v → E := fun i => ‖(i : E)‖⁻¹ • (i : E)
  have U : Units m u := by
    refine ⟨fun i j => ?_, fun i => m0 i i rfl, fun i j => ?_, ?_, fun i => ?_, fun i j hij => ?_⟩
    · by_cases hij : i = j
      · rw [hij]
      · have h1 := hm i j hij
        rw [mul_comm, ← hm j i (Ne.symm hij)] at h1
        exact_mod_cast h1
    · obtain ⟨p⟩ := preconnected h hv hi i j
      induction p with
      | nil => exact .refl
      | @cons a b c hab _ ih =>
        refine .head ?_ ih
        intro h0
        have h1 := hm a b hab.1
        rw [h0, Nat.cast_zero, eq_comm, mul_eq_zero, n_eq_zero_iff (nz b),
          n_eq_zero_iff (nz a), real_inner_comm (a : E) b, or_self] at h1
        exact hab.2 h1
    · exact (independent h hv).units_smul (fun i => Units.mk0 ‖(i : E)‖⁻¹ (inv_ne_zero (np i).ne'))
    · simp only [u, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm]
      rw [inv_mul_cancel₀ (np i).ne', one_pow]
    · have hle : ⟪u i, u j⟫ ≤ 0 := by
        simp only [u, real_inner_smul_left, real_inner_smul_right]
        have := inner_nonpos h hv i.2 j.2 (fun q => hij (Subtype.ext q))
        have h1 := inv_pos.mpr (np i)
        have h2 := inv_pos.mpr (np j)
        exact mul_nonpos_of_nonneg_of_nonpos h2.le (mul_nonpos_of_nonneg_of_nonpos h1.le this)
      have hsq : (m i j : ℝ) = (-2 * ⟪u i, u j⟫) ^ 2 := by
        rw [hm i j hij]
        simp only [u, n, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_comm (i : E) (j : E)]
        have := (np i).ne'
        have := (np j).ne'
        field_simp
      rw [hsq, Real.sqrt_sq (by linarith)]; ring
  have : Nonempty (simple Φ v) := by
    have := (basis h hv).index_nonempty
    exact this
  -- a path with a multiple edge, in one of the two directions
  have orient : ∀ N c w, 2 ≤ w → c + 1 < N → IsIso (wp N c w) m → ∃ (a : Fin N ≃ simple Φ v),
      (∀ i j, i ≠ j → (wp N c w i j : ℝ) = n (a i : E) (a j) * n (a j : E) (a i)) ∧
      ((∃ hc : c+1 < N, ‖(a ⟨c+1, hc⟩ : E)‖ < ‖(a ⟨c, by omega⟩ : E)‖) ∨
       (∃ hc : c+1 < N, ‖(a ⟨c, by omega⟩ : E)‖ < ‖(a ⟨c+1, hc⟩ : E)‖)) := by
    intro N c w hw hc ⟨a, ha⟩
    have h1 : ∀ i j, i ≠ j → (wp N c w i j : ℝ) = n (a i : E) (a j) * n (a j : E) (a i) :=
      fun i j hij => by rw [← ha, hm _ _ (fun q => hij (a.injective q))]
    refine ⟨a, h1, ?_⟩
    have hne : (⟨c+1, hc⟩ : Fin N) ≠ ⟨c, by omega⟩ := fun q => by simp at q
    have h2 := norm_ne h hv (a ⟨c+1, hc⟩).2 (a ⟨c, by omega⟩).2
      (fun q => hne (a.injective (Subtype.ext q))) (h1 _ _ hne) (by
        have : ¬ (c+1+1 = c) := by omega
        simpa [wp, this] using hw)
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact .inl ⟨hc, h3⟩
    · exact .inr ⟨hc, h3⟩
  -- turn the path around
  have turn : ∀ (N c w : ℕ) (hc : c+1 < N) (a : Fin N ≃ simple Φ v),
      (∀ i j, i ≠ j → (wp N c w i j : ℝ) = n (a i : E) (a j) * n (a j : E) (a i)) →
      ∃ a' : Fin N ≃ simple Φ v,
      (∀ i j, i ≠ j → (wp N (N-2-c) w i j : ℝ) = n (a' i : E) (a' j) * n (a' j : E) (a' i)) ∧
      a' ⟨N-2-c, by omega⟩ = a ⟨c+1, hc⟩ ∧ a' ⟨N-2-c+1, by omega⟩ = a ⟨c, by omega⟩ := by
    intro N c w hc a ha
    refine ⟨Fin.revPerm.trans a, fun i j hij => ?_, ?_, ?_⟩
    · rw [← wp_rev hc, ha _ _ (fun q => hij (Fin.rev_injective q))]; rfl
    · change a (Fin.rev _) = _
      congr 1; apply Fin.ext; simp only [Fin.val_rev]; omega
    · change a (Fin.rev _) = _
      congr 1; apply Fin.ext; simp only [Fin.val_rev]; omega
  rcases U.cases m3 with ⟨g, hg⟩ | hg | ⟨N, c, hc, hcc, hg⟩
  · -- single edges
    have fin : ∀ {V : Type} (m' : V → V → ℕ), (∀ i j, m' i j ≤ 1) → IsIso m' m →
        ∃ a : V ≃ simple Φ v, IsDiagram ⟨m', fun _ _ => False⟩ a := by
      rintro V m' h1 ⟨a, ha⟩
      refine ⟨a, fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
      · change m' i i = 0
        rw [← ha]; exact m0 _ _ rfl
      · change (m' i j : ℝ) = _
        rw [← ha, hm _ _ (fun q => hij (a.injective q))]
      · have := h1 i j
        simp only [false_iff, not_and]
        omega
    have a1 : ∀ l : Fin 3 → ℕ, ∀ i j, arms l i j ≤ 1 := by
      rintro l (_ | i) (_ | j) <;> simp only [arms] <;> (try split_ifs) <;> omega
    rcases g with k | k | _ | _ | _
    · exact ⟨.A k, fin _ (fun i j => by unfold path; split_ifs <;> omega) hg⟩
    · exact ⟨.D k, fin _ (a1 _) hg⟩
    · exact ⟨.E6, fin _ (a1 _) hg⟩
    · exact ⟨.E7, fin _ (a1 _) hg⟩
    · exact ⟨.E8, fin _ (a1 _) hg⟩
  · -- a triple edge
    refine ⟨.G2, ?_⟩
    obtain ⟨a, ha, ⟨hc, hl⟩ | ⟨hc, hl⟩⟩ := orient 2 0 3 (by omega) (by omega) hg
    · exact ⟨a, isDiagram_wp h hv (by omega) hc a ha true hl⟩
    · obtain ⟨a', ha', e1, e2⟩ := turn _ _ _ hc a ha
      exact ⟨a', isDiagram_wp h hv (by omega) (by omega) a' ha' true
        (by rw [← e1, ← e2] at hl; exact hl)⟩
  · -- a double edge
    obtain ⟨a, ha, hl⟩ := orient N c 2 le_rfl hc hg
    obtain ⟨a', ha', e1, e2⟩ := turn _ _ _ hc a ha
    -- the arrow points along the path
    have up : ∀ (c : ℕ) (hc : c+1 < N) (a : Fin N ≃ simple Φ v),
        (∀ i j, i ≠ j → (wp N c 2 i j : ℝ) = n (a i : E) (a j) * n (a j : E) (a i)) →
        ‖(a ⟨c+1, hc⟩ : E)‖ < ‖(a ⟨c, by omega⟩ : E)‖ →
        (c = 0 ∨ c + 2 = N ∨ (c = 1 ∧ N = 4)) →
        ∃ (t : Name) (a : t.V ≃ simple Φ v), IsDiagram t.diagram a := by
      intro c hc a ha hl hcc
      by_cases h1 : c + 2 = N
      · subst h1
        exact ⟨.B c, a, isDiagram_wp h hv le_rfl hc a ha true hl⟩
      rcases hcc with rfl | h2 | ⟨rfl, rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N-3, by omega⟩
        obtain ⟨a', ha', e1, e2⟩ := turn _ _ _ hc a ha
        exact ⟨.C k, a', isDiagram_wp h hv le_rfl (by omega) a' ha' false
          (by rw [← e1, ← e2] at hl; exact hl)⟩
      · exact absurd h2 h1
      · exact ⟨.F4, a, isDiagram_wp h hv le_rfl hc a ha true hl⟩
    rcases hl with ⟨_, hl⟩ | ⟨_, hl⟩
    · exact up c hc a ha hl hcc
    · exact up (N-2-c) (by omega) a' ha' (by rw [e1, e2]; exact hl) (by omega)

end

/-- The diagram determines the system up to isomorphism. -/
theorem determines {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {Φ' : Set E'}
    {v' : E'} (h : IsRootSystem Φ) (hv : Regular Φ v) (h' : IsRootSystem Φ') (hv' : Regular Φ' v')
    {V : Type*} {D : Diagram V} {a : V ≃ simple Φ v} {a' : V ≃ simple Φ' v'}
    (hD : IsDiagram D a) (hD' : IsDiagram D a') : Isomorphic Φ Φ' := by
  classical
  refine ⟨_, phi_isIso h hv h' hv' a a' ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    change n (a i : E) (a i) = n (a' i : E') (a' i)
    rw [n_self (h.ne_zero (simple_subset (a i).2)), n_self (h'.ne_zero (simple_subset (a' i).2))]
  · exact (entry h hv hD i j hij).trans (entry h' hv' hD' i j hij).symm

end Arche.Lessons.RootSystems.ClassificationDiagram
