import Arche.Lessons.Cells.Extension
import Arche.Lessons.Singular.CellDegree

/-! `top.morse.handle.proof`, Step 5: a space with one more cell is homotopy equivalent to a complex
with one more cell. -/

noncomputable section
open Set Function
namespace Arche.Lessons.ManifoldForms.AddCell
open Arche.Lessons.Cells.Complex Arche.Lessons.Cells.Reattach
open Arche.Lessons.Singular.CellDegree Arche.Lessons.Singular.Excision
open scoped ContinuousMap

section attach
variable {K : Type} [TopologicalSpace K] {n : ℕ} (ψ : C(S n, K))

open Classical in
/-- The normal form of a point of `K ∪ e`. -/
def nf : Att ψ → K ⊕ D n := Quot.lift
  (Sum.elim .inl fun z => if h : ‖z.1‖ = 1 then .inl (ψ ⟨z, h⟩) else .inr z)
  (by rintro _ _ ⟨z⟩; simp [z.2])

lemma nf_base (y : K) : nf ψ (base ψ y) = .inl y := rfl
lemma nf_disc {z : D n} (h : ‖z.1‖ < 1) : nf ψ (disc ψ z) = .inr z := dite_eq_right h.ne
lemma base_inj : Injective (base ψ) := fun _ _ h => Sum.inl_injective (congrArg (nf ψ) h)
lemma base_ne {y : K} {z : D n} (h : ‖z.1‖ < 1) : base ψ y ≠ disc ψ z := fun e => by
  have := congrArg (nf ψ) e
  rw [nf_base, nf_disc ψ h] at this; cases this

lemma closed_att {A : Set (Att ψ)} (h1 : IsClosed (base ψ ⁻¹' A)) (h2 : IsClosed (disc ψ ⁻¹' A)) : IsClosed A :=
  isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨h1, h2⟩)

variable (C : CW.{0, 0} K)

/-- The cells of `K` and one more. -/
abbrev Cel' (n : ℕ) (k : ℕ) : Type := C.Cell k ⊕ PLift (k = n)

/-- The characteristic maps. -/
def Φ' : ∀ {k}, Cel' C n k → C(D k, Att ψ)
  | _, .inl e => (base ψ).comp (C.Φ e)
  | k, .inr h => (disc ψ).comp ⟨fun z => (h.down ▸ z : D n), by obtain ⟨rfl⟩ := h; fun_prop⟩

lemma Φ'_inr (z : D n) : Φ' ψ C (.inr ⟨rfl⟩) z = disc ψ z := rfl

variable (hψ : ∀ z, ψ z ∈ C.sk n)
include hψ

lemma in_sk {k : ℕ} (e : Cel' C n k) (z : D k) :
    ∃ c : (Σ n', Cel' C n n'), c.1 < k + 1 ∧ ∃ w : D c.1, ‖w.1‖ < 1 ∧ Φ' ψ C c.2 w = Φ' ψ C e z := by
  rcases e with e | ⟨⟨rfl⟩⟩
  · obtain ⟨c, h1, w, h2, h3⟩ := C.Φ_sk e z
    exact ⟨⟨c.1, .inl c.2⟩, h1, w, h2, congrArg (base ψ) h3⟩
  · rcases (D_le z).lt_or_eq with h | h
    · exact ⟨⟨k, .inr ⟨rfl⟩⟩, k.lt_succ_self, z, h, rfl⟩
    · obtain ⟨c, h1, w, h2, h3⟩ := hψ ⟨z, h⟩
      exact ⟨⟨c.1, .inl c.2⟩, h1.trans k.lt_succ_self, w, h2,
        (congrArg (base ψ) h3).trans (glued ⟨z, h⟩).symm⟩

/-- The complex `K ∪ e`. -/
def cw : CW.{0, 0} (Att ψ) where
  Cell := Cel' C n
  Φ := Φ' ψ C
  cover x := by
    induction x using Quot.ind with
    | mk a =>
      rcases a with y | z
      · obtain ⟨c, w, h2, h3⟩ := C.cover y
        exact ⟨⟨c.1, .inl c.2⟩, w, h2, congrArg (base ψ) h3⟩
      · obtain ⟨c, -, w, h2, h3⟩ := in_sk ψ C hψ (.inr ⟨rfl⟩ : Cel' C n n) z
        exact ⟨c, w, h2, h3⟩
  inj := by
    rintro ⟨k, e | ⟨⟨rfl⟩⟩⟩ ⟨k', e' | ⟨⟨rfl⟩⟩⟩ z z' h h' H
    · have := C.inj ⟨k, e⟩ ⟨k', e'⟩ z z' h h' (base_inj ψ H)
      cases this; rfl
    · exact absurd H (base_ne ψ h')
    · exact absurd H.symm (base_ne ψ h)
    · have : z = z' := by
        have := congrArg (nf ψ) (show disc ψ z = disc ψ z' from H)
        rw [nf_disc ψ h, nf_disc ψ h'] at this; exact Sum.inr_injective this
      rw [this]
  border := by
    rintro k (e | ⟨⟨rfl⟩⟩) z h
    · obtain ⟨c, h1, w, h2, h3⟩ := C.border e z h
      exact ⟨⟨c.1, .inl c.2⟩, h1, w, h2, congrArg (base ψ) h3⟩
    · obtain ⟨c, h1, w, h2, h3⟩ := hψ ⟨z, h⟩
      exact ⟨⟨c.1, .inl c.2⟩, h1, w, h2, (congrArg (base ψ) h3).trans (glued ⟨z, h⟩).symm⟩
  closed_attach N A h1 h2 := by
    have b : IsClosed (base ψ ⁻¹' A) := by
      refine C.closed_attach N _ (fun x hx => ?_) fun k hk e => h2 k hk (.inl e)
      obtain ⟨⟨k, e | ⟨⟨rfl⟩⟩⟩, hk, w, hw, h⟩ := h1 _ hx
      · exact ⟨⟨k, e⟩, hk, w, hw, base_inj ψ h⟩
      · exact absurd h.symm (base_ne ψ hw)
    refine closed_att ψ b ?_
    by_cases hN : n < N
    · exact h2 n hN (.inr ⟨rfl⟩)
    · have cl : IsClosed {z : D n | ‖z.1‖ = 1} := isClosed_eq (by fun_prop) continuous_const
      have : disc ψ ⁻¹' A = Subtype.val '' (ψ ⁻¹' (base ψ ⁻¹' A)) := by
        ext z
        constructor
        · intro hz
          obtain ⟨⟨k, e | ⟨⟨rfl⟩⟩⟩, hk, w, hw, h⟩ := h1 _ hz
          · rcases (D_le z).lt_or_eq with h' | h'
            · exact absurd h (base_ne ψ h')
            · refine ⟨⟨z, h'⟩, ?_, rfl⟩
              change base ψ (ψ ⟨z, h'⟩) ∈ A
              rw [← glued]; exact hz
          · exact absurd hk hN
        · rintro ⟨y, hy, rfl⟩
          change disc ψ y.1 ∈ A
          rw [glued]; exact hy
      rw [this]
      exact cl.isClosedEmbedding_subtypeVal.isClosedMap _ (b.preimage ψ.continuous)
  closed_union A h := by
    have key : ∀ {k} (e : Cel' C n k), IsClosed (Φ' ψ C e ⁻¹' A) := by
      intro k e
      have := (h (k + 1)).preimage (Φ' ψ C e).continuous
      convert this using 1
      ext z
      exact (and_iff_left (in_sk ψ C hψ e z)).symm
    exact closed_att ψ ((C.closed_iff _).2 fun k e => key (.inl e)) (key (.inr ⟨rfl⟩))

end attach

/-- `X` is homotopy equivalent to a CW complex with `N k` cells of dimension `k`. -/
def Good (X : Type) [TopologicalSpace X] (N : ℕ → ℕ) : Prop :=
  ∃ (K : Type) (_ : TopologicalSpace K) (C : CW.{0, 0} K), Nonempty (X ≃ₕ K) ∧
    ∀ k, Finite (C.Cell k) ∧ Nat.card (C.Cell k) = N k

lemma Good.equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {N : ℕ → ℕ} (e : Y ≃ₕ X) :
    Good X N → Good Y N := fun ⟨K, t, C, ⟨u⟩, h⟩ => ⟨K, t, C, ⟨e.trans u⟩, h⟩

lemma good_empty {X : Type} [TopologicalSpace X] [IsEmpty X] : Good X 0 :=
  ⟨X, _, ⟨fun _ => Empty, fun e => e.elim, fun x => isEmptyElim x, fun c => c.2.elim, fun e => e.elim,
    fun _ A _ _ => by rw [Set.eq_empty_of_isEmpty A]; exact isClosed_empty,
    fun A _ => by rw [Set.eq_empty_of_isEmpty A]; exact isClosed_empty⟩,
    ⟨.refl X⟩, fun k => ⟨(inferInstance : Finite Empty), (Nat.card_of_isEmpty : Nat.card Empty = 0)⟩⟩

/-- The two points of `S^0` as a complex. -/
def twoCW : CW.{0, 0} (Sph 1) := by
  have fin : Finite (Sph 1) := by
    refine Finite.of_injective (β := Bool) (fun x => decide (0 < x.1 0)) fun x y h => ?_
    have a : ∀ x : Sph 1, x.1 0 = 1 ∨ x.1 0 = -1 := fun x => by
      have := mem_sphere_zero_iff_norm.1 x.2
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs] at this
      exact eq_or_eq_neg_of_abs_eq this
    refine Subtype.ext (PiLp.ext fun i => ?_)
    obtain rfl := Subsingleton.elim i 0
    rcases a x with h1 | h1 <;> rcases a y with h2 | h2 <;>
      first | exact h1.trans h2.symm | (exfalso; norm_num [h1, h2] at h)
  let Cell : ℕ → Type := fun k => Sph 1 × PLift (k = 0)
  have : Finite (Σ k, Cell k) := by
    refine Finite.of_injective (β := Sph 1) (fun c => c.2.1) ?_
    rintro ⟨k, x, ⟨rfl⟩⟩ ⟨k', x', ⟨rfl⟩⟩ h
    cases (show x = x' from h); rfl
  have zero (z : D 0) : ‖z.1‖ < 1 := by rw [Subsingleton.elim z.1 0, norm_zero]; exact one_pos
  refine finiteCW _ Cell (fun e => .const _ e.1) (fun x => ⟨⟨0, x, ⟨rfl⟩⟩, ⟨0, by simp⟩, zero _, rfl⟩) ?_ ?_
  · rintro ⟨k, x, ⟨rfl⟩⟩ ⟨k', x', ⟨rfl⟩⟩ z z' _ _ h
    cases (show x = x' from h)
    rw [show z = z' from Subtype.ext (Subsingleton.elim _ _)]
  · rintro k ⟨x, ⟨rfl⟩⟩ z h
    exact absurd h (zero z).ne

lemma two_dim : ∀ c : (Σ k, twoCW.Cell k), c.1 ≤ 0 := by rintro ⟨k, x, ⟨rfl⟩⟩; exact le_rfl

/-- A map of a sphere can be moved into the skeleton of smaller dimension. -/
lemma into {K : Type} [TopologicalSpace K] (C : CW.{0, 0} K) {n : ℕ} (φ : C(S n, K)) :
    ∃ ψ : C(S n, K), φ.Homotopic ψ ∧ ∀ z, ψ z ∈ C.sk n := by
  rcases n with - | m
  · refine ⟨φ, .refl _, fun z => ?_⟩
    have := z.2; rw [Subsingleton.elim z.1.1 0, norm_zero] at this; norm_num at this
  · let a : C(Sph (m + 1), S (m + 1)) :=
      ⟨fun x => ⟨⟨x.1, Metric.sphere_subset_closedBall x.2⟩, mem_sphere_zero_iff_norm.1 x.2⟩, by fun_prop⟩
    let b : C(S (m + 1), Sph (m + 1)) := ⟨fun z => ⟨z.1.1, mem_sphere_zero_iff_norm.2 z.2⟩, by fun_prop⟩
    have B : ∃ B : CW.{0, 0} (Sph (m + 1)), ∀ c : (Σ k, B.Cell k), c.1 ≤ m := by
      rcases m with - | m
      · exact ⟨twoCW, two_dim⟩
      · refine ⟨sphereCW m.succ_pos (shrink_exists _ m.succ_pos).some, ?_⟩
        rintro ⟨k, ⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩⟩
        exacts [Nat.zero_le _, le_rfl]
    obtain ⟨B, hB⟩ := B
    obtain ⟨g, g1, g2⟩ := Cells.Extension.certificate.{0, 0}.2.2.1 _ _ C B (CW.Sub.empty B) m hB (φ.comp a)
      fun q h => h.elim
    refine ⟨g.comp b, ?_, fun z => g2 _⟩
    have : φ = (φ.comp a).comp b := by ext z; rfl
    rw [this]
    exact ContinuousMap.Homotopic.comp ⟨g1.some.toHomotopy⟩ (.refl b)

/-- One more cell. -/
theorem Good.attach {X : Type} [TopologicalSpace X] {N : ℕ → ℕ} (hX : Good X N) {n : ℕ} (φ : C(S n, X)) :
    Good (Att φ) fun k => N k + if k = n then 1 else 0 := by
  obtain ⟨K, t, C, ⟨u⟩, h⟩ := hX
  obtain ⟨ψ, h1, h2⟩ := into C (u.toFun.comp φ)
  obtain ⟨e, -⟩ := equivalence_extends u φ
  obtain ⟨e', -⟩ := homotopic_attaching h1
  refine ⟨Att ψ, _, cw ψ C h2, ⟨e.trans e'⟩, fun k => ?_⟩
  have := (h k).1
  refine ⟨inferInstanceAs (Finite (C.Cell k ⊕ PLift (k = n))), ?_⟩
  change Nat.card (C.Cell k ⊕ PLift (k = n)) = _
  rw [Nat.card_sum, (h k).2]
  by_cases hk : k = n
  · have : Unique (PLift (k = n)) := ⟨⟨⟨hk⟩⟩, fun _ => rfl⟩
    simp [hk]
  · have : IsEmpty (PLift (k = n)) := ⟨fun a => hk a.down⟩
    simp [hk]

end Arche.Lessons.ManifoldForms.AddCell
