import Arche.Lessons.GeoPlane.Polygon
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Counting the images of the corners of a triangle by their stabilisers. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Reflect
open Set Real

/-- Two families that identify the same members have the same number of values. -/
lemma ncard_same {α β γ : Type*} {s : Set α} {f : α → β} {h : α → γ}
    (e : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ h a = h b) : (f '' s).ncard = (h '' s).ncard := by
  classical
  have mem : ∀ x : f '' s, ∃ a ∈ s, f a = x := fun x => x.2
  choose k ks hk using mem
  have im : h '' s = (fun x : f '' s => h (k x)) '' univ := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨f a, a, ha, rfl⟩, trivial, (e _ (ks _) a ha).mp (hk _)⟩
    · rintro ⟨x, -, rfl⟩; exact ⟨_, ks x, rfl⟩
  have inj : Function.Injective fun x : f '' s => h (k x) := fun x y hxy =>
    Subtype.ext (by rw [← hk x, ← hk y]; exact (e _ (ks x) _ (ks y)).mpr hxy)
  rw [im, ncard_image_of_injective _ inj, ncard_univ, Nat.card_coe_set_eq]

universe u
variable {X : Type u} [MetricSpace X] {M : CoxeterMatrix (Fin 3)} (D : Data X M)

/-- The images of a point `Q` of the side `i` under the group of a corner on this side. -/
theorem Data.ring {i j : Fin 3} (h : i ≠ j) {Q : X} (Qi : D.φ i Q = 0) (Qj : 0 < D.φ j Q) :
    (fun u : X ≃ᵢ X => u Q) '' (D.at i j : Set (X ≃ᵢ X)) = range (fun k : Fin (M i j) => D.word i j (k, false) Q) ∧
    Function.Injective (fun k : Fin (M i j) => D.word i j (k, false) Q) ∧
    ((fun u : X ≃ᵢ X => u Q) '' (D.at i j : Set (X ≃ᵢ X))).ncard = M i j := by
  have fQ : D.s i Q = Q := D.fix _ _ Qi
  have e : (fun u : X ≃ᵢ X => u Q) '' (D.at i j : Set (X ≃ᵢ X)) =
      range (fun k : Fin (M i j) => D.word i j (k, false) Q) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨k, hk, w | w⟩ := (D.pair h).words hu
      · exact ⟨⟨k, hk⟩, by change _ = u Q; rw [w]; rfl⟩
      · refine ⟨⟨k, hk⟩, ?_⟩
        change ((D.s j * D.s i)^k) Q = u Q
        rw [w]
        change _ = ((D.s j * D.s i)^k) (D.s i Q)
        rw [fQ]
    · rintro ⟨k, rfl⟩; exact ⟨_, D.word_mem i j (k, false), rfl⟩
  have inj : Function.Injective (fun k : Fin (M i j) => D.word i j (k, false) Q) := by
    intro k k' eq
    have fx : ((D.word i j (k', false))⁻¹ * D.word i j (k, false)) Q = Q := by
      change (D.word i j (k', false)).symm (D.word i j (k, false) Q) = Q
      rw [show D.word i j (k, false) Q = D.word i j (k', false) Q from eq]
      exact (D.word i j (k', false)).symm_apply_apply _
    have m := (D.pair h).meet (mul_mem (inv_mem (D.word_mem i j (k', false))) (D.word_mem i j (k, false))) (x := Q)
      Qi.ge Qj.le (by change 0 ≤ D.φ i (((D.word i j (k', false))⁻¹ * D.word i j (k, false)) Q); rw [fx]; exact Qi.ge)
      (by change 0 ≤ D.φ j (((D.word i j (k', false))⁻¹ * D.word i j (k, false)) Q); rw [fx]; exact Qj.le)
    rcases m with m | m | m | m
    · exact absurd m.2 Qj.ne'
    · exact (congrArg Prod.fst (D.word_inj h (inv_mul_eq_one.mp m))).symm
    · have := D.word_inj h (a₁ := (k, false)) (a₂ := (k', true)) (inv_mul_eq_iff_eq_mul.mp m.1)
      exact absurd (congrArg Prod.snd this) (by simp)
    · exact absurd m.2 Qj.ne'
  exact ⟨e, inj, by rw [e, ← Nat.card_coe_set_eq, Nat.card_range_of_injective inj, Nat.card_eq_fintype_card,
    Fintype.card_fin]⟩

/-- The orbit of a corner. -/
def Data.orbit (P : X) : Set X := {x | ∃ g ∈ D.group, x = g P}

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- The number of the images of a corner: the order of the group divided by `2m`. -/
theorem Data.orbit_card {i j l : Fin 3} (h : i ≠ j) (cs : ∀ k, k = i ∨ k = j ∨ k = l) {P : X} (hi : D.φ i P = 0)
    (hj : D.φ j P = 0) (hl : 0 < D.φ l P) : (D.orbit P).ncard * (2 * M i j) = Nat.card D.group := by
  let act : MulAction D.group X := MulAction.compHom X (toPerm.comp D.group.subtype)
  have o : D.orbit P = MulAction.orbit D.group P := by
    ext x
    exact ⟨fun ⟨g, hg, e⟩ => ⟨⟨g, hg⟩, e.symm⟩, fun ⟨g, e⟩ => ⟨g.1, g.2, e.symm⟩⟩
  have st : Nat.card (MulAction.stabilizer D.group P) = 2 * M i j := by
    rw [← D.at_card h]
    refine Nat.card_congr ⟨fun g => ⟨g.1.1, (D.at_stab cs hi hj hl _).mpr ⟨g.1.2, g.2⟩⟩,
      fun g => ⟨⟨g.1, ((D.at_stab cs hi hj hl _).mp g.2).1⟩, ((D.at_stab cs hi hj hl _).mp g.2).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [o, ← Nat.card_coe_set_eq, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer D.group P), ← st]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

/-- Corners with different numbers never lie at the same point. -/
theorem Data.orbit_eq {P Q : X} (hP : P ∈ D.tri) (hQ : Q ∈ D.tri) {g g' : X ≃ᵢ X} (hg : g ∈ D.group)
    (hg' : g' ∈ D.group) (e : g P = g' Q) : P = Q :=
  ((poincare D).2.1 g hg g' hg' P hP Q hQ e).1

end Arche.Lessons.GeoPlane.Reflect
