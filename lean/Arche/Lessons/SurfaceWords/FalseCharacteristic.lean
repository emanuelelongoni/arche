import Arche.Lessons.SurfaceWords.Recognise
import Arche.Lessons.SurfaceWords.MovesTheorem

/-! top.surfaces.false-characteristic.witness: the torus `aba⁻¹b⁻¹` and the Klein bottle `abab⁻¹` have the
characteristic 0 and are not homeomorphic. -/

open Set Topology unitInterval MulOpposite
open Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
open Arche.Lessons.SurfaceWords.WordGroup Arche.Lessons.SurfaceWords.Classification
open Arche.Lessons.SurfaceWords.Homology Arche.Lessons.SurfaceWords.CornerCount
open Arche.Lessons.SurfaceWords.NormalForm Arche.Lessons.SurfaceWords.SurfaceList
open Arche.Lessons.SurfaceWords.Recognise
open scoped Arche.Lessons.SurfaceWords.MovesTheorem
namespace Arche.Lessons.SurfaceWords.FalseCharacteristic

/-- `aba⁻¹b⁻¹`. -/
def torus : Word ℕ := [(0, true), (1, true), (0, false), (1, false)]
/-- `abab⁻¹`. -/
def klein : Word ℕ := [(0, true), (1, true), (0, true), (1, false)]

lemma word_torus : IsWord torus := by unfold IsWord torus; decide
lemma word_klein : IsWord klein := by unfold IsWord klein; decide
lemma both_torus : Both torus := by unfold Both torus; decide
lemma not_both_klein : ¬ Both klein := by unfold Both klein; decide

lemma V_torus : V torus = 1 := by
  have a := (turn (W := torus) (i := 0) (j := 2) rfl rfl).2 (by decide)
  have b := (turn (W := torus) (i := 1) (j := 3) rfl rfl).2 (by decide)
  have l : cor torus 4 = cor torus 0 := cor_len
  simp only [Nat.reduceAdd, zero_add] at a b
  refine V_one word_torus.1 fun i hi => ?_
  have h1 := b.1.trans l
  have hi : i < 4 := hi
  interval_cases i
  exacts [rfl, h1, a.2.symm.trans h1, a.1.symm]

lemma V_klein : V klein = 1 := by
  have a := (turn (W := klein) (i := 0) (j := 2) rfl rfl).1 rfl
  have b := (turn (W := klein) (i := 1) (j := 3) rfl rfl).2 (by decide)
  have l : cor klein 4 = cor klein 0 := cor_len
  simp only [Nat.reduceAdd, zero_add] at a b
  refine V_one word_klein.1 fun i hi => ?_
  have h1 := b.1.trans l
  have hi : i < 4 := hi
  interval_cases i
  exacts [rfl, h1, a.1.symm, a.2.symm.trans h1]

lemma chi_torus : chi torus = 0 := by rw [chi_eq word_torus V_torus (n := 2) rfl]; norm_num
lemma chi_klein : chi klein = 0 := by rw [chi_eq word_klein V_klein (n := 2) rfl]; norm_num

/-- The group of the torus is `ℤ²`: the relation says that the two generators commute. -/
lemma group_torus (x : Surface torus) :
    Nonempty (FundamentalGroup (Surface torus) x ≃* Multiplicative (Fin 2 → ℤ)) := by
  have one : (poly torus).OneCorner := by
    refine (oneCorner_poly torus).mpr ⟨cor torus 0, fun i hi => ?_⟩
    obtain ⟨p, hp⟩ := ncard_eq_one.mp V_torus
    have h (i) (hi : i < torus.length) : cor torus i = p := by
      have : cor torus i ∈ corners torus := ⟨⟨i, hi⟩, rfl⟩
      rwa [hp] at this
    exact (h i hi).trans (h 0 (by decide)).symm
  obtain ⟨-, -, e, -⟩ := presentation word_torus.1 one
  let P := PresentedGroup {word torus}
  let i0 : Fin torus.length := ⟨0, by decide⟩
  let i1 : Fin torus.length := ⟨1, by decide⟩
  let a : P := PresentedGroup.of (letter torus i0)
  let b : P := PresentedGroup.of (letter torus i1)
  have ab : a * b = b * a := by
    have h : (QuotientGroup.mk (word torus) : P) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure rfl)
    have : a * b * a⁻¹ * b⁻¹ = 1 := h
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact this
  have gen (l : Letters torus) : (PresentedGroup.of l : P) = a ∨ (PresentedGroup.of l : P) = b := by
    obtain ⟨l, i, h⟩ := l
    have : i.1 < 4 := i.2
    obtain ⟨i, hi⟩ := i
    subst h
    interval_cases i
    exacts [Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl]
  have comm (x y : P) : x * y = y * x := by
    have top (x : P) : x ∈ Subgroup.closure (range (PresentedGroup.of (rels := {word torus}))) := by
      rw [PresentedGroup.closure_range_of]; trivial
    refine Subgroup.closure_induction₂ (p := fun x y _ _ => Commute x y) ?_ (fun _ _ => Commute.one_left _)
      (fun _ _ => Commute.one_right _) (fun _ _ _ _ _ _ h k => h.mul_left k)
      (fun _ _ _ _ _ _ h k => h.mul_right k) (fun _ _ _ _ h => h.inv_left) (fun _ _ _ _ h => h.inv_right)
      (top x) (top y)
    rintro _ _ ⟨l, rfl⟩ ⟨m, rfl⟩
    rcases gen l with h | h <;> rcases gen m with k | k <;> rw [h, k]
    exacts [Commute.refl a, ab, ab.symm, Commute.refl b]
  let t := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (corner' torus 0)
  have comm' (y z : FundamentalGroup (Surface torus) x) : y * z = z * y := by
    apply t.injective
    apply op_injective
    apply e.injective
    rw [map_mul, map_mul, op_mul, op_mul, map_mul, map_mul]
    exact comm _ _
  let _ : CommGroup (FundamentalGroup (Surface torus) x) := { mul_comm := comm' }
  obtain ⟨m, hm, ⟨f⟩⟩ := (homology word_torus x).1 both_torus
  rw [chi_torus] at hm
  obtain rfl : m = 2 := by omega
  exact ⟨Group.Abelianization.equivOfComm.trans f⟩

/-- The characteristic and the exponents determine the surface. -/
lemma same {α β : Type*} [DecidableEq α] [DecidableEq β] {V : Word α} {W : Word β} (hV : IsWord V)
    (hW : IsWord W) (e : chi V = chi W) (h : Both V ↔ Both W) : V ∼ W := by
  by_cases b : Both V
  · obtain ⟨g, ⟨k⟩, x⟩ := (determined hV).1 b
    obtain ⟨g', ⟨k'⟩, x'⟩ := (determined hW).1 (h.mp b)
    obtain rfl : g = g' := by omega
    exact ⟨k.trans k'.symm⟩
  · obtain ⟨g, -, ⟨k⟩, x⟩ := (determined hV).2 b
    obtain ⟨g', -, ⟨k'⟩, x'⟩ := (determined hW).2 fun c => b (h.mpr c)
    obtain rfl : g = g' := by omega
    exact ⟨k.trans k'.symm⟩

/-- If the characteristic is odd, the surface is not orientable. -/
lemma odd {α : Type*} [DecidableEq α] {V : Word α} (hV : IsWord V) (o : Odd (chi V)) : ¬ Both V := by
  intro b
  obtain ⟨g, -, x⟩ := (determined hV).1 b
  obtain ⟨n, hn⟩ := o
  omega

/-- top.surfaces.false-characteristic.witness. The statement is false. The words `aba⁻¹b⁻¹` and `abab⁻¹` have
one class of corners and the characteristic 0. The group of the first surface is `ℤ²`, and the commutator
quotient of the group of the second one is `ℤ ⊕ ℤ/2`, so they are not homeomorphic. The first is `S₁` and the
second is `N₂`. What is true: the characteristic and the exponents together determine the surface, and if the
characteristic is odd, the surface is not orientable and the characteristic is enough. -/
theorem witness :
    ¬ (∀ V W : Word ℕ, IsWord V → IsWord W → chi V = chi W → V ∼ W) ∧
    (V torus = 1 ∧ V klein = 1 ∧ chi torus = 0 ∧ chi klein = 0 ∧ torus = handles 1 ∧
      (∀ x, Nonempty (FundamentalGroup (Surface torus) x ≃* Multiplicative (Fin 2 → ℤ))) ∧
      (∀ x, Nonempty (Group.Abelianization (FundamentalGroup (Surface klein) x) ≃*
        Multiplicative ((Fin 1 → ℤ) × ZMod 2))) ∧
      ¬ torus ∼ klein ∧
      klein ∼ ([(2, true), (2, true), (1, false), (1, false)] : Word ℕ) ∧ klein ∼ crosscaps 2) ∧
    (∀ (α β : Type*) [DecidableEq α] [DecidableEq β] (V : Word α) (W : Word β), IsWord V → IsWord W →
      chi V = chi W → ((Both V ↔ Both W) → V ∼ W) ∧ (Odd (chi V) → ¬ Both V ∧ V ∼ W)) := by
  have ne : ¬ torus ∼ klein := fun ⟨h⟩ =>
    not_both_klein ((invariant word_torus word_klein h).2.mp both_torus)
  have two : ([(2, true), (2, true), (1, false), (1, false)] : Word ℕ) ∼ crosscaps 2 := by
    -- the second letter with the other direction is a letter too
    refine MovesTheorem.homeo ((Calculus.Sim.rename (fun a => if a = 2 then 0 else 1) (fun a => decide (a = 1)) _ ?_).trans
      (Calculus.Sim.of_eq ?_))
    · simp [names]
    · decide
  have b : klein ∼ ([(2, true), (2, true), (1, false), (1, false)] : Word ℕ) :=
    MovesTheorem.moves.2.1 (0, true) (2, true) [(1, true)] [(1, false)] word_klein (by unfold IsWord; decide)
  refine ⟨fun h => ne (h _ _ word_torus word_klein (chi_torus.trans chi_klein.symm)),
    ⟨V_torus, V_klein, chi_torus, chi_klein, rfl, group_torus, fun x => ?_, ne, b, b.trans two⟩,
    fun α β _ _ V W hV hW e => ⟨same hV hW e, fun o => ⟨odd hV o, same hV hW e ?_⟩⟩⟩
  · obtain ⟨m, hm, f⟩ := (homology word_klein x).2 not_both_klein
    rw [chi_klein] at hm
    obtain rfl : m = 1 := by omega
    exact f
  · exact iff_of_false (odd hV o) (odd hW (e ▸ o))

end Arche.Lessons.SurfaceWords.FalseCharacteristic
