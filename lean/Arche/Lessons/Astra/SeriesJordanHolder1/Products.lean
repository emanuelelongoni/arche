import Arche.Lessons.Astra.SeriesJordanHolder1.Length

namespace Arche.Lessons.Astra.SeriesJordanHolder1.Products

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.JordanHolder
open Arche.Lessons.GroupSeries.UnrefinableSeries

universe u
variable {G H : Type u} [Group G] [Group H]

def Has (G : Type u) [Group G] : Prop := ∃ A : Series G, A.IsComposition

def Formula (G H : Type u) [Group G] [Group H] : Prop :=
  (Has (G × H) ↔ Has G ∧ Has H) ∧
  ∀ (P : Series (G × H)) (A : Series G) (B : Series H),
    P.IsComposition → A.IsComposition → B.IsComposition →
    P.length = A.length + B.length ∧ ∀ (X : Type u) [Group X],
      multiplicity P X = multiplicity A X + multiplicity B X

private def first (G H : Type u) [Group G] [Group H] : G ≃* (MonoidHom.snd G H).ker where
  toFun g := ⟨(g, 1), rfl⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl (show x.val.2 = 1 from x.property).symm)
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (one_mul _).symm)

private def second (G H : Type u) [Group G] [Group H] : H ≃* (MonoidHom.fst G H).ker where
  toFun h := ⟨(1, h), rfl⟩
  invFun x := x.val.2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext (show x.val.1 = 1 from x.property).symm rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (one_mul _).symm rfl)

private def outFirst (G H : Type u) [Group G] [Group H] :
    ((G × H) ⧸ (MonoidHom.fst G H).ker) ≃* G :=
  QuotientGroup.quotientKerEquivOfRightInverse (MonoidHom.fst G H) (fun g => (g, 1))
    (fun _ => rfl)

private def outSecond (G H : Type u) [Group G] [Group H] :
    ((G × H) ⧸ (MonoidHom.snd G H).ker) ≃* H :=
  QuotientGroup.quotientKerEquivOfRightInverse (MonoidHom.snd G H) (fun h => (1, h))
    (fun _ => rfl)

private theorem carry {A : Series G} (ha : A.IsComposition) (e : G ≃* H) :
    (transport A e).IsComposition :=
  transport_factorsHave isSimpleGroup_invariant ha e

private theorem stack {A : Series G} {B : Series H} (ha : A.IsComposition)
    (hb : B.IsComposition) :
    (splice (transport A (outFirst G H).symm) (transport B (second G H))).IsComposition ∧
    (∀ i ≤ A.length, tm (splice (transport A (outFirst G H).symm)
      (transport B (second G H))) i = (tm A i).prod ⊤) ∧
    ∀ j, tm (splice (transport A (outFirst G H).symm)
      (transport B (second G H))) (A.length + j) = (⊥ : Subgroup G).prod (tm B j) := by
  refine ⟨splice_factorsHave isSimpleGroup_invariant (carry ha _) (carry hb _), ?_, ?_⟩
  · intro i hi
    rw [tm_splice_left _ _ hi, tm_transport]
    ext x
    change (∃ g ∈ tm A i, (outFirst G H).symm g = QuotientGroup.mk x) ↔ x.1 ∈ tm A i ∧ True
    simp only [MulEquiv.symm_apply_eq, and_true, exists_eq_right]
    rfl
  · intro j
    refine (tm_splice_right (transport A (outFirst G H).symm) (transport B (second G H)) j).trans ?_
    rw [tm_transport, Subgroup.map_map]
    ext x
    change (∃ h ∈ tm B j, (1, h) = x) ↔ x.1 = 1 ∧ x.2 ∈ tm B j
    exact ⟨fun ⟨_, h, e⟩ => e ▸ ⟨rfl, h⟩, fun ⟨e, h⟩ => ⟨_, h, Prod.ext e.symm rfl⟩⟩

private theorem compareSeries {A : Series G} {B : Series H} (ha : A.IsComposition)
    (hb : B.IsComposition) (e : G ≃* H) : A.length = B.length ∧
      ∀ (X : Type u) [Group X], multiplicity A X = multiplicity B X := by
  have h := by_refinements _ B (carry ha e) hb
  exact ⟨h.length_eq, fun X _ =>
    (multiplicity_of_equivalent (transport_equivalent (isSubnormal_of_factorsHave ha) e) X).trans
    (h.multiplicity_eq X)⟩


private theorem recover : Has (G × H) → Has G ∧ Has H := by
  rintro ⟨P, hp⟩
  obtain ⟨A, B, ha, hb, _⟩ := Length.normal P hp (MonoidHom.snd G H).ker
  exact ⟨⟨_, carry ha (first G H).symm⟩, ⟨_, carry hb (outSecond G H)⟩⟩

/-- Cut at G × 1, with quotient H. In the reverse direction lift the H-series above G. -/
theorem throughFirst (G H : Type u) [Group G] [Group H] : Formula G H := by
  refine ⟨⟨recover, ?_⟩, ?_⟩
  · rintro ⟨⟨A, ha⟩, ⟨B, hb⟩⟩
    exact ⟨_, splice_factorsHave isSimpleGroup_invariant (carry hb (outSecond G H).symm)
      (carry ha (first G H))⟩
  · intro P A B hp ha hb
    obtain ⟨C, D, hc, hd, hl, hm⟩ := Length.normal P hp (MonoidHom.snd G H).ker
    obtain ⟨la, ma⟩ := compareSeries hc ha (first G H).symm
    obtain ⟨lb, mb⟩ := compareSeries hd hb (outSecond G H)
    exact ⟨hl.trans (congrArg₂ Nat.add la lb), fun X _ =>
      (hm X).trans (congrArg₂ Nat.add (ma X) (mb X))⟩

/-- Stack the G-series times H above 1 times the H-series. -/
theorem byStacking (G H : Type u) [Group G] [Group H] : Formula G H ∧
    ∀ (A : Series G) (B : Series H), A.IsComposition → B.IsComposition →
      ∃ P : Series (G × H), P.IsComposition ∧ P.length = A.length + B.length ∧
        (∀ i ≤ A.length, tm P i = (tm A i).prod ⊤) ∧
        ∀ j, tm P (A.length + j) = (⊥ : Subgroup G).prod (tm B j) := by
  refine ⟨⟨⟨recover, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨⟨A, ha⟩, ⟨B, hb⟩⟩
    exact ⟨_, (stack ha hb).1⟩
  · intro P A B hp ha hb
    have h := by_refinements P _ hp (stack ha hb).1
    refine ⟨h.length_eq, fun X _ => ?_⟩
    rw [h.multiplicity_eq X, Length.spliceCount (carry ha (outFirst G H).symm) (carry hb (second G H)) X]
    exact congrArg₂ Nat.add
      (multiplicity_of_equivalent (transport_equivalent (isSubnormal_of_factorsHave ha)
        (outFirst G H).symm) X).symm
      (multiplicity_of_equivalent (transport_equivalent (isSubnormal_of_factorsHave hb)
        (second G H)) X).symm
  · intro A B ha hb
    exact ⟨_, (stack ha hb).1, rfl, (stack ha hb).2⟩

end Arche.Lessons.Astra.SeriesJordanHolder1.Products
