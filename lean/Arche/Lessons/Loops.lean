import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
M078. The group van Kampen theorem from Bradley–Bryson–Terilla §6.7,
Proposition 6.2 is an explicit input. We use the path-connected pieces
case throughout. Put the *maps* into winding coordinates, not only the
groups. The disconnected example bypasses this theorem altogether.
-/

noncomputable section
namespace Arche.Loops
open Set unitInterval
universe u

abbrev Track := AddCircle (4 : ℝ)
abbrev Z := Multiplicative ℤ
local instance period : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def inc {S T : Set X} (h : S ⊆ T) (x : S) :=
  FundamentalGroup.map (⟨Set.inclusion h, continuous_inclusion h⟩ : C(S, T)) x

def into (S : Set X) (x : S) :=
  FundamentalGroup.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, X)) x

def Extends {A B P H : Type*} [Group A] [Group B] [Group P] [Group H]
    (l : A →* P) (r : B →* P) (f : A →* H) (g : B →* H) :=
  ∃! h : P →* H, h.comp l = f ∧ h.comp r = g

def PointedVanKampen : Prop :=
  ∀ (T : Type) [TopologicalSpace T] (U V : Set T) (b : ↥(U ∩ V)),
    IsOpen U → IsOpen V → U ∪ V = univ →
    PathConnectedSpace U → PathConnectedSpace V → PathConnectedSpace ↥(U ∩ V) →
    ∀ (H : Type u) [Group H]
      (f : FundamentalGroup U ⟨b.val, b.property.1⟩ →* H)
      (g : FundamentalGroup V ⟨b.val, b.property.2⟩ →* H),
      f.comp (inc inter_subset_left b) = g.comp (inc inter_subset_right b) →
      Extends (into U ⟨b.val, b.property.1⟩) (into V ⟨b.val, b.property.2⟩) f g

-- Both ways of viewing an overlap loop in the whole space literally coincide.
theorem square (U V : Set X) (b : ↥(U ∩ V)) :
    (into U ⟨b.val, b.property.1⟩).comp (inc inter_subset_left b) =
    (into V ⟨b.val, b.property.2⟩).comp (inc inter_subset_right b) := by
  ext ⟨⟨p⟩⟩
  rfl

structure Slide (b : X) (r : X → X) where
  run : C(I × X, X)
  start : ∀ x, run (0, x) = r x
  finish : ∀ x, run (1, x) = x
  fixed : ∀ t, run (t, b) = b

variable {b : X} {r : X → X}

theorem Slide.join (s : Slide b r) (x : X) : Joined (r x) x :=
  ⟨⟨⟨fun t => s.run (t, x), by fun_prop⟩, s.start x, s.finish x⟩⟩

theorem Slide.connected (s : Slide b (fun _ => b)) : PathConnectedSpace X :=
  ⟨⟨b⟩, fun x y => (s.join x).symm.trans (s.join y)⟩

-- Run the slide pointwise on a representative, fixing both ends.
def Slide.onLoop (s : Slide b r) (p q : Path b b)
    (h : ∀ t, q t = r (p t)) : q.Homotopy p where
  toFun z := s.run (z.1, p z.2)
  continuous_toFun := by fun_prop
  map_zero_left t := (s.start _).trans (h t).symm
  map_one_left t := s.finish _
  prop' t x hx := by
    change s.run (t, p x) = q x
    rw [h, ← s.start]
    rcases hx with rfl | hx
    · rw [p.source, s.fixed, s.fixed]
    · rw [Set.mem_singleton_iff] at hx
      rw [hx, p.target, s.fixed, s.fixed]

theorem Slide.trivial (s : Slide b (fun _ => b)) (g : FundamentalGroup X b) : g = 1 := by
  obtain ⟨⟨p⟩⟩ := g
  apply CategoryTheory.End.ext
  exact (Path.Homotopic.Quotient.eq.mpr ⟨s.onLoop p (Path.refl b) (fun _ => rfl)⟩).symm

structure RingModel (b : X) where
  proj : C(X, Track)
  axis : C(Track, X)
  base : proj b = 0
  back : axis 0 = b
  round : ∀ t, proj (axis t) = t
  slide : Slide b (fun x => axis (proj x))

theorem RingModel.connected (m : RingModel b) : PathConnectedSpace X :=
  ⟨⟨b⟩, fun x y => (m.slide.join x).symm.trans <|
    ((PathConnectedSpace.joined (m.proj x) (m.proj y)).map m.axis.continuous).trans
      (m.slide.join y)⟩

-- The two induced maps really are inverse: first slide, then use the strict retraction.
def RingModel.equiv (m : RingModel b) : FundamentalGroup X b ≃* FundamentalGroup Track 0 where
  toFun := FundamentalGroup.mapOfEq m.proj m.base
  invFun := FundamentalGroup.mapOfEq m.axis m.back
  map_mul' := map_mul _
  left_inv := by
    rintro ⟨⟨p⟩⟩
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.eq.mpr ⟨m.slide.onLoop p
      ((((p.map m.proj.continuous).cast m.base.symm m.base.symm).map m.axis.continuous).cast
        m.back.symm m.back.symm) (fun _ => rfl)⟩
  right_inv := by
    rintro ⟨⟨p⟩⟩
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk ((((p.map m.axis.continuous).cast m.back.symm m.back.symm).map
      m.proj.continuous).cast m.base.symm m.base.symm) = Path.Homotopic.Quotient.mk p
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => m.round (p t)))

def RingModel.turns (m : RingModel b) : FundamentalGroup X b ≃* Z :=
  m.equiv.trans (AddCircle.windingNumberIso 0)

def chart (a : ℝ) := AddCircle.openPartialHomeomorphCoe (4 : ℝ) a
def pos (a : ℝ) : Track := a

theorem avoids {a r : ℝ} (h : r ∈ Ioo a (a + 4)) : pos r ≠ pos a :=
  (chart a).map_source h

theorem coord {a r : ℝ} (h : r ∈ Ioo a (a + 4)) : (chart a).symm (pos r) = r :=
  (chart a).left_inv h

theorem across : pos (-2) = pos 2 := by
  have h : (-2 : ℝ) + 4 = 2 := by norm_num
  exact (AddCircle.coe_add_period (4 : ℝ) (-2)).symm.trans (congrArg pos h)

theorem zeroGood : (0 : Track) ≠ pos (-2) := avoids (r := 0) (by norm_num)

-- Use the open interval coordinate to scale a cut circle towards zero.
def shrink (t : I) (x : Track) := pos (t.val * (chart (-2)).symm x)

theorem shrink_good (t : I) {x : Track} (hx : x ≠ pos (-2)) :
    shrink t x ≠ pos (-2) := by
  have hr : (chart (-2)).symm x ∈ Ioo (-2 : ℝ) (-2 + 4) := (chart (-2)).map_target hx
  apply avoids
  constructor <;> nlinarith [hr.1, hr.2, t.property.1, t.property.2]

theorem shrink_cont {f : X → Track} {t : X → I} (ht : Continuous t) (hf : Continuous f)
    (h : ∀ z, f z ≠ pos (-2)) : Continuous fun z => shrink (t z) (f z) :=
  (AddCircle.continuous_mk' (4 : ℝ)).comp (ht.subtypeVal.mul
    ((chart (-2)).continuousOn_invFun.comp_continuous hf h))

@[simp] theorem shrink_start (x : Track) : shrink 0 x = 0 := by
  simp [shrink, pos]

@[simp] theorem shrink_zero (t : I) : shrink t 0 = 0 := by
  have h : (chart (-2)).symm 0 = 0 := coord (r := 0) (by norm_num)
  simp [shrink, h, pos]

theorem shrink_end {x : Track} (hx : x ≠ pos (-2)) : shrink 1 x = x := by
  change pos ((1 : I).val * _) = x
  change pos (1 * _) = x
  rw [one_mul]
  exact (chart (-2)).right_inv hx


/-! The two axes, with one antipode removed on each side. -/
abbrev W := {p : Track × Track // p.1 = 0 ∨ p.2 = 0}
def station : W := ⟨(0, 0), Or.inl rfl⟩
def wU : Set W := {p | p.val.2 ≠ pos (-2)}
def wV : Set W := {p | p.val.1 ≠ pos (-2)}
abbrev wD := wU ∩ wV
def uw : wU := ⟨station, zeroGood⟩
def vw : wV := ⟨station, zeroGood⟩
def dw : wD := ⟨station, zeroGood, zeroGood⟩

theorem wedgeOpen : IsOpen wU ∧ IsOpen wV ∧ wU ∪ wV = univ := by
  refine ⟨isOpen_ne_fun (by fun_prop) continuous_const,
    isOpen_ne_fun (by fun_prop) continuous_const, eq_univ_of_forall fun p => ?_⟩
  rcases p.property with h | h
  · exact Or.inr (show p.val.1 ≠ pos (-2) by rw [h]; exact zeroGood)
  · exact Or.inl (show p.val.2 ≠ pos (-2) by rw [h]; exact zeroGood)

def leftModel : RingModel uw where
  proj := ⟨fun p => p.val.val.1, by fun_prop⟩
  axis := ⟨fun x => ⟨⟨(x, 0), Or.inr rfl⟩, zeroGood⟩, by fun_prop⟩
  base := rfl
  back := rfl
  round _ := rfl
  slide := {
    run := ⟨fun z => ⟨⟨(z.2.val.val.1, shrink z.1 z.2.val.val.2),
      z.2.val.property.imp_right (fun h => by rw [h, shrink_zero])⟩,
      shrink_good _ z.2.property⟩,
      ((continuous_snd.subtypeVal.subtypeVal.fst.prodMk
        (shrink_cont continuous_fst continuous_snd.subtypeVal.subtypeVal.snd
          (fun z => z.2.property))).subtype_mk _).subtype_mk _⟩
    start p := Subtype.ext (Subtype.ext (Prod.ext rfl (shrink_start _)))
    finish p := Subtype.ext (Subtype.ext (Prod.ext rfl (shrink_end p.property)))
    fixed t := Subtype.ext (Subtype.ext (Prod.ext rfl (shrink_zero t))) }

def rightModel : RingModel vw where
  proj := ⟨fun p => p.val.val.2, by fun_prop⟩
  axis := ⟨fun y => ⟨⟨(0, y), Or.inl rfl⟩, zeroGood⟩, by fun_prop⟩
  base := rfl
  back := rfl
  round _ := rfl
  slide := {
    run := ⟨fun z => ⟨⟨(shrink z.1 z.2.val.val.1, z.2.val.val.2),
      z.2.val.property.imp_left (fun h => by rw [h, shrink_zero])⟩,
      shrink_good _ z.2.property⟩,
      (((shrink_cont continuous_fst continuous_snd.subtypeVal.subtypeVal.fst
          (fun z => z.2.property)).prodMk
        continuous_snd.subtypeVal.subtypeVal.snd).subtype_mk _).subtype_mk _⟩
    start p := Subtype.ext (Subtype.ext (Prod.ext (shrink_start _) rfl))
    finish p := Subtype.ext (Subtype.ext (Prod.ext (shrink_end p.property) rfl))
    fixed t := Subtype.ext (Subtype.ext (Prod.ext (shrink_zero t) rfl)) }

def tails : Slide dw (fun _ => dw) where
  run := ⟨fun z => ⟨⟨(shrink z.1 z.2.val.val.1, shrink z.1 z.2.val.val.2),
    z.2.val.property.imp (fun h => by rw [h, shrink_zero]) (fun h => by rw [h, shrink_zero])⟩,
    shrink_good _ z.2.property.1, shrink_good _ z.2.property.2⟩,
    (((shrink_cont continuous_fst continuous_snd.subtypeVal.subtypeVal.fst
       (fun z => z.2.property.2)).prodMk
       (shrink_cont continuous_fst continuous_snd.subtypeVal.subtypeVal.snd
       (fun z => z.2.property.1))).subtype_mk _).subtype_mk _⟩
  start _ := Subtype.ext (Subtype.ext (Prod.ext (shrink_start _) (shrink_start _)))
  finish p := Subtype.ext (Subtype.ext
    (Prod.ext (shrink_end p.property.2) (shrink_end p.property.1)))
  fixed t := Subtype.ext (Subtype.ext (Prod.ext (shrink_zero t) (shrink_zero t)))

theorem wedgeMaps (d : FundamentalGroup wD dw) :
    d = 1 ∧ leftModel.turns (inc inter_subset_left dw d) = 1 ∧
      rightModel.turns (inc inter_subset_right dw d) = 1 := by
  refine ⟨tails.trivial d, ?_, ?_⟩
  · exact (congrArg leftModel.turns ((congrArg (inc inter_subset_left dw)
      (tails.trivial d)).trans (map_one _))).trans (map_one _)
  · exact (congrArg rightModel.turns ((congrArg (inc inter_subset_right dw)
      (tails.trivial d)).trans (map_one _))).trans (map_one _)

def leftLap : Z →* FundamentalGroup W station :=
  (into wU uw).comp leftModel.turns.symm.toMonoidHom

def rightLap : Z →* FundamentalGroup W station :=
  (into wV vw).comp rightModel.turns.symm.toMonoidHom

-- Change coordinates on the two legs without losing uniqueness.
theorem restrict_iff {A P H : Type*} [Group A] [Group P] [Group H]
    (e : A ≃* Z) (l : A →* P) (h : P →* H) (f : Z →* H) :
    h.comp (l.comp e.symm.toMonoidHom) = f ↔ h.comp l = f.comp e.toMonoidHom := by
  constructor
  · intro eq
    apply MonoidHom.ext
    intro x
    simpa using DFunLike.congr_fun eq (e x)
  · intro eq
    apply MonoidHom.ext
    intro x
    simpa using DFunLike.congr_fun eq (e.symm x)

theorem wedge (vk : PointedVanKampen.{u}) (H : Type u) [Group H] (f g : Z →* H) :
    Extends leftLap rightLap f g := by
  obtain ⟨o, o', c⟩ := wedgeOpen
  have agreement : (f.comp leftModel.turns.toMonoidHom).comp (inc inter_subset_left dw) =
      (g.comp rightModel.turns.toMonoidHom).comp (inc inter_subset_right dw) := by
    apply MonoidHom.ext
    intro d
    exact (congrArg f (wedgeMaps d).2.1).trans ((map_one f).trans
      ((congrArg g (wedgeMaps d).2.2).trans (map_one g)).symm)
  obtain ⟨h, ⟨a, b⟩, uniq⟩ := vk W wU wV dw o o' c leftModel.connected rightModel.connected
    tails.connected H _ _ agreement
  have L (k : FundamentalGroup W station →* H) :=
    restrict_iff leftModel.turns (into wU uw) k f
  have R (k : FundamentalGroup W station →* H) :=
    restrict_iff rightModel.turns (into wV vw) k g
  exact ⟨h, ⟨(L h).mpr a, (R h).mpr b⟩, fun k hk =>
    uniq k ⟨(L k).mp hk.1, (R k).mp hk.2⟩⟩

def lap : Z := Multiplicative.ofAdd 1

theorem oneDetermines {H : Type*} [Group H] (f g : Z →* H) (e : f lap = g lap) : f = g := by
  apply MonoidHom.ext
  intro x
  have hx : x = lap ^ x.toAdd := by simp [lap, ← ofAdd_zsmul]
  rw [hx, map_zpow, map_zpow, e]

theorem score (vk : PointedVanKampen.{0}) :
    (∃! h : FundamentalGroup W station →* Z, h (leftLap lap) = lap ∧ h (rightLap lap) = 1) ∧
      leftLap lap ≠ rightLap lap := by
  obtain ⟨h, ⟨hl, hr⟩, uniq⟩ := wedge vk Z (MonoidHom.id Z) 1
  have a : h (leftLap lap) = lap := DFunLike.congr_fun hl _
  have b : h (rightLap lap) = 1 := DFunLike.congr_fun hr _
  refine ⟨⟨h, ⟨a, b⟩, fun k hk =>
    uniq k ⟨oneDetermines _ _ hk.1, oneDetermines _ _ hk.2⟩⟩, fun e => ?_⟩
  have bad := a.symm.trans ((congrArg h e).trans b)
  exact one_ne_zero (show (1 : ℤ) = 0 from congrArg Multiplicative.toAdd bad)


/-! Height bands. Each projection measures the *same* first coordinate. -/
abbrev Drum := Track × ℝ
def mid : Drum := (0, 0)
def low : Set Drum := {p | p.2 < 1}
def high : Set Drum := {p | -1 < p.2}
abbrev both := low ∩ high
def centre : both := ⟨mid, by exact ⟨(zero_lt_one : (0 : ℝ) < 1), (neg_one_lt_zero : (-1 : ℝ) < 0)⟩⟩

theorem bandsOpen : IsOpen low ∧ IsOpen high ∧ low ∪ high = univ := by
  refine ⟨isOpen_lt continuous_snd continuous_const, isOpen_lt continuous_const continuous_snd,
    eq_univ_of_forall fun x => ?_⟩
  exact (lt_or_ge x.2 1).imp_right fun h => lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 1) h

def band (S : Set Drum) (base : mid ∈ S) (ring : ∀ x : Track, (x, (0 : ℝ)) ∈ S)
    (stable : ∀ t : I, ∀ x ∈ S, (x.1, t.val * x.2) ∈ S) :
    RingModel (⟨mid, base⟩ : S) where
  proj := ⟨fun p => p.val.1, by fun_prop⟩
  axis := ⟨fun x => ⟨(x, 0), ring x⟩, by fun_prop⟩
  base := rfl
  back := rfl
  round _ := rfl
  slide := {
    run := ⟨fun z => ⟨(z.2.val.1, z.1.val * z.2.val.2), stable _ _ z.2.property⟩, by fun_prop⟩
    start p := Subtype.ext (Prod.ext rfl (zero_mul _))
    finish p := Subtype.ext (Prod.ext rfl (one_mul _))
    fixed t := Subtype.ext (Prod.ext rfl (mul_zero _)) }

theorem scaleLow (t : I) (x : Drum) (h : x ∈ low) : (x.1, t.val * x.2) ∈ low := by
  change x.2 < 1 at h
  change t.val * x.2 < 1
  rcases t.property.1.eq_or_lt with he | hp
  · rw [← he, zero_mul]; exact zero_lt_one
  · exact (mul_lt_mul_of_pos_left h hp).trans_le (by simpa using t.property.2)

theorem scaleHigh (t : I) (x : Drum) (h : x ∈ high) : (x.1, t.val * x.2) ∈ high := by
  change -1 < x.2 at h
  change -1 < t.val * x.2
  rcases t.property.1.eq_or_lt with he | hp
  · rw [← he, zero_mul]; exact neg_one_lt_zero
  · exact lt_of_le_of_lt (by simp [t.property.2]) (mul_lt_mul_of_pos_left h hp)

def lower := band low centre.property.1 (fun _ => (zero_lt_one : (0 : ℝ) < 1)) scaleLow
def upper := band high centre.property.2 (fun _ => (neg_one_lt_zero : (-1 : ℝ) < 0)) scaleHigh
def shared := band both centre.property (fun _ => ⟨(zero_lt_one : (0 : ℝ) < 1), (neg_one_lt_zero : (-1 : ℝ) < 0)⟩)
  (fun t x h => ⟨scaleLow t x h.1, scaleHigh t x h.2⟩)

def cylinder : RingModel mid where
  proj := ⟨Prod.fst, continuous_fst⟩
  axis := ⟨fun x => (x, 0), by fun_prop⟩
  base := rfl
  back := rfl
  round _ := rfl
  slide := {
    run := ⟨fun z => (z.2.1, z.1.val * z.2.2), by fun_prop⟩
    start p := Prod.ext rfl (zero_mul _)
    finish p := Prod.ext rfl (one_mul _)
    fixed t := Prod.ext rfl (mul_zero _) }

theorem RingModel.natural (m : RingModel b) (f : C(X, Y)) (n : RingModel (f b))
    (h : ∀ x, n.proj (f x) = m.proj x) (g : FundamentalGroup X b) :
    n.turns (FundamentalGroup.map f b g) = m.turns g := by
  obtain ⟨⟨p⟩⟩ := g
  apply congrArg (AddCircle.windingNumberIso (0 : Track))
  change FundamentalGroup.mapOfEq _ _ _ = FundamentalGroup.mapOfEq _ _ _
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk
    (((p.map f.continuous).map n.proj.continuous).cast n.base.symm n.base.symm) =
    Path.Homotopic.Quotient.mk ((p.map m.proj.continuous).cast m.base.symm m.base.symm)
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => h (p t)))

theorem bandMaps (d : FundamentalGroup both centre)
    (a : FundamentalGroup low ⟨mid, centre.property.1⟩)
    (b : FundamentalGroup high ⟨mid, centre.property.2⟩) :
    lower.turns (inc inter_subset_left centre d) = shared.turns d ∧
    upper.turns (inc inter_subset_right centre d) = shared.turns d ∧
    cylinder.turns (into low ⟨mid, centre.property.1⟩ a) = lower.turns a ∧
    cylinder.turns (into high ⟨mid, centre.property.2⟩ b) = upper.turns b :=
  ⟨shared.natural ⟨Set.inclusion (inter_subset_left : both ⊆ low), continuous_inclusion _⟩
      lower (fun _ => rfl) d,
    shared.natural ⟨Set.inclusion (inter_subset_right : both ⊆ high), continuous_inclusion _⟩
      upper (fun _ => rfl) d,
    lower.natural ⟨Subtype.val, continuous_subtypeVal⟩ cylinder (fun _ => rfl) a,
    upper.natural ⟨Subtype.val, continuous_subtypeVal⟩ cylinder (fun _ => rfl) b⟩

-- Verify the applicability of the quoted theorem. The following calculation
-- checks its predicted square independently in winding coordinates.
theorem bands (vk : PointedVanKampen.{u}) (H : Type u) [Group H]
    (f : FundamentalGroup low ⟨mid, centre.property.1⟩ →* H)
    (g : FundamentalGroup high ⟨mid, centre.property.2⟩ →* H)
    (h : f.comp (inc inter_subset_left centre) = g.comp (inc inter_subset_right centre)) :
    Extends (into low ⟨mid, centre.property.1⟩) (into high ⟨mid, centre.property.2⟩) f g :=
  vk _ _ _ centre bandsOpen.1 bandsOpen.2.1 bandsOpen.2.2
    lower.connected upper.connected shared.connected H f g h

theorem identify {H : Type u} [Group H] (f g : Z →* H) :
    (f.comp (MonoidHom.id Z) = g.comp (MonoidHom.id Z) ↔ f = g) ∧
    (f = g ↔ f lap = g lap) ∧
    (Extends (MonoidHom.id Z) (MonoidHom.id Z) f g ↔ f = g) := by
  refine ⟨Iff.rfl, ⟨fun e => DFunLike.congr_fun e _, oneDetermines _ _⟩, ?_⟩
  constructor
  · rintro ⟨h, ⟨a, b⟩, _⟩
    exact a.symm.trans b
  · intro e
    exact ⟨f, ⟨rfl, e⟩, fun _ h => h.1⟩

theorem conflict :
    (∃ d : FundamentalGroup both centre, shared.turns d = lap ∧
      lower.turns (inc inter_subset_left centre d) = lap ∧
      upper.turns (inc inter_subset_right centre d) = lap) ∧
    (¬ ∃ h : Z →* Z, h.comp (MonoidHom.id Z) = MonoidHom.id Z ∧
       h.comp (MonoidHom.id Z) = 1) := by
  let d := shared.turns.symm lap
  have hd : shared.turns d = lap := shared.turns.apply_symm_apply _
  have m := bandMaps d 1 1
  refine ⟨⟨d, hd, m.1.trans hd, m.2.1.trans hd⟩, fun h => ?_⟩
  obtain ⟨k, a, b⟩ := h
  have e := DFunLike.congr_fun (a.symm.trans b) lap
  exact one_ne_zero (show (1 : ℤ) = 0 from congrArg Multiplicative.toAdd e)


/-! A connected circle with disconnected overlap. -/
def cut (a : ℝ) : Set Track := {x | x ≠ pos a}
abbrev west := cut (-2)
abbrev east := cut 0
abbrev stops := west ∩ east

theorem wraps : pos 3 = pos (-1) := by
  have h : (-1 : ℝ) + 4 = 3 := by norm_num
  exact (congrArg pos h.symm).trans (AddCircle.coe_add_period (4 : ℝ) (-1))

def p : stops := ⟨pos (-1), avoids (by norm_num), by
  change pos (-1) ≠ pos 0
  rw [← wraps]
  exact avoids (by norm_num)⟩
def q : stops := ⟨pos 1, avoids (by norm_num), avoids (by norm_num)⟩

abbrev pU : west := ⟨p.val, p.property.1⟩
abbrev pV : east := ⟨p.val, p.property.2⟩
abbrev qU : west := ⟨q.val, q.property.1⟩
abbrev qV : east := ⟨q.val, q.property.2⟩

theorem cutsOpen : IsOpen west ∧ IsOpen east ∧ west ∪ east = univ := by
  refine ⟨isOpen_ne_fun continuous_id continuous_const,
    isOpen_ne_fun continuous_id continuous_const, eq_univ_of_forall fun x => ?_⟩
  by_cases hx : x = pos 0
  · exact Or.inl (show x ≠ pos (-2) by rw [hx]; exact zeroGood)
  · exact Or.inr hx

def line (a b : ℝ) (t : I) := (1 - t.val) * a + t.val * b
theorem inside {a b l r : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) (t : I) :
    line a b t ∈ Ioo l r :=
  convex_Ioo l r ha hb (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

@[simp] theorem line0 (a b : ℝ) : line a b 0 = a := by simp [line]
@[simp] theorem line1 (a b : ℝ) : line a b 1 = b := by simp [line]
@[simp] theorem lineSame (a : ℝ) (t : I) : line a a t = a := by unfold line; ring

def contract (a : ℝ) (x : cut a) (c : ℝ) (hc : c ∈ Ioo a (a + 4)) (e : pos c = x.val) :
    Slide x (fun _ => x) where
  run := ⟨fun z => ⟨pos (line c ((chart a).symm z.2.val) z.1),
    avoids (inside hc ((chart a).map_target z.2.property) _)⟩, by
      apply Continuous.subtype_mk
      have h : Continuous fun z : I × ↥(cut a) => (chart a).symm z.2.val :=
        (chart a).continuousOn_invFun.comp_continuous continuous_snd.subtypeVal
          (fun z => z.2.property)
      apply (AddCircle.continuous_mk' (4 : ℝ)).comp
      unfold line
      fun_prop⟩
  start y := by apply Subtype.ext; change pos (line c _ 0) = _; rwa [line0]
  finish y := by
    apply Subtype.ext
    change pos (line c _ 1) = _
    rw [line1]
    exact (chart a).right_inv y.property
  fixed t := by
    apply Subtype.ext
    change pos (line c ((chart a).symm x.val) t) = x.val
    rw [← e, coord hc, lineSame]

def westSlide := contract (-2) pU (-1) (by norm_num) rfl
def eastSlide := contract 0 pV 3 (by norm_num) wraps

def readStop : C(stops, ℝ) :=
  ⟨fun x => (chart (-2)).symm x.val,
    (chart (-2)).continuousOn_invFun.comp_continuous continuous_subtypeVal
      (fun z => z.property.1)⟩
theorem atP : readStop p = -1 := coord (r := -1) (by norm_num)
theorem atQ : readStop q = 1 := coord (r := 1) (by norm_num)
theorem atStop (x : stops) : pos (readStop x) = x.val :=
  (chart (-2)).right_inv x.property.1

theorem missing (x : stops) : readStop x ≠ 0 := by
  intro h
  exact x.property.2 ((atStop x).symm.trans (congrArg pos h))

theorem disconnected : ¬ PreconnectedSpace stops := by
  intro h
  obtain ⟨x, hx⟩ := intermediate_value_univ p q readStop.continuous
    (show (0 : ℝ) ∈ Icc (readStop p) (readStop q) by rw [atP, atQ]; norm_num)
  exact missing x hx

theorem negative {x : stops} (a : Path p x) (t : I) : readStop (a t) ∈ Ioo (-2 : ℝ) 0 := by
  have h : readStop (a t) ∈ Ioo (-2 : ℝ) (-2 + 4) :=
    (chart (-2)).map_target (a t).property.1
  refine ⟨h.1, ?_⟩
  by_contra! h'
  obtain ⟨u, hu⟩ := intermediate_value_univ (0 : I) t (readStop.continuous.comp a.continuous)
    (show (0 : ℝ) ∈ Icc (readStop (a 0)) (readStop (a t)) from
      ⟨by rw [a.source, atP]; norm_num, h'⟩)
  exact missing (a u) hu

theorem stays {r : ℝ} (h : r ∈ Ioo (-2 : ℝ) 0) : pos r ∈ stops := by
  have hr : r ∈ Ioo (-2 : ℝ) (-2 + 4) := ⟨h.1, by linarith [h.2]⟩
  refine ⟨avoids hr, ?_⟩
  intro e
  have he := congrArg (chart (-2)).symm (show pos r = pos 0 from e)
  rw [coord hr, coord (a := -2) (r := 0) (by norm_num)] at he
  exact h.2.ne he

def atPlatform (a : Path p p) : (Path.refl p).Homotopy a where
  toFun z := ⟨pos (line (-1) (readStop (a z.2)) z.1),
    stays (inside (by norm_num) (negative a z.2) z.1)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (AddCircle.continuous_mk' (4 : ℝ)).comp
    unfold line
    fun_prop
  map_zero_left s := by apply Subtype.ext; simp only [line0]; rfl
  map_one_left s := by apply Subtype.ext; simp only [line1]; exact atStop _
  prop' t s hs := by
    apply Subtype.ext
    change pos (line (-1) (readStop (a s)) t) = p.val
    rcases hs with rfl | hs
    · rw [a.source, atP, lineSame]; rfl
    · rw [Set.mem_singleton_iff] at hs
      rw [hs, a.target, atP, lineSame]; rfl

theorem platform (g : FundamentalGroup stops p) : g = 1 := by
  obtain ⟨⟨a⟩⟩ := g
  apply CategoryTheory.End.ext
  exact (Path.Homotopic.Quotient.eq.mpr ⟨atPlatform a⟩).symm

theorem cutMaps (d : FundamentalGroup stops p) :
    d = 1 ∧ inc inter_subset_left p d = (1 : FundamentalGroup west pU) ∧
      inc inter_subset_right p d = (1 : FundamentalGroup east pV) :=
  ⟨platform d, westSlide.trivial _, eastSlide.trivial _⟩

def firstTrip : Path pU qU where
  toFun t := ⟨pos (-1 + 2 * t.val),
    avoids (a := -2) (by constructor <;> linarith [t.property.1, t.property.2])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (AddCircle.continuous_mk' (4 : ℝ)).comp
    fun_prop
  source' := by apply Subtype.ext; norm_num; rfl
  target' := by apply Subtype.ext; norm_num; rfl

def secondTrip : Path qV pV where
  toFun t := ⟨pos (1 + 2 * t.val),
    avoids (a := 0) (by constructor <;> linarith [t.property.1, t.property.2])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (AddCircle.continuous_mk' (4 : ℝ)).comp
    fun_prop
  source' := by apply Subtype.ext; norm_num; rfl
  target' := by apply Subtype.ext; norm_num; exact wraps

theorem journey : AddCircle.windingNumber (x := p.val)
    (.of (.mk ((firstTrip.map continuous_subtypeVal).trans
      (secondTrip.map continuous_subtypeVal)))) = 1 := by
  let lift : C(I, ℝ) := ⟨fun t => -1 + 4 * t.val, by fun_prop⟩
  have h : (fun r : ℝ => (r : Track)) ∘ lift =
      ⇑((firstTrip.map continuous_subtypeVal).trans (secondTrip.map continuous_subtypeVal)) := by
    funext t
    rw [Path.trans_apply]
    split
    · change pos (-1 + 4 * t.val) = pos (-1 + 2 * (2 * t.val))
      congr 1; ring
    · change pos (-1 + 4 * t.val) = pos (1 + 2 * (2 * t.val - 1))
      congr 1; ring
  have result := AddCircle.windingNumber_eq_div _ lift h
  norm_num [lift] at result
  exact result


-- When all three groups are trivial their ordinary pushout is trivial.
theorem prediction (H : Type u) [Group H]
    (f : FundamentalGroup west pU →* H) (g : FundamentalGroup east pV →* H) :
    f.comp (inc inter_subset_left p) = g.comp (inc inter_subset_right p) ∧
    Extends (1 : FundamentalGroup west pU →* FundamentalGroup stops p)
      (1 : FundamentalGroup east pV →* FundamentalGroup stops p) f g := by
  have trivialLeft : ∀ a, f a = 1 :=
    fun a => (congrArg f (westSlide.trivial a)).trans (map_one _)
  have trivialRight : ∀ a, g a = 1 :=
    fun a => (congrArg g (eastSlide.trivial a)).trans (map_one _)
  exact ⟨MonoidHom.ext fun d => (trivialLeft _).trans (trivialRight _).symm,
    1, ⟨MonoidHom.ext fun a => (trivialLeft a).symm, MonoidHom.ext fun a => (trivialRight a).symm⟩,
    fun k _ => MonoidHom.ext fun d => (congrArg k (platform d)).trans (map_one _)⟩

-- The two trivial scores on the arcs have two different extensions on the circle.
theorem fails : IsOpen west ∧ IsOpen east ∧ west ∪ east = univ ∧
    PathConnectedSpace west ∧ PathConnectedSpace east ∧ ¬ PreconnectedSpace stops ∧
    (1 : FundamentalGroup west pU →* Z).comp (inc inter_subset_left p) =
      (1 : FundamentalGroup east pV →* Z).comp (inc inter_subset_right p) ∧
    ¬ Extends (into west pU) (into east pV) (1 : FundamentalGroup west pU →* Z)
      (1 : FundamentalGroup east pV →* Z) := by
  refine ⟨cutsOpen.1, cutsOpen.2.1, cutsOpen.2.2, westSlide.connected, eastSlide.connected,
    disconnected, (prediction Z 1 1).1, ?_⟩
  rintro ⟨h, _, uniq⟩
  have same (k : FundamentalGroup Track p.val →* Z) : k = h :=
    uniq k ⟨MonoidHom.ext fun a => (congrArg (k.comp (into west pU))
      (westSlide.trivial a)).trans (map_one _), MonoidHom.ext fun a =>
      (congrArg (k.comp (into east pV)) (eastSlide.trivial a)).trans (map_one _)⟩
  let e := AddCircle.windingNumberIso p.val
  have bad := DFunLike.congr_fun ((same e.toMonoidHom).trans (same 1).symm) (e.symm lap)
  change e (e.symm lap) = 1 at bad
  rw [e.apply_symm_apply] at bad
  exact one_ne_zero (show (1 : ℤ) = 0 from congrArg Multiplicative.toAdd bad)

end Arche.Loops

