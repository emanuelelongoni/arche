import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! M081. Take one turn as the period, with multiplication rightmost first. -/
noncomputable section
namespace Arche.Gear
open unitInterval

abbrev Wheel := AddCircle (1 : ℝ)
def p (x : Wheel) := (3 : ℤ) • x
abbrev Fibre (r : ℝ) := ↥(p ⁻¹' {(r : Wheel)})

theorem covering : IsCoveringMap p :=
  (AddCircle.isAddQuotientCoveringMap_zsmul (1 : ℝ) (n := 3) (by norm_num)).isCoveringMap

theorem triple (x : ℝ) : p x = ((3 * x : ℝ) : Wheel) := by
  rw [p, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  norm_num

theorem readings (x y : ℝ) :
    (x : Wheel) = (y : Wheel) ↔ ∃ k : ℤ, (k : ℝ) = x - y := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

def pin (r : ℝ) (k : ℤ) : Fibre r :=
  ⟨↑((r + k) / 3), by
    change p ((r + k) / 3 : ℝ) = (r : Wheel)
    rw [triple, readings]
    exact ⟨k, by ring⟩⟩

theorem onto (r : ℝ) : Function.Surjective (pin r) := by
  rintro ⟨x, hx⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  change p (s : Wheel) = (r : Wheel) at hx
  rw [triple, readings] at hx
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, Subtype.ext ?_⟩
  change (((r + k) / 3 : ℝ) : Wheel) = ↑s
  rw [show (r + k) / 3 = s by linarith]

theorem labels (r : ℝ) (i j : ℤ) : pin r i = pin r j ↔ 3 ∣ i - j := by
  rw [Subtype.ext_iff]
  change (((r + i) / 3 : ℝ) : Wheel) = (((r + j) / 3 : ℝ) : Wheel) ↔ _
  rw [readings]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have e : (i : ℝ) - j = 3 * m := by linarith
    exact_mod_cast e
  · rintro ⟨m, hm⟩
    have e : (i : ℝ) - j = 3 * m := by exact_mod_cast hm
    exact ⟨m, by linarith⟩

theorem three (r : ℝ) : Function.Bijective (fun i : Fin 3 => pin r (i.val : ℤ)) := by
  constructor
  · intro i j h
    have h' := (labels r i.val j.val).mp h
    apply Fin.ext
    omega
  · intro x
    obtain ⟨k, rfl⟩ := onto r x
    refine ⟨⟨(k % 3).toNat, by omega⟩, ?_⟩
    apply (labels r _ _).mpr
    simp only
    omega


abbrev start : Wheel := ((0 : ℝ) : Wheel)
abbrev Tooth := Fibre 0
abbrev LoopGroup := FundamentalGroup Wheel start
abbrev film (n : ℤ) := AddCircle.zsmulLoop 1 0 n

theorem frame (n : ℤ) (t : I) : film n t = ((n * (t : ℝ) : ℝ) : Wheel) := by
  rw [film, AddCircle.zsmulLoop_apply, mul_one, AddCircle.coe_zero, add_zero,
    ← AddCircle.coe_zsmul, zsmul_eq_mul]

def lift (k n : ℤ) : C(I, Wheel) :=
  ⟨fun t => ↑(((k : ℝ) + n * (t : ℝ)) / 3), by fun_prop⟩

theorem follow (k n : ℤ) :
    (p ∘ lift k n = ⇑(film n)) ∧ lift k n 0 = (pin 0 k).val ∧
    lift k n 1 = (pin 0 (k + n)).val ∧
    ∀ f : C(I, Wheel), p ∘ f = ⇑(film n) → f 0 = (pin 0 k).val → f = lift k n := by
  have above : p ∘ lift k n = ⇑(film n) := by
    funext t
    rw [Function.comp_apply, frame]
    change p ((((k : ℝ) + n * (t : ℝ)) / 3 : ℝ) : Wheel) = _
    rw [triple, readings]
    exact ⟨k, by ring⟩
  have initial : lift k n 0 = (pin 0 k).val := by simp [lift, pin]
  refine ⟨above, initial, by simp [lift, pin], ?_⟩
  intro f hf h0
  have h := (film n).source.trans (pin 0 k).property.symm
  exact ((covering.eq_liftPath_iff' (γ := (film n).toContinuousMap) h).mpr ⟨hf, h0⟩).trans
    ((covering.eq_liftPath_iff' (γ := (film n).toContinuousMap) h).mpr ⟨above, initial⟩).symm

theorem fixedEnds (x : Tooth) (u v : Path start start) (h : u.Homotopic v) :
    covering.liftPath u.toContinuousMap x.val (u.source.trans x.property.symm) 1 =
    covering.liftPath v.toContinuousMap x.val (v.source.trans x.property.symm) 1 :=
  covering.liftPath_apply_one_eq_of_homotopicRel h _ _ _

-- The two paths even have distinct endpoints.
theorem twoStarts :
    p ∘ lift 0 1 = ⇑(film 1) ∧ p ∘ lift 1 1 = ⇑(film 1) ∧
    lift 0 1 0 ≠ lift 1 1 0 ∧ lift 0 1 1 ≠ lift 1 1 1 := by
  obtain ⟨pa, a, a', -⟩ := follow 0 1
  obtain ⟨pb, b, b', -⟩ := follow 1 1
  refine ⟨pa, pb, ?_, ?_⟩
  · rw [a, b, ne_eq, ← Subtype.ext_iff, labels]
    decide
  · rw [a', b', ne_eq, ← Subtype.ext_iff, labels]
    decide

def reel (n : ℤ) : LoopGroup := .of (.mk (film n))

theorem winds (n : ℤ) : AddCircle.windingNumber (reel n) = n :=
  AddCircle.windingNumber_zsmulLoop 0 n

theorem reelEnd (n k : ℤ) :
    covering.monodromy (reel n).asHom (pin 0 k) = pin 0 (k + n) := by
  obtain ⟨above, beginAt, finish, -⟩ := follow k n
  exact Subtype.ext ((covering.monodromy_eq_apply_one (γ := film n) (e := pin 0 k)
    (Γ := lift k n) above beginAt).trans finish)

-- The quotient on which monodromy is defined uses fixedEnds.
theorem byWinding (g : LoopGroup) (k : ℤ) :
    covering.monodromy g.asHom (pin 0 k) = pin 0 (k + AddCircle.windingNumber g) := by
  let n := AddCircle.windingNumber g
  have eq : g = reel n := by
    apply (AddCircle.windingNumberIso start).injective
    exact congrArg Multiplicative.ofAdd (winds n).symm
  exact (congrArg (fun h : LoopGroup => covering.monodromy h.asHom (pin 0 k)) eq).trans
    (reelEnd n k)

def move (n : ℤ) := covering.monodromy (reel n).asHom

theorem cycle :
    move 1 (pin 0 0) = pin 0 1 ∧ move 1 (pin 0 1) = pin 0 2 ∧
    move 1 (pin 0 2) = pin 0 0 := by
  refine ⟨reelEnd 1 0, reelEnd 1 1, (reelEnd 1 2).trans ?_⟩
  exact (labels _ _ _).mpr (by decide)


theorem motion (n k : ℤ) : move n (pin 0 k) = pin 0 (k + n) :=
  reelEnd _ _

theorem commands (x : Tooth) (m n : ℤ) :
    move 0 x = x ∧ move (m + n) x = move m (move n x) ∧ move (-n) (move n x) = x := by
  obtain ⟨k, rfl⟩ := onto 0 x
  simp only [motion]
  rw [add_zero, add_assoc, add_comm m n, add_neg_cancel_right]
  exact ⟨rfl, rfl, rfl⟩

theorem travel (x y : Tooth) : ∃ n : ℤ, move n x = y := by
  obtain ⟨i, rfl⟩ := onto 0 x
  obtain ⟨j, rfl⟩ := onto 0 y
  exact ⟨j - i, by rw [motion, add_sub_cancel]⟩

theorem stabiliser (x : Tooth) (n : ℤ) : move n x = x ↔ 3 ∣ n := by
  obtain ⟨k, rfl⟩ := onto 0 x
  rw [motion, labels, add_sub_cancel_left]

theorem logbook (i j n : ℤ) : move n (pin 0 i) = pin 0 j ↔ 3 ∣ (n - (j - i)) := by
  rw [motion, labels, show i + n - j = n - (j - i) by omega]

theorem blur (x : Tooth) (n : ℤ) :
    move (n + 3) x = move n x ∧ AddCircle.windingNumber (reel (n + 3)) ≠
    AddCircle.windingNumber (reel n) := by
  obtain ⟨k, rfl⟩ := onto 0 x
  rw [motion, motion, labels, winds, winds]
  omega

abbrev Names := ℤ ⧸ AddSubgroup.zmultiples (3 : ℤ)
def coset (k : ℤ) : Names := QuotientAddGroup.mk k

theorem sameName (j a b : ℤ) :
    pin 0 (j + a) = pin 0 (j + b) ↔ coset a = coset b := by
  rw [labels, show j + a - (j + b) = a - b by omega]
  exact (QuotientAddGroup.eq_iff_sub_mem.trans Int.mem_zmultiples_iff).symm

def matchTooth (j : ℤ) : Names → Tooth :=
  Quotient.lift (fun k : ℤ => pin 0 (j + k)) fun a b h =>
    (sameName j a b).mpr (Quotient.sound h)

theorem marked (j : ℤ) : Function.Bijective (matchTooth j) ∧
    matchTooth j 0 = pin 0 j ∧
    ∀ (k n : ℤ), matchTooth j (coset k + coset n) = move n (matchTooth j (coset k)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b
    obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact (sameName j k l).mp
  · intro x
    obtain ⟨i, rfl⟩ := onto 0 x
    refine ⟨coset (i - j), ?_⟩
    change pin 0 (j + (i - j)) = _
    rw [add_sub_cancel]
  · change pin 0 (j + 0) = _
    rw [add_zero]
  · intro k n
    change pin 0 (j + (k + n)) = move n (pin 0 (j + k))
    rw [motion, add_assoc]

theorem shift (i j k : ℤ) :
    matchTooth j (coset k) = move (j - i) (matchTooth i (coset k)) := by
  change pin 0 (j + k) = move (j - i) (pin 0 (i + k))
  rw [motion, show i + k + (j - i) = j + k by omega]

theorem orientation :
    move (-1) (pin 0 0) = pin 0 2 ∧ move (-1) (pin 0 2) = pin 0 1 ∧
    move (-1) (pin 0 1) = pin 0 0 ∧
    (∀ m : ℤ, -(-m) = m) ∧ ¬ ∃ n : ℤ, n * 3 = 1 := by
  simp only [motion, labels]
  refine ⟨by decide, by decide, by decide, neg_neg, ?_⟩
  omega

theorem reversed (x : Tooth) (n : ℤ) : (move (-n) x = x ↔ 3 ∣ n) ∧ move 3 x = x := by
  rw [stabiliser, stabiliser]
  omega

abbrev Long := AddCircle (3 : ℝ)
def draw (j : ℤ) : Long ≃ₜ Wheel :=
  (Homeomorph.addLeft (((j : ℝ) : Long))).trans
    (AddCircle.homeomorphAddCircle 3 1 (by norm_num) one_ne_zero)

theorem drawing (j : ℤ) (s : ℝ) : draw j s = ((((j : ℝ) + s) / 3 : ℝ) : Wheel) := by
  change AddCircle.homeomorphAddCircle 3 1 _ _ ((((j : ℝ) + s) : ℝ) : Long) = _
  rw [AddCircle.homeomorphAddCircle_apply_mk, mul_one, div_eq_mul_inv]

theorem rebuild (j : ℤ) : IsCoveringMap (p ∘ draw j) ∧
    (∀ s : ℝ, p (draw j s) = (s : Wheel)) ∧
    ∀ k : ℤ, draw j (k : ℝ) = (matchTooth j (coset k)).val := by
  refine ⟨covering.comp_homeomorph _, fun s => ?_, fun k => ?_⟩
  · rw [drawing, triple, readings]
    exact ⟨j, by ring⟩
  · change draw j (k : ℝ) = (pin 0 (j + k)).val
    simp [drawing, pin]

-- Include the instant t = 1 at which the two arcs meet.
theorem strip (j k : ℤ) :
    (∀ t : I, draw j ((k : ℝ) + (t : ℝ) : ℝ) = lift (j + k) 1 t ∧
      p (draw j ((k : ℝ) + (t : ℝ) : ℝ)) = (↑(t : ℝ) : Wheel)) ∧
    draw j ((k : ℝ) + 1 : ℝ) = (matchTooth j (coset (k + 1))).val := by
  constructor
  · intro t
    constructor
    · rw [drawing]
      simp [lift, add_assoc]
    · rw [(rebuild j).2.1, readings]
      exact ⟨k, by ring⟩
  · simpa using (rebuild j).2.2 (k + 1)

/-- The quoted lifting result. The general part asks for a covering,
a continuous path and an actual point over its first value. -/
theorem liftingTheorem {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] :
    (∀ n : ℤ, n ≠ 0 → IsCoveringMap (fun x : Wheel => n • x)) ∧
    (∀ {q : E → X}, IsCoveringMap q → ∀ (u : C(I, X)) (a : E), u 0 = q a → ∃! f : C(I, E), q ∘ f = ⇑u ∧ f 0 = a) ∧
    (∀ {q : E → X} (h : IsCoveringMap q) (u v : C(I, X)), u.HomotopicRel v {0, 1} →
      ∀ (a : E) (h₀ : u 0 = q a) (h₁ : v 0 = q a),
      h.liftPath u a h₀ 1 = h.liftPath v a h₁ 1) := by
  refine ⟨fun n hn => ?_, fun {_} h u a h₀ => ?_, fun {_} h _ _ e => h.liftPath_apply_one_eq_of_homotopicRel e⟩
  · exact (AddCircle.isAddQuotientCoveringMap_zsmul (1 : ℝ) (n := n)
      (Int.cast_ne_zero.mpr hn).isUnit).isCoveringMap
  · exact ⟨h.liftPath u a h₀, ⟨h.liftPath_lifts u a h₀, h.liftPath_zero u a h₀⟩,
      fun _ h' => (h.eq_liftPath_iff' h₀).mpr h'⟩

theorem unitWinding :
    Function.Bijective (AddCircle.windingNumber (x := start)) ∧
    (∀ g h : LoopGroup, AddCircle.windingNumber (g * h) =
      AddCircle.windingNumber g + AddCircle.windingNumber h) ∧
    (∀ n : ℤ, AddCircle.windingNumber (reel n) = n) := by
  refine ⟨?_, fun g h => ?_, winds⟩
  · exact (AddCircle.windingNumberIso start).bijective
  · exact congrArg Multiplicative.toAdd (map_mul (AddCircle.windingNumberIso start) g h)

theorem rescale (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∃ h : AddCircle a ≃ₜ AddCircle b,
      ∀ s : ℝ, h s = (((s * b / a) : ℝ) : AddCircle b)) ∧
    (∀ x : AddCircle a, ∃ t : AddCircle a ≃ₜ AddCircle a, (∀ y, t y = x + y) ∧
      ∀ y, t.symm y = -x + y) := by
  refine ⟨⟨AddCircle.homeomorphAddCircle a b ha.ne' hb.ne', fun s => ?_⟩,
    fun x => ⟨Homeomorph.addLeft x, fun _ => rfl, fun _ => rfl⟩⟩
  rw [AddCircle.homeomorphAddCircle_apply_mk, show s * (a⁻¹ * b) = s * b / a by ring]

/- Public endpoints. Keep each complete conclusion under one name, so a
   reader arriving directly at an atom can also check the joins. -/

def Fibres : Prop :=
  ∀ r : ℝ, Function.Surjective (pin r) ∧ (∀ i j : ℤ, pin r i = pin r j ↔ 3 ∣ i - j) ∧
    Function.Bijective (fun i : Fin 3 => pin r (i.val : ℤ))

theorem fibres : Fibres := fun r => ⟨onto r, labels r, three r⟩

def Laps : Prop :=
  (∀ k n : ℤ, (p ∘ lift k n = ⇑(film n)) ∧ lift k n 0 = (pin 0 k).val ∧
    lift k n 1 = (pin 0 (k + n)).val ∧
    ∀ f : C(I, Wheel), p ∘ f = ⇑(film n) → f 0 = (pin 0 k).val → f = lift k n) ∧
  (move 1 (pin 0 0) = pin 0 1 ∧ move 1 (pin 0 1) = pin 0 2 ∧ move 1 (pin 0 2) = pin 0 0)

theorem laps : Laps := ⟨follow, cycle⟩

def Monodromy : Prop :=
  (∀ (x : Tooth) (u v : Path start start), u.Homotopic v →
    covering.liftPath u.toContinuousMap x.val (u.source.trans x.property.symm) 1 =
    covering.liftPath v.toContinuousMap x.val (v.source.trans x.property.symm) 1) ∧
  (∀ (g : LoopGroup) (k : ℤ),
    covering.monodromy g.asHom (pin 0 k) = pin 0 (k + AddCircle.windingNumber g)) ∧
  (∀ (x : Tooth) (m n : ℤ),
    move 0 x = x ∧ move (m + n) x = move m (move n x) ∧ move (-n) (move n x) = x) ∧
  Nonempty Tooth ∧ (∀ x y : Tooth, ∃ n : ℤ, move n x = y)

theorem monodromy : Monodromy :=
  ⟨fixedEnds, byWinding, commands, ⟨pin 0 0⟩, travel⟩

def Returns : Prop :=
  (∀ (x : Tooth) (n : ℤ), move n x = x ↔ 3 ∣ n) ∧
  (∀ i j n : ℤ, move n (pin 0 i) = pin 0 j ↔ 3 ∣ (n - (j - i))) ∧
  (∀ n : ℤ, AddCircle.windingNumber (reel n) = n) ∧
  (∀ (x : Tooth) (n : ℤ), move (n + 3) x = move n x ∧
    AddCircle.windingNumber (reel (n + 3)) ≠ AddCircle.windingNumber (reel n))

theorem returns : Returns := ⟨stabiliser, logbook, winds, blur⟩

theorem lapAnswer :
    IsCoveringMap p ∧ Fibres ∧ Laps ∧
    (p ∘ lift 0 1 = ⇑(film 1) ∧ p ∘ lift 1 1 = ⇑(film 1) ∧
      lift 0 1 0 ≠ lift 1 1 0 ∧ lift 0 1 1 ≠ lift 1 1 1) ∧
    Monodromy ∧ Returns :=
  ⟨covering, fibres, laps, twoStarts, monodromy, returns⟩

def Matching (j : ℤ) : Prop :=
  (∀ (x : Tooth) (n : ℤ), move n x = x ↔ 3 ∣ n) ∧
  (∀ k : ℤ, matchTooth j (coset k) = pin 0 (j + k)) ∧
  (Function.Bijective (matchTooth j) ∧ matchTooth j 0 = pin 0 j ∧
    ∀ k n : ℤ, matchTooth j (coset k + coset n) = move n (matchTooth j (coset k))) ∧
  (∀ i k : ℤ, matchTooth j (coset k) = move (j - i) (matchTooth i (coset k)))

theorem matching (j : ℤ) : Matching j :=
  ⟨stabiliser, fun _ => rfl, marked j, fun i => shift i j⟩

def GeneratorTest : Prop :=
  (move (-1) (pin 0 0) = pin 0 2 ∧ move (-1) (pin 0 2) = pin 0 1 ∧
    move (-1) (pin 0 1) = pin 0 0 ∧
    (∀ m : ℤ, -(-m) = m) ∧ ¬ ∃ n : ℤ, n * 3 = 1) ∧
  (∀ (k n : ℤ), move (-n) (pin 0 k) = pin 0 (k + -n)) ∧
  (∀ (x : Tooth) (n : ℤ), (move (-n) x = x ↔ 3 ∣ n) ∧ move 3 x = x)

theorem generatorTest : GeneratorTest := ⟨orientation, fun k n => motion (-n) k, reversed⟩

def Reconstruction (j : ℤ) : Prop :=
  (∀ s : ℝ, draw j s = ((((j : ℝ) + s) / 3 : ℝ) : Wheel)) ∧
  (IsCoveringMap (p ∘ draw j) ∧ (∀ s : ℝ, p (draw j s) = (s : Wheel)) ∧
    ∀ k : ℤ, draw j (k : ℝ) = (matchTooth j (coset k)).val) ∧
  (∀ k : ℤ, (∀ t : I, draw j ((k : ℝ) + (t : ℝ) : ℝ) = lift (j + k) 1 t ∧
    p (draw j ((k : ℝ) + (t : ℝ) : ℝ)) = (↑(t : ℝ) : Wheel)) ∧
    draw j ((k : ℝ) + 1 : ℝ) = (matchTooth j (coset (k + 1))).val)

theorem reconstruction (j : ℤ) : Reconstruction j := ⟨drawing j, rebuild j, strip j⟩

theorem repairAnswer (j : ℤ) : Matching j ∧ GeneratorTest ∧ Reconstruction j :=
  ⟨matching j, generatorTest, reconstruction j⟩

end Arche.Gear
