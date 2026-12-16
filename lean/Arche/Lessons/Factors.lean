import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! M087. Two refinements of a single step on the six-square board. -/
namespace Arche.Factors

abbrev G := ZMod 2 × ZMod 3
abbrev row : G →+ ZMod 2 := AddMonoidHom.fst _ _
abbrev col : G →+ ZMod 3 := AddMonoidHom.snd _ _
abbrev R := row.ker
abbrev C := col.ker
abbrev lower (H : AddSubgroup G) := H ⧸ (⊥ : AddSubgroup H)

theorem strict : (⊥ < R ∧ R < ⊤) ∧ (⊥ < C ∧ C < ⊤) ∧ R ≠ C := by
  have hr : ((0,1) : G) ∈ R := rfl
  have hc : ((1,0) : G) ∈ C := rfl
  have nr : ((1,0) : G) ∉ R := one_ne_zero
  have nc : ((0,1) : G) ∉ C := one_ne_zero
  refine ⟨⟨bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩,
    ⟨bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩, fun h => nc (h ▸ hr)⟩
  · intro h
    rw [h, AddSubgroup.mem_bot] at hr
    exact one_ne_zero (congrArg Prod.snd hr)
  · exact fun h => nr (by rw [h]; trivial)
  · intro h
    rw [h, AddSubgroup.mem_bot] at hc
    exact one_ne_zero (congrArg Prod.fst hc)
  · exact fun h => nc (by rw [h]; trivial)

def readRow : (G ⧸ R) ≃+ ZMod 2 :=
  QuotientAddGroup.quotientKerEquivOfRightInverse row (fun r => (r,0)) fun _ => rfl

def alongRow : lower R ≃+ ZMod 3 :=
  (show lower R ≃+ R from QuotientAddGroup.quotientBot).trans
    { toFun := fun x => x.val.2
      invFun := fun c => ⟨(0,c), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext (Eq.symm x.property) rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

def readCol : (G ⧸ C) ≃+ ZMod 3 :=
  QuotientAddGroup.quotientKerEquivOfRightInverse col (fun c => (0,c)) fun _ => rfl

def alongCol : lower C ≃+ ZMod 2 :=
  (show lower C ≃+ C from QuotientAddGroup.quotientBot).trans
    { toFun := fun x => x.val.1
      invFun := fun r => ⟨(r,0), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (Eq.symm x.property))
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

theorem primeFactor {A : Type*} [AddGroup A] {p : ℕ} [Fact p.Prime] (e : A ≃+ ZMod p) :
    IsSimpleAddGroup A := by
  apply isSimpleAddGroup_of_prime_card (p := p)
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem cross : IsSimpleAddGroup (G ⧸ R) ∧ IsSimpleAddGroup (lower R) ∧
    IsSimpleAddGroup (G ⧸ C) ∧ IsSimpleAddGroup (lower C) ∧
    Nonempty ((G ⧸ R) ≃+ lower C) ∧ Nonempty (lower R ≃+ (G ⧸ C)) :=
  ⟨primeFactor readRow, primeFactor alongRow, primeFactor readCol, primeFactor alongCol,
   ⟨readRow.trans alongCol.symm⟩, ⟨alongRow.trans readCol.symm⟩⟩

theorem picture : (∀ x : G, x = (0,0) ∨ x = (0,1) ∨ x = (0,2) ∨
    x = (1,0) ∨ x = (1,1) ∨ x = (1,2)) ∧
    (∀ x y : G, x+y = (x.1+y.1, x.2+y.2)) ∧
    (∀ x : G, x ∈ R ↔ x.1 = 0) ∧ (∀ x : G, x ∈ C ↔ x.2 = 0) :=
  ⟨by decide, fun _ _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem maps : ((⊥ < R ∧ R < ⊤) ∧ (⊥ < C ∧ C < ⊤) ∧ R ≠ C) ∧
    (∀ x : G, readRow (QuotientAddGroup.mk x) = x.1) ∧
    (∀ x : R, alongRow (QuotientAddGroup.mk x) = x.val.2) ∧
    (∀ x : G, readCol (QuotientAddGroup.mk x) = x.2) ∧
    (∀ x : C, alongCol (QuotientAddGroup.mk x) = x.val.1) :=
  ⟨strict, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

def AbelianSteps (H : AddSubgroup G) : Prop :=
  (∀ a b : G ⧸ H, a + b = b + a) ∧ (∀ a b : lower H, a + b = b + a)

/-- Translate the abelian-series test into Mathlib's derived-series convention
by using the inherited extension criterion on the very same middle term. -/
theorem bySteps (H : AddSubgroup G) (s : AbelianSteps H) : AddGroup.IsSolvable G := by
  refine (AddGroup.isSolvable_iff_addSubgroup_quotient H).mpr ⟨?_, AddGroup.isSolvable_of_comm s.1⟩
  apply AddGroup.isSolvable_of_comm
  intro x y
  exact congrArg (show lower H ≃+ H from QuotientAddGroup.quotientBot)
    (s.2 (QuotientAddGroup.mk x) (QuotientAddGroup.mk y))

theorem board : R.Normal ∧ C.Normal ∧
    List.Sublist [⊤, ⊥] [⊤, R, ⊥] ∧ List.Sublist [⊤, ⊥] [⊤, C, ⊥] ∧
    AbelianSteps R ∧ AbelianSteps C ∧ AddGroup.IsSolvable G := by
  have sr : AbelianSteps R := ⟨add_comm, add_comm⟩
  have sc : AbelianSteps C := ⟨add_comm, add_comm⟩
  exact ⟨inferInstance, inferInstance, .cons_cons _ (.cons _ (.refl _)),
    .cons_cons _ (.cons _ (.refl _)), sr, sc, bySteps R sr⟩

abbrev middle := R ⧸ (⊤ : AddSubgroup R)

theorem repeatRow : List.Sublist [⊤, R, ⊥] [⊤, R, R, ⊥] ∧
    (∀ x : R, (QuotientAddGroup.mk x : middle) = 0) ∧
    ¬ IsSimpleAddGroup middle ∧ (∀ x y : middle, x + y = y + x) ∧
    AbelianSteps R ∧ AddGroup.IsSolvable G := by
  have same (x : R) : (QuotientAddGroup.mk x : middle) = 0 := by
    change (QuotientAddGroup.mk x : middle) = QuotientAddGroup.mk (0 : R)
    exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_top _)
  have unique (q : middle) : q = 0 := Quotient.inductionOn' q same
  have : Subsingleton middle := ⟨fun a b => (unique a).trans (unique b).symm⟩
  exact ⟨.cons_cons _ (.cons _ (.refl _)), same, fun h => not_nontrivial middle h.toNontrivial,
    fun _ _ => Subsingleton.elim _ _, board.2.2.2.2.1, board.2.2.2.2.2.2⟩

abbrev P := Equiv.Perm (Fin 3)
abbrev K := MulAction.stabilizer P (0 : Fin 3)
abbrev h : P := Equiv.swap 1 2
abbrev g : P := Equiv.swap 0 1

theorem obstruction : ⊥ < K ∧ K < ⊤ ∧ (g⁻¹ * h * g) 0 = 2 ∧ ¬ K.Normal ∧
    (QuotientGroup.mk (1 : P) : P ⧸ K) = QuotientGroup.mk h ∧
    (QuotientGroup.mk (h*g) : P ⧸ K) ≠ QuotientGroup.mk g := by
  have inside : h ∈ K := show h 0 = 0 by decide
  have outside : g ∉ K := show g 0 ≠ 0 by decide
  have low : ⊥ < K := by
    apply bot_lt_iff_ne_bot.mpr
    intro e
    rw [e, Subgroup.mem_bot] at inside
    exact (by decide : h 1 ≠ 1) (congrArg (fun p : P => p 1) inside)
  have high : K < ⊤ := lt_top_iff_ne_top.mpr fun e => outside (by rw [e]; trivial)
  have moved : (g⁻¹ * h * g) 0 = 2 := by decide
  have bad : g⁻¹ * h * g ∉ K := show (g⁻¹ * h * g) 0 ≠ 0 by rw [moved]; decide
  refine ⟨low, high, moved, fun n => bad ?_, QuotientGroup.eq.mpr ?_, fun e => bad ?_⟩
  · simpa only [inv_inv] using n.conj_mem h inside g⁻¹
  · simpa using inside
  · rw [mul_assoc]
    exact QuotientGroup.eq.mp e.symm

theorem scalarTest (A : Type*) [AddCommGroup A] : IsSimpleAddGroup A ↔ IsSimpleModule ℤ A := by
  rw [isSimpleModule_iff, ← (AddSubgroup.toIntSubmodule : AddSubgroup A ≃o _).isSimpleOrder_iff]
  exact ⟨fun _ => inferInstance, fun _ => IsSimpleAddGroup.of_isSimpleOrder⟩

theorem keepMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    ∃ f : A ≃ₗ[ℤ] B, ∀ x, f x = e x :=
  ⟨e.toIntLinearEquiv, fun _ => rfl⟩

theorem transfer : IsSimpleModule ℤ (G ⧸ R) ∧ IsSimpleModule ℤ (lower R) ∧
    IsSimpleModule ℤ (G ⧸ C) ∧ IsSimpleModule ℤ (lower C) ∧
    Nonempty ((G ⧸ R) ≃ₗ[ℤ] lower C) ∧ Nonempty (lower R ≃ₗ[ℤ] (G ⧸ C)) := by
  obtain ⟨a,b,c,d,⟨u⟩,⟨v⟩⟩ := cross
  exact ⟨(scalarTest _).mp a, (scalarTest _).mp b, (scalarTest _).mp c,
    (scalarTest _).mp d, ⟨(keepMap u).choose⟩, ⟨(keepMap v).choose⟩⟩

end Arche.Factors
