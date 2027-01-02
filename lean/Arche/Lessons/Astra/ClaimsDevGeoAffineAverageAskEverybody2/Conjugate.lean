import Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Complements
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody2.Conjugate
open Subgroup Multiplicative ClaimsDevGeoAffineAverageAskEverybody1.Complements

def Related {G : Type*} [Group G] (K L : Subgroup G) :=
  ∃ g : G, L = K.map (MulAut.conj g).toMonoidHom

/-- K is a transversal precisely when it meets each coset once. -/
theorem cosets {G : Type*} [Group G] (A K : Subgroup G) :
    K.IsComplement' A ↔ ∀ g : G, ∃! k : K, (k : G)⁻¹ * g ∈ A :=
  isComplement_iff_existsUnique_inv_mul_mem

def Certain (m n : ℕ) :=
  ∀ {G : Type} [Group G] [Finite G] (A K L : Subgroup G) [A.Normal] [IsMulCommutative A],
    Nat.card A = m → Nat.card K = n → K.IsComplement' A → L.IsComplement' A → Related K L

theorem coprime {m n : ℕ} (h : Nat.Coprime m n) : Certain m n := by
  intro G _ _ A K L _ _ hm hn hk hl
  have co : Nat.Coprime (Nat.card A) (Nat.card K) := by rwa [hm, hn]
  obtain ⟨a, ha⟩ := two_complements A K hk (powCoprime co).bijective L hl
  exact ⟨a, ha⟩

abbrev C (p : ℕ) := Multiplicative (ZMod p)
abbrev Plane (p : ℕ) := C p × C p

variable {p : ℕ}

def axis (p : ℕ) : Subgroup (Plane p) := (MonoidHom.snd (C p) (C p)).ker

def line (m : ZMod p) : Subgroup (Plane p) where
  carrier := {x | x.1.toAdd = m * x.2.toAdd}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change x.1.toAdd = m * x.2.toAdd at hx
    change y.1.toAdd = m * y.2.toAdd at hy
    simp [hx, hy, mul_add]
  inv_mem' := by
    intro x hx
    change x.1.toAdd = m * x.2.toAdd at hx
    simp [hx]

private lemma sections (K : Subgroup (Plane p)) :
    K.IsComplement' (axis p) ↔ ∀ t : C p, ∃! k : K, k.val.2 = t := by
  rw [cosets]
  simp only [axis, MonoidHom.mem_ker, MonoidHom.coe_snd, Prod.snd_mul, Prod.snd_inv,
    inv_mul_eq_one]
  exact ⟨fun h t => h (1, t), fun h g => h g.2⟩

private lemma isLine (m : ZMod p) : (line m).IsComplement' (axis p) := by
  refine (sections _).mpr fun t => ⟨⟨(ofAdd (m * t.toAdd), t), rfl⟩, rfl, ?_⟩
  rintro ⟨⟨x, y⟩, h⟩ rfl
  exact Subtype.ext (Prod.ext (congrArg ofAdd h) rfl)

private lemma axis_card (p : ℕ) [NeZero p] : Nat.card (axis p) = p := by
  let e : axis p ≃ ZMod p := {
    toFun := fun g => g.val.1.toAdd
    invFun := fun t => ⟨(ofAdd t, 1), rfl⟩
    left_inv := fun g => Subtype.ext (Prod.ext rfl (Eq.symm g.property))
    right_inv := fun t => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

private lemma line_card [NeZero p] (m : ZMod p) : Nat.card (line m) = p := by
  let e : line m ≃ ZMod p := {
    toFun := fun g => g.val.2.toAdd
    invFun := fun t => ⟨(ofAdd (m * t), ofAdd t), rfl⟩
    left_inv := fun g => Subtype.ext (Prod.ext (congrArg ofAdd g.property.symm) rfl)
    right_inv := fun t => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

private lemma distinct {m n : ZMod p} (h : Related (line m) (line n)) : m = n := by
  obtain ⟨g, hg⟩ := h
  have a : (ofAdd m, ofAdd (1 : ZMod p)) ∈ line m := (mul_one m).symm
  have b := Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom a
  rw [← hg] at b
  simp [MulAut.conj_apply, mul_comm g, mul_assoc] at b
  change m = n * 1 at b
  simpa using b

/-- The unique representative above 1 generates the entire complement. -/
private lemma allLines [NeZero p] (K : Subgroup (Plane p)) (h : K.IsComplement' (axis p)) :
    ∃ m : ZMod p, line m = K := by
  obtain ⟨⟨⟨a,b⟩, hab⟩, e, _⟩ := (sections K).mp h (ofAdd 1)
  change b = ofAdd 1 at e
  subst b
  refine ⟨a.toAdd, eq_of_le_of_card_ge ?_ (le_of_eq ?_)⟩
  · rintro ⟨x,y⟩ hx
    change x.toAdd = a.toAdd * y.toAdd at hx
    have e : (a, ofAdd (1 : ZMod p)) ^ y.toAdd.val = (x,y) := by
      apply Prod.ext <;> apply Multiplicative.toAdd.injective
      · simp [toAdd_pow, nsmul_eq_mul, hx, mul_comm]
      · simp [toAdd_pow, nsmul_eq_mul]
    rw [← e]
    exact K.pow_mem hab _
  · rw [← h.index_eq_card, (isLine a.toAdd).index_eq_card]

def Example (p : ℕ) :=
  Nat.card (Plane p) = p * p ∧ (∀ x : Plane p, x ^ p = 1) ∧ Nat.card (axis p) = p ∧
  (∀ m : ZMod p, (line m).IsComplement' (axis p) ∧ Nat.card (line m) = p) ∧
  (∀ K : Subgroup (Plane p), K.IsComplement' (axis p) → ∃ m : ZMod p, line m = K) ∧
  (∀ m n : ZMod p, Related (line m) (line n) → m = n) ∧ ¬ Certain p p

theorem counter [NeZero p] (hp : 1 < p) : Example p := by
  have card : Nat.card (C p) = p := by
    rw [Nat.card_congr (Multiplicative.toAdd : C p ≃ ZMod p),
      Nat.card_eq_fintype_card, ZMod.card]
  have pow (g : C p) : g ^ p = 1 := by
    simpa only [card] using pow_card_eq_one' (x := g)
  refine ⟨by rw [Nat.card_prod, card], fun x => ?_, axis_card p,
    fun m => ⟨isLine m, line_card m⟩, allLines, fun _ _ => distinct, ?_⟩
  · exact Prod.ext (pow x.1) (pow x.2)
  · intro h
    let : Fact (1 < p) := ⟨hp⟩
    exact zero_ne_one (distinct (h (axis p) (line 0) (line 1) (axis_card p)
      (line_card 0) (isLine 0) (isLine 1)))

/-- The slopes in the two examples enumerate respectively two and three
pairwise nonconjugate complements. The coprime pairs always give conjugacy. -/
theorem conjugate_for_certain :
    Example 2 ∧ Certain 4 3 ∧ Example 3 ∧ Certain 5 4 :=
  ⟨counter (by decide), coprime (by decide), counter (by decide), coprime (by decide)⟩

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody2.Conjugate
