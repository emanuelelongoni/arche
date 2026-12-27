import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Compare
import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Faithful

noncomputable section
namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Shared
open Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1
open Distinct Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]

inductive Label (p : ℕ) where
  | cyclic | product | dihedral | dic
  | faithful (h : p % 4 = 1)
open Label

def idx : Label p ≃ (Bool × Bool) ⊕ PLift (p % 4 = 1) where
  toFun
    | cyclic => .inl (false,false)
    | product => .inl (false,true)
    | dihedral => .inl (true,false)
    | dic => .inl (true,true)
    | faithful h => .inr ⟨h⟩
  invFun
    | .inl (false,false) => cyclic
    | .inl (false,true) => product
    | .inl (true,false) => dihedral
    | .inl (true,true) => dic
    | .inr h => faithful h.down
  left_inv l := by cases l <;> rfl
  right_inv l := by rcases l with ⟨_|_,_|_⟩ | ⟨h⟩ <;> rfl

omit hp in
lemma count : Nat.card (Label p) = if p % 4 = 1 then 5 else 4 := by
  classical
  rw [Nat.card_congr idx, Nat.card_sum, Nat.card_prod]
  split
  next h =>
    let : Unique (PLift (p % 4 = 1)) := ⟨⟨⟨h⟩⟩,fun _ => Subsingleton.elim _ _⟩
    simp
  next h =>
    have : IsEmpty (PLift (p % 4 = 1)) := ⟨fun x => h x.down⟩
    simp

def Model : Label p → Type
  | cyclic => C (4*p)
  | product => C (2*p) × C 2
  | dihedral => DihedralGroup (2*p)
  | dic => QuaternionGroup p
  | faithful h => Compare.F (Compare.existsUnit h).choose (Compare.existsUnit h).choose_spec

instance modelGroup (l : Label p) : Group (Model l) :=
  match l with
  | cyclic => inferInstanceAs (Group (C (4*p)))
  | product => inferInstanceAs (Group (C (2*p) × C 2))
  | dihedral => inferInstanceAs (Group (DihedralGroup (2*p)))
  | dic => inferInstanceAs (Group (QuaternionGroup p))
  | faithful h => inferInstanceAs (Group (Compare.F (Compare.existsUnit h).choose
      (Compare.existsUnit h).choose_spec))

def code : Label p → ℕ × Bool
  | cyclic => (4*p,true)
  | product => (4*p,false)
  | dihedral => (2,false)
  | dic => (2,true)
  | faithful _ => (1,true)

lemma data (odd : Odd p) (l : Label p) :
    ∃ i j, Row p (Model l) (code l).2 (code l).1 i j := by
  cases l with
  | cyclic => exact ⟨_,_,BasicRows.cyclic odd⟩
  | product => exact ⟨_,_,BasicRows.pair odd⟩
  | dihedral => exact ⟨_,_,BasicRows.dihedral odd⟩
  | dic => exact ⟨_,_,BasicRows.dicyclic odd⟩
  | faithful h => exact ⟨_,_,Compare.faithful _ (Compare.existsUnit h).choose_spec odd⟩

def Listed (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] := ∃ l : Label p, Nonempty (G ≃* Model l)

def Classification (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] :=
  (∃! N : Subgroup G, Nat.card N = p) ∧
  (∀ N : Subgroup G, Nat.card N = p → N.Normal) ∧
  (∃! l : Label p, Nonempty (G ≃* Model l)) ∧
  (∀ l : Label p, Nat.card (Model l) = 4*p) ∧
  (∀ i j : Label p, (Model i ≃* Model j) → i = j) ∧
  Nat.card (Label p) = if p % 4 = 1 then 5 else 4

lemma conclude (h : 5 ≤ p) (a : ∃! N : Subgroup G, Nat.card N = p)
    (b : ∀ N : Subgroup G, Nat.card N = p → N.Normal) (c : Listed p G) :
    Classification p G := by
  have odd := hp.out.odd_of_ne_two (by omega)
  have unique (i j : Label p) (e : Model i ≃* Model j) : i = j := by
    obtain ⟨_,_,x⟩ := data odd i
    obtain ⟨_,_,y⟩ := data odd j
    have eq := separate x y e
    cases i <;> cases j <;> simp [code] at eq ⊢ <;> omega
  obtain ⟨l,⟨e⟩⟩ := c
  exact ⟨a,b,⟨l,⟨e⟩,fun i f => unique i l (f.some.symm.trans e)⟩,
    fun i => (data odd i).choose_spec.choose_spec.size,unique,count⟩

lemma possibilities {d : ℕ} (h : d ∣ 4) : d = 1 ∨ d = 2 ∨ d = 4 := by
  have := Nat.le_of_dvd (by decide : 0 < 4) h
  interval_cases d <;> norm_num at *

lemma fourth (h : 5 ≤ p) (t : (ZMod p)ˣ) (ht : orderOf t = 4) : p % 4 = 1 := by
  have d := orderOf_dvd_natCard t
  rw [ht,Nat.card_eq_fintype_card,ZMod.card_units] at d
  omega

lemma cyclicCase (h : 5 ≤ p) (hc : Nat.card G = 4*p) (a b : G) (ha : orderOf a = p)
    (hb : orderOf b = 4) (t : (ZMod p)ˣ) (tw : b*a*b⁻¹ = a ^ t.val.val)
    (ht : orderOf t ∣ 4) : Listed p G := by
  have pair : Faithful.Pair p a b (t.val.val : ℤ) := ⟨hc,ha,hb,by rw [zpow_natCast]; exact tw⟩
  obtain ⟨u,v,w⟩ := Faithful.exhibit (by omega) pair
  have cast : ((t.val.val : ℤ) : ZMod p) = t.val := by simp
  rcases possibilities ht with ho|ho|ho
  · exact ⟨cyclic,u (cast.trans (congrArg Units.val (orderOf_eq_one_iff.mp ho)))⟩
  · have sq : t.val^2 = 1 := by
      rw [← Units.val_pow_eq_pow_val,orderOf_dvd_iff_pow_eq_one.mp ho.dvd]
      rfl
    have neg := (sq_eq_one_iff.mp sq).resolve_left fun e =>
      (by have o := orderOf_eq_one_iff.mpr (show t = 1 from Units.ext e); omega)
    exact ⟨dic,v (cast.trans neg)⟩
  have h4 := fourth h t ho
  exact ⟨faithful h4,w h4 (by rw [cast,orderOf_units,ho]) _
    (Compare.existsUnit h4).choose_spec⟩

lemma restrictRange (a : G) (Q : Subgroup G) (χ : G →* (ZMod p)ˣ) (ha : χ a = 1)
    (gen : ∀ g : G, ∃ (i : ℕ) (q : Q), g = a^i * q.val) :
    (χ.comp Q.subtype).range = χ.range := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.val,rfl⟩
  rintro ⟨g,rfl⟩
  obtain ⟨i,q,rfl⟩ := gen g
  exact ⟨q,by rw [map_mul,map_pow,ha,one_pow,one_mul]; rfl⟩

lemma liftGenerator (Q : Subgroup G) (hq : Nat.card Q = 4) (χ : G →* (ZMod p)ˣ)
    (r : (χ.comp Q.subtype).range = χ.range) (h : Nat.card χ.range = 4) :
    ∃ b : G, orderOf b = 4 ∧ orderOf (χ b) = 4 := by
  let φ := χ.comp Q.subtype
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := φ.range)
  have ho : orderOf x.val = 4 :=
    (orderOf_submonoid (H := φ.range.toSubmonoid) x).trans
      (hx.trans (show Nat.card φ.range = 4 by unfold φ; rw [r,h]))
  obtain ⟨q,hq'⟩ := x.property
  have e : orderOf (φ q) = 4 := by rw [hq',ho]
  have lo := orderOf_map_dvd φ q
  rw [e] at lo
  have hi := orderOf_dvd_natCard q
  rw [hq] at hi
  exact ⟨q.val,(orderOf_submonoid (H := Q.toSubmonoid) q).trans (Nat.dvd_antisymm hi lo),e⟩

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Shared
