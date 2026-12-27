import Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Lattice
import Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers2.Counting
import Mathlib
namespace Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers2.Generators
open AddSubgroup
open Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Lattice
variable {n d : ℕ} [NeZero n]

def Formula (n : ℕ) := ∀ x : ZMod n, addOrderOf x = n / x.val.gcd n

lemma bez : Formula n := by
  intro x
  have e : zmultiples x = zmultiples ((x.val.gcd n : ℕ) : ZMod n) := by
    have h := zmultiples_zsmul_sup (1 : ZMod n) (x.val : ℤ) (n : ℤ)
    rw [show Int.gcd x.val n = x.val.gcd n from rfl] at h
    simpa [zsmul_eq_mul] using h
  have hd := Nat.gcd_dvd_right x.val n
  have h := card (Nat.div_dvd_of_dvd hd)
  rw [H, Nat.div_div_self hd (NeZero.ne n)] at h
  rw [← Nat.card_zmultiples, e, h]

lemma power : Formula n := by
  intro x
  have h := addOrderOf_nsmul (n := x.val) (1 : ZMod n)
  simpa [nsmul_eq_mul, ZMod.addOrderOf_one, Nat.gcd_comm] using h

lemma full (x : ZMod n) : zmultiples x = ⊤ ↔ addOrderOf x = n := by
  have h : Nat.card (ZMod n) = n := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [← Nat.card_zmultiples]
  exact ⟨fun e => by rw [e, AddSubgroup.card_top, h], fun e => eq_top_of_card_eq _ (e.trans h.symm)⟩

lemma crit (f : Formula n) (x : ZMod n) : zmultiples x = ⊤ ↔ x.val.gcd n = 1 := by
  rw [full, f, Nat.div_eq_self, or_iff_right (NeZero.ne n)]

lemma generators (f : Formula n) : Nat.card {x : ZMod n // zmultiples x = ⊤} = n.totient := by
  rw [Nat.totient_eq_card_lt_and_coprime]
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨x.val.val, ZMod.val_lt _, Nat.Coprime.symm ((crit f _).mp x.property)⟩
    invFun := fun j => ⟨↑j.val, (crit f _).mpr (by rw [ZMod.val_natCast_of_lt j.property.1]; exact j.property.2.symm)⟩
    left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val _)
    right_inv := fun j => Subtype.ext (ZMod.val_natCast_of_lt j.property.1) }

lemma species (hd : d ∣ n) (x : ZMod n) : addOrderOf x = d ↔ zmultiples x = H n d := by
  rw [← Nat.card_zmultiples]
  exact ⟨fun h => ((pull_back n).2.2.1 d |>.mp hd).unique h (card hd),
    fun h => by rw [h, card hd]⟩

lemma transport (hd : d ∣ n) : Nat.card {x : ZMod n // addOrderOf x = d} = d.totient := by
  let : NeZero d := ⟨(positive hd).ne'⟩
  let g : H n d := ⟨↑(n/d), mem_zmultiples _⟩
  have gen (y : H n d) : y ∈ zmultiples g := by
    obtain ⟨k,hk⟩ := mem_zmultiples_iff.mp (show y.val ∈ zmultiples ((n/d : ℕ) : ZMod n) from y.property)
    exact ⟨k, Subtype.ext hk⟩
  let e := zmodAddEquivOfGenerator gen (card hd)
  let f := (H n d).subtype.comp e.toAddMonoidHom
  have inj : Function.Injective f := (H n d).subtype_injective.comp e.injective
  rw [← generators (bez (n := d))]
  symm
  apply Nat.card_congr
  let F : {x : ZMod d // zmultiples x = ⊤} → {x : ZMod n // addOrderOf x = d} :=
    fun x => ⟨f x.val, (addOrderOf_injective f inj _).trans ((full _).mp x.property)⟩
  refine Equiv.ofBijective F ⟨fun x y h => Subtype.ext (inj (congrArg (fun z : {x : ZMod n // addOrderOf x = d} => z.val) h)), ?_⟩
  rintro ⟨y,hy⟩
  have mem : y ∈ H n d := by rw [← (species hd y).mp hy]; exact mem_zmultiples _
  obtain ⟨x,hx⟩ := e.surjective ⟨y,mem⟩
  have eq : f x = y := congrArg Subtype.val hx
  exact ⟨⟨x, (full _).mpr (by rw [← addOrderOf_injective f inj x, eq, hy])⟩, Subtype.ext eq⟩

def Result (n : ℕ) : Prop :=
  Formula n ∧
  (∀ x : ZMod n, zmultiples x = ⊤ ↔ x.val.gcd n = 1) ∧
  Nat.card {x : ZMod n // zmultiples x = ⊤} = n.totient ∧
  (∀ d, d ∣ n → Nat.card {x : ZMod n // addOrderOf x = d} = d.totient ∧
    ∀ x : ZMod n, addOrderOf x = d ↔ zmultiples x = H n d) ∧
  (∀ x : ZMod n, addOrderOf x ∣ n) ∧
  ∑ d ∈ n.divisors, d.totient = n

lemma package (f : Formula n)
    (count : ∀ d, d ∣ n → Nat.card {x : ZMod n // addOrderOf x = d} = d.totient) :
    Result n := by
  refine ⟨f, crit f, generators f, fun d h => ⟨count d h, species h⟩,
    fun x => by rw [f]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..), ?_⟩
  have eq := sum_card_addOrderOf_eq_card_nsmul_eq_zero (G := ZMod n) (NeZero.ne n)
  refine Eq.trans (Finset.sum_congr rfl ?_) (eq.trans ?_)
  · intro d hd
    rw [← count d (Nat.mem_divisors.mp hd).1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · simp [nsmul_eq_mul, ZMod.card]

theorem by_bezout (n : ℕ) [NeZero n] : Result n := package bez (fun _ => transport)

theorem by_power (n : ℕ) [NeZero n] : Result n := by
  apply package power
  intro d hd
  simp_rw [show ∀ x : ZMod n, addOrderOf x = n / x.val.gcd n from power]
  exact Counting.count n d (NeZero.pos n) hd
end Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers2.Generators
