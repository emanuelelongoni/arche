import Mathlib

namespace Arche.Lessons.Matchings.Mobius
open Finset IncidenceAlgebra
variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [LocallyFiniteOrderBot P]
  [DecidableEq P] [DecidableLE P]
local notation "A" => IncidenceAlgebra ℤ P
local notation "Z" => (zeta ℤ : A)
local notation "B" => (1 - Z)

-- Split a strict chain at its penultimate point.
def chains (y : P) : ℕ → P → ℕ
  | 0, x => if y = x then 1 else 0
  | k+1, x => ∑ z ∈ Icc y x, if z = x then 0 else chains y k z

omit [LocallyFiniteOrderBot P] in
lemma signed (k : ℕ) (y x : P) : (B ^ k) y x = (-1 : ℤ)^k * chains y k x := by
  induction k generalizing x with
  | zero => simp [chains]
  | succ k ih =>
    rw [pow_succ, IncidenceAlgebra.mul_apply, chains, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have l := (mem_Icc.mp hz).2
    by_cases h : z = x
    · simp [h]
    simp [IncidenceAlgebra.sub_apply,h,l,ih,pow_succ]


lemma vanish (k : ℕ) (y x : P) (h : (Iic x).card ≤ k) : (B ^ k) y x = 0 := by
  induction k generalizing x with
  | zero =>
    have := card_pos.mpr (show (Iic x).Nonempty from ⟨x,mem_Iic.mpr le_rfl⟩)
    omega
  | succ k ih =>
    rw [pow_succ, IncidenceAlgebra.mul_apply]
    apply sum_eq_zero
    intro z hz
    by_cases e : z = x
    · simp [e]
    have lt := card_lt_card (Iic_ssubset_Iic.mpr (lt_of_le_of_ne (mem_Icc.mp hz).2 e))
    rw [ih z (by omega),zero_mul]

def series : A :=
  ⟨fun y x => ∑ k ∈ range (Iic x).card, (B ^ k) y x,
    fun _ _ h => sum_eq_zero fun _ _ => apply_eq_zero_of_not_le h _⟩

lemma truncate (y x : P) (m : ℕ) (h : (Iic x).card ≤ m) :
    series y x = (∑ k ∈ range m, B ^ k) y x := by
  let ev : A →+ ℤ := {toFun := fun f => f y x, map_zero' := rfl, map_add' := by intros; rfl}
  change _ = ev _
  rw [map_sum]
  exact sum_subset (range_mono h) fun k _ hk => vanish k y x (le_of_not_gt (mt mem_range.mpr hk))

lemma inverse : series * Z = 1 ∧ Z * series = 1 := by
  have e : Z = 1 - B := (sub_sub_cancel _ _).symm
  constructor
  · ext y x
    let m := (Iic x).card
    calc
      _ = ((∑ k ∈ range m, B ^ k) * Z) y x := by
        rw [IncidenceAlgebra.mul_apply,IncidenceAlgebra.mul_apply]
        exact sum_congr rfl fun z hz => congrArg (· * Z z x)
          (truncate y z m (card_le_card (Iic_subset_Iic.mpr (mem_Icc.mp hz).2)))
      _ = _ := by
        have g := geom_sum_mul_neg B m
        rw [← e] at g
        rw [g,IncidenceAlgebra.sub_apply,vanish m y x le_rfl,sub_zero]
  · ext y x
    let m := (Iic x).card
    calc
      _ = (Z * ∑ k ∈ range m, B ^ k) y x := by
        rw [IncidenceAlgebra.mul_apply,IncidenceAlgebra.mul_apply]
        exact sum_congr rfl fun z _ => congrArg (Z y z * ·) (truncate z x m le_rfl)
      _ = _ := by
        have g := mul_neg_geom_sum B m
        rw [← e] at g
        rw [g,IncidenceAlgebra.sub_apply,vanish m y x le_rfl,sub_zero]

variable {G : Type*} [AddCommGroup G]
def act (a : A) (f : P → G) (x : P) := ∑ y ∈ Iic x, a y x • f y

omit [DecidableEq P] [DecidableLE P] in
lemma compose (a b : A) (f : P → G) (x : P) :
    act b (act a f) x = act (a*b) f x := by
  simp only [act,IncidenceAlgebra.mul_apply,sum_smul,smul_sum,mul_comm (a _ _) (b _ _),mul_smul,sum_sigma']
  apply sum_nbij' (fun ⟨y,z⟩ => ⟨z,y⟩) (fun ⟨z,y⟩ => ⟨y,z⟩) <;>
    simp <;> aesop (add unsafe le_trans)

/-- comb.order.mobius.proof. Both products, uniqueness, chain expansion and group inversion. -/
theorem inversion :
    (∃! a : A, a * Z = 1) ∧ series * Z = 1 ∧ Z * series = 1 ∧
    (∀ y x : P, series y x = ∑ k ∈ range (Iic x).card, (-1 : ℤ)^k * chains y k x) ∧
    ∀ f g : P → G, (∀ x, f x = ∑ y ∈ Iic x, g y) ↔
      (∀ x, g x = ∑ y ∈ Iic x, series y x • f y) := by
  obtain ⟨l,r⟩ := inverse (P := P)
  refine ⟨⟨series,l,fun a ha => ?_⟩,l,r,fun y x => by simp [series,signed],?_⟩
  · calc
      a = a * (Z * series) := by rw [r,mul_one]
      _ = series := by rw [← mul_assoc,ha,one_mul]
  have unit : ∀ (f : P → G) x, act 1 f x = f x := by
    intro f x
    simp [act,ite_smul]
  have summ : ∀ (g : P → G) x, act Z g x = ∑ y ∈ Iic x, g y := by
    intro g x
    exact sum_congr rfl fun y h => by simp [mem_Iic.mp h]
  intro f g
  simp_rw [← summ g]
  change (∀ x, f x = act Z g x) ↔ ∀ x, g x = act series f x
  constructor
  · intro h x
    rw [funext h,compose,r,unit]
  · intro h x
    rw [funext h,compose,l,unit]


lemma parity {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : ℤ)^t.card = if s = ∅ then 1 else 0 := by
  classical
  simpa [zero_pow_eq] using (prod_one_add (f := fun _ => (-1 : ℤ)) s).symm

/-- comb.order.eg-mobius. The Boolean formula satisfies the defining interval sums. -/
theorem subsets {α : Type*} [DecidableEq α] (a b : Finset α) (h : a ⊆ b) :
    ∑ c ∈ Icc a b, (-1 : ℤ)^(c \ a).card = if a = b then 1 else 0 := by
  have e : b \ a = ∅ ↔ a = b := by rw [sdiff_eq_empty_iff_subset]; exact
    ⟨fun l => Subset.antisymm h l,fun l => l ▸ Subset.rfl⟩
  simp only [← e]
  rw [← parity]
  apply sum_nbij' (· \ a) (a ∪ ·)
  · intro c hc
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_Icc.mp hc).2 Subset.rfl)
  · intro c hc
    exact mem_Icc.mpr ⟨subset_union_left,union_subset h ((mem_powerset.mp hc).trans sdiff_subset)⟩
  · intro c hc
    exact union_sdiff_of_subset (mem_Icc.mp hc).1
  · intro c hc
    have := mem_powerset.mp hc
    ext x
    simp only [mem_sdiff,mem_union]
    grind
  · intros; rfl

open Nat in
/-- comb.order.eg-mobius. Divide the interval by d and sum the squarefree signs over divisors. -/
theorem divisors (m : ℕ) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, if Squarefree d then (-1 : ℤ)^d.primeFactors.card else 0) =
      if m = 1 then 1 else 0 := by
  have e : m.primeFactors = ∅ ↔ m = 1 := by simp [primeFactors_eq_empty,hm]
  simp only [← e]
  rw [← parity, ← sum_filter]
  have sub : ∀ s ∈ m.primeFactors.powerset, (∏ p ∈ s, p) ∣ ∏ p ∈ m.primeFactors, p :=
    fun s hs => prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs)
  have inv : ∀ s ∈ m.primeFactors.powerset, (∏ p ∈ s, p).primeFactors = s :=
    fun _ hs => primeFactors_prod fun _ hp => prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  apply sum_nbij' Nat.primeFactors (fun s => ∏ p ∈ s, p)
  · intro d hd
    exact mem_powerset.mpr (primeFactors_mono (dvd_of_mem_divisors (mem_filter.mp hd).1) hm)
  · intro s hs
    exact mem_filter.mpr ⟨mem_divisors.mpr ⟨dvd_trans (sub s hs) m.prod_primeFactors_dvd,hm⟩,
      m.squarefree_prod_primeFactors.squarefree_of_dvd (sub s hs)⟩
  · exact fun _ hd => prod_primeFactors_of_squarefree (mem_filter.mp hd).2
  · exact inv
  · intros; rfl

/-- comb.order.eg-mobius. Interior of the divisor interval and its chain signs. -/
theorem six : (6 : ℕ).properDivisors.erase 1 = {2,3} ∧ ¬(2 ∣ (3 : ℕ)) ∧ ¬(3 ∣ (2 : ℕ)) ∧
    (-1 + ((6 : ℕ).properDivisors.erase 1).card : ℤ) = (-1)^2 ∧ (-1 : ℤ)^2 = 1 := by
  decide

/-- comb.order.eg-mobius. The original interval, before rescaling by its lower endpoint. -/
theorem interval (d n : ℕ) (hn : n ≠ 0) (hd : d ∣ n) :
    (∑ z ∈ n.divisors.filter (d ∣ ·), if Squarefree (z/d) then
      (-1 : ℤ)^(z/d).primeFactors.card else 0) = if d = n then 1 else 0 := by
  obtain ⟨m,rfl⟩ := hd
  obtain ⟨hd',hm⟩ := mul_ne_zero_iff.mp hn
  have pos := Nat.pos_of_ne_zero hd'
  have e : d = d*m ↔ m = 1 := by rw [eq_comm,mul_eq_left₀ hd']
  simp only [e]
  rw [← divisors m hm]
  apply sum_nbij' (· / d) (d * ·)
  · intro z hz
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    apply Nat.mem_divisors.mpr
    refine ⟨(Nat.mul_dvd_mul_iff_left pos).mp ?_,hm⟩
    rw [Nat.mul_div_cancel' h']
    exact Nat.dvd_of_mem_divisors h
  · intro z hz
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left d (Nat.dvd_of_mem_divisors hz),hn⟩,dvd_mul_right ..⟩
  · exact fun _ h => Nat.mul_div_cancel' (mem_filter.mp h).2
  · exact fun _ _ => Nat.mul_div_cancel_left _ pos
  · intros; rfl


/-- comb.order.eg-mobius. Both interval identities and the chains from one to six. -/
theorem examples {α : Type*} [DecidableEq α] :
    (∀ a b : Finset α, a ⊆ b →
      ∑ c ∈ Icc a b, (-1 : ℤ)^(c \ a).card = if a = b then 1 else 0) ∧
    (∀ d n : ℕ, n ≠ 0 → d ∣ n →
      (∑ z ∈ n.divisors.filter (d ∣ ·), if Squarefree (z/d) then
        (-1 : ℤ)^(z/d).primeFactors.card else 0) = if d = n then 1 else 0) ∧
    (6 : ℕ).properDivisors.erase 1 = {2,3} ∧ ¬(2 ∣ (3 : ℕ)) ∧ ¬(3 ∣ (2 : ℕ)) ∧
    (-1 + ((6 : ℕ).properDivisors.erase 1).card : ℤ) = (-1)^2 ∧ (-1 : ℤ)^2 = 1 :=
  ⟨subsets,interval,six⟩

end Arche.Lessons.Matchings.Mobius
