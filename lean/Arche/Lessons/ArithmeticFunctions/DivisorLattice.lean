import Mathlib
import Arche.Lessons.ArithmeticFunctions.PosetInversion

namespace Arche.Lessons.ArithmeticFunctions.DivisorLattice
open Finset PosetInversion
noncomputable section

def c (i j : ℕ) : ℤ := (if i = j then 1 else 0) - (if i+1 = j then 1 else 0)

/-- nt.functions.divisor-lattice.proof (a), on any segment of the natural chain. -/
theorem chain {i j : ℕ} (h : i ≤ j) : mu i j = c i j := by
  symm
  apply uniqueRow i j (c i) _ j (right_mem_Icc.mpr h)
  intro t ht
  have l := (mem_Icc.mp ht).1
  by_cases e : i = t
  · subst t; simp [c]
  have s : i+1 ≤ t := by omega
  simp [c,sum_sub_distrib,l,s,e]

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]
  [LocallyFiniteOrder P] [LocallyFiniteOrder Q] [DecidableEq P] [DecidableEq Q]

/-- nt.functions.divisor-lattice.proof (b), rectangular interval sums. -/
theorem product [DecidableLE (P × Q)] (x y : P × Q) (h : x ≤ y) :
    mu x y = mu x.1 y.1 * mu x.2 y.2 := by
  symm
  refine uniqueRow x y (fun t => mu x.1 t.1 * mu x.2 t.2) ?_ y (right_mem_Icc.mpr h)
  intro t ht
  have l := (mem_Icc.mp ht).1
  rw [Icc_prod_def, sum_product]
  simp only [← mul_sum, ← sum_mul, row l.1, row l.2]
  simp [Prod.ext_iff, mul_ite, ite_and]
  split_ifs <;> rfl

-- An interval isomorphism expressed by its endpoint values, order reflection and coverage.
lemma transport {x y : P} (h : x ≤ y) (F : P → Q)
    (ord : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, F a ≤ F b ↔ a ≤ b)
    (onto : ∀ q ∈ Icc (F x) (F y), ∃ z ∈ Icc x y, F z = q) :
    mu x y = mu (F x) (F y) := by
  have hx := left_mem_Icc.mpr h
  have hy := right_mem_Icc.mpr h
  have inj (a) (ha : a ∈ Icc x y) (b) (hb : b ∈ Icc x y) (e : F a = F b) : a = b :=
    le_antisymm ((ord a ha b hb).mp e.le) ((ord b hb a ha).mp e.ge)
  symm
  refine uniqueRow x y (fun z => mu (F x) (F z)) ?_ y hy
  intro t ht
  obtain ⟨l,u⟩ := mem_Icc.mp ht
  have sub := Icc_subset_Icc le_rfl u (a₁ := x)
  have E : F x = F t ↔ x = t := ⟨inj x hx t ht,congrArg F⟩
  have R := row ((ord x hx t ht).mpr l)
  simp only [E] at R
  refine Eq.trans ?_ R
  refine sum_bij (fun z _ => F z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    exact mem_Icc.mpr ⟨(ord x hx z (sub hz)).mpr (mem_Icc.mp hz).1,
      (ord z (sub hz) t ht).mpr (mem_Icc.mp hz).2⟩
  · exact fun a ha b hb => inj a (sub ha) b (sub hb)
  · intro q hq
    obtain ⟨a,b⟩ := mem_Icc.mp hq
    obtain ⟨z,hz,rfl⟩ := onto q (mem_Icc.mpr ⟨a,b.trans ((ord t ht y hy).mpr u)⟩)
    exact ⟨z,mem_Icc.mpr ⟨(mem_Icc.mp hz).1,(ord z hz t ht).mp b⟩,rfl⟩

/-- nt.functions.divisor-lattice.proof (a), the chain with endpoints 0 and k. -/
theorem finiteChain {k : ℕ} (i j : Fin (k+1)) (h : i ≤ j) :
    mu i j = if j.val = i.val then 1 else if j.val = i.val+1 then -1 else 0 := by
  have H := transport h Fin.val (fun _ _ _ _ => Iff.rfl) (by
    intro q hq
    obtain ⟨l,u⟩ := mem_Icc.mp hq
    exact ⟨⟨q,lt_of_le_of_lt u j.isLt⟩,mem_Icc.mpr ⟨l,u⟩,rfl⟩)
  rw [H,chain (show i.val ≤ j.val from h)]
  unfold c
  split_ifs <;> omega

abbrev Vec := ℕ →₀ ℕ

lemma splitPrime (v : Vec) (p : ℕ) :
    mu (0 : Vec) v = c 0 (v p) * mu (0 : Vec) (v.erase p) := by
  let F : Vec → ℕ × Vec := fun a => (a p,a.erase p)
  have ord (a b : Vec) : F a ≤ F b ↔ a ≤ b := by
    constructor
    · intro h q
      by_cases e : p = q
      · subst q; exact h.1
      · simpa [F,Finsupp.erase_apply,e,Ne.symm e] using h.2 q
    · intro h
      refine ⟨h p,fun q => ?_⟩
      change a.erase p q ≤ b.erase p q
      simp only [Finsupp.erase_apply]
      split <;> simp [h q]
  have cover : ∀ q ∈ Icc (F 0) (F v), ∃ z ∈ Icc 0 v, F z = q := by
    rintro ⟨k,w⟩ hw
    have wp : w p = 0 := Nat.eq_zero_of_le_zero (by
      simpa [F] using (mem_Icc.mp hw).2.2 p)
    let z := w.update p k
    have E : F z = (k,w) := by
      apply Prod.ext
      · simp [F,z]
      · change z.erase p = w
        ext q
        by_cases e : p = q
        · subst q; simp [wp]
        · simp [z,Ne.symm e]
    exact ⟨z,mem_Icc.mpr ⟨bot_le,(ord z v).mp (by rw [E]; exact (mem_Icc.mp hw).2)⟩,E⟩
  rw [transport (show (0 : Vec) ≤ v from bot_le) F (fun a _ b _ => ord a b) cover,
    product _ _ ((ord 0 v).mpr bot_le)]
  simp [F,chain (Nat.zero_le _)]

lemma coordinates (v : Vec) :
    mu (0 : Vec) v = ∏ p ∈ v.support, c 0 (v p) := by
  by_cases h : v = 0
  · subst v; simp
  obtain ⟨p,hp⟩ := Finsupp.support_nonempty_iff.mpr h
  rw [splitPrime v p, coordinates (v.erase p), Finsupp.support_erase,
    ← mul_prod_erase _ _ hp]
  congr 1
  refine prod_congr rfl fun q hq => ?_
  rw [Finsupp.erase_ne (mem_erase.mp hq).1]
termination_by v.support.card
decreasing_by simp [Finsupp.support_erase, card_erase_lt_of_mem hp]

lemma evaluate {m : ℕ} (hm : m ≠ 0) :
    mu (0 : Vec) m.factorization = ArithmeticFunction.moebius m := by
  rw [coordinates]
  by_cases sq : Squarefree m
  · rw [ArithmeticFunction.moebius_apply_of_squarefree sq,
      ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hm).mpr sq,
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    have H (p) (hp : p ∈ m.factorization.support) : c 0 (m.factorization p) = -1 := by
      have a := Finsupp.mem_support_iff.mp hp
      have b := (Nat.squarefree_iff_factorization_le_one hm).mp sq p
      have e : m.factorization p = 1 := by omega
      simp [c,e]
    rw [prod_congr rfl H, prod_const, Nat.support_factorization]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree sq]
    rw [Nat.squarefree_iff_factorization_le_one hm] at sq
    push Not at sq
    obtain ⟨p,hp⟩ := sq
    apply prod_eq_zero (Finsupp.mem_support_iff.mpr (show m.factorization p ≠ 0 by omega))
    simp [c,show 0 ≠ m.factorization p by omega,show 1 ≠ m.factorization p by omega]

@[ext] structure D (N : ℕ) where
  val : ℕ
  mem : val ∈ N.divisors
deriving DecidableEq

variable {N : ℕ}
instance : PartialOrder (D N) where
  le a b := a.val ∣ b.val
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ a b := D.ext (Nat.dvd_antisymm a b)

instance : DecidableLE (D N) := fun a b => inferInstanceAs (Decidable (a.val ∣ b.val))
instance : Fintype (D N) := Fintype.ofEquiv (↥N.divisors)
  ⟨fun a => ⟨a.val,a.property⟩,fun a => ⟨a.val,a.mem⟩,fun _ => rfl,fun _ => rfl⟩
instance : LocallyFiniteOrder (D N) := by classical exact Fintype.toLocallyFiniteOrder
instance : LocallyFiniteOrderBot (D N) :=
  LocallyFiniteOrderBot.ofIic' _ (fun n => univ.filter (· ≤ n)) (by simp)

lemma positive (n : D N) : 0 < n.val := Nat.pos_of_mem_divisors n.mem

lemma quotient (d n : D N) (h : d ≤ n) : 0 < n.val / d.val :=
  Nat.div_pos (Nat.le_of_dvd (positive n) h) (positive d)

/-- nt.functions.divisor-lattice.proof (c), translation by d and prime coordinates. -/
theorem divisor (d n : D N) (h : d ≤ n) :
    mu d n = ArithmeticFunction.moebius (n.val/d.val) := by
  let F : D N → Vec := fun z => (z.val/d.val).factorization
  have base : F d = 0 := by simp [F]
  have ord (a) (ha : a ∈ Icc d n) (b) (hb : b ∈ Icc d n) : F a ≤ F b ↔ a ≤ b := by
    have da := (mem_Icc.mp ha).1
    have db := (mem_Icc.mp hb).1
    unfold F
    rw [Nat.factorization_le_iff_dvd (quotient d a da).ne' (quotient d b db).ne',
      ← Nat.mul_dvd_mul_iff_left (positive d), Nat.mul_div_cancel' (show d.val ∣ a.val from da),
      Nat.mul_div_cancel' (show d.val ∣ b.val from db)]
    rfl
  have onto : ∀ q ∈ Icc (F d) (F n), ∃ z ∈ Icc d n, F z = q := by
    intro q hq
    have le : q ≤ (n.val/d.val).factorization := (mem_Icc.mp hq).2
    let t := q.prod (· ^ ·)
    have ht : t ∈ (n.val/d.val).divisors := by
      rw [Nat.divisors_eq_image_Iic_factorization_prod_pow (quotient d n h).ne']
      exact mem_image.mpr ⟨q,mem_Iic.mpr le,rfl⟩
    have dn : d.val * t ∣ n.val := by
      have H := Nat.mul_dvd_mul_left d.val (Nat.dvd_of_mem_divisors ht)
      rwa [Nat.mul_div_cancel' (show d.val ∣ n.val from h)] at H
    let z : D N := ⟨d.val*t,Nat.mem_divisors.mpr
      ⟨dn.trans (Nat.dvd_of_mem_divisors n.mem),(Nat.mem_divisors.mp n.mem).2⟩⟩
    refine ⟨z,mem_Icc.mpr ⟨dvd_mul_right _ _,dn⟩,?_⟩
    change (d.val*t/d.val).factorization = q
    rw [Nat.mul_div_cancel_left _ (positive d)]
    exact Nat.factorization_prod_pow_eq_self_of_le_factorization le
  rw [transport h F ord onto,base]
  exact evaluate (quotient d n h).ne'

variable {A : Type*} [CommRing A]

lemma restrictSum (n : D N) (f : ℕ → A) :
    ∑ d ∈ Iic n, f d.val = ∑ d ∈ n.val.divisors, f d := by
  refine sum_bij (fun d _ => d.val) ?_ (fun _ _ _ _ e => D.ext e) ?_ (fun _ _ => rfl)
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨mem_Iic.mp hd,(positive n).ne'⟩
  · intro d hd
    have dn := Nat.dvd_of_mem_divisors hd
    exact ⟨⟨d,Nat.mem_divisors.mpr ⟨dn.trans (Nat.dvd_of_mem_divisors n.mem),
      (Nat.mem_divisors.mp n.mem).2⟩⟩,mem_Iic.mpr dn,rfl⟩

lemma restricted (N : ℕ) (f g : ℕ → A) :
    (∀ n : D N, g n.val = ∑ d ∈ n.val.divisors, f d) ↔
    (∀ n : D N, f n.val = ∑ d ∈ n.val.divisors,
      (ArithmeticFunction.moebius (n.val/d) : A) * g d) := by
  have E := inversion (fun n : D N => f n.val) (fun n => g n.val)
  simp only [restrictSum] at E
  refine E.trans (forall_congr' fun n => ?_)
  rw [← restrictSum n (fun d => (ArithmeticFunction.moebius (n.val/d) : A) * g d)]
  exact iff_of_eq (congrArg (f n.val = ·) (sum_congr rfl fun d hd => by
    rw [divisor d n (mem_Iic.mp hd)]))

/-- nt.functions.mobius.proof-divisors-as-an-ordered-set, specialize to N = n. -/
theorem viaOrder (f g : ℕ → A) :
    (∀ n : ℕ, 0 < n → g n = ∑ d ∈ n.divisors, f d) ↔
    (∀ n : ℕ, 0 < n → f n = ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n/d) : A) * g d) := by
  constructor
  · intro H n hn
    exact (restricted n f g).mp (fun d => H d.val (positive d))
      ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩⟩
  · intro H n hn
    exact (restricted n f g).mpr (fun d => H d.val (positive d))
      ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩⟩

end
end Arche.Lessons.ArithmeticFunctions.DivisorLattice
