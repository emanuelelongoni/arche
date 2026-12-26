import Mathlib
import Arche.Lessons.Loops.Degree

/-!
Two maps of the circle agree at least as often as their degrees differ.
-/

open scoped unitInterval Real
noncomputable section
namespace Arche.Lessons.Next.N4Turns.Coincidences
open Arche.Lessons.Loops Lifting Degree

lemma e_int_mul (n : ℤ) (t : ℝ) : e (n * t) = e t ^ n := by
  unfold e
  rw [← Circle.exp_zsmul]
  congr 1
  simp [mul_assoc]

/-- `top.loops.degree`: lifts can be subtracted. -/
lemma degree_div (f g : C(Circle,Circle)) : degree (f / g) = degree f - degree g := by
  have H := compute (f / g) (a := fun s => angle f s - angle g s) (by fun_prop)
    (fun s => by rw [esub,angle_spec,angle_spec]; rfl)
  have : (degree (f / g) : ℝ) = degree f - degree g := by linarith [delta f,delta g]
  exact_mod_cast this

/-- Step 1 for a positive difference `d` of the degrees. -/
lemma meet (f g : C(Circle,Circle)) (d : ℕ) (hd : degree f - degree g = d) :
    (d : ℕ∞) ≤ {z | f z = g z}.encard := by
  -- a lift of the quotient grows by `d`
  let h := angle (f / g)
  have grow : h 1 = h 0 + d := by
    have := delta (f / g)
    rw [degree_div,hd] at this
    push_cast at this
    linarith
  -- the `d` integers `k` with `h 0 ≤ k < h 0 + d`
  let K : Finset ℤ := Finset.Ico ⌈h 0⌉ (⌈h 0⌉ + d)
  have card : K.card = d := by simp [K]
  have range (k : ℤ) (hk : k ∈ K) : h 0 ≤ k ∧ (k : ℝ) < h 0 + d := by
    rw [Finset.mem_Ico] at hk
    refine ⟨Int.ceil_le.mp hk.1,?_⟩
    have := Int.lt_ceil.mp (show k - d < ⌈h 0⌉ by omega)
    push_cast at this
    linarith
  -- each of them is a value of the lift, at a time before the end
  have time (k : ℤ) (hk : k ∈ K) : ∃ s : I, h s = k ∧ s ≠ 1 := by
    obtain ⟨lo,hi⟩ := range k hk
    obtain ⟨s,-,hs⟩ := intermediate_value_Icc (zero_le_one : (0:I) ≤ 1) h.continuous.continuousOn
      (show (k:ℝ) ∈ Set.Icc (h 0) (h 1) from ⟨lo,by rw [grow]; exact hi.le⟩)
    refine ⟨s,hs,?_⟩
    rintro rfl
    linarith
  choose! s hs s1 using time
  -- the points `e (s k)` are different
  have inj : Set.InjOn (fun k => lap (s k)) K := by
    intro k hk k' hk' H
    obtain ⟨n,hn⟩ := (integral (a := (s k : ℝ) - s k')).mp
      (by rw [esub,show e (s k) = e (s k') from H,div_self'])
    have lt := lt_of_le_of_ne (s k).property.2 (fun q => s1 k hk (Subtype.ext q))
    have lt' := lt_of_le_of_ne (s k').property.2 (fun q => s1 k' hk' (Subtype.ext q))
    have a : (-1 : ℝ) < n := by linarith [(s k).property.1]
    have b : (n : ℝ) < 1 := by linarith [(s k').property.1]
    have : -1 < n := by exact_mod_cast a
    have : n < 1 := by exact_mod_cast b
    obtain rfl : n = 0 := by omega
    have same : s k = s k' := Subtype.ext (by simpa [sub_eq_zero] using hn)
    have := (hs k hk).symm.trans ((congrArg h same).trans (hs k' hk'))
    exact_mod_cast this
  have maps : Set.MapsTo (fun k => lap (s k)) K {z | f z = g z} := by
    intro k hk
    have H := angle_spec (f / g) (s k)
    rw [show angle (f / g) (s k) = k from hs k hk,integral.mpr ⟨k,rfl⟩] at H
    exact div_eq_one.mp H.symm
  have := Set.encard_le_encard_of_injOn maps inj
  rwa [Set.encard_coe_eq_coe_finsetCard,card] at this

/-- Step 1. We may exchange `f` and `g`. -/
lemma step1 (f g : C(Circle,Circle)) :
    ((degree f - degree g).natAbs : ℕ∞) ≤ {z | f z = g z}.encard := by
  rcases le_total (degree g) (degree f) with h | h
  · exact meet f g _ (by omega)
  · have := meet g f (degree f - degree g).natAbs (by omega)
    simpa only [eq_comm] using this

/-- The solutions of `z ^ k = 1` are the `k` powers of `e (1/k)`. -/
lemma roots (k : ℕ) (hk : 0 < k) :
    {z : Circle | z ^ k = 1} = (fun j : ℕ => e (1 / k) ^ j) '' (Finset.range k : Set ℕ) ∧
    Set.InjOn (fun j : ℕ => e (1 / k) ^ j) (Finset.range k : Set ℕ) := by
  have pos : (0:ℝ) < k := by exact_mod_cast hk
  have pow (j : ℕ) : e (1 / k) ^ j = e (j / k) := by
    have := e_int_mul j (1 / k)
    rw [zpow_natCast] at this
    rw [← this]
    congr 1
    push_cast
    ring
  have one : e (1 / k) ^ k = 1 := by rw [pow,div_self pos.ne',e1]
  constructor
  · ext z
    constructor
    · intro hz
      -- write `z = e x`; then `k x` is an integer `m`
      have hx : e ((k:ℤ) * ell z) = 1 := by
        rw [e_int_mul,sectionE,zpow_natCast]; exact hz
      obtain ⟨m,hm⟩ := integral.mp hx
      have hz' : z = e (1 / k) ^ m := by
        rw [← e_int_mul,← sectionE z,← hm]
        congr 1
        push_cast
        field_simp
      have hk' : (0:ℤ) < k := by exact_mod_cast hk
      refine ⟨(m % k).toNat,?_,?_⟩
      · have := Int.emod_lt_of_pos m hk'
        have := Int.emod_nonneg m hk'.ne'
        simp only [Finset.coe_range,Set.mem_Iio]
        omega
      · change e (1 / k) ^ (m % k).toNat = z
        rw [← zpow_natCast,Int.toNat_of_nonneg (Int.emod_nonneg m hk'.ne'),hz']
        conv_rhs => rw [← Int.emod_add_mul_ediv m k,zpow_add,zpow_mul,zpow_natCast _ k,one,
          one_zpow,mul_one]
    · rintro ⟨j,-,rfl⟩
      change (e (1 / k) ^ j) ^ k = 1
      rw [← pow_mul,mul_comm,pow_mul,one,one_pow]
  · intro i hi j hj H
    simp only [Finset.coe_range,Set.mem_Iio] at hi hj
    dsimp only at H
    rw [pow,pow] at H
    obtain ⟨n,hn⟩ := (integral (a := (i:ℝ)/k - j/k)).mp (by rw [esub,H,div_self'])
    rw [← sub_div,div_eq_iff pos.ne'] at hn
    have hn' : (i:ℤ) - j = n * k := by exact_mod_cast hn
    have : n < 1 := by by_contra! q; nlinarith
    have : -1 < n := by by_contra! q; nlinarith
    obtain rfl : n = 0 := by omega
    omega

/-- Step 2. -/
lemma step2 (m n : ℤ) (h : m ≠ n) :
    {z : Circle | z ^ m = z ^ n}.encard = ((m - n).natAbs : ℕ∞) := by
  have eq : {z : Circle | z ^ m = z ^ n} = {z | z ^ (m - n).natAbs = 1} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    rw [← div_eq_one,div_eq_mul_inv,← zpow_sub,← zpow_natCast]
    rcases Int.natAbs_eq (m - n) with q | q
    · rw [← q]
    · conv_lhs => rw [q,zpow_neg,inv_eq_one]
  obtain ⟨r,i⟩ := roots (m - n).natAbs (by omega)
  rw [eq,r,i.encard_image,Set.encard_coe_eq_coe_finsetCard,Finset.card_range]

/-- `top.turns.coincidences.proof`. Two continuous maps of the circle agree in at least
`|deg f - deg g|` points, and `z ^ m` and `z ^ n` agree in exactly `|m - n|` points if `m ≠ n`. -/
theorem coincidences :
    (∀ f g : C(Circle,Circle),
      ((degree f - degree g).natAbs : ℕ∞) ≤ {z | f z = g z}.encard) ∧
    ∀ m n : ℤ, m ≠ n → {z : Circle | z ^ m = z ^ n}.encard = ((m - n).natAbs : ℕ∞) :=
  ⟨step1,step2⟩

end Arche.Lessons.Next.N4Turns.Coincidences
