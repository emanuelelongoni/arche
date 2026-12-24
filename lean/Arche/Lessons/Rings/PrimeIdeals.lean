import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Arche.PrimeIdeals
open Ideal
noncomputable section
variable {R : Type*} [CommRing R]

theorem quotient (I : Ideal R) : IsDomain (R ⧸ I) ↔ I.IsPrime := by
  constructor
  · intro h
    let : IsDomain (R ⧸ I) := h
    refine ⟨Ideal.Quotient.zero_ne_one_iff.mp zero_ne_one, ?_⟩
    intro x y he
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul] at he
    rwa [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem,
      ← mul_eq_zero]
  · intro h
    let : Nontrivial (R ⧸ I) :=
      ⟨0,1,Ideal.Quotient.zero_ne_one_iff.mpr h.ne_top⟩
    have nd : NoZeroDivisors (R ⧸ I) := by
      constructor
      intro x y
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem,
        Ideal.Quotient.eq_zero_iff_mem]
      exact h.mem_or_mem
    exact NoZeroDivisors.to_isDomain _

theorem zero : IsDomain R ↔ (⊥ : Ideal R).IsPrime := by
  constructor
  · intro h
    let : IsDomain R := h
    refine ⟨(Ideal.ne_top_iff_one _).mpr (by simp),?_⟩
    simp
  intro h
  let : Nontrivial R := ⟨1,0,fun e => h.one_notMem (Ideal.mem_bot.mpr e)⟩
  have nd : NoZeroDivisors R :=
    ⟨fun {_ _} he => (h.mem_or_mem (Ideal.mem_bot.mpr he)).imp Ideal.mem_bot.mp Ideal.mem_bot.mp⟩
  exact NoZeroDivisors.to_isDomain _

theorem maximal (M : Ideal R) (h : M.IsMaximal) : M.IsPrime := by
  have hf := (Ideal.Quotient.maximal_ideal_iff_isField_quotient M).mp h
  let := hf.toField
  exact (quotient M).mp (inferInstance : IsDomain (R ⧸ M))

theorem complement (P : Ideal R) :
    P.IsPrime ↔ 1 ∉ P ∧ ∀ x y : R, x ∉ P → y ∉ P → x*y ∉ P := by
  refine ⟨fun hp => ⟨hp.one_notMem, fun x y hx hy h => (hp.mem_or_mem h).elim hx hy⟩,?_⟩
  rintro ⟨h,c⟩
  refine ⟨(P.ne_top_iff_one).mpr h,?_⟩
  intro x y he
  by_cases hx : x ∈ P
  · exact Or.inl hx
  exact Or.inr (Classical.byContradiction fun hy => c x y hx hy he)

theorem whole (R : Type*) [CommRing R] :
    (∀ x y : R, x*y ∈ (⊤ : Ideal R) → x ∈ (⊤ : Ideal R) ∨ y ∈ (⊤ : Ideal R)) ∧
    (∀ I J : Ideal R, I*J ≤ ⊤ → I ≤ ⊤ ∨ J ≤ ⊤) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ f : Fin n → Ideal R, ∏ i, f i ≤ ⊤ → ∃ i, f i ≤ ⊤) ∧
    ¬ (⊤ : Ideal R).IsPrime ∧ ¬ IsDomain (R ⧸ (⊤ : Ideal R)) := by
  have np : ¬ (⊤ : Ideal R).IsPrime := fun h => h.ne_top rfl
  exact ⟨fun _ _ _ => Or.inl trivial,fun _ _ _ => Or.inl le_top,
    fun _ hn _ _ => ⟨⟨0,by omega⟩,le_top⟩,np,fun h => np ((quotient _).mp h)⟩

theorem preimage {S : Type*} [CommRing S] (f : R →+* S) (P : Ideal S)
    (hp : P.IsPrime) : (P.comap f).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).mpr ?_,?_⟩
  · change f 1 ∉ P
    rw [map_one]
    exact hp.one_notMem
  intro a b
  change f (a*b) ∈ P → f a ∈ P ∨ f b ∈ P
  rw [map_mul]
  exact hp.mem_or_mem

theorem transport (I J : Ideal R) (h : I ≤ J) :
    J.IsPrime ↔ (J.map (Ideal.Quotient.mk I)).IsPrime := by
  let π := Ideal.Quotient.mk I
  have test (x : R) : π x ∈ J.map π ↔ x ∈ J := Ideal.mem_quotient_iff_mem h
  constructor
  · intro hp
    refine ⟨(Ideal.ne_top_iff_one _).mpr ?_,?_⟩
    · rw [← map_one π,test]
      exact hp.one_notMem
    intro x y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    change π a * π b ∈ J.map π → π a ∈ J.map π ∨ π b ∈ J.map π
    rw [← map_mul,test,test,test]
    exact hp.mem_or_mem
  intro hp
  refine ⟨(J.ne_top_iff_one).mpr ?_,?_⟩
  · rw [← test,map_one]
    exact hp.one_notMem
  intro a b
  rw [← test,← test,← test,map_mul]
  exact hp.mem_or_mem

theorem chain (s : Set (Ideal R)) (ne : s.Nonempty)
    (pr : ∀ I ∈ s, Ideal.IsPrime I) (ord : ∀ I ∈ s, ∀ J ∈ s, I ≤ J ∨ J ≤ I) :
    (sInf s).IsPrime := by
  obtain ⟨K,hK⟩ := ne
  refine ⟨(Ideal.ne_top_iff_one _).mpr (fun h => (pr K hK).one_notMem
    (Ideal.mem_sInf.mp h hK)), ?_⟩
  intro a b hab
  by_cases ha : a ∈ sInf s
  · exact Or.inl ha
  right
  rw [Ideal.mem_sInf] at ha
  push Not at ha
  obtain ⟨I,hI,hi⟩ := ha
  have hb := ((pr I hI).mem_or_mem (Ideal.mem_sInf.mp hab hI)).resolve_left hi
  refine Ideal.mem_sInf.mpr ?_
  intro J hJ
  rcases ord I hI J hJ with h|h
  · exact h hb
  exact ((pr J hJ).mem_or_mem (Ideal.mem_sInf.mp hab hJ)).resolve_left (fun e => hi (h e))

theorem descending (f : ℕ → Ideal R) (pr : ∀ i, (f i).IsPrime) (h : Antitone f) :
    (⨅ i, f i).IsPrime := by
  rw [← sInf_range]
  apply chain _ (Set.range_nonempty _)
  · rintro _ ⟨i,rfl⟩
    exact pr i
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (le_total i j).symm.imp (fun e => h e) (fun e => h e)

theorem extract {ι : Type*} (P : Ideal R) (hp : P.IsPrime)
    (s : Finset ι) (I : ι → Ideal R) (h : s.prod I ≤ P) :
    ∃ i ∈ s, I i ≤ P := by
  classical
  by_contra fail
  have pick (i : ι) : ∃ a : R, a ∈ I i ∧ (i ∈ s → a ∉ P) := by
    by_cases hi : i ∈ s
    · have hnot : ¬ I i ≤ P := fun e => fail ⟨i,hi,e⟩
      obtain ⟨a,ha,na⟩ := Set.not_subset.mp hnot
      exact ⟨a,ha,fun _ => na⟩
    exact ⟨0,(I i).zero_mem,fun e => (hi e).elim⟩
  choose x hx outside using pick
  have inside : s.prod x ∈ P := h (Ideal.prod_mem_prod fun i _ => hx i)
  have no (u : Finset ι) (hu : u ⊆ s) : u.prod x ∉ P := by
    induction u using Finset.induction_on with
    | empty => simpa using hp.one_notMem
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi]
      exact (complement P).mp hp |>.2 _ _ (outside i (hu (Finset.mem_insert_self _ _)))
        (ih (Finset.Subset.trans (Finset.subset_insert _ _) hu))
  exact no s (by rfl) inside

theorem products (P : Ideal R) (proper : P ≠ ⊤) :
    (P.IsPrime ↔ ∀ I J : Ideal R, I*J ≤ P → I ≤ P ∨ J ≤ P) ∧
    (P.IsPrime ↔ ∀ n : ℕ, 2 ≤ n → ∀ f : Fin n → Ideal R,
      ∏ i, f i ≤ P → ∃ i, f i ≤ P) := by
  have two (h : ∀ I J : Ideal R, I*J ≤ P → I ≤ P ∨ J ≤ P) : P.IsPrime := by
    refine ⟨proper,?_⟩
    intro x y he
    have le : span {x} * span {y} ≤ P := by
      rw [span_singleton_mul_span_singleton,span_singleton_le_iff_mem]
      exact he
    exact (h _ _ le).imp (P.span_singleton_le_iff_mem.mp) (P.span_singleton_le_iff_mem.mp)
  have many (hp : P.IsPrime) (n : ℕ) (_ : 2 ≤ n) (I : Fin n → Ideal R)
      (h : ∏ i, I i ≤ P) : ∃ i, I i ≤ P := by
    obtain ⟨i,_,e⟩ := extract P hp Finset.univ I h
    exact ⟨i,e⟩
  have pair (h : ∀ n : ℕ, 2 ≤ n → ∀ f : Fin n → Ideal R,
      ∏ i, f i ≤ P → ∃ i, f i ≤ P) (I J : Ideal R) (le : I*J ≤ P) :
      I ≤ P ∨ J ≤ P := by
    let f : Fin 2 → Ideal R := fun i => if i = 0 then I else J
    obtain ⟨i,hi⟩ := h 2 le_rfl f (by simpa [f,Fin.prod_univ_two])
    by_cases e : i = 0
    · exact Or.inl (by simpa [f,e] using hi)
    exact Or.inr (by simpa [f,e] using hi)
  exact ⟨⟨fun hp => pair (many hp),two⟩,⟨many,fun h => two (pair h)⟩⟩

theorem intersections {ι : Type*} (P : Ideal R) (hp : P.IsPrime)
    (s : Finset ι) (I : ι → Ideal R) :
    (s.inf I ≤ P → ∃ i ∈ s, I i ≤ P) ∧
    (s.inf I = P → ∃ i ∈ s, I i = P) := by
  have h (e : s.inf I ≤ P) := extract P hp s I (Ideal.prod_le_inf.trans e)
  refine ⟨h,fun e => ?_⟩
  obtain ⟨i,hi,le⟩ := h e.le
  exact ⟨i,hi,le.antisymm (e ▸ Finset.inf_le hi)⟩

theorem radicalPrime (P : Ideal R) (hp : P.IsPrime) : P.radical = P := by
  ext x
  rw [Ideal.mem_radical_iff]
  constructor
  · rintro ⟨n,h⟩
    induction n with
    | zero => rw [pow_zero] at h; exact (hp.one_notMem h).elim
    | succ n ih => rw [pow_succ] at h; exact (hp.mem_or_mem h).elim ih id
  exact fun h => ⟨1,by simpa using h⟩

theorem fieldKernel {S : Type*} [Field S] (f : R →+* S) : (RingHom.ker f).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).mpr ?_,?_⟩
  · simp
  intro x y
  simp [map_mul]

theorem integers (n : ℕ) (pos : 0 < n) :
    (span {(n : ℤ)}).IsPrime ↔ n.Prime := by
  constructor
  · intro hp
    have ne : n ≠ 1 := by
      intro h
      subst n
      exact hp.one_notMem (by simp)
    refine Nat.prime_def.mpr ⟨by omega,?_⟩
    intro a ha
    obtain ⟨b,e⟩ := ha
    have ab : (a : ℤ)*b ∈ span {(n : ℤ)} := by rw [← Nat.cast_mul,← e]; exact subset_span (by simp)
    rcases hp.mem_or_mem ab with h|h
    · have hna : n ∣ a := by exact_mod_cast Ideal.mem_span_singleton.mp h
      exact Or.inr (Nat.dvd_antisymm ⟨b,e⟩ hna)
    · have hnb : n ∣ b := by exact_mod_cast Ideal.mem_span_singleton.mp h
      have be := Nat.dvd_antisymm (show b ∣ n from ⟨a,by rw [mul_comm]; exact e⟩) hnb
      rw [be] at e
      exact Or.inl (Nat.eq_of_mul_eq_mul_right pos (by simpa using e.symm))
  intro hn
  have hp := Nat.prime_iff_prime_int.mp hn
  refine ⟨(Ideal.ne_top_iff_one _).mpr ?_,?_⟩
  · rw [Ideal.mem_span_singleton]
    exact hp.not_dvd_one
  intro a b
  simp only [Ideal.mem_span_singleton]
  exact hp.dvd_or_dvd

theorem signed (m : ℤ) (hm : m ≠ 0) : (span {m}).IsPrime ↔ m.natAbs.Prime := by
  have e : span {m} = span {(m.natAbs : ℤ)} := by
    ext x
    simp [Ideal.mem_span_singleton]
  rw [e]
  exact integers _ (Int.natAbs_pos.mpr hm)

theorem negativeTwo : (span {(-2 : ℤ)}).IsPrime ∧ ¬ 1 < (-2 : ℤ) := by
  have e : span {(-2 : ℤ)} = span {(2 : ℤ)} := by
    ext x; simp [Ideal.mem_span_singleton]
  rw [e]
  exact ⟨by simpa using (integers 2 (by decide)).mpr Nat.prime_two,by decide⟩

theorem failsMeet :
    (span {(2 : ℤ)}).IsPrime ∧ (span {(3 : ℤ)}).IsPrime ∧
    ¬ (span {(2 : ℤ)} ⊓ span {(3 : ℤ)}).IsPrime := by
  refine ⟨by simpa using (integers 2 (by decide)).mpr Nat.prime_two,
    by simpa using (integers 3 (by decide)).mpr Nat.prime_three,?_⟩
  intro hp
  have h := hp.mem_or_mem (x := 2) (y := 3) (by norm_num [Ideal.mem_span_singleton])
  norm_num [Ideal.mem_span_singleton] at h

def g : GaussianInt := ⟨1,1⟩

theorem gaussian : (span {g}).IsPrime := by
  have evenNorm (z : GaussianInt) (h : z ∈ span {g}) : Even z.norm := by
    obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [Zsqrtd.norm_mul]
    exact Int.even_mul.mpr (Or.inl (by decide))
  have back (z : GaussianInt) (h : Even z.norm) : z ∈ span {g} := by
    have eq : z.norm = z.re^2 + z.im^2 := by rw [Zsqrtd.norm_def]; ring
    rw [eq,Int.even_add,Int.even_pow,Int.even_pow] at h
    have par : Even z.re ↔ Even z.im := by simpa using h
    obtain ⟨n,hn⟩ := Int.even_add.mpr par
    obtain ⟨m,hm⟩ := Int.even_sub.mpr par
    apply Ideal.mem_span_singleton.mpr
    refine ⟨⟨n,-m⟩,Zsqrtd.ext ?_ ?_⟩
    · change z.re = 1*n + (-1)*1*(-m)
      omega
    · change z.im = 1*(-m) + 1*n
      omega
  refine ⟨(Ideal.ne_top_iff_one _).mpr (fun e => ?_),?_⟩
  · have h := evenNorm 1 e
    simp at h
  intro a b he
  have h := evenNorm _ he
  rw [Zsqrtd.norm_mul,Int.even_mul] at h
  exact h.imp (back a) (back b)

open Polynomial in
theorem indeterminate :
    let I : Ideal ℤ[X] := span {X}
    let J : Ideal ℤ[X] := span {2,X}
    I.IsPrime ∧ I < J ∧ J ≠ ⊤ ∧ ¬ I.IsMaximal := by
  intro I J
  have test (p : ℤ[X]) : p ∈ I ↔ constantCoeff p = 0 := by
    rw [show I = span {X} from rfl,Ideal.mem_span_singleton,X_dvd_iff]
    rfl
  have primeI : I.IsPrime := by
    refine ⟨(I.ne_top_iff_one).mpr (by rw [test,map_one]; decide),?_⟩
    intro p q
    rw [test,test,test,map_mul]
    exact eq_zero_or_eq_zero_of_mul_eq_zero
  have le : I ≤ J := (Ideal.span_singleton_le_iff_mem J).mpr (subset_span (by simp))
  have mem : (2 : ℤ[X]) ∈ J := subset_span (by simp)
  have miss : (2 : ℤ[X]) ∉ I := by rw [test]; norm_num
  have proper : J ≠ ⊤ := by
    have e : J ≤ (span {(2 : ℤ)}).comap constantCoeff := by
      apply Ideal.span_le.mpr
      intro p hp
      change constantCoeff p ∈ span {(2 : ℤ)}
      rcases hp with rfl | h
      · norm_num [Ideal.mem_span_singleton]
      rw [Set.mem_singleton_iff.mp h]
      simp
    apply J.ne_top_iff_one.mpr
    intro h
    have bad : constantCoeff (1 : ℤ[X]) ∈ span {(2 : ℤ)} := e h
    norm_num [Ideal.mem_span_singleton] at bad
  exact ⟨primeI,lt_of_le_not_ge le (fun h => miss (h mem)),proper,
    fun h => (J.ne_top_iff_one.mp proper) ((Ideal.isMaximal_iff.mp h).2 J 2 le miss mem)⟩

end
end Arche.PrimeIdeals
