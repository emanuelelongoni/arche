import Arche.Lessons.Additive.Increment

open Finset
namespace Arche.Lessons.Additive.Roth

def triple (A : Finset ℕ) : Prop :=
  ∃ x d : ℕ, 1 ≤ d ∧ x ∈ A ∧ x+d ∈ A ∧ x+2*d ∈ A

def bad (δ : ℝ) (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Icc 1 N ∧ δ * N ≤ A.card ∧ ¬ triple A

def indexMap (a q j : ℕ) := a + (j-1)*q

def piece (A : Finset ℕ) (a q L : ℕ) :=
  (Icc 1 L).filter fun j => indexMap a q j ∈ A

private lemma transfer (A : Finset ℕ) (a q L : ℕ) (hq : 1 ≤ q)
    (h : ¬ triple A) : ¬ triple (piece A a q L) := by
  rintro ⟨x,d,hd,hx,hy,hz⟩
  have hx1 := (mem_Icc.mp (mem_filter.mp hx).1).1
  have shift (t : ℕ) : indexMap a q (x+t) = indexMap a q x + t*q := by
    unfold indexMap
    rw [show x+t-1 = x-1+t by omega, add_mul, add_assoc]
  refine h ⟨indexMap a q x,d*q, Nat.mul_pos hd hq,(mem_filter.mp hx).2,?_,?_⟩
  · rw [← shift]
    exact (mem_filter.mp hy).2
  · rw [← mul_assoc, ← shift]
    exact (mem_filter.mp hz).2

private lemma size (A : Finset ℕ) (a q L : ℕ) (hq : 1 ≤ q) :
    (piece A a q L).card = (A ∩ (Icc 1 L).image (indexMap a q)).card := by
  apply card_bij (fun j _ => indexMap a q j)
  · intro j hj
    exact mem_inter.mpr ⟨(mem_filter.mp hj).2, mem_image_of_mem _ (mem_filter.mp hj).1⟩
  · intro i hi j hj he
    have hi' := (mem_Icc.mp (mem_filter.mp hi).1).1
    have hj' := (mem_Icc.mp (mem_filter.mp hj).1).1
    unfold indexMap at he
    have := Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel he)
    omega
  · intro b hb
    obtain ⟨hm,hi⟩ := mem_inter.mp hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨j,mem_filter.mpr ⟨hj,hm⟩,rfl⟩

def frequent (δ : ℝ) := ∀ M : ℕ, ∃ N ≥ M, ∃ A, bad δ N A

private lemma ceilingDensity {δ : ℝ} (h : frequent δ) : δ ≤ 1 := by
  obtain ⟨N,hN,A,hs,hc,_⟩ := h 1
  have c : A.card ≤ N := by simpa using card_le_card hs
  have cn : (A.card : ℝ) ≤ N := by exact_mod_cast c
  exact le_of_mul_le_mul_right (by simpa using hc.trans cn : δ * N ≤ 1 * (N:ℝ))
    (by exact_mod_cast Nat.zero_lt_of_lt hN)

/-- nt.additive.roth.proof, iteration obstruction. If Roth fails, at some fixed
density arbitrarily large counterexamples have no increment progression. -/
theorem obstruction (δ : ℝ) (hd : 0 < δ) (hf : frequent δ) :
    ∃ t : ℝ, δ ≤ t ∧ t ≤ 1 ∧ ∀ M : ℕ, ∃ N ≥ M, ∃ A, bad t N A ∧
      ¬ ∃ a q L : ℕ, 1 ≤ q ∧ (Icc 1 L).image (indexMap a q) ⊆ Icc 1 N ∧
        t^3 / 800 * Real.sqrt N ≤ L ∧
        (t + t^3 / 112) * L ≤ ((A ∩ (Icc 1 L).image (indexMap a q)).card : ℝ) := by
  by_contra! h
  have iterate (k : ℕ) : ∃ t : ℝ, δ + k * (δ^3 / 112) ≤ t ∧ frequent t := by
    induction k with
    | zero => exact ⟨δ,by simp,hf⟩
    | succ k ih =>
      obtain ⟨t,ht,ft⟩ := ih
      have dt : δ ≤ t := le_trans (le_add_of_nonneg_right (by positivity)) ht
      have tp := hd.trans_le dt
      obtain ⟨M,hM⟩ := h t dt (ceilingDensity ft)
      refine ⟨t + t^3 / 112,?_,?_⟩
      · push_cast
        linarith [pow_le_pow_left₀ hd.le dt 3]
      intro B
      obtain ⟨R,hR⟩ := exists_nat_gt (((B:ℝ) / (t^3 / 800))^2)
      obtain ⟨N,hN,A,ha⟩ := ft (max M R)
      obtain ⟨a,q,L,hq,_,hl,hc⟩ := hM N (le_of_max_le_left hN) A ha
      have rn : (R:ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
      have bs : (B:ℝ) / (t^3 / 800) ≤ Real.sqrt N :=
        Real.le_sqrt_of_sq_le ((hR.le).trans rn)
      have bl := (div_le_iff₀ (by positivity : 0 < t^3 / 800)).mp bs
      rw [mul_comm] at hl
      rw [← size A a q L hq] at hc
      exact ⟨L,by exact_mod_cast bl.trans hl,piece A a q L,filter_subset _ _,hc,
        transfer A a q L hq ha.2.2⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (112 / δ^3)
  obtain ⟨t,ht,ft⟩ := iterate k
  linarith [ceilingDensity ft, (div_lt_iff₀ (by positivity : 0 < δ^3)).mp hk]

/-- The two descriptions of a progression, with the first index `0` or `1`. -/
private lemma image_index (a q L : ℕ) :
    (Icc 1 L).image (indexMap a q) = IncrementPartition.prog a q L := by
  ext x
  rw [mem_image, IncrementPartition.mem_prog]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [mem_Icc] at hj
    exact ⟨j-1, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j+1, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

/-- nt.additive.roth.proof. For every `δ > 0` there is `N₁` such that for all `N ≥ N₁` every
`A ⊆ {1, …, N}` with at least `δN` elements contains `x, x+d, x+2d` with `d ≥ 1`. -/
theorem roth (δ : ℝ) (hd : 0 < δ) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ A ⊆ Icc 1 N, δ * N ≤ A.card →
      ∃ x d : ℕ, 1 ≤ d ∧ x ∈ A ∧ x+d ∈ A ∧ x+2*d ∈ A := by
  by_contra! h
  have hf : frequent δ := by
    intro M
    obtain ⟨N, hN, A, sub, dense, free⟩ := h M
    exact ⟨N, hN, A, sub, dense, fun ⟨x, d, h1, h2, h3, h4⟩ => free x d h1 h2 h3 h4⟩
  obtain ⟨t, dt, t1, none⟩ := obstruction δ hd hf
  obtain ⟨N₀, inc⟩ := Increment.increment t (hd.trans_le dt) t1
  obtain ⟨N, hN, A, ⟨sub, dense, free⟩, no⟩ := none N₀
  obtain ⟨a, q, l, hq, inside, long, gain⟩ := inc N hN A sub dense free
  exact no ⟨a, q, l, hq, by rwa [image_index], long, by rwa [image_index]⟩

end Arche.Lessons.Additive.Roth
