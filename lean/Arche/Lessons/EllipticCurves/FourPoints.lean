import Mathlib

namespace Arche.Lessons.EllipticCurves.FourPoints

/-- x.nt.elliptic.four-points.solution, step 1. The axis and infinity. -/
theorem axis (n : ℚ) :
    {P : Option (ℚ × ℚ) | match P with
      | none => True
      | some (x,y) => y=0 ∧ y^2=x^3-n^2*x} =
    {none, some (0,0), some (n,0), some (-n,0)} := by
  ext p
  rcases p with _|⟨x,y⟩
  · simp
  by_cases hy : y = 0
  · subst y
    simp [show x^3-n^2*x = x*(x-n)*(x+n) by ring, eq_comm (a := (0:ℚ)),
      mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]
  · simp [hy]

/-- x.nt.elliptic.four-points.solution, step 1. Characterise the possible
multiples of four dividing all the large good-prime counts. -/
theorem sieve (bound : ℕ) :
    {N : ℕ | 4 ∣ N ∧ ∀ p > bound, p.Prime → p%4=3 → N ∣ p+1} = {4} := by
  ext N
  change _ ↔ N = 4
  constructor
  · rintro ⟨⟨k,rfl⟩,h⟩
    have no8 : ¬8 ∣ 4*k := by
      obtain ⟨p,hp,prime,e⟩ := Nat.forall_exists_prime_gt_and_modEq bound
        (q := 8) (a := 3) (by decide) (by decide)
      unfold Nat.ModEq at e
      intro hd
      have := hd.trans (h p hp prime (by omega))
      omega
    have noOdd (l : ℕ) (hl : l.Prime) (odd : Odd l) : ¬l ∣ 4*k := by
      have cop : Nat.Coprime (2*l+1) (4*l) := by
        apply Nat.Coprime.mul_right
        · exact (Nat.coprime_pow_right_iff (by decide : 0 < 2) _ 2).mpr
            (Odd.coprime_two_right ⟨l,rfl⟩)
        · rw [Nat.coprime_mul_right_add_left]; simp
      obtain ⟨p,hp,prime,e⟩ := Nat.forall_exists_prime_gt_and_modEq bound
        (by have := hl.pos; positivity) cop
      have a := e.of_dvd (dvd_mul_right 4 l)
      obtain ⟨j,hj⟩ := odd
      unfold Nat.ModEq at a
      have b : p ≡ 1 [MOD l] := (e.of_dvd (dvd_mul_left l 4)).trans
        (by rw [Nat.ModEq, mul_comm 2, Nat.mul_add_mod])
      intro hd
      have d := hd.trans (h p hp prime (by omega))
      have dl : l ∣ 2 := Nat.modEq_zero_iff_dvd.mp
        ((b.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
      have := Nat.le_of_dvd (by decide : 0 < 2) dl
      have := hl.two_le
      omega
    have one : k = 1 := by
      by_contra ne
      obtain ⟨l,hl,d⟩ := Nat.exists_prime_and_dvd ne
      rcases hl.eq_two_or_odd with rfl|odd
      · omega
      exact noOdd l hl ⟨l/2, by omega⟩ (dvd_mul_of_dvd_right d 4)
    simp [one]
  · rintro rfl
    exact ⟨dvd_refl _, fun p _ _ e => by omega⟩

/-- x.nt.elliptic.four-points.solution, step 2. Odd multiples are distinct
and none is killed by two. -/
theorem multiples {G : Type*} [AddCommGroup G] (P : G) (h : ¬IsOfFinAddOrder P) :
    Function.Injective (fun k : ℕ => (2*k+1) • P) ∧
    ∀ k : ℕ, (2:ℕ) • ((2*k+1) • P) ≠ 0 := by
  have inj := injective_nsmul_iff_not_isOfFinAddOrder.mpr h
  constructor
  · intro i j e
    have := inj e
    omega
  · intro k e
    rw [← mul_smul] at e
    have := inj (e.trans (zero_smul ℕ P).symm)
    omega

open Polynomial

private lemma finiteX (n t : ℚ) (hn : 0 < n) (ht : t ≠ 0) :
    Set.Finite {x : ℚ | 2*n*x/(x^2+n^2)=t} := by
  let f : ℚ[X] := C (2*n)*X-C t*(X^2+C (n^2))
  have ne : f ≠ 0 := by
    intro e
    have := congrArg (eval 0) e
    simp [f, ht, hn.ne'] at this
  apply (finite_setOfPred_isRoot ne).subset
  intro x hx
  change 2*n*x/(x^2+n^2)=t at hx
  simpa [IsRoot, f, sub_eq_zero] using (div_eq_iff (by positivity : x^2+n^2 ≠ 0)).mp hx

/-- x.nt.elliptic.four-points.solution, step 2. Each fixed positive B/C
has finite preimage even allowing both signs of the ratio and of y. -/
theorem fibres (n B H : ℚ) (hn : 0 < n) (hb : 0 < B) (hc : 0 < H) :
    Set.Finite {p : ℚ × ℚ | p.2^2=p.1^3-n^2*p.1 ∧
      (2*n*p.1/(p.1^2+n^2)=B/H ∨ 2*n*p.1/(p.1^2+n^2)= -(B/H))} := by
  have hx := (finiteX n (B/H) hn (by positivity)).union
    (finiteX n (-(B/H)) hn (neg_ne_zero.mpr (by positivity)))
  have hy (x : ℚ) : Set.Finite {y : ℚ | y^2=x^3-n^2*x} := by
    by_cases h : ∃ y : ℚ, y^2=x^3-n^2*x
    · obtain ⟨z,hz⟩ := h
      rw [← hz]
      simp [sq_eq_sq_iff_eq_or_eq_neg, Set.ofPred_or]
    · exact Set.finite_empty.subset (fun y e => (h ⟨y,e⟩).elim)
  apply (hx.biUnion (fun x _ => (hy x).image (fun y => (x,y)))).subset
  rintro ⟨x,y⟩ ⟨e,h⟩
  exact Set.mem_iUnion₂.mpr ⟨x,h,y,e,rfl⟩

/-- x.nt.elliptic.four-points.solution, step 2. Infinitely many off-axis
points yield infinitely many outputs of the triangle construction. -/
theorem triangleImages (n : ℚ) (hn : 0 < n) :
    let S := {p : ℚ × ℚ | p.2 ≠ 0 ∧ p.2^2=p.1^3-n^2*p.1}
    let T := fun p : ℚ × ℚ =>
      (|(p.1^2-n^2)/p.2|, |2*n*p.1/p.2|, (p.1^2+n^2)/|p.2|)
    S.Infinite → (T '' S).Infinite := by
  intro S T inf fin
  let F := fun t : ℚ × ℚ × ℚ => {p ∈ S | T p = t}
  have each : ∀ t ∈ T '' S, (F t).Finite := by
    rintro _ ⟨⟨a,b⟩,hab,rfl⟩
    change b ≠ 0 ∧ b^2=a^3-n^2*a at hab
    have ha : a ≠ 0 := by
      intro e
      simp [e, hab.1] at hab
    have hb := hab.1
    apply (fibres n |2*n*a/b| ((a^2+n^2)/|b|) hn (by positivity) (by positivity)).subset
    rintro ⟨x,y⟩ ⟨⟨hy,e⟩,eq⟩
    have hB : |2*n*x/y| = |2*n*a/b| := congrArg Prod.fst (congrArg Prod.snd eq)
    have hC : (x^2+n^2)/|y| = (a^2+n^2)/|b| := congrArg Prod.snd (congrArg Prod.snd eq)
    refine ⟨e, ?_⟩
    change 2*n*x/(x^2+n^2) = _ ∨ 2*n*x/(x^2+n^2) = _
    rw [← hB, ← hC]
    have ratio : |2*n*x/y| / ((x^2+n^2)/|y|) = |2*n*x/(x^2+n^2)| := by
      rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < x^2+n^2)]
      change y ≠ 0 at hy
      field_simp
    rw [ratio]
    rcases le_total 0 (2*n*x/(x^2+n^2)) with h|h
    · exact Or.inl (abs_of_nonneg h).symm
    · right; rw [abs_of_nonpos h, neg_neg]
  exact inf ((fin.biUnion each).subset (fun p hp =>
    Set.mem_iUnion₂.mpr ⟨T p,⟨p,hp,rfl⟩,hp,rfl⟩))

end Arche.Lessons.EllipticCurves.FourPoints
