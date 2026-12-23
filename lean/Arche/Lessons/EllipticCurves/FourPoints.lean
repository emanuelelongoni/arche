import Arche.Lessons.EllipticCurves.Torsion
import Arche.Lessons.EllipticCurves.Count
import Arche.Lessons.EllipticCurves.Congruent

namespace Arche.Lessons.EllipticCurves.FourPoints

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

open WeierstrassCurve Affine TwoTorsion

/-- x.nt.elliptic.four-points.solution, step 1. The reduced curve has `p+1` points. -/
theorem reducedCount {p : ℕ} [Fact p.Prime] (h3 : p%4=3) {A B c : ZMod p} (hA : A = -c)
    (hB : B = 0) (hc : c ≠ 0) (smooth : ∀ x y : ZMod p, y^2=x^3+A*x+B → (E A B).Nonsingular x y) :
    Nat.card (E A B).Point = p+1 := by
  have cu (x y : ZMod p) : y^2=x^3-c*x ↔ y^2=x^3+A*x+B := by
    rw [hA,hB,show x^3+ -c*x+0=x^3-c*x by ring]
  let g : Option (Count.Points c) → (E A B).Point
    | none => .zero
    | some ⟨x,y,h⟩ => .some x y (smooth x y ((cu x y).mp h))
  have bij : Function.Bijective g := by
    constructor
    · rintro (_|⟨x,y,h⟩) (_|⟨z,w,k⟩) e
      · rfl
      · cases e
      · cases e
      · obtain ⟨rfl,rfl⟩ := Point.some.inj e
        rfl
    · intro P
      cases P with
      | zero => exact ⟨none,rfl⟩
      | some x y h => exact ⟨some ⟨x,y,(cu x y).mpr (eqn.mp h.1)⟩,rfl⟩
  rw [← Nat.card_eq_of_bijective g bij,Nat.card_eq_fintype_card,(Count.count h3 c hc).2]

/-- x.nt.elliptic.four-points.solution, step 1: the points of finite order. -/
theorem finiteOrder (n : ℤ) (hn : 1 ≤ n) {A B : ℚ} (hA : A = ((-n^2 : ℤ):ℚ))
    (hB : B = ((0:ℤ):ℚ)) :
    ∃ h0 h1 h2, ({P | IsOfFinAddOrder P} : Set (E A B).Point) =
        {0, .some 0 0 h0, .some (n:ℚ) 0 h1, .some (-(n:ℚ)) 0 h2} ∧
      Set.ncard {P : (E A B).Point | IsOfFinAddOrder P} = 4 := by
  have nq : (n:ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd : 4*A^3+27*B^2 ≠ 0 := by
    rw [hA,hB]; push_cast
    rw [show 4*(-(n:ℚ)^2)^3+27*0^2 = -(4*(n:ℚ)^6) by ring]
    exact neg_ne_zero.mpr (by positivity)
  have root (x : ℚ) (hx : x*(x-n)*(x+n)=0) : (E A B).Nonsingular x 0 :=
    rootPoint hd (by rw [hA,hB]; push_cast; linear_combination hx)
  let h0 := root 0 (by ring)
  let h1 := root n (by ring)
  let h2 := root (-n) (by ring)
  let F : Set (E A B).Point := {0, .some 0 0 h0, .some (n:ℚ) 0 h1, .some (-(n:ℚ)) 0 h2}
  have four : F.ncard=4 := by
    have ne : (n:ℚ) ≠ -n := fun e => nq (by linarith)
    unfold F
    rw [Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,Set.ncard_pair]
    · simpa [Point.some.injEq] using ne
    · simp [Point.some.injEq,nq.symm,nq]
    · simp [(Point.some_ne_zero _).symm]
  -- the four points form the kernel of doubling
  obtain ⟨S,hS,cS⟩ := size (a:=A) (b:=B) two_ne_zero hd
  have FS : F ⊆ S.carrier := by
    rintro P (rfl|rfl|rfl|rfl)
    · exact S.zero_mem
    all_goals exact (hS _).mpr ((self two_ne_zero _).mpr rfl)
  have finS : S.carrier.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have cardS : Nat.card S = 4 := by
    have := Set.ncard_le_ncard FS finS
    change S.carrier.ncard = 4
    omega
  have ST : S ≤ AddCommGroup.torsion (E A B).Point := by
    intro P hP
    change IsOfFinAddOrder P
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨2,by decide,by rw [two_nsmul]; exact (hS P).mp hP⟩
  have N : Nat.card (AddCommGroup.torsion (E A B).Point) = 4 := by
    have mem : Nat.card (AddCommGroup.torsion (E A B).Point) ∈
        {N : ℕ | 4 ∣ N ∧ ∀ p > (8*n^6).natAbs, p.Prime → p%4=3 → N ∣ p+1} := by
      refine ⟨cardS ▸ AddSubgroup.card_dvd_of_le ST,fun p big prime h3 => ?_⟩
      have : Fact p.Prime := ⟨prime⟩
      have pos : 0 < 8*n^6 := by positivity
      have nd : ¬ (p:ℤ) ∣ 8*n^6 := fun d => by
        have := Int.le_of_dvd pos d
        omega
      have good : ¬ (p:ℤ) ∣ 2*(4*(-n^2)^3+27*0^2) := by
        rw [show 2*(4*(-n^2)^3+27*0^2) = -(8*n^6) by ring,dvd_neg]
        exact nd
      have hc : ((n:ZMod p)^2) ≠ 0 := by
        intro e
        apply nd
        have : ((n:ℤ):ZMod p)=0 := (pow_eq_zero_iff two_ne_zero).mp e
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
        exact dvd_mul_of_dvd_right (dvd_pow this (by decide)) 8
      have hD : 4*(-n^2)^3+27*0^2 ≠ 0 := by
        intro e; rw [e] at good; simp at good
      have t := ((Torsion.torsion (-n^2) 0 hD).2 p this good).2.2.2
      rw [reducedCount (c:=(n:ZMod p)^2) h3 (by push_cast; ring) (by simp) hc
        (fun x y e => Torsion.smooth good e)] at t
      rw [hA,hB]
      exact t
    rwa [sieve] at mem
  have NF : Set.ncard {P : (E A B).Point | IsOfFinAddOrder P} = 4 := N
  have fin : Set.Finite {P : (E A B).Point | IsOfFinAddOrder P} :=
    Set.finite_of_ncard_ne_zero (by omega)
  exact ⟨h0,h1,h2,(Set.eq_of_subset_of_ncard_le (FS.trans ST) (N.trans four.symm).le fin).symm,NF⟩

/-- x.nt.elliptic.four-points.solution, step 2. A point off the axis gives a triangle. -/
lemma triangle (n : ℚ) (hn : 0 < n) {x y : ℚ} (hy : y ≠ 0) (e : y^2=x^3-n^2*x) :
    Congruent.Triangle n |(x^2-n^2)/y| |2*n*x/y| ((x^2+n^2)/|y|) := by
  have prod : x*(x^2-n^2)=y^2 := by linarith
  have nz : x*(x^2-n^2) ≠ 0 := by rw [prod]; exact pow_ne_zero 2 hy
  have hx := left_ne_zero_of_mul nz
  have hd := right_ne_zero_of_mul nz
  refine ⟨abs_pos.mpr (div_ne_zero hd hy),abs_pos.mpr (by positivity),by positivity,?_,?_⟩
  · simp only [div_pow,sq_abs]
    ring
  · rw [← abs_mul]
    have : (x^2-n^2)/y*(2*n*x/y)=2*n := by
      field_simp
      linear_combination prod
    rw [this,abs_of_pos (by positivity)]
    ring

/-- x.nt.elliptic.four-points.solution, step 2. -/
theorem manyTriangles (n : ℤ) (hn : 1 ≤ n) {A B : ℚ} (hA : A = ((-n^2 : ℤ):ℚ))
    (hB : B = ((0:ℤ):ℚ)) (ex : ∃ a b c, Congruent.Triangle n a b c) :
    Set.Infinite {t : ℚ × ℚ × ℚ | Congruent.Triangle n t.1 t.2.1 t.2.2} := by
  have hq : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨x,y,hy,e⟩ := (Congruent.correspondence n hn).mp ex
  have cu (x y : ℚ) : y^2=x^3+A*x+B ↔ y^2=x^3-(n:ℚ)^2*x := by
    rw [hA,hB]; push_cast
    rw [show x^3+ -(n:ℚ)^2*x+0=x^3-(n:ℚ)^2*x by ring]
  have H : (E A B).Nonsingular x y := by
    rw [nonsingular_iff,eqn]
    refine ⟨(cu x y).mpr e,Or.inr ?_⟩
    intro t
    simp only [E,zero_mul,sub_zero] at t
    exact hy (by linarith)
  -- by the first step the point has infinite order
  have inf : ¬ IsOfFinAddOrder (Point.some x y H) := by
    intro f
    obtain ⟨h0,h1,h2,ids,-⟩ := finiteOrder n hn hA hB
    have m : Point.some x y H ∈ {P : (E A B).Point | IsOfFinAddOrder P} := f
    rw [ids] at m
    rcases m with m|m|m|m
    · exact Point.some_ne_zero _ m
    all_goals exact hy (Point.some.inj m).2
  obtain ⟨inj,two⟩ := multiples _ inf
  let g : (E A B).Point → ℚ × ℚ
    | .zero => (0,0)
    | .some x y _ => (x,y)
  have many : Set.Infinite {p : ℚ × ℚ | p.2 ≠ 0 ∧ p.2^2=p.1^3-(n:ℚ)^2*p.1} := by
    have off (P : (E A B).Point) (h : (2:ℕ) • P ≠ 0) :
        (g P).2 ≠ 0 ∧ (g P).2^2=(g P).1^3-(n:ℚ)^2*(g P).1 := by
      cases P with
      | zero => exact (h (nsmul_zero _)).elim
      | some x y k =>
        refine ⟨fun t => h ?_,(cu x y).mp (eqn.mp k.1)⟩
        rw [two_nsmul]
        exact (self two_ne_zero k).mpr t
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => g ((2*k+1) • Point.some x y H)) ?_ (fun k => off _ (two k))
    intro i j q
    apply inj
    have oi := two i
    have oj := two j
    change g ((2*i+1) • Point.some x y H) = g ((2*j+1) • Point.some x y H) at q
    change (2*i+1) • Point.some x y H = (2*j+1) • Point.some x y H
    generalize (2*i+1) • Point.some x y H = P at *
    generalize (2*j+1) • Point.some x y H = Q at *
    cases P with
    | zero => exact (oi (nsmul_zero _)).elim
    | some => cases Q with
      | zero => exact (oj (nsmul_zero _)).elim
      | some => rw [Point.some.injEq]; exact Prod.mk.inj q
  apply (triangleImages n hq many).mono
  rintro _ ⟨⟨u,v⟩,⟨hv,k⟩,rfl⟩
  exact triangle n hq hv k

/-- x.nt.elliptic.four-points.solution: the four points of finite order, and
infinitely many triangles as soon as there is one. -/
theorem fourPoints (n : ℤ) (hn : 1 ≤ n) :
    (∃ h0 h1 h2, ({P | IsOfFinAddOrder P} : Set (E (-(n:ℚ)^2) 0).Point) =
        {0, .some 0 0 h0, .some (n:ℚ) 0 h1, .some (-(n:ℚ)) 0 h2} ∧
      Set.ncard {P : (E (-(n:ℚ)^2) 0).Point | IsOfFinAddOrder P} = 4) ∧
    ((∃ a b c, Congruent.Triangle n a b c) →
      Set.Infinite {t : ℚ × ℚ × ℚ | Congruent.Triangle n t.1 t.2.1 t.2.2}) :=
  ⟨finiteOrder n hn (by push_cast; rfl) (by simp),
    manyTriangles n hn (A := -(n:ℚ)^2) (B := 0) (by push_cast; rfl) (by simp)⟩

end Arche.Lessons.EllipticCurves.FourPoints
