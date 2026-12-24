import Arche.Lessons.EllipticCurves.Pairs

/-! The rank of `y² = x³ - 36x` is `1`. -/
namespace Arche.Lessons.EllipticCurves.RankSix
open WeierstrassCurve Affine Shared Pairs

lemma six : (6:ℤ) ≠ 0 := by decide

/-- The 32 pairs of the group `A`. -/
def A : Finset (ℤ × ℤ) := {1,-1,2,-2,3,-3,6,-6} ×ˢ {1,2,3,6}

/-- The four pairs of the group `C`. -/
def C : Finset (ℤ × ℤ) := {(1,1),(1,2),(2,1),(2,2)}

lemma nzA : ∀ p ∈ A, Nz p := by decide
lemma nzC : ∀ p ∈ C, Nz p := by decide

/-- Step 1: every pair is in `A`. -/
lemma step1 (P : (curve 6).Point) : ∃ p ∈ A, Ph six P = pr p := by
  obtain ⟨⟨b,c⟩,hb,hc,c0,-,h⟩ := bound (n := 6) (N := 6) (by decide) (fun p hp k =>
    -- a prime that divides `12` divides `6`
    (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2) (k.trans (by decide))) P
  refine ⟨(b,c),Finset.mk_mem_product ?_ ?_,h⟩
  · have := abs_le.mp (Int.le_of_dvd (by decide) ((abs_dvd b 6).mpr hb))
    have all : ∀ b ∈ Finset.Icc (-6:ℤ) 6, b ∣ 6 → b ∈ ({1,-1,2,-2,3,-3,6,-6} : Finset ℤ) := by
      decide
    exact all b (Finset.mem_Icc.mpr this) hb
  · have all : ∀ c ∈ Finset.Icc (1:ℤ) 6, c ∣ 6 → c ∈ ({1,2,3,6} : Finset ℤ) := by decide
    exact all c (Finset.mem_Icc.mpr ⟨c0,Int.le_of_dvd (by decide) hc⟩) hc

/-- Step 2, the congruences modulo `3`: one of the coefficients is `1` and two are `2`. -/
lemma modThree {m d u v t b₁ b₂ b₃ : ℤ} (cop : IsCoprime m d)
    (hb : (b₁,b₂,b₃) ∈ ({(1,2,2),(2,2,1),(2,1,2)} : Finset (ℤ × ℤ × ℤ)))
    (h1 : m = b₁*u^2) (h2 : m-6*d^2 = b₂*v^2) (h3 : m+6*d^2 = b₃*t^2) : False := by
  have three : ∀ u v t : ZMod 3, (u^2 = 2*v^2 ∧ u^2 = 2*t^2 → u = 0) ∧
      (2*u^2 = 2*v^2 ∧ 2*u^2 = t^2 → u = 0) ∧ (2*u^2 = v^2 ∧ 2*u^2 = 2*t^2 → u = 0) := by decide
  have s : (6:ZMod 3) = 0 := by decide
  have e2 := congrArg (Int.cast : ℤ → ZMod 3) (h1.symm.trans (sub_eq_iff_eq_add.mp h2))
  have e3 := congrArg (Int.cast : ℤ → ZMod 3) (h1.symm.trans (eq_sub_of_add_eq h3))
  push_cast at e2 e3
  rw [s, zero_mul, add_zero] at e2
  rw [s, zero_mul, sub_zero] at e3
  have hu : (3:ℤ) ∣ u := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp only [Int.cast_one, Int.cast_ofNat, one_mul] at e2 e3
    · exact (three u v t).1 ⟨e2,e3⟩
    · exact (three u v t).2.1 ⟨e2,e3⟩
    · exact (three u v t).2.2 ⟨e2,e3⟩
  -- then `3` divides `v` too, because `b₂` is prime to `3`
  obtain ⟨u',rfl⟩ := hu
  have hv : (3:ℤ) ∣ v := by
    have : (3:ℤ) ∣ b₂*v^2 := ⟨3*b₁*u'^2-2*d^2, by rw [← h2, h1]; ring⟩
    rcases Int.prime_three.dvd_or_dvd this with k|k
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hb
      rcases hb with ⟨-,rfl,-⟩|⟨-,rfl,-⟩|⟨-,rfl,-⟩ <;>
        exact absurd k (by decide)
    · exact Int.prime_three.dvd_of_dvd_pow k
  obtain ⟨v',rfl⟩ := hv
  -- `9 ∣ m` and `9 ∣ 6d²`, so `3 ∣ d`
  have hd : (3:ℤ) ∣ d := by
    have : (3:ℤ) ∣ 2*d^2 := ⟨b₁*u'^2-b₂*v'^2, by linarith⟩
    exact Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_or_dvd this).resolve_left (by decide))
  exact Int.prime_three.not_isUnit (cop.isUnit_of_dvd' ⟨3*b₁*u'^2, by rw [h1]; ring⟩ hd)

/-- Step 2: no point has a pair of `C` except `(1,1)`. -/
lemma step2 (P : (curve 6).Point) {p : ℤ × ℤ} (hp : p ∈ C) (h : Ph six P = pr p) : p = (1,1) := by
  by_contra ne
  have nz := nzC p hp
  have off : ∀ q ∈ ({(1,1),(-1,6),(6,2*6),(-6,2)} : Finset (ℤ × ℤ)), Nz q ∧ (∀ p ∈ C,
      p ≠ (1,1) → ¬ Same q p) := by decide +kernel
  have clash {q : ℤ × ℤ} (hq : q ∈ ({(1,1),(-1,6),(6,2*6),(-6,2)} : Finset (ℤ × ℤ)))
      (k : Ph six P = pr q) : False :=
    (off q hq).2 p hp ne ((pr_eq (off q hq).1 nz).mp (k.symm.trans h))
  cases P with
  | zero => exact clash (q := (1,1)) (by decide) (axisPairs six).1
  | some x y H =>
  by_cases y0 : y = 0
  · subst y0
    rcases axis_only six H with k|k|k
    · exact clash (by decide) k
    · exact clash (by decide) k
    · exact clash (by decide) k
  have go {b₁ b₂ b₃ : ℤ} (hb : (b₁,b₂,b₃) ∈ ({(1,2,2),(2,2,1),(2,1,2)} : Finset (ℤ × ℤ × ℤ)))
      (s1 : Squarefree b₁) (s2 : Squarefree b₂) (s3 : Squarefree b₃) (sq : IsSquare (b₁*b₃*b₂))
      (k : Ph six (.some x y H) = pr (b₁,b₃)) : False := by
    obtain ⟨m,d,u,v,t,cop,h1,h2,h3⟩ := equations (curve_eq 6) (split six) H y0 s1 s2 s3 sq k
    exact modThree cop hb (u := u) (v := v) (t := t) (by linarith) h2 (by linarith)
  have q1 : Squarefree (1:ℤ) := squarefree_one
  have q2 : Squarefree (2:ℤ) := Int.prime_two.squarefree
  simp only [C, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact ne rfl
  · exact go (b₂ := 2) (by decide) q1 q2 q2 ⟨2, by norm_num⟩ h
  · exact go (b₂ := 2) (by decide) q2 q2 q1 ⟨2, by norm_num⟩ h
  · exact go (b₂ := 1) (by decide) q2 q1 q2 ⟨2, by norm_num⟩ h

/-- Step 3, `|B| ≤ 32/4`: different elements of `B` lie in different cosets of `C`. -/
lemma atMostEight : Nat.card (Ph six).range ≤ 8 := by
  classical
  have fin : Finite (Ph six).range := (finite_range (curve_eq 6) (split six)).to_subtype
  let F : (Ph six).range × C → ((A.image pr : Finset _) : Set (Additive Sq × Additive Sq)) :=
    fun z => ⟨z.1.1 + pr z.2.1, by
      obtain ⟨⟨_,P,rfl⟩,c,hc⟩ := z
      obtain ⟨p,hp,h⟩ := step1 P
      have closed : ∀ p ∈ A, ∀ c ∈ C, ∃ q ∈ A, Nz (p*c) ∧ Same (p*c) q := by decide +kernel
      obtain ⟨q,hq,n,k⟩ := closed p hp c hc
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q,hq,?_⟩)
      change _ = Ph six P + pr c
      rw [h, pr_add (nzA p hp) (nzC c hc), (pr_eq n (nzA q hq)).mpr k]⟩
  have inj : Function.Injective F := by
    rintro ⟨⟨_,P,rfl⟩,c,hc⟩ ⟨⟨_,Q,rfl⟩,c',hc'⟩ h
    have e : Ph six P + pr c = Ph six Q + pr c' := congrArg Subtype.val h
    have group : ∀ c ∈ C, ∀ c' ∈ C, ∃ q ∈ C, Nz (c'*c) ∧ Same (c'*c) q ∧ (q = (1,1) → c = c') := by
      decide +kernel
    obtain ⟨q,hq,n,k,one⟩ := group c hc c' hc'
    have two : pr c + pr c = 0 := Prod.ext (cls_self _) (cls_self _)
    have d : Ph six (P-Q) = pr q := by
      rw [← (pr_eq n (nzC q hq)).mpr k, ← pr_add (nzC c' hc') (nzC c hc), map_sub,
        sub_eq_iff_eq_add]
      calc Ph six P = Ph six P + pr c + pr c := by rw [add_assoc, two, add_zero]
        _ = _ := by rw [e]; abel
    obtain rfl := one (step2 _ hq d)
    exact Prod.ext (Subtype.ext (by simpa using e)) rfl
  have := Nat.card_le_card_of_injective F inj
  have c : Nat.card C = 4 := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide
  rw [Nat.card_prod, c, Nat.card_coe_set_eq, Set.ncard_coe_finset] at this
  have a : (A.image pr).card ≤ 32 := Finset.card_image_le.trans (by decide)
  omega

/-- x.nt.elliptic.rank-six.solution. The rank of `y² = x³ - 36x` is `1`, the group modulo doubles
has `8` elements, and `(-3,9)`, `(0,0)`, `(6,0)` generate a subgroup of odd index. -/
theorem rankSix :
    let P : (curve 6).Point := .some (-3) 9 (on six (by norm_num))
    let Q : (curve 6).Point := .some 0 0 (on six (by norm_num))
    let R : (curve 6).Point := .some 6 0 (on six (by norm_num))
    let H := AddSubgroup.closure {P,Q,R}
    Rank.Conclusion (curve 6) ∧
    Nonempty ((curve 6).Point ≃+ AddCommGroup.torsion (curve 6).Point × (Fin 1 → ℤ)) ∧
    Nat.card ((curve 6).Point ⧸ Rank.Dbl (curve 6).Point) = 8 ∧ H.index ≠ 0 ∧ Odd H.index := by
  intro P Q R H
  have hP : P ∈ H := AddSubgroup.subset_closure (by simp)
  have hQ : Q ∈ H := AddSubgroup.subset_closure (by simp)
  have hR : R ∈ H := AddSubgroup.subset_closure (by simp)
  obtain ⟨h0,h1,h2,-⟩ := axisPairs six
  have p1 : Ph six Q = pr (-1,6) := h1
  have p2 : Ph six R = pr (6,2*6) := by simpa using h2
  have p3 : Ph six P = pr (-3,3) := pair_of six (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) ⟨3, by norm_num⟩ ⟨3, by norm_num⟩
  obtain ⟨-,card,iso,ind⟩ := conclude (curve_eq 6) (split six) 1
    (lt_of_le_of_lt atMostEight (by norm_num)) H {(1,1),(-1,6),(6,3),(-6,2),(-3,3)}
    (by decide) (by decide +kernel) (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,H.zero_mem,h0⟩
      · exact ⟨Q,hQ,p1⟩
      · exact ⟨R,hR,p2.trans ((pr_eq (by decide) (by decide)).mpr (by decide +kernel))⟩
      · -- `(-6,0) = (0,0) + (6,0)`
        refine ⟨Q+R,H.add_mem hQ hR,?_⟩
        have := map_add (Ph six) Q R
        rw [p1, p2, pr_add (by decide) (by decide)] at this
        exact this.trans ((pr_eq (by decide) (by decide)).mpr (by decide +kernel))
      · exact ⟨P,hP,p3⟩) (by decide)
  exact ⟨Rank.ofRoots (curve_eq 6) (split six),iso,card,ind⟩

end Arche.Lessons.EllipticCurves.RankSix
