import Arche.Lessons.EllipticCurves.Rank

/-! Pairs of squarefree integers for the classes at two roots, and how a bound from above and a
bound from below give the rank. Shared by `ThreeRanks` and `RankSix`. The atom prints a point
`P` as `(b₁,b₃)`; here this is `Phi P = pr (b₁,b₃)`. -/
namespace Arche.Lessons.EllipticCurves.Pairs
open WeierstrassCurve Affine Shared

noncomputable def pr (p : ℤ × ℤ) : Additive Sq × Additive Sq :=
  (Additive.ofMul (cls p.1), Additive.ofMul (cls p.2))

/-- Two pairs agree modulo squares. -/
abbrev Same (p q : ℤ × ℤ) : Prop := IsSquare (p.1*q.1) ∧ IsSquare (p.2*q.2)

/-- Both entries are different from `0`. -/
abbrev Nz (p : ℤ × ℤ) : Prop := p.1 ≠ 0 ∧ p.2 ≠ 0

lemma cls_int {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : cls (a:ℚ) = cls (b:ℚ) ↔ IsSquare (a*b) := by
  rw [cls_eq (by exact_mod_cast ha) (by exact_mod_cast hb), ← Rat.isSquare_intCast_iff]
  push_cast; rfl

lemma pr_eq {p q : ℤ × ℤ} (hp : Nz p) (hq : Nz q) : pr p = pr q ↔ Same p q := by
  unfold Same
  rw [← and_congr (cls_int hp.1 hq.1) (cls_int hp.2 hq.2)]
  exact Prod.ext_iff

lemma pr_add {p q : ℤ × ℤ} (hp : Nz p) (hq : Nz q) : pr p + pr q = pr (p*q) := by
  have (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
      cls (a:ℚ) * cls (b:ℚ) = cls ((a*b : ℤ) : ℚ) := by
    rw [Int.cast_mul, cls_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact Prod.ext (congrArg Additive.ofMul (this _ _ hp.1 hq.1))
    (congrArg Additive.ofMul (this _ _ hp.2 hq.2))

variable {W : Affine ℚ} {e f g : ℤ}

/-- The pairs of the points with `y = 0`. -/
lemma axis (hW : W = Descent.E e f g) (s : Split (e:ℚ) f g) {x : ℚ} (H : W.Nonsingular x 0) :
    (x = e ∧ Phi hW s (.some x 0 H) = pr ((e-f)*(e-g), e-g)) ∨
    (x = f ∧ Phi hW s (.some x 0 H) = pr (f-e, f-g)) ∨
    (x = g ∧ Phi hW s (.some x 0 H) = pr (g-e, (g-e)*(g-f))) := by
  have z : (x-e)*(x-f)*(x-g)=0 := by
    have H' := H.1
    rw [hW] at H'
    rw [← (eqn s.1).mp H']; ring
  have both : Phi hW s (.some x 0 H) = (Additive.ofMul (cls (val e f g (Point.some x 0 H))),
      Additive.ofMul (cls (val g e f (Point.some x 0 H)))) := rfl
  rw [both, val_some, val_some]
  obtain ⟨-,ef,eg,fg⟩ := s
  rcases mul_eq_zero.mp z with z|z
  · rcases mul_eq_zero.mp z with z|z
    · left
      obtain rfl := sub_eq_zero.mp z
      refine ⟨rfl, ?_⟩
      rw [ite_eq_left rfl, ite_eq_right eg]; simp [pr]
    · right; left
      obtain rfl := sub_eq_zero.mp z
      refine ⟨rfl, ?_⟩
      rw [ite_eq_right ef.symm, ite_eq_right fg]; simp [pr]
  · right; right
    obtain rfl := sub_eq_zero.mp z
    refine ⟨rfl, ?_⟩
    rw [ite_eq_right eg.symm, ite_eq_left rfl]; simp [pr]

lemma Phi_some (hW : W = Descent.E e f g) (s : Split (e:ℚ) f g) {x y : ℚ}
    (H : W.Nonsingular x y) (xe : x ≠ e) (xg : x ≠ g) :
    Phi hW s (.some x y H) = (Additive.ofMul (cls (x-e)), Additive.ofMul (cls (x-g))) := by
  have both : Phi hW s (.some x y H) = (Additive.ofMul (cls (val e f g (Point.some x y H))),
      Additive.ofMul (cls (val g e f (Point.some x y H)))) := rfl
  rw [both, val_some, val_some, ite_eq_right xe, ite_eq_right xg]

/-- The bound from above: `b₁` divides `M` and `b₃` divides `N` if these are divisible by the
primes that divide the differences of the roots, and `b₃ > 0` if `g` is the least root. -/
lemma upper (hW : W = Descent.E e f g) (s : Split (e:ℚ) f g) (ge : g < e) (gf : g < f)
    {M N : ℤ} (hM : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ e-f ∨ (p:ℤ) ∣ e-g → (p:ℤ) ∣ M)
    (hN : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ g-e ∨ (p:ℤ) ∣ g-f → (p:ℤ) ∣ N) (P : W.Point) :
    ∃ p : ℤ × ℤ, p.1 ∣ M ∧ p.2 ∣ N ∧ 0 < p.2 ∧ Nz p ∧ Phi hW s P = pr p := by
  have sum : e+f+g=0 := by exact_mod_cast s.1
  have n1 := val_ne (W:=W) s.2.1 s.2.2.1 P
  have n3 := val_ne (W:=W) s.rot.2.1 s.rot.2.2.1 P
  obtain ⟨b,hb,sb,qb⟩ := representative n1 fun p hp o => hM p hp (odd_support sum hW P hp o)
  obtain ⟨c,hc,sc,qc⟩ := representative n3 fun p hp o =>
    hN p hp (odd_support (by linarith) (hW.trans E_rot) P hp o)
  have ge' : (g:ℚ) < e := by exact_mod_cast ge
  have gf' : (g:ℚ) < f := by exact_mod_cast gf
  have pos : 0 < val g e f P := by
    cases P with
    | zero => exact one_pos
    | some x y H =>
      rw [val_some]
      split_ifs with k
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      -- if `x-g<0`, all three factors are negative, and `y²<0`
      by_contra! neg
      have neg : x-g<0 := lt_of_le_of_ne neg (sub_ne_zero.mpr k)
      have H' := H.1
      rw [hW] at H'
      have q := (eqn s.1).mp H'
      have := mul_pos_of_neg_of_neg (show x-e<0 by linarith) (show x-f<0 by linarith)
      nlinarith [mul_neg_of_pos_of_neg this neg, sq_nonneg y]
  have c0 : (0:ℚ) < c := lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left pos).mp qc.nonneg)
    (by exact_mod_cast sc.ne_zero.symm)
  exact ⟨(b,c),hb,hc,by exact_mod_cast c0,⟨sb.ne_zero,sc.ne_zero⟩,
    Prod.ext (congrArg Additive.ofMul ((cls_eq n1 (by exact_mod_cast sb.ne_zero)).mpr qb))
      (congrArg Additive.ofMul ((cls_eq n3 (by exact_mod_cast sc.ne_zero)).mpr qc))⟩

/-- An integer in the class of the squarefree `b` is `b` times a square. -/
lemma times_square {z b : ℤ} (hb : Squarefree b) (h : IsSquare (z*b)) : ∃ u, z = b*u^2 := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨k,rfl⟩ : b ∣ r := (hb.dvd_pow_iff_dvd two_ne_zero).mp ⟨z, by rw [sq, ← hr, mul_comm]⟩
  exact ⟨k, mul_right_cancel₀ hb.ne_zero (by rw [hr]; ring)⟩

/-- The equations between integers for a point with `y ≠ 0` that has the pair `(b₁,b₃)`;
`b₂` is the squarefree number in the class of `b₁b₃`. -/
lemma equations (hW : W = Descent.E e f g) (s : Split (e:ℚ) f g) {x y : ℚ}
    (H : W.Nonsingular x y) (y0 : y ≠ 0) {b₁ b₂ b₃ : ℤ} (h1 : Squarefree b₁) (h2 : Squarefree b₂)
    (h3 : Squarefree b₃) (hb : IsSquare (b₁*b₃*b₂)) (h : Phi hW s (.some x y H) = pr (b₁,b₃)) :
    ∃ m d u v t : ℤ, IsCoprime m d ∧
      m-e*d^2=b₁*u^2 ∧ m-f*d^2=b₂*v^2 ∧ m-g*d^2=b₃*t^2 := by
  have H' := H.1
  rw [hW] at H'
  have q := (eqn s.1).mp H'
  have prod : (x-e)*(x-f)*(x-g) ≠ 0 := by rw [← q]; exact pow_ne_zero 2 y0
  obtain ⟨ef,xg⟩ := mul_ne_zero_iff.mp prod
  obtain ⟨xe,xf⟩ := mul_ne_zero_iff.mp ef
  rw [Phi_some hW s H (sub_ne_zero.mp xe) (sub_ne_zero.mp xg)] at h
  have q1 : cls (x-e) = cls (b₁:ℚ) := congrArg (fun z => z.1.toMul) h
  have q3 : cls (x-g) = cls (b₃:ℚ) := congrArg (fun z => z.2.toMul) h
  have n1 : (b₁:ℚ) ≠ 0 := by exact_mod_cast h1.ne_zero
  have n2 : (b₂:ℚ) ≠ 0 := by exact_mod_cast h2.ne_zero
  have n3 : (b₃:ℚ) ≠ 0 := by exact_mod_cast h3.ne_zero
  have q2 : cls (x-f) = cls (b₂:ℚ) := by
    have a : cls (x-e) * cls (x-f) * cls (x-g) = 1 := by
      rw [← cls_mul xe xf, ← cls_mul ef xg, ← q, cls_eq_one (pow_ne_zero 2 y0)]
      exact ⟨y, sq y⟩
    have b : cls (b₁:ℚ) * cls (b₃:ℚ) = cls (b₂:ℚ) := by
      rw [← cls_mul n1 n3, cls_eq (mul_ne_zero n1 n3) n2]
      exact_mod_cast Rat.isSquare_intCast_iff.mpr hb
    rw [q1, q3, mul_right_comm, b] at a
    rw [← mul_one (cls (x-f)), ← cls_self b₂, ← mul_assoc, mul_comm (cls (x-f)), a, one_mul]
  obtain ⟨m,d,-,d0,cop,hx,-,-⟩ := coords (by exact_mod_cast s.1) q
  have dq : (d:ℚ) ≠ 0 := by exact_mod_cast d0.ne'
  have clear {j b : ℤ} (hb : Squarefree b) (n : x-j ≠ 0) (c : cls (x-j) = cls (b:ℚ)) :
      ∃ u, m-j*d^2=b*u^2 := by
    apply times_square hb
    rw [← Rat.isSquare_intCast_iff]
    have := ((cls_eq n (by exact_mod_cast hb.ne_zero)).mp c).mul (⟨d,rfl⟩ : IsSquare ((d:ℚ)*d))
    convert this using 1
    rw [hx]; push_cast; field_simp
  obtain ⟨u,hu⟩ := clear h1 xe q1
  obtain ⟨v,hv⟩ := clear h2 xf q2
  obtain ⟨t,ht⟩ := clear h3 xg q3
  exact ⟨m,d,u,v,t,cop,hu,hv,ht⟩

/-- `|B| = |E(ℚ)/2E(ℚ)|` for the group `B` of all pairs. -/
lemma card_range (hW : W = Descent.E e f g) (s : Split (e:ℚ) f g) :
    Nat.card (Phi hW s).range = Nat.card (W.Point ⧸ Rank.Dbl W.Point) := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (Phi hW s)).toEquiv, ker_Phi]

lemma range_le (hW : W = Descent.E e f g) (s : Split (e:ℚ) f g) (U : Finset (ℤ × ℤ))
    (h : ∀ P, ∃ p ∈ U, Phi hW s P = pr p) : Nat.card (Phi hW s).range ≤ U.card := by
  classical
  calc Nat.card (Phi hW s).range ≤ Nat.card ((U.image pr : Finset _) : Set _) :=
        Nat.card_mono (Finset.finite_toSet _) (by
          rintro _ ⟨P,rfl⟩
          obtain ⟨p,hp,h⟩ := h P
          rw [h]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem pr hp))
    _ ≤ U.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; exact Finset.card_image_le

/-- The rank is `r` if the number of all pairs is less than `4·2^(r+1)` and the points of the
subgroup `H` have more than `2·2^r` pairs. Then `H` has all pairs and an odd index. -/
theorem conclude (hW : W = Descent.E e f g) (s : Split (e:ℚ) f g) (r : ℕ)
    (up : Nat.card (Phi hW s).range < 4*2^(r+1)) (H : AddSubgroup W.Point) (L : Finset (ℤ × ℤ))
    (nz : ∀ p ∈ L, Nz p) (distinct : ∀ p ∈ L, ∀ q ∈ L, Same p q → p = q)
    (hit : ∀ p ∈ L, ∃ P ∈ H, Phi hW s P = pr p) (low : 2*2^r < L.card) :
    Nat.card (Phi hW s).range = 4*2^r ∧ Nat.card (W.Point ⧸ Rank.Dbl W.Point) = 4*2^r ∧
    Nonempty (W.Point ≃+ AddCommGroup.torsion W.Point × (Fin r → ℤ)) ∧
    H.index ≠ 0 ∧ Odd H.index := by
  classical
  obtain ⟨-,⟨r',hr,-⟩,card,odd⟩ := Rank.ofRoots hW s
  have c := (card_range hW s).trans (card r' hr)
  have fin : Finite (Phi hW s).range := (finite_range hW s).to_subtype
  have le : H.map (Phi hW s) ≤ (Phi hW s).range := by
    rintro _ ⟨P,-,rfl⟩; exact ⟨P,rfl⟩
  have big : L.card ≤ Nat.card (H.map (Phi hW s)) := by
    rw [← Finset.card_image_of_injOn (f := pr) (s := L) fun p hp q hq h =>
      distinct p hp q hq ((pr_eq (nz p hp) (nz q hq)).mp h), ← Set.ncard_coe_finset,
      ← Nat.card_coe_set_eq]
    refine Nat.card_mono (Set.Finite.subset (finite_range hW s) le) ?_
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    obtain ⟨P,hP,h⟩ := hit p hp
    exact ⟨P,hP,h⟩
  have dvd := AddSubgroup.card_dvd_of_le le
  have rr : r' = r := by
    have a : r' < r+1 := by
      rw [c] at up
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
    have b : r < r'+1 := by
      have := big.trans (Nat.le_of_dvd (by rw [c]; positivity) dvd)
      rw [c] at this
      apply (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
      rw [pow_succ]; omega
    omega
  subst rr
  refine ⟨c,card _ hr,hr,odd H fun P => ?_⟩
  -- the order of the image of `H` divides `4·2^r` and is greater than its half
  have all : H.map (Phi hW s) = (Phi hW s).range := by
    apply AddSubgroup.eq_of_le_of_card_ge le
    obtain ⟨k,hk⟩ := dvd
    have : k < 2 := by
      by_contra! k2
      have := Nat.mul_le_mul_left (Nat.card (H.map (Phi hW s))) k2
      omega
    have : k ≠ 0 := by rintro rfl; rw [c] at hk; simp at hk
    rw [hk, show k = 1 by omega, mul_one]
  obtain ⟨h,hH,eq⟩ : Phi hW s P ∈ H.map (Phi hW s) := all ▸ ⟨P,rfl⟩
  obtain ⟨Q,hQ⟩ := double_of_Phi hW s (P-h) (by rw [map_sub, eq, sub_self])
  exact ⟨h,hH,Q,by rw [two_nsmul, hQ]; abel⟩

/-- The curve `y² = x³ - n²x`, with the roots `0`, `n`, `-n`. -/
def curve (n : ℤ) : Affine ℚ := ⟨0,0,0,-(n:ℚ)^2,0⟩

lemma curve_eq (n : ℤ) : curve n = Descent.E (0:ℤ) n (-n : ℤ) := by
  unfold curve Descent.E; push_cast; congr 1 <;> ring

lemma split {n : ℤ} (hn : n ≠ 0) : Split ((0:ℤ):ℚ) n (-n : ℤ) :=
  Split.ofInt (by ring) (by omega) (by omega) (by omega)

lemma curve_eqn {n : ℤ} {x y : ℚ} : (curve n).Equation x y ↔ y^2 = x^3-n^2*x := by
  simp [equation_iff, curve, sub_eq_add_neg]

lemma on {n : ℤ} (hn : n ≠ 0) {x y : ℚ} (h : y^2 = x^3-n^2*x) : (curve n).Nonsingular x y := by
  have := elliptic (curve_eq n) (split hn)
  exact equation_iff_nonsingular.mp (curve_eqn.mpr h)

/-- The descent homomorphism of `y² = x³ - n²x`. -/
noncomputable abbrev Ph {n : ℤ} (hn : n ≠ 0) := Phi (curve_eq n) (split hn)

/-- The points of finite order that are not `O` have the pairs `(-1,n)`, `(n,2n)`, `(-n,2)`. -/
lemma axisPairs {n : ℤ} (hn : n ≠ 0) :
    Ph hn 0 = pr (1,1) ∧
    Ph hn (.some 0 0 (on hn (by ring))) = pr (-1,n) ∧
    Ph hn (.some n 0 (on hn (by ring))) = pr (n,2*n) ∧
    Ph hn (.some (-n) 0 (on hn (by ring))) = pr (-n,2) := by
  have nq : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have sq2 : (n:ℚ) ≠ -n := fun h => nq (by linarith)
  refine ⟨?_,?_,?_,?_⟩
  · rw [map_zero]
    have : cls ((1:ℤ):ℚ) = 1 := (cls_eq_one (by simp)).mpr ⟨1, by simp⟩
    unfold pr; rw [this]; rfl
  · rcases axis (curve_eq n) (split hn) (on hn (x := 0) (y := 0) (by ring)) with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
    · rw [k, pr_eq (by constructor <;> simp [hn]) (by constructor <;> simp [hn])]
      exact ⟨⟨n, by ring⟩,⟨n, by ring⟩⟩
    · exact absurd h nq.symm
    · push_cast at h; exact absurd h (neg_ne_zero.mpr nq).symm
  · rcases axis (curve_eq n) (split hn) (on hn (x := n) (y := 0) (by ring)) with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
    · push_cast at h; exact absurd h nq
    · rw [k, pr_eq (by constructor <;> simp <;> omega) (by constructor <;> simp [hn])]
      exact ⟨⟨n, by ring⟩,⟨2*n, by ring⟩⟩
    · push_cast at h; exact absurd h sq2
  · rcases axis (curve_eq n) (split hn) (on hn (x := -n) (y := 0) (by ring)) with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
    · push_cast at h; exact absurd h (neg_ne_zero.mpr nq)
    · exact absurd h sq2.symm
    · rw [k, pr_eq (by constructor <;> simp <;> omega) (by constructor <;> simp [hn])]
      exact ⟨⟨n, by ring⟩,⟨2*n, by ring⟩⟩

/-- A point with `y = 0` has one of these pairs. -/
lemma axis_only {n : ℤ} (hn : n ≠ 0) {x : ℚ} (H : (curve n).Nonsingular x 0) :
    Ph hn (.some x 0 H) = pr (-1,n) ∨ Ph hn (.some x 0 H) = pr (n,2*n) ∨
      Ph hn (.some x 0 H) = pr (-n,2) := by
  obtain ⟨-,h0,h1,h2⟩ := axisPairs hn
  rcases axis (curve_eq n) (split hn) H with ⟨h,-⟩|⟨h,-⟩|⟨h,-⟩ <;> push_cast at h <;> subst h
  · exact .inl h0
  · exact .inr (.inl h1)
  · exact .inr (.inr h2)

lemma pair_of {n : ℤ} (hn : n ≠ 0) {x y : ℚ} (h : y^2 = x^3-n^2*x) (x0 : x ≠ 0) (xn : x ≠ -n)
    {b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) (q : IsSquare (x*b)) (r : IsSquare ((x+n)*c)) :
    Ph hn (.some x y (on hn h)) = pr (b,c) := by
  rw [Phi_some _ _ _ (by simpa using x0) (by simpa using xn)]
  refine Prod.ext (congrArg Additive.ofMul ?_) (congrArg Additive.ofMul ?_)
  · exact (cls_eq (by simpa using x0) (by exact_mod_cast hb)).mpr (by simpa using q)
  · refine (cls_eq ?_ (by exact_mod_cast hc)).mpr (by simpa using r)
    exact sub_ne_zero.mpr (by simpa using xn)

/-- For the curve of `n` the entries `b₁`, `b₃` divide `n` and `N` if the primes of `2n` divide `N`,
and `b₃ > 0`. -/
lemma bound {n N : ℤ} (hn : 0 < n) (hN : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ 2*n → (p:ℤ) ∣ N)
    (P : (curve n).Point) :
    ∃ p : ℤ × ℤ, p.1 ∣ n ∧ p.2 ∣ N ∧ 0 < p.2 ∧ Nz p ∧ Ph hn.ne' P = pr p := by
  refine upper (curve_eq n) (split hn.ne') (by omega) (by omega) ?_ ?_ P
  · rintro p - (h|h)
    · simpa using h
    · simpa using h
  · rintro p hp (h|h)
    · exact hN p hp (dvd_mul_of_dvd_right (by simpa using h) 2)
    · exact hN p hp (by rw [← dvd_neg]; convert h using 1; ring)

end Arche.Lessons.EllipticCurves.Pairs
