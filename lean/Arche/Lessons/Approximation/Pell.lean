import Mathlib
namespace Arche.Lessons.Approximation.Pell

variable {d : ℕ}
local notation "R" => Real.sqrt d

def N (d : ℕ) (a : ℚ) : ℤ := a.num^2 - d*(a.den:ℤ)^2

lemma small (hd : ¬IsSquare d) (a : ℚ) (ha : |R-a| < 1/(a.den:ℝ)^2) :
    N d a ≠ 0 ∧ |(N d a : ℝ)| < 1+2*R := by
  have I := irrational_sqrt_natCast_iff.mpr hd
  have Q : (0:ℝ) < a.den := by exact_mod_cast a.den_pos
  have Q1 : (1:ℝ) ≤ a.den := by exact_mod_cast a.den_pos
  have F : (N d a : ℝ) = (a.num-a.den*R)*(a.num+a.den*R) := by
    unfold N
    push_cast
    linear_combination (a.den:ℝ)^2 * Real.sq_sqrt (Nat.cast_nonneg d)
  constructor
  · intro h
    rw [h,Int.cast_zero] at F
    rcases mul_eq_zero.mp F.symm with H|H
    · apply I.ne_rational a.num a.den
      push_cast
      exact (eq_div_iff Q.ne').mpr (by linarith)
    · apply I.ne_rational (-a.num) a.den
      push_cast
      exact (eq_div_iff Q.ne').mpr (by linarith)
  have A : |(a.num:ℝ)-a.den*R| < 1/a.den := by
    rw [Rat.cast_def] at ha
    convert mul_lt_mul_of_pos_right ha Q using 1
    · conv => rhs; rhs; rw [← abs_of_pos Q]
      rw [abs_sub_comm R,← abs_mul]
      congr 1
      field_simp
    · field_simp
  have B : |(a.num:ℝ)+a.den*R| < 1/a.den+2*a.den*R := by
    rw [abs_lt] at A ⊢
    constructor <;> nlinarith [Real.sqrt_nonneg d, one_div_pos.mpr Q]
  rw [F,abs_mul]
  calc
    _ < 1/(a.den:ℝ)*(1/a.den+2*a.den*R) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos A.le B (abs_nonneg _) (by positivity)
    _ = 1/(a.den:ℝ)^2+2*R := by field_simp
    _ ≤ _ := by exact add_le_add_left (by rw [div_le_iff₀ (by positivity)]; nlinarith) _

/-- nt.approx.pell.proof. Reduced rationals index the pairs with positive denominator. -/
theorem existsPositive (hd₁ : 1 ≤ d) (hd : ¬IsSquare d) :
    ∃ x y : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ x^2-d*y^2 = 1 := by
  have I := irrational_sqrt_natCast_iff.mpr hd
  let S := {a : ℚ | |R-a| < 1/(a.den:ℝ)^2}
  have inf : S.Infinite := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational I
  let b := ⌈1+2*R⌉
  have repeatN : ∃ m : ℤ, {a ∈ S | N d a = m}.Infinite := by
    by_contra! h
    apply inf
    apply ((Set.finite_Icc (-b) b).biUnion (fun m _ => h m)).subset
    intro a ha
    have H := (small hd a ha).2.trans_le (Int.le_ceil _)
    have L : |N d a| ≤ b := by exact_mod_cast H.le
    exact Set.mem_biUnion (show N d a ∈ Set.Icc (-b) b from abs_le.mp L) ⟨ha,rfl⟩
  obtain ⟨m,M⟩ := repeatN
  obtain ⟨u,hu,eu⟩ := M.nonempty
  have hm : m ≠ 0 := eu ▸ (small hd u hu).1
  let f (a : ℚ) := (a.num % m, (a.den:ℤ) % m)
  have rem (z : ℤ) : z % m ∈ Set.Ico 0 |m| :=
    ⟨Int.emod_nonneg _ hm,Int.emod_lt_abs _ hm⟩
  obtain ⟨a,⟨_,ea⟩,c,⟨_,ec⟩,ne,e⟩ := M.exists_ne_map_eq_of_mapsTo
    (t := Set.Ico 0 |m| ×ˢ Set.Ico 0 |m|) (f := f) (fun a _ => ⟨rem a.num,rem a.den⟩)
    ((Set.finite_Ico 0 |m|).prod (Set.finite_Ico 0 |m|))
  obtain ⟨i,hi⟩ := Int.modEq_iff_dvd.mp (show a.num ≡ c.num [ZMOD m] from congrArg Prod.fst e)
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp
    (show (a.den:ℤ) ≡ c.den [ZMOD m] from congrArg Prod.snd e)
  unfold N at ea ec
  let x := 1+a.num*i-(d:ℤ)*a.den*j
  let y := a.num*j-(a.den:ℤ)*i
  have X : a.num*c.num-(d:ℤ)*a.den*c.den = m*x := by
    dsimp [x]
    linear_combination ea + a.num*hi - (d:ℤ)*a.den*hj
  have Y : a.num*(c.den:ℤ)-(a.den:ℤ)*c.num = m*y := by
    dsimp [y]
    linear_combination a.num*hj - (a.den:ℤ)*hi
  have E : x^2-d*y^2 = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    calc
      _ = (m*x)^2-d*(m*y)^2 := by ring
      _ = (a.num^2-d*(a.den:ℤ)^2)*(c.num^2-d*(c.den:ℤ)^2) := by rw [← X,← Y]; ring
      _ = _ := by rw [ea,ec]; ring
  have hy : y ≠ 0 := by
    intro H
    rw [H,mul_zero,sub_eq_zero] at Y
    apply ne
    conv => lhs; rw [← Rat.num_div_den a]
    conv => rhs; rw [← Rat.num_div_den c]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [mul_comm (c.num:ℚ)]
    exact_mod_cast Y
  have hx : x ≠ 0 := by
    intro H
    rw [H] at E
    nlinarith [show 0 ≤ (d:ℤ)*y^2 by positivity]
  exact ⟨|x|,|y|,Int.add_one_le_of_lt (abs_pos.mpr hx),Int.add_one_le_of_lt (abs_pos.mpr hy),
    by rwa [sq_abs,sq_abs]⟩


def U (d : ℕ) (z : ℝ) : Prop :=
  ∃ x y : ℤ, x^2-d*y^2 = 1 ∧ z = x+y*Real.sqrt d

lemma coeff (hd : ¬IsSquare d) (x y : ℤ) :
    U d (x+y*R) ↔ x^2-d*y^2 = 1 := by
  refine ⟨?_, fun H => ⟨x,y,H,rfl⟩⟩
  rintro ⟨u,v,E,F⟩
  have Y : y = v := by
    by_contra h
    apply (irrational_sqrt_natCast_iff.mpr hd).ne_rational (u-x) (y-v)
    push_cast
    apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast h))).mpr
    linarith
  subst v
  have X : x = u := by exact_mod_cast (add_right_cancel F)
  rwa [X]

lemma conjProd {x y : ℤ} (E : x^2-d*y^2 = 1) :
    (x+y*R)*(x-y*R) = 1 := by
  have A := congrArg (Int.cast : ℤ → ℝ) E
  push_cast at A
  linear_combination A - (y:ℝ)^2*Real.sq_sqrt (Nat.cast_nonneg d)

lemma invU {z : ℝ} (h : U d z) : z ≠ 0 ∧ U d z⁻¹ := by
  obtain ⟨x,y,E,rfl⟩ := h
  have H := conjProd E
  refine ⟨left_ne_zero_of_mul_eq_one H, x,-y,by simpa using E,?_⟩
  rw [inv_eq_of_mul_eq_one_right H]
  push_cast
  ring

lemma mulU {z w : ℝ} (h : U d z) (g : U d w) : U d (z*w) := by
  obtain ⟨x,y,E,rfl⟩ := h
  obtain ⟨u,v,F,rfl⟩ := g
  refine ⟨x*u+d*y*v,x*v+y*u,?_,?_⟩
  · linear_combination (u^2-d*v^2)*E + F
  · push_cast
    linear_combination (y:ℝ)*v*Real.sq_sqrt (Nat.cast_nonneg d)

lemma negU {z : ℝ} (h : U d z) : U d (-z) := by
  obtain ⟨x,y,E,rfl⟩ := h
  exact ⟨-x,-y,by simpa using E,by push_cast; ring⟩

def Least (d : ℕ) (a b : ℤ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ a^2-d*b^2 = 1 ∧
  ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → x^2-d*y^2 = 1 → b ≤ y

lemma leastExists (h : 1 ≤ d) (hd : ¬IsSquare d) : ∃ a b, Least d a b := by
  obtain ⟨x,y,X,Y,E⟩ := existsPositive h hd
  obtain ⟨b,⟨B,a,A,F⟩,L⟩ := Int.exists_least_of_bdd
    (P := fun v => 1 ≤ v ∧ ∃ u : ℤ, 1 ≤ u ∧ u^2-d*v^2 = 1)
    ⟨1,fun _ H => H.1⟩ ⟨y,Y,x,X,E⟩
  exact ⟨a,b,A,B,F,fun u v U' V G => L v ⟨V,u,U',G⟩⟩

lemma minimal {a b : ℤ} (L : Least d a b) {z : ℝ} (H : U d z) (Z : 1 < z) :
    a+b*R ≤ z := by
  obtain ⟨x,y,E,rfl⟩ := H
  have P := conjProd E
  have T := inv_eq_of_mul_eq_one_right P
  have C := inv_pos.mpr (zero_lt_one.trans Z)
  have D := inv_lt_one_of_one_lt₀ Z
  rw [T] at C D
  have X : 1 ≤ x := by
    have : (0:ℝ) < x := by linarith
    exact Int.add_one_le_of_lt (by exact_mod_cast this : (0:ℤ) < x)
  have Y : 1 ≤ y := by
    by_contra! h
    have : (y:ℝ) ≤ 0 := by exact_mod_cast (show y ≤ 0 by omega)
    linarith [mul_nonpos_of_nonpos_of_nonneg this (Real.sqrt_nonneg d)]
  obtain ⟨A,B,F,M⟩ := L
  have V := M x y X Y E
  have W : a ≤ x := by
    have S : (d:ℤ)*b^2 ≤ d*y^2 := by gcongr
    nlinarith
  exact add_le_add (by exact_mod_cast W)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast V) (Real.sqrt_nonneg d))

lemma powers {e : ℝ} (H : U d e) (k : ℤ) : U d (e^k) := by
  have P (n : ℕ) : U d (e^n) := by
    induction n with
    | zero => exact ⟨1,0,by simp,by simp⟩
    | succ n ih => rw [pow_succ]; exact mulU ih H
  cases k with
  | ofNat n => simpa using P n
  | negSucc n => simpa [zpow_negSucc] using (invU (P (n+1))).2

lemma squeeze {e : ℝ} (H : U d e) (E : 1 < e)
    (M : ∀ z, U d z → 1 < z → e ≤ z) {z : ℝ} (G : U d z) (Z : 0 < z) :
    ∃ k : ℤ, z = e^k := by
  let k := ⌊Real.log z / Real.log e⌋
  have L := Real.log_pos E
  have P := zero_lt_one.trans E
  have Q : 0 < e^k := by positivity
  have A : e^k ≤ z := by
    apply (Real.log_le_log_iff Q Z).mp
    rw [Real.log_zpow]
    exact (le_div_iff₀ L).mp (Int.floor_le _)
  have B : z < e*e^k := by
    apply (Real.log_lt_log_iff Z (mul_pos P Q)).mp
    rw [Real.log_mul P.ne' Q.ne',Real.log_zpow]
    have T : Real.log z < ((k:ℝ)+1)*Real.log e :=
      (div_lt_iff₀ L).mp (Int.lt_floor_add_one _)
    linarith
  have J : U d (z/e^k) := by rw [div_eq_mul_inv]; exact mulU G (invU (powers H k)).2
  have D : z/e^k = 1 := le_antisymm
    (le_of_not_gt fun h => ((div_lt_iff₀ Q).mpr B).not_ge (M _ J h)) ((one_le_div Q).mpr A)
  exact ⟨k,(div_eq_one_iff_eq Q.ne').mp D⟩

/-- nt.approx.pell-all.proof. Classification for any positive solution of least y. -/
theorem allSolutions (h : 1 ≤ d) (hd : ¬IsSquare d) :
    (∃ a b, Least d a b) ∧ ∀ a b, Least d a b → ∀ x y : ℤ,
    x^2-d*y^2 = 1 ↔ ∃ k : ℤ, x+y*R = (a+b*R)^k ∨ x+y*R = -(a+b*R)^k := by
  refine ⟨leastExists h hd, ?_⟩
  intro a b L x y
  have H : U d (a+b*R) := ⟨a,b,L.2.2.1,rfl⟩
  have E : 1 < a+b*R := by
    have A : (1:ℝ) ≤ a := by exact_mod_cast L.1
    have B : (0:ℝ) < b := by exact_mod_cast (show 0 < b from L.2.1)
    have D : 0 < d := h
    exact lt_add_of_le_of_pos A (by positivity)
  have M := fun z (g : U d z) (u : 1 < z) => minimal L g u
  rw [← coeff hd]
  constructor
  · intro G
    rcases lt_or_gt_of_ne (invU G).1 with l|r
    · obtain ⟨k,K⟩ := squeeze H E M (negU G) (neg_pos.mpr l)
      exact ⟨k,Or.inr (neg_eq_iff_eq_neg.mp K)⟩
    · obtain ⟨k,K⟩ := squeeze H E M G r
      exact ⟨k,Or.inl K⟩
  · rintro ⟨k,K|K⟩
    · rw [K]; exact powers H k
    · rw [K]; exact negU (powers H k)

end Arche.Lessons.Approximation.Pell
