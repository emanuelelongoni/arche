import Mathlib

namespace Arche.Lessons.Linear.FiniteSubgroupsOfGL2Z

open Matrix Real
noncomputable section
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Γ" => GL (Fin 2) ℤ
local notation "ι" => Int.castRingHom ℝ

variable {B : Type} [Group B]

/-- grp.linear.finite-subgroups-of-gl2-z. The determinant-one subgroup within G. -/
def plus (G : Subgroup Γ) : Subgroup G :=
  (GeneralLinearGroup.det.comp G.subtype).ker

/-- grp.linear.finite-subgroups-of-gl2-z. Real matrix representation. -/
def realRep (G : Subgroup Γ) : G →* M :=
  (ι).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp G.subtype)

/-- grp.linear.finite-subgroups-of-gl2-z.proof-integer-trace-and-averaged-inner-product.
Step average. Separate the identity summand, then reindex by right translation. -/
theorem average [Fintype B] (f : B →* M) :
    let S := ∑ h : B, (f h)ᵀ * f h
    Sᵀ = S ∧ S.PosDef ∧ ∀ g, (f g)ᵀ * S * f g = S := by
  classical
  dsimp only
  refine ⟨by simp [transpose_sum, transpose_mul], ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : B)), map_one,
        transpose_one, one_mul]
    apply PosDef.one.add_posSemidef
    apply posSemidef_sum
    intro i _
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (f i)
  · intro g
    rw [Finset.mul_sum, Finset.sum_mul]
    simpa only [Equiv.coe_mulRight, map_mul, transpose_mul, mul_assoc] using
      Equiv.sum_comp (Equiv.mulRight g) (fun h => (f h)ᵀ * f h)

/-- grp.linear.finite-subgroups-of-gl2-z.proof-integer-trace-and-averaged-inner-product.
Step conjugate. Explicit upper triangular factor, testing the form on (1,0) and (b,-a). -/
theorem factor (S : M) (hs : Sᵀ = S) (hp : S.PosDef) :
    ∃ P : M, IsUnit P.det ∧ Pᵀ * P = S := by
  let a := S 0 0
  let b := S 0 1
  let c := S 1 1
  have e : S 1 0 = b := congrArg (fun A : M => A 0 1) hs
  have ha : 0 < a := by
    have q := hp.dotProduct_mulVec_pos (x := ![1,0]) (by
      intro h; simpa using congrFun h 0)
    simpa [dotProduct, mulVec, Fin.sum_univ_two, a] using q
  have hd : 0 < a*c-b*b := by
    have q := hp.dotProduct_mulVec_pos (x := ![b,-a]) (by
      intro h; exact ha.ne' (by simpa using congrFun h 1))
    have eval : star ![b,-a] ⬝ᵥ (S *ᵥ ![b,-a]) = a * (a*c-b*b) := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, e, a, b, c]
      ring
    rw [eval] at q
    exact pos_of_mul_pos_right q ha.le
  have ht := div_pos hd ha
  have hu := sqrt_pos.2 ha
  refine ⟨!![√a, b / √a; 0, √((a*c-b*b)/a)], ?_, ?_⟩
  · simp only [isUnit_iff_ne_zero, det_fin_two, of_apply, cons_val_zero, cons_val_one,
      mul_zero, sub_zero]
    rw [← Real.sqrt_mul ha.le, mul_div_cancel₀ _ ha.ne']
    exact (sqrt_pos.2 hd).ne'
  · have last : b / √a * (b / √a) + √((a*c-b*b)/a) * √((a*c-b*b)/a) = c := by
      rw [div_mul_div_comm, mul_self_sqrt ha.le, mul_self_sqrt ht.le]
      field_simp
      ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    · change √a * √a + 0 * 0 = a
      rw [zero_mul, add_zero, mul_self_sqrt ha.le]
    · change √a * (b / √a) + 0 * _ = b
      rw [zero_mul, add_zero, mul_div_cancel₀ _ hu.ne']
    · change b / √a * √a + _ * 0 = S 1 0
      rw [mul_zero, add_zero, div_mul_cancel₀ _ hu.ne', e]
    · exact last

/-- grp.linear.finite-subgroups-of-gl2-z.proof-integer-trace-and-averaged-inner-product.
Step conjugate. An injective homomorphism presents its image with the original group
as carrier. The equation AᵀA = 1 expresses orthogonality. -/
theorem conjugate (G : Subgroup Γ) (S : M) (hs : Sᵀ = S) (hp : S.PosDef)
    (inv : ∀ g, (realRep G g)ᵀ * S * realRep G g = S) :
    ∃ f : G →* M, Function.Injective f ∧ (∀ g, (f g)ᵀ * f g = 1) ∧
      (∀ g, (f g).det = ((g.val.val.det : ℤ) : ℝ)) ∧
      (∀ g, (f g).trace = ((g.val.val.trace : ℤ) : ℝ)) := by
  obtain ⟨P,u,hP⟩ := factor S hs hp
  have L := nonsing_inv_mul P u
  have R := mul_nonsing_inv P u
  let F := realRep G
  let f : G →* M := {
    toFun g := P * F g * P⁻¹
    map_one' := by rw [map_one, mul_one, R]
    map_mul' x y := by
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc P⁻¹ P, L, one_mul] }
  have eq (g : G) : f g = P * F g * P⁻¹ := rfl
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x y h
    have back (g : G) : P⁻¹ * f g * P = F g := by
      rw [eq, ← mul_assoc, ← mul_assoc, L, one_mul, mul_assoc, L, mul_one]
    have he := (back x).symm.trans ((congrArg (fun A => P⁻¹ * A * P) h).trans (back y))
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact Int.cast_injective (α := ℝ) (congrArg (fun A : M => A i j) he)
  · intro g
    have v : (F g)ᵀ * (Pᵀ * P) * F g = Pᵀ * P := by rw [hP]; exact inv g
    rw [eq, transpose_mul, transpose_mul]
    calc
      _ = (P⁻¹)ᵀ * ((F g)ᵀ * (Pᵀ * P) * F g) * P⁻¹ := by simp only [mul_assoc]
      _ = 1 := by rw [v, ← mul_assoc, ← transpose_mul, R, transpose_one, one_mul, R]
  · intro g
    rw [eq, det_mul, det_mul, mul_right_comm, ← det_mul, R, det_one, one_mul]
    exact ((ι).map_det g.val.val).symm
  · intro g
    rw [eq, trace_mul_comm, ← mul_assoc, L, one_mul]
    exact (AddMonoidHom.map_trace ι g.val.val).symm

/-- grp.linear.finite-subgroups-of-o2. Faithful rotations act by the nth roots
of unity. The positive primitive root gives the specified generator even at n = 1. -/
theorem rotations [Finite B] (f : B →* M) (inj : Function.Injective f)
    (orth : ∀ x, (f x)ᵀ * f x = 1) (det : ∀ x, (f x).det = 1) :
    let t := 2 * π / Nat.card B
    ∃ r : B, f r = !![cos t, -sin t; sin t, cos t] ∧ Subgroup.zpowers r = ⊤ := by
  let n := Nat.card B
  have hn : n ≠ 0 := Nat.card_pos.ne'
  let : NeZero n := ⟨hn⟩
  let z (x : B) : ℂ := ⟨f x 0 0, f x 1 0⟩
  have shape (x : B) : f x = !![(z x).re, -(z x).im; (z x).im, (z x).re] := by
    have e : f x = !![f x 0 0, f x 0 1; f x 1 0, f x 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have h : f x ∈ specialOrthogonalGroup (Fin 2) ℝ :=
      mem_specialOrthogonalGroup_iff.mpr
        ⟨(mem_orthogonalGroup_iff _ _).mpr (mul_eq_one_comm.mp (orth x)), det x⟩
    rw [e] at h
    obtain ⟨a,b,_⟩ := of_mem_specialOrthogonalGroup_fin_two_iff.mp h
    exact e.trans (by simp [z, a, b])
  let χ : B →* ℂ := {
    toFun := z
    map_one' := by apply Complex.ext <;> simp [z]
    map_mul' x y := by
      change z (x*y) = z x * z y
      change (⟨f (x*y) 0 0, f (x*y) 1 0⟩ : ℂ) = z x * z y
      rw [map_mul, shape x, shape y]
      apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  have ci : Function.Injective χ := by
    intro x y he
    change z x = z y at he
    apply inj
    rw [shape x, shape y, he]
  let w := Complex.exp (2 * π * Complex.I / n)
  have hw : IsPrimitiveRoot w n := Complex.isPrimitiveRoot_exp n hn
  have ex (x : B) : ∃ i : Fin n, w ^ i.val = χ x := by
    obtain ⟨i,hi,e⟩ := hw.eq_pow_of_pow_eq_one (ξ := χ x)
      (by rw [← map_pow, show x ^ n = 1 from pow_card_eq_one', map_one])
    exact ⟨⟨i,hi⟩,e⟩
  choose idx hi using ex
  have bij := (Nat.bijective_iff_injective_and_card idx).mpr
    ⟨fun x y h => ci (by rw [← hi x, ← hi y, h]), by simp [n]⟩
  obtain ⟨k,hk,ek⟩ := hw.eq_pow_of_pow_eq_one hw.pow_eq_one
  obtain ⟨r,hr⟩ := bij.2 ⟨k,hk⟩
  have er : χ r = w := by rw [← hi r, hr]; exact ek
  refine ⟨r, ?_, (Subgroup.eq_top_iff' _).mpr ?_⟩
  · have ew : z r = Complex.exp (((2 * π / n : ℝ) : ℂ) * Complex.I) := by
      refine er.trans ?_
      unfold w
      push_cast
      rw [div_mul_eq_mul_div]
    rw [shape r, ew, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · intro x
    exact ⟨((idx x).val : ℤ), by
      dsimp only
      rw [zpow_natCast]
      exact ci (by rw [map_pow, er, hi])⟩

/-- grp.linear.orthogonal-group. The other determinant sign. -/
theorem negativeDet {A : M} (h : Aᵀ * A = 1) (hne : A.det ≠ 1) : A.det = -1 := by
  have d := congrArg Matrix.det h
  rw [det_mul, det_transpose, det_one] at d
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (A.det - 1) * (A.det - -1) = 0 by
    nlinarith)).resolve_left (sub_ne_zero.mpr hne)

/-- grp.linear.o2-rotations-and-reflections and grp.linear.rotation-reflection-rules.
The negative determinant normal form is symmetric, so orthogonality gives R2.
Applying it also to sr gives R3. -/
theorem reflections (f : B →* M) (inj : Function.Injective f)
    (orth : ∀ x, (f x)ᵀ * f x = 1) (s : B) (hs : (f s).det ≠ 1) :
    orderOf s = 2 ∧ ∀ r, (f r).det = 1 → s * r * s⁻¹ = r⁻¹ := by
  have sqr (x : B) (hx : (f x).det ≠ 1) : x * x = 1 := by
    have neg := negativeDet (orth x) hx
    have adj : (f x).adjugate = -(f x)ᵀ := by
      calc
        _ = (f x)ᵀ * (f x * (f x).adjugate) := by rw [← mul_assoc, orth, one_mul]
        _ = _ := by rw [mul_adjugate, neg, neg_one_smul, mul_neg, mul_one]
    rw [adjugate_fin_two] at adj
    have off : f x 0 1 = f x 1 0 := by
      simpa using congrArg (fun A : M => A 0 1) adj
    have sym : (f x)ᵀ = f x := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [off]
    apply inj
    rw [map_mul, map_one]
    simpa only [sym] using orth x
  have ss := sqr s hs
  refine ⟨orderOf_eq_prime (by rw [sq,ss]) (by rintro rfl; simp at hs), ?_⟩
  intro r hr
  have sr := sqr (s*r) (by rw [map_mul, det_mul, hr, mul_one]; exact hs)
  rw [show s⁻¹ = s from inv_eq_of_mul_eq_one_right ss]
  exact eq_inv_of_mul_eq_one_left (by rw [mul_assoc (s*r)]; exact sr)


/-- grp.linear.finite-subgroups-of-o2. Identify the two cosets with the two
constructors of DihedralGroup, including n = 1 and n = 2. -/
theorem dihedral [Finite B] (K : Subgroup B) [IsCyclic K] (s : B) (hs : s ∉ K)
    (ss : s * s = 1) (coset : ∀ x, x ∉ K → s * x ∈ K)
    (inv : ∀ x ∈ K, s * x * s⁻¹ = x⁻¹) :
    Nonempty (B ≃* DihedralGroup (Nat.card K)) := by
  let n := Nat.card K
  let : NeZero n := ⟨Nat.card_pos.ne'⟩
  let e : Multiplicative (ZMod n) ≃* K := mulEquivOfCyclicCardEq (by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  let a (i : ZMod n) : B := (e (Multiplicative.ofAdd i)).val
  have am (i : ZMod n) : a i ∈ K := (e _).property
  have ai : Function.Injective a := fun _ _ h =>
    congrArg Multiplicative.toAdd (e.injective (Subtype.ext h))
  have outside (i : ZMod n) : s * a i ∉ K := fun h =>
    hs (by simpa using K.mul_mem h (K.inv_mem (am i)))
  have add (i j : ZMod n) : a (i+j) = a i * a j :=
    congrArg Subtype.val (map_mul e (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
  have sub (j i : ZMod n) : a (j-i) = (a i)⁻¹ * a j := by
    rw [sub_eq_neg_add, add]
    exact congrArg (· * a j) (congrArg Subtype.val (map_inv e (Multiplicative.ofAdd i)))
  have slide (i : ZMod n) : a i * s = s * (a i)⁻¹ := by
    rw [← inv _ (am i), ← mul_assoc, ← mul_assoc, ss, one_mul,
        inv_eq_of_mul_eq_one_right ss]
  let f : DihedralGroup n → B
    | .r i => a i
    | .sr i => s * a i
  have bij : Function.Bijective f := by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg DihedralGroup.r (ai h)
      · exact (outside j ((show a i = s * a j from h) ▸ am i)).elim
      · exact (outside i ((show a j = s * a i from h.symm) ▸ am j)).elim
      · exact congrArg DihedralGroup.sr (ai (mul_left_cancel (a := s) h))
    · intro x
      by_cases hx : x ∈ K
      · obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
        exact ⟨.r i.toAdd, congrArg Subtype.val hi⟩
      · obtain ⟨i,hi⟩ := e.surjective ⟨s*x,coset x hx⟩
        refine ⟨.sr i.toAdd, ?_⟩
        change s * a i.toAdd = x
        rw [show a i.toAdd = s*x from congrArg Subtype.val hi, ← mul_assoc, ss, one_mul]
  suffices h : ∀ x y, f (x*y) = f x * f y from
    ⟨(show DihedralGroup n ≃* B from { Equiv.ofBijective f bij with map_mul' := h }).symm⟩
  rintro (i|i) (j|j)
  · exact add i j
  · change s * a (j-i) = a i * (s * a j)
    rw [sub, ← mul_assoc (a i), slide, mul_assoc]
  · change s * a (i+j) = s * a i * a j
    rw [add, mul_assoc]
  · change a (j-i) = s * a i * (s * a j)
    rw [sub, mul_assoc s, ← mul_assoc (a i), slide, ← mul_assoc s, ← mul_assoc s, ss, one_mul]

/-- grp.linear.finite-subgroups-of-gl2-z. The two alternatives, stated within B. -/
def alternatives (K : Subgroup B) : Prop :=
  (K = ⊤ → IsCyclic B ∧ Nat.card B = Nat.card K) ∧
  (K ≠ ⊤ → Nat.card B = 2 * Nat.card K ∧
    (∀ s ∉ K, orderOf s = 2 ∧ ∀ r ∈ K, s * r * s⁻¹ = r⁻¹) ∧
    Nonempty (B ≃* DihedralGroup (Nat.card K)))

/-- grp.linear.finite-subgroups-of-gl2-z.proof-integer-trace-and-averaged-inner-product.
Step classify. Proves the needed grp.linear.finite-subgroups-of-o2 for any finite
group faithfully represented in O(2), with determinant kernel K. -/
theorem classify [Finite B] (f : B →* M) (inj : Function.Injective f)
    (orth : ∀ x, (f x)ᵀ * f x = 1) (K : Subgroup B)
    (ker : ∀ x, x ∈ K ↔ (f x).det = 1) :
    let t := 2 * π / Nat.card K
    (∃ r : K, f r = !![cos t, -sin t; sin t, cos t] ∧ Subgroup.zpowers r = ⊤) ∧
    IsCyclic K ∧ alternatives K := by
  obtain ⟨r, hr, gen⟩ := rotations (f.comp K.subtype)
    (inj.comp K.subtype_injective) (fun x => orth x) (fun x => (ker x).mp x.property)
  have cyc : IsCyclic K := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨r,gen⟩
  refine ⟨⟨r,hr,gen⟩,cyc,?_,?_⟩
  · intro ht
    subst K
    exact ⟨isCyclic_of_surjective Subgroup.topEquiv.toMonoidHom Subgroup.topEquiv.surjective,
      (Nat.card_congr Subgroup.topEquiv.toEquiv).symm⟩
  · intro ht
    have acts (s : B) (hs : s ∉ K) :
        orderOf s = 2 ∧ ∀ x ∈ K, s * x * s⁻¹ = x⁻¹ := by
      obtain ⟨o,h⟩ := reflections f inj orth s (mt (ker s).mpr hs)
      exact ⟨o,fun x hx => h x ((ker x).mp hx)⟩
    have neg (x : B) (hx : x ∉ K) : (f x).det = -1 := by
      exact negativeDet (orth x) (mt (ker x).mpr hx)
    obtain ⟨s,hs⟩ := not_forall.mp (mt (Subgroup.eq_top_iff' K).mpr ht)
    have ss := pow_orderOf_eq_one s
    rw [(acts s hs).1, sq] at ss
    have coset (x : B) (hx : x ∉ K) : s*x ∈ K := by
      rw [ker, map_mul, det_mul, neg s hs, neg x hx, neg_mul_neg, one_mul]
    obtain ⟨e⟩ := dihedral K s hs ss coset (acts s hs).2
    exact ⟨(Nat.card_congr e.toEquiv).trans DihedralGroup.nat_card, acts, ⟨e⟩⟩

/-- grp.linear.finite-subgroups-of-gl2-z. The five allowed orders. -/
def allowed (n : ℕ) : Prop := n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6

/-- grp.linear.finite-subgroups-of-gl2-z.proof-integer-trace-and-averaged-inner-product.
Step trace. Strict monotonicity on [0,π] traps the trace between consecutive integers. -/
theorem traceBound (n : ℕ) (hn : 0 < n) (z : ℤ)
    (hz : 2 * cos (2 * π / n) = z) : allowed n := by
  have p := pi_pos
  by_cases big : 7 ≤ n
  · have seven : (7 : ℝ) ≤ n := by exact_mod_cast big
    have low : 0 < 2 * π / n := by positivity
    have high : 2 * π / n < π / 3 := by
      rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ))]
      nlinarith
    have l := cos_lt_cos_of_nonneg_of_le_pi low.le (by linarith) high
    have u := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) low
    rw [cos_pi_div_three] at l
    rw [cos_zero] at u
    have a : (1 : ℝ) < z := by linarith
    have b : (z : ℝ) < 2 := by linarith
    have : 1 < z := by exact_mod_cast a
    have : z < 2 := by exact_mod_cast b
    omega
  by_cases five : n = 5
  · subst n
    norm_num at hz
    have l := cos_lt_cos_of_nonneg_of_le_pi (x := 2*π/5) (y := π/2)
      (by linarith) (by linarith) (by linarith)
    have u := cos_lt_cos_of_nonneg_of_le_pi (x := π/3) (y := 2*π/5)
      (by linarith) (by linarith) (by linarith)
    rw [cos_pi_div_two] at l
    rw [cos_pi_div_three] at u
    have a : (0 : ℝ) < z := by linarith
    have b : (z : ℝ) < 1 := by linarith
    have : 0 < z := by exact_mod_cast a
    have : z < 1 := by exact_mod_cast b
    omega
  unfold allowed
  omega

/-- grp.linear.finite-subgroups-of-gl2-z. Part 2, using the subgroup of G so
that equality with G is expressed by equality with top. -/
def subgroupResult (G : Subgroup Γ) : Prop :=
  allowed (Nat.card (plus G)) ∧ IsCyclic (plus G) ∧ alternatives (plus G)

/-- grp.linear.finite-subgroups-of-gl2-z.proof-integer-trace-and-averaged-inner-product.
Step orders. Apply part 2 to the cyclic subgroup and split on determinant one. -/
theorem orders (classif : ∀ G : Subgroup Γ, Finite G → subgroupResult G)
    (g : Γ) (hg : IsOfFinOrder g) : allowed (orderOf g) := by
  let G := Subgroup.zpowers g
  let x : G := ⟨g,Subgroup.mem_zpowers g⟩
  obtain ⟨bound,_,_,other⟩ := classif G hg.finite_zpowers
  by_cases h : x ∈ plus G
  · have d : GeneralLinearGroup.det g = 1 := h
    have top : plus G = ⊤ := by
      apply (Subgroup.eq_top_iff' _).mpr
      intro y
      change GeneralLinearGroup.det y.val = 1
      obtain ⟨i,e⟩ := Subgroup.mem_zpowers_iff.mp y.property
      rw [← e, map_zpow, d, _root_.one_zpow]
    rw [top, Subgroup.card_top] at bound
    rw [← Nat.card_zpowers]
    exact bound
  · have ht : plus G ≠ ⊤ := fun e => h (by rw [e]; trivial)
    have o : orderOf g = 2 := (Subgroup.orderOf_coe x).trans ((other ht).2.1 x h).1
    exact Or.inr (Or.inl o)

/-- grp.linear.finite-subgroups-of-gl2-z and
grp.linear.finite-subgroups-of-gl2-z.proof-integer-trace-and-averaged-inner-product.
Both numbered assertions, including the actual dihedral isomorphism. The lattice
examples realising the nine types are separate from these implications. -/
theorem finiteSubgroupsOfGL2Z :
    (∀ g : Γ, IsOfFinOrder g → allowed (orderOf g)) ∧
    (∀ G : Subgroup Γ, Finite G → subgroupResult G) := by
  have partTwo (G : Subgroup Γ) (hG : Finite G) : subgroupResult G := by
    let : Fintype G := Fintype.ofFinite G
    -- average
    obtain ⟨sym,pos,invar⟩ := average (realRep G)
    -- conjugate
    obtain ⟨f,inj,orth,det,tr⟩ := conjugate G _ sym pos invar
    have ker (x : G) : x ∈ plus G ↔ (f x).det = 1 := by
      rw [det]
      change GeneralLinearGroup.det x.val = 1 ↔ _
      rw [← Units.val_inj]
      change x.val.val.det = 1 ↔ _
      norm_cast
    -- classify
    obtain ⟨⟨r,hr,_⟩,cyc,casesG⟩ := classify f inj orth (plus G) ker
    -- trace
    have integerTrace := tr r.val
    rw [hr, trace_fin_two] at integerTrace
    refine ⟨traceBound _ Nat.card_pos r.val.val.val.trace ?_,cyc,casesG⟩
    simpa [two_mul] using integerTrace
  -- orders
  exact ⟨orders partTwo,partTwo⟩

end
end Arche.Lessons.Linear.FiniteSubgroupsOfGL2Z

#print axioms Arche.Lessons.Linear.FiniteSubgroupsOfGL2Z.finiteSubgroupsOfGL2Z
