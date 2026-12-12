import Mathlib
import Arche.Lessons.Linear.NonsplitTorus
import Arche.Lessons.Linear.SylowOfSL2

namespace Arche.Lessons.Linear.InvolutionsAndQuaternionsInSL2
open Matrix
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2)
variable {F : Type*} [Field F]

-- square-formula: grp.linear.two-by-two-trace-determinant-identity
theorem squareFormula (A : SL₂ F) :
    (A : Mat₂ F) * (A : Mat₂ F) = trace (A : Mat₂ F) • (A : Mat₂ F) - 1 := by
  rw [NonsplitTorus.traceDet, A.det_coe, one_smul]

-- linear-condition (core)
theorem linearCondition (A : SL₂ F) :
    A * A = 1 ↔ trace (A : Mat₂ F) • (A : Mat₂ F) = (2 : F) • (1 : Mat₂ F) := by
  have hcoe : A * A = 1 ↔ (A : Mat₂ F) * (A : Mat₂ F) = 1 :=
    ⟨fun h => congrArg (fun B : SL₂ F => (B : Mat₂ F)) h, fun h => Subtype.ext h⟩
  rw [hcoe, squareFormula, sub_eq_iff_eq_add, two_smul]

/-- Source: grp.linear.elements-of-order-two-in-sl2, part 1.
Over a field where two is nonzero, the only square roots of the identity are ±I. -/
-- odd-case
theorem squareOneOdd (h2 : (2 : F) ≠ 0) (A : SL₂ F) :
    A * A = 1 ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro h
    have hs := (linearCondition A).mp h
    have htrace : trace (A : Mat₂ F) ≠ 0 := by
      intro hz
      have hh := congrArg (fun M : Mat₂ F => M 0 0) hs
      simp [hz] at hh
      exact h2 hh.symm
    have hscalar : (A : Mat₂ F) = (2 / trace (A : Mat₂ F)) • (1 : Mat₂ F) := by
      apply (smul_right_injective (Mat₂ F) htrace)
      change trace (A : Mat₂ F) • (A : Mat₂ F) =
        trace (A : Mat₂ F) • ((2 / trace (A : Mat₂ F)) • (1 : Mat₂ F))
      rw [smul_smul, mul_div_cancel₀ _ htrace]
      exact hs
    let a : F := 2 / trace (A : Mat₂ F)
    change (A : Mat₂ F) = a • (1 : Mat₂ F) at hscalar
    have hsq := congrArg (fun B : SL₂ F => (B : Mat₂ F)) h
    change (A : Mat₂ F) * (A : Mat₂ F) = 1 at hsq
    rw [hscalar, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul] at hsq
    have ha : a ^ 2 = 1 := by
      simpa [pow_two] using congrArg (fun M : Mat₂ F => M 0 0) hsq
    rcases (sq_eq_one_iff.mp ha) with hp | hm
    · left
      apply Subtype.ext
      simpa [hp] using hscalar
    · right
      apply Subtype.ext
      simpa [hm] using hscalar
  · rintro (rfl | rfl) <;> simp

/-- Source: grp.linear.elements-of-order-two-in-sl2, part 1.
The negative identity is the unique element of order two. -/
theorem orderTwoOdd (h2 : (2 : F) ≠ 0) (A : SL₂ F) :
    orderOf A = 2 ↔ A = -1 := by
  have hn : (-1 : SL₂ F) ≠ 1 := by
    intro h
    have e := congrArg (fun B : SL₂ F => (B : Mat₂ F) 0 0) h
    have e' : -(1 : F) = 1 := by simpa using e
    exact h2 (by linear_combination -e')
  rw [orderOf_eq_prime_iff, pow_two, squareOneOdd h2 A]
  aesop


theorem subgroupUnique (h : (2 : F) ≠ 0) (H : Subgroup (SL₂ F)) :
    Set.Subsingleton {A : H | orderOf A = 2} := by
  intro A ha B hb
  exact Subtype.ext (((orderTwoOdd h _).mp ((Subgroup.orderOf_coe A).trans ha)).trans
    ((orderTwoOdd h _).mp ((Subgroup.orderOf_coe B).trans hb)).symm)

/-- Source: grp.linear.elements-of-order-two-in-sl2, part 2.
Over a field where two is zero, squaring to the identity is equivalent to trace zero. -/
-- even-case
theorem squareOneEven (h2 : (2 : F) = 0) (A : SL₂ F) :
    A * A = 1 ↔ trace (A : Mat₂ F) = 0 := by
  rw [linearCondition, h2, zero_smul, smul_eq_zero]
  have hn : (A : Mat₂ F) ≠ 0 := by
    intro hz
    have hd := A.det_coe
    rw [hz, det_zero] at hd
    exact zero_ne_one hd
  simp [hn]

/-- Source: grp.linear.elements-of-order-two-in-sl2, part 2.
In characteristic two, the involutions are the nonidentity matrices of trace zero. -/
theorem orderTwoEven (h2 : (2 : F) = 0) (A : SL₂ F) :
    orderOf A = 2 ↔ trace (A : Mat₂ F) = 0 ∧ A ≠ 1 := by
  rw [orderOf_eq_prime_iff, pow_two, squareOneEven h2 A]

-- count: the two summands encode (a,b) with b nonzero, and c with b zero.
theorem count [Finite F] (h2 : (2 : F) = 0) :
    Nat.card { A : SL₂ F // orderOf A = 2 } = Nat.card F ^ 2 - 1 := by
  classical
  let T := { A : SL₂ F // trace (A : Mat₂ F) = 0 }
  let make (a b c : F) (e : a^2 + b*c = 1) : T :=
    ⟨⟨!![a,b;c,a], by
      simp [det_fin_two]
      linear_combination e - h2*b*c⟩, by
        change trace (!![a,b;c,a] : Mat₂ F) = 0
        simp [trace_fin_two]
        linear_combination h2*a⟩
  let build : (F × Fˣ) ⊕ F → T
    | .inl (a,b) => make a b ((1-a^2)/b.val) (by rw [mul_div_cancel₀ _ b.ne_zero]; ring)
    | .inr c => make 1 0 c (by simp)
  have cardT : Nat.card T = Nat.card F ^ 2 := by
    have bij : Function.Bijective build := by
      constructor
      · rintro (⟨a,b⟩ | c) (⟨d,e⟩ | f) h
        all_goals
          have u := congrArg (fun A : T => (A.val : Mat₂ F) 0 1) h
        · have v := congrArg (fun A : T => (A.val : Mat₂ F) 0 0) h
          exact congrArg Sum.inl (Prod.ext v (Units.ext u))
        · exact (b.ne_zero u).elim
        · exact (e.ne_zero u.symm).elim
        · exact congrArg Sum.inr (congrArg (fun A : T => (A.val : Mat₂ F) 1 0) h)
      · intro A
        let a := (A.val : Mat₂ F) 0 0
        let b := (A.val : Mat₂ F) 0 1
        let c := (A.val : Mat₂ F) 1 0
        have d : (A.val : Mat₂ F) 1 1 = a := by
          have t := A.property
          rw [trace_fin_two] at t
          unfold a
          linear_combination t - h2 * (A.val : Mat₂ F) 0 0
        have eq : a^2 + b*c = 1 := by
          have hd := A.val.det_coe
          rw [det_fin_two, d] at hd
          change a*a-b*c = 1 at hd
          linear_combination hd + h2*b*c
        by_cases hb : b = 0
        · have ha : a = 1 := by
            apply sub_eq_zero.mp
            apply sq_eq_zero_iff.mp
            rw [hb] at eq
            linear_combination eq + h2*(1-a)
          refine ⟨.inr c, Subtype.ext (Subtype.ext ?_)⟩
          ext i j
          fin_cases i <;> fin_cases j
          · exact ha.symm
          · exact hb.symm
          · rfl
          · exact ha.symm.trans d.symm
        · refine ⟨.inl (a, Units.mk0 b hb), Subtype.ext (Subtype.ext ?_)⟩
          ext i j
          fin_cases i <;> fin_cases j
          · rfl
          · rfl
          · exact (div_eq_iff hb).mpr (by linear_combination -eq : 1-a^2 = c*b)
          · exact d.symm
    rw [← Nat.card_congr (Equiv.ofBijective build bij), Nat.card_sum, Nat.card_prod,
      Nat.card_units]
    have := Nat.card_pos (α := F)
    rw [Nat.mul_sub, mul_one, pow_two, Nat.sub_add_cancel (by nlinarith)]
  let e : {A : SL₂ F // orderOf A = 2} ≃ {A : T // A.val ≠ 1} :=
    { toFun := fun A => ⟨⟨A.val, (squareOneEven h2 A.val).1
          (by simpa [pow_two] using (orderOf_eq_prime_iff.1 A.property).1)⟩,
          (orderOf_eq_prime_iff.1 A.property).2⟩
      invFun := fun A => ⟨A.val.val, orderOf_eq_prime
          (by simpa [pow_two] using (squareOneEven h2 A.val.val).2 A.val.property) A.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let identity : T := ⟨1, (squareOneEven h2 1).1 (by simp)⟩
  let e' : {A : T // A.val ≠ 1} ≃ {A : T // ¬ A = identity} :=
    Equiv.subtypeEquivRight (fun A => not_congr ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩)
  let : Fintype T := Fintype.ofFinite T
  rw [Nat.card_congr (e.trans e'), Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, cardT]

-- centre: grp.linear.centre-of-gl, part 2 via SylowOfSL2.memCentreIff
theorem centre :
    (-1 : SL₂ F) ∈ Subgroup.center (SL₂ F) ∧
    ((2 : F) = 0 → (-1 : SL₂ F) = 1 ∧ Subgroup.center (SL₂ F) = ⊥ ∧
      ∀ A : SL₂ F, orderOf A = 2 → A ∉ Subgroup.center (SL₂ F)) := by
  refine ⟨(SylowOfSL2.memCentreIff _).2 (.inr rfl), fun h => ?_⟩
  have e : -(1 : F) = 1 := neg_eq_iff_add_eq_zero.2 (by rwa [one_add_one_eq_two])
  have n : (-1 : SL₂ F) = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e]
  have z : Subgroup.center (SL₂ F) = ⊥ := by
    ext A
    rw [SylowOfSL2.memCentreIff, n, or_self, Subgroup.mem_bot]
  exact ⟨n,z,fun A ha hA => ((orderTwoEven h A).mp ha).2 (by simpa [z] using hA)⟩

theorem involutions :
    ((2 : F) ≠ 0 → (∀ A : SL₂ F, (A*A = 1 ↔ A = 1 ∨ A = -1) ∧
      (orderOf A = 2 ↔ A = -1)) ∧
      ∀ H : Subgroup (SL₂ F), Set.Subsingleton {A : H | orderOf A = 2}) ∧
    ((2 : F) = 0 → ∀ A : SL₂ F, (A*A = 1 ↔ trace (A : Mat₂ F) = 0) ∧
      (orderOf A = 2 ↔ trace (A : Mat₂ F) = 0 ∧ A ≠ 1)) ∧
    (∀ [Finite F], (2 : F) = 0 →
      Nat.card {A : SL₂ F // orderOf A = 2} = Nat.card F ^ 2 - 1) ∧
    (-1 : SL₂ F) ∈ Subgroup.center (SL₂ F) ∧
    ((2 : F) = 0 → (-1 : SL₂ F) = 1 ∧ Subgroup.center (SL₂ F) = ⊥ ∧
      ∀ A : SL₂ F, orderOf A = 2 → A ∉ Subgroup.center (SL₂ F)) :=
  ⟨fun h => ⟨fun A => ⟨squareOneOdd h A, orderTwoOdd h A⟩, subgroupUnique h⟩,
   fun h A => ⟨squareOneEven h A, orderTwoEven h A⟩, fun h => count h, centre⟩

-- relations: SylowOfSL2.quaternionRelations multiplies the displayed matrices.
theorem relations (x y : F) (h : x^2 + y^2 = -1) :
    ∃ w b : SL₂ F, (w : Mat₂ F) = !![0,1;-1,0] ∧ (b : Mat₂ F) = !![x,y;y,-x] ∧
    w*w = -1 ∧ b*b = -1 ∧ b*w = -(w*b) := by
  obtain ⟨d,e,u,v,t⟩ := SylowOfSL2.quaternionRelations x y h
  exact ⟨⟨_,d⟩,⟨_,e⟩,rfl,rfl,Subtype.ext u,Subtype.ext v,Subtype.ext t⟩

def signed (w b : SL₂ F) : Set (SL₂ F) := {1,-1,w,-w,b,-b,w*b,-(w*b)}

-- table (core): no entry calculations and no restriction on characteristic.
theorem table (w b : SL₂ F) (hw : w*w = -1) (hb : b*b = -1) (t : b*w = -(w*b)) :
    let c := w*b
    c*c = -1 ∧ b*c = w ∧ c*b = -w ∧ c*w = b ∧ w*c = -b ∧ w*b = c ∧ b*w = -c ∧
    ∀ u ∈ signed w b, ∀ v ∈ signed w b, u*v ∈ signed w b := by
  let c := w*b
  have cc : c*c = -1 := calc
    c*c = w * ((b*w)*b) := by simp only [c, mul_assoc]
    _ = -(w*w*(b*b)) := by simp only [t, neg_mul, mul_neg, mul_assoc]
    _ = -1 := by simp [hw,hb]
  have cb : c*b = -w := by simp [c, mul_assoc, hb]
  have bc : b*c = w := by
    change b*(w*b) = w
    rw [← mul_assoc,t,neg_mul,cb,neg_neg]
  have wc : w*c = -b := by simp [c, ← mul_assoc, hw]
  have cw : c*w = b := by
    change (w*b)*w = b
    rw [mul_assoc,t,mul_neg,wc,neg_neg]
  refine ⟨cc,bc,cb,cw,wc,rfl,t,?_⟩
  let P : Set (SL₂ F) := {1,w,b,c}
  have split (m) (hm : m ∈ signed w b) : m ∈ P ∨ -m ∈ P := by
    simp only [signed, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [P,c]
  have neg (m) (hm : m ∈ signed w b) : -m ∈ signed w b := by
    simp only [signed, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [signed]
  have pos (u) (hu : u ∈ P) (v) (hv : v ∈ P) : u*v ∈ signed w b := by
    simp only [P,Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
    rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;>
      simp [signed,hw,hb,cc,cb,bc,wc,cw,t,show w*b = c from rfl]
  intro u hu v hv
  rcases split u hu with a|a <;> rcases split v hv with d|d
  · exact pos _ a _ d
  · simpa using neg _ (pos _ a _ d)
  · simpa using neg _ (pos _ a _ d)
  · simpa using pos _ a _ d

-- quoted result: grp.foundations.finite-subgroup-test
theorem finiteTest {G : Type*} [Group G] (S : Set G) (fin : S.Finite)
    (ne : S.Nonempty) (cl : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) :
    ∃ H : Subgroup G, (H : Set G) = S := by
  let : Finite S := fin
  have onto (a) (ha : a ∈ S) (b) (hb : b ∈ S) : ∃ c ∈ S, a*c = b := by
    let f : S → S := fun x => ⟨a*x.val,cl a ha _ x.property⟩
    obtain ⟨x,hx⟩ := Finite.surjective_of_injective (f := f)
      (fun x y h => Subtype.ext (mul_left_cancel (congrArg Subtype.val h : a*x.val = a*y.val)))
      ⟨b,hb⟩
    exact ⟨x,x.property,congrArg Subtype.val hx⟩
  obtain ⟨a,ha⟩ := ne
  obtain ⟨x,hx,he⟩ := onto a ha a ha
  have one : (1 : G) ∈ S := (mul_left_cancel (he.trans (mul_one a).symm) : x = 1) ▸ hx
  refine ⟨{ carrier := S, mul_mem' := fun {a b} ha hb => cl a ha b hb, one_mem' := one, inv_mem' := ?_ },rfl⟩
  intro b hb
  obtain ⟨y,hy,ey⟩ := onto b hb 1 one
  exact (inv_eq_of_mul_eq_one_right ey).symm ▸ hy

-- subgroup
theorem subgroup (w b : SL₂ F) (cl : ∀ u ∈ signed w b, ∀ v ∈ signed w b, u*v ∈ signed w b) :
    ∃ H : Subgroup (SL₂ F), (H : Set (SL₂ F)) = signed w b :=
  finiteTest _ (by unfold signed; simp) ⟨1,by simp [signed]⟩ cl

-- eight-elements
theorem eightElements (h : (2 : F) ≠ 0) (w b : SL₂ F)
    (hw : w*w = -1) (hb : b*b = -1) (t : b*w = -(w*b))
    (cc : w*b*(w*b) = -1) (H : Subgroup (SL₂ F)) (hs : (H : Set (SL₂ F)) = signed w b) :
    Nat.card H = 8 ∧ ∃ x y : H, x*y ≠ y*x := by
  have hn : (-1 : SL₂ F) ≠ 1 :=
    (orderOf_eq_prime_iff.mp ((orderTwoOdd h _).mpr rfl)).2
  have diff (m : SL₂ F) : m ≠ -m := by
    intro e
    exact hn (mul_right_cancel (show (-1 : SL₂ F)*m = 1*m by simpa using e.symm))
  have nons (m : SL₂ F) (sq : m*m = -1) : m ≠ 1 ∧ m ≠ -1 := by
    constructor <;> intro e <;> apply hn <;> rw [← sq, e] <;> simp
  obtain ⟨w1,wn⟩ := nons w hw
  obtain ⟨b1,bn⟩ := nons b hb
  obtain ⟨c1,cn⟩ := nons _ cc
  have nc : b*w ≠ w*b := by rw [t]; exact (diff _).symm
  have bw : b ≠ w := fun e => nc (by rw [e])
  have bw' : b ≠ -w := fun e => nc (by rw [e,neg_mul,mul_neg])
  have cw : w*b ≠ w := fun e => b1 (mul_left_cancel (e.trans (mul_one w).symm))
  have cw' : w*b ≠ -w := fun e => bn (mul_left_cancel (e.trans (mul_neg_one w).symm))
  have cb : w*b ≠ b := fun e => w1 (mul_right_cancel (e.trans (one_mul b).symm))
  have cb' : w*b ≠ -b := fun e => wn (mul_right_cancel (e.trans (neg_one_mul b).symm))
  constructor
  · change (H : Set (SL₂ F)).ncard = 8
    rw [hs]
    have rev : signed w b = {w*b,-(w*b),b,-b,w,-w,1,-1} := by
      ext z
      simp only [signed,Set.mem_insert_iff,Set.mem_singleton_iff]
      simp only [or_assoc,or_left_comm,or_comm]
    rw [rev]
    have add (a : SL₂ F) (S : Set (SL₂ F)) (fin : S.Finite) (p : a ∉ S) (n : -a ∉ S) :
        (insert a (insert (-a) S)).ncard = S.ncard + 1 + 1 := by
      rw [Set.ncard_insert_of_notMem (a := a) (by simp [diff,p]) (fin.insert _),
          Set.ncard_insert_of_notMem n fin]
    rw [add (w*b) {b,-b,w,-w,1,-1} (by simp) (by simp [cw,cw',cb,cb',c1,cn])
          (by simp [neg_eq_iff_eq_neg,cw,cw',cb,cb',c1,cn]),
        add b {w,-w,1,-1} (by simp) (by simp [bw,bw',b1,bn]) (by simp [neg_eq_iff_eq_neg,bw,bw',b1,bn]),
        add w {1,-1} (by simp) (by simp [w1,wn]) (by simp [neg_eq_iff_eq_neg,w1,wn]),
        Set.ncard_pair hn.symm]
  · exact ⟨⟨b,by change b ∈ (H : Set _); simp [hs,signed]⟩,
      ⟨w,by change w ∈ (H : Set _); simp [hs,signed]⟩,fun e => nc (congrArg Subtype.val e)⟩

private def quaternionValue (w b c : SL₂ F) : QuaternionGroup 2 → SL₂ F
  | .a i => (![1, w, -1, -w] : Fin 4 → SL₂ F) i
  | .xa i => (![b, -c, -b, c] : Fin 4 → SL₂ F) i

/-- Source: grp.linear.quaternion-subgroup-of-sl2, parts 2 and 3.
The normal forms multiply as in the quaternion group. -/
private def quaternionMap (w b : SL₂ F) (hw : w*w = -1) (hb : b*b = -1)
    (hwb : b*w = -(w*b)) : QuaternionGroup 2 →* SL₂ F := by
  let c := w*b
  obtain ⟨hc,hbc,hcb,hcw,hwc,_,hbw,_⟩ := table w b hw hb hwb
  refine { toFun := quaternionValue w b c, map_one' := rfl, map_mul' := ?_ }
  rintro (i | i) (j | j) <;>
    simp only [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa,
      QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa] <;>
    change Fin 4 at i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [quaternionValue, hw, hb, hc, hbw, hwc, hcw, hcb, hbc, c] <;> rfl

-- quoted result: grp.zoo.dicn-small-and-odd-cases, part 2, specialised to SL₂.
theorem dicyclic (h : (2 : F) ≠ 0) (H : Subgroup (SL₂ F)) (w b : SL₂ F)
    (card : Nat.card H = 8) (gen : H = Subgroup.closure {w,b})
    (ow : orderOf w = 4) (ob : orderOf b = 4) (inv : b*w*b⁻¹ = w⁻¹) :
    ∃ e : H ≃* QuaternionGroup 2, (e.symm (.a 1)).val = w ∧ (e.symm (.xa 0)).val = b := by
  have sq (m : SL₂ F) (om : orderOf m = 4) : m*m = -1 := by
    rw [← orderTwoOdd h, ← pow_two,orderOf_pow' m (by norm_num : (2:ℕ) ≠ 0),om]
    rfl
  have hw := sq w ow
  have hb := sq b ob
  have t : b*w = -(w*b) := by
    have e : w⁻¹ = -w := inv_eq_of_mul_eq_one_right (by rw [mul_neg,hw,neg_neg])
    rw [e] at inv
    simpa using congrArg (· * b) inv
  let f := quaternionMap w b hw hb t
  have le : H ≤ f.range := by
    rw [gen,Subgroup.closure_le]
    rintro a (rfl|ha)
    · exact ⟨.a 1,rfl⟩
    · exact ⟨.xa 0,(show f (.xa 0) = b from rfl).trans (Set.mem_singleton_iff.mp ha).symm⟩
  have wh : w ∈ H := by rw [gen]; exact Subgroup.subset_closure (by simp)
  have bh : b ∈ H := by rw [gen]; exact Subgroup.subset_closure (by simp)
  have nh : (-1 : SL₂ F) ∈ H := hw ▸ H.mul_mem wh wh
  have neg (a : SL₂ F) (ha : a ∈ H) : -a ∈ H := by simpa using H.mul_mem nh ha
  have mem (z) : f z ∈ H := by
    cases z with
    | a i =>
      change Fin 4 at i
      fin_cases i
      exact H.one_mem
      exact wh
      exact nh
      exact neg _ wh
    | xa i =>
      change Fin 4 at i
      fin_cases i
      exact bh
      exact neg _ (H.mul_mem wh bh)
      exact neg _ bh
      exact H.mul_mem wh bh
  let g := f.codRestrict H mem
  have bij : Function.Bijective g := by
    rw [Nat.bijective_iff_surjective_and_card]
    refine ⟨fun y => ?_,by rw [card,Nat.card_eq_fintype_card,QuaternionGroup.card]⟩
    obtain ⟨z,hz⟩ := le y.property
    exact ⟨z,Subtype.ext hz⟩
  exact ⟨(MulEquiv.ofBijective g bij).symm,rfl,rfl⟩

-- quaternion
theorem quaternion (h : (2 : F) ≠ 0) (w b : SL₂ F)
    (hw : w*w = -1) (hb : b*b = -1) (t : b*w = -(w*b))
    (H : Subgroup (SL₂ F)) (hs : (H : Set (SL₂ F)) = signed w b) (card : Nat.card H = 8) :
    orderOf w = 4 ∧ orderOf b = 4 ∧ b*w*b⁻¹ = w⁻¹ ∧ H = Subgroup.closure {w,b} ∧
    ∃ e : H ≃* QuaternionGroup 2, (e.symm (.a 1)).val = w ∧ (e.symm (.xa 0)).val = b := by
  have hn : (-1 : SL₂ F) ≠ 1 :=
    (orderOf_eq_prime_iff.mp ((orderTwoOdd h _).mpr rfl)).2
  have four (m : SL₂ F) (sq : m*m = -1) : orderOf m = 4 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · rw [pow_one,pow_two,sq]; exact hn
    · rw [pow_succ 2 1,pow_mul,pow_one,pow_two,pow_two,sq]; simp
  have ow := four w hw
  have ob := four b hb
  have inv : b*w*b⁻¹ = w⁻¹ := by
    have e : w⁻¹ = w^3 := inv_eq_of_mul_eq_one_right (by
      rw [← pow_succ',show (3:ℕ)+1 = 4 from rfl,← ow,pow_orderOf_eq_one])
    rw [t,neg_mul,mul_inv_cancel_right,e,show (3:ℕ) = 2+1 from rfl,pow_succ,pow_two,hw,neg_one_mul]
  have gen : H = Subgroup.closure {w,b} := by
    let K := Subgroup.closure ({w,b} : Set (SL₂ F))
    have u : w ∈ K := Subgroup.subset_closure (by simp)
    have v : b ∈ K := Subgroup.subset_closure (by simp)
    have n : (-1 : SL₂ F) ∈ K := by rw [← hw]; exact K.mul_mem u u
    have neg (a : SL₂ F) (ha : a ∈ K) : -a ∈ K := by simpa using K.mul_mem n ha
    apply le_antisymm
    · intro a ha
      change a ∈ (H : Set _) at ha
      rw [hs] at ha
      simp only [signed,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exact K.one_mem
      exact n
      exact u
      exact neg _ u
      exact v
      exact neg _ v
      exact K.mul_mem u v
      exact neg _ (K.mul_mem u v)
    · rw [Subgroup.closure_le,hs]
      simp [Set.subset_def,signed]
  exact ⟨ow,ob,inv,gen,dicyclic h H w b card gen ow ob inv⟩

-- two-squares
theorem twoSquares [Finite F] : ∃ x y : F, x^2 + y^2 = -1 := by
  classical
  by_cases h : (2 : F) = 0
  · exact ⟨1,0,by linear_combination h⟩
  let _ := Fintype.ofFinite F
  let U := Finset.univ.erase (0 : F)
  let f := fun x : F => x^2
  have two (z) (hz : z ∈ U.image f) : (U.filter fun x => f x = z).card = 2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have xn := (Finset.mem_erase.mp hx).1
    have ne : x ≠ -x := by
      intro e
      exact mul_ne_zero h xn (by linear_combination e)
    have eq : (U.filter fun y => f y = f x) = {x,-x} := by
      ext y
      simp only [U,f,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,
        sq_eq_sq_iff_eq_or_eq_neg,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨And.right,fun p => ⟨by rcases p with rfl|rfl <;> simp [xn],p⟩⟩
    rw [eq,Finset.card_pair ne]
  have n := Finset.card_eq_sum_card_image f U
  rw [Finset.sum_congr rfl two,Finset.sum_const,smul_eq_mul] at n
  have u : U.card = Fintype.card F - 1 := by simp [U]
  let S := insert 0 (U.image f)
  have zero : 0 ∉ U.image f := by simp [U,f]
  have size : 2*S.card = Fintype.card F + 1 := by
    have pos := Fintype.card_pos (α := F)
    unfold S; rw [Finset.card_insert_of_notMem zero]
    omega
  let g := fun a : F => -1-a
  have sz : (S.image g).card = S.card :=
    Finset.card_image_of_injective _ (fun _ _ e => sub_right_injective e)
  have meet : (S ∩ S.image g).Nonempty := by
    have m := Finset.card_union_add_card_inter S (S.image g)
    have l := Finset.card_le_univ (S ∪ S.image g)
    apply Finset.card_pos.mp
    omega
  have root (a) (ha : a ∈ S) : ∃ x : F, x^2 = a := by
    rcases Finset.mem_insert.mp ha with rfl|p
    · exact ⟨0,by simp⟩
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp p
    exact ⟨x,e⟩
  obtain ⟨z,hz⟩ := meet
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
  obtain ⟨x,hx⟩ := root z a
  obtain ⟨t,ht,e⟩ := Finset.mem_image.mp b
  obtain ⟨y,hy⟩ := root t ht
  exact ⟨x,y,by rw [hx,hy,← e]; unfold g; ring⟩

def Display (x y : F) : Prop :=
  ∃ w b : SL₂ F, (w : Mat₂ F) = !![0,1;-1,0] ∧ (b : Mat₂ F) = !![x,y;y,-x] ∧
    w*w = -1 ∧ b*b = -1 ∧ b*w = -(w*b) ∧
    ∃ H : Subgroup (SL₂ F), (H : Set (SL₂ F)) = signed w b ∧
      ((2 : F) ≠ 0 → Nat.card H = 8 ∧ (∃ u v : H, u*v ≠ v*u) ∧
        ∃ e : H ≃* QuaternionGroup 2, (e.symm (.a 1)).val = w ∧ (e.symm (.xa 0)).val = b)

theorem quaternions :
    (∀ x y : F, x^2 + y^2 = -1 → Display x y) ∧
    (∀ [Finite F], (∃ x y : F, x^2 + y^2 = -1) ∧
      ((2 : F) ≠ 0 → ∃ H : Subgroup (SL₂ F), Nonempty (H ≃* QuaternionGroup 2))) := by
  have display (x y : F) (e : x^2 + y^2 = -1) : Display x y := by
    obtain ⟨w,b,d,k,hw,hb,t⟩ := relations x y e
    obtain ⟨cc,_,_,_,_,_,_,cl⟩ := table w b hw hb t
    obtain ⟨H,hs⟩ := subgroup w b cl
    refine ⟨w,b,d,k,hw,hb,t,H,hs,fun h => ?_⟩
    obtain ⟨card,nc⟩ := eightElements h w b hw hb t cc H hs
    exact ⟨card,nc,(quaternion h w b hw hb t H hs card).2.2.2.2⟩
  refine ⟨display,?_⟩
  intro fin
  obtain ⟨x,y,h⟩ := twoSquares (F := F)
  refine ⟨⟨x,y,h⟩,fun odd => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,H,_,p⟩ := display x y h
  obtain ⟨e,_⟩ := (p odd).2.2
  exact ⟨H,⟨e⟩⟩

end Arche.Lessons.Linear.InvolutionsAndQuaternionsInSL2
