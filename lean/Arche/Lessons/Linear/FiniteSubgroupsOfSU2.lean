import Mathlib
import Arche.Lessons.Linear.SU2CoversSO3
import Arche.Lessons.Linear.FiniteSubgroupsOfSO3

namespace Arche.Lessons.Linear.FiniteSubgroupsOfSU2

open Matrix Real PolesOfRotationGroup RotationGroupsOfSolids SU2CoversSO3
open scoped Quaternion
noncomputable section
set_option maxHeartbeats 1600000
local notation "S" => specialOrthogonalGroup (Fin 3) ℝ
local notation "V" => Fin 3 → ℝ
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "ℍ₀" => Quaternion ℝ
open FiniteSubgroupsOfSO3 (Z D r h)

/-- grp.linear.finite-subgroups-of-su2. Full preimage. -/
abbrev pre (K : Subgroup S) := K.comap pi

/-- grp.linear.finite-subgroups-of-su2. Conjugation of a subgroup. -/
abbrev move {A : Type*} [Group A] (a : A) (L : Subgroup A) :=
  L.map (MulAut.conj a).toMonoidHom

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Preimage F1, count the two lifts over each rotation without classification. -/
theorem lifts (K : Subgroup S) :
    (-1 : Q) ∈ pre K ∧ (pre K).map pi = K ∧ Nat.card (pre K) = 2 * Nat.card K := by
  classical
  have neg : pi (-1) = 1 := (kernel _).mpr (.inr rfl)
  refine ⟨show pi (-1) ∈ K from neg.symm ▸ K.one_mem, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx
    · intro y hy
      obtain ⟨x,rfl⟩ := onto y
      exact ⟨x,hy,rfl⟩
  choose f hf using SU2CoversSO3.onto
  let g (p : Bool × K) := if p.1 then f p.2.val else -f p.2.val
  have pg (p : Bool × K) : pi (g p) = p.2.val := by
    unfold g
    split
    · exact hf _
    · exact ((fibers _ _).mpr (.inr rfl)).trans (hf _)
  let F : Bool × K → pre K := fun p => ⟨g p, show pi (g p) ∈ K by rw [pg]; exact p.2.property⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨b,y⟩ ⟨c,z⟩ eq
      have e : g (b,y) = g (c,z) := congrArg Subtype.val eq
      have yz : y = z := Subtype.ext ((pg (b,y)).symm.trans ((congrArg pi e).trans (pg (c,z))))
      subst z
      cases b <;> cases c <;> first | rfl | exact False.elim (ne_neg _ e) | exact False.elim (ne_neg _ e.symm)
    · intro x
      let y : K := ⟨pi x.val,x.property⟩
      rcases (fibers x.val (f y.val)).mp (hf y.val).symm with e|e
      · exact ⟨(true,y),Subtype.ext e.symm⟩
      · exact ⟨(false,y),Subtype.ext e.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_prod]
  simp

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Preimage F2, the other lift is the product with -1. -/
theorem full (G : Subgroup Q) (hg : (-1 : Q) ∈ G) : G = pre (G.map pi) := by
  apply le_antisymm
  · exact fun x hx => ⟨x,hx,rfl⟩
  · rintro x ⟨y,hy,e⟩
    rcases (fibers x y).mp e.symm with rfl|rfl
    · exact hy
    · simpa using G.mul_mem hg hy

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two. Preimage F3. -/
theorem imageMove (a : Q) (G : Subgroup Q) :
    (move a G).map pi = move (pi a) (G.map pi) := by
  rw [move, move, Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x : 1
  simp [MulAut.conj_apply]

/-- grp.linear.finite-subgroups-of-su2. First coordinate axis. -/
def axis : V := (1 : M).col 0

/-- grp.linear.finite-subgroups-of-su2. First axis has length one. -/
theorem unitAxis : axis ⬝ᵥ axis = 1 := by
  simp [axis, dotProduct, Fin.sum_univ_succ, Matrix.col]

/-- grp.linear.finite-subgroups-of-su2. Generator on the complex circle. -/
def c (m : ℕ) := polar axis unitAxis (2 * π / m)

/-- grp.linear.finite-subgroups-of-su2. Standard cyclic group. -/
abbrev C (m : ℕ) := Subgroup.zpowers (c m)

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two. Standard, Q7. -/
theorem power (m k : ℕ) : c m ^ k = polar axis unitAxis (k * (2 * π / m)) := by
  simpa [c] using polar_pow axis unitAxis (2 * π / m) (k : ℤ)

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Standard, exactly the integral turns give one. -/
theorem cOrder (n : ℕ) (hn : 0 < n) : orderOf (c n) = n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  apply (orderOf_eq_iff hn).mpr
  constructor
  · rw [power, show (n : ℝ) * (2 * π / n) = 2 * π by field_simp]
    apply Subtype.ext
    simp [polar]
  intro k hk hk' eq
  rw [power] at eq
  have hc := congrArg (fun q : Q => q.val.re) eq
  simp [polar,SU2CoversSO3.vec] at hc
  obtain ⟨z,hz⟩ := (Real.cos_eq_one_iff _).mp hc
  have hπ := Real.pi_pos
  have e : (z : ℝ) * n = k := by field_simp at hz; linarith
  have hz' : z * (n : ℤ) = k := by exact_mod_cast e
  rcases le_or_gt z 0 with hz0 | hz0
  · have := mul_nonpos_of_nonpos_of_nonneg hz0 (Int.natCast_nonneg n)
    omega
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) (Int.natCast_nonneg n)
    omega

/-- grp.linear.finite-subgroups-of-su2. Standard cyclic list, unconditional. -/
theorem cyclicList (n : ℕ) (hn : 0 < n) :
    IsCyclic (C n) ∧ Nat.card (C n) = n ∧ orderOf (c n) = n ∧
    ∀ x : Q, x ∈ C n ↔ ∃ k : ℕ, k < n ∧ x = polar axis unitAxis (k * (2 * π / n)) := by
  classical
  have he := cOrder n hn
  refine ⟨inferInstance,(Nat.card_zpowers _).trans he,he,fun x => ?_⟩
  have fin : IsOfFinOrder (c n) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,hn,(orderOf_eq_iff hn).mp he |>.1⟩
  rw [C,fin.mem_zpowers_iff_mem_range_orderOf,he,Finset.mem_image]
  simp only [Finset.mem_range,power,eq_comm]

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Standard, double the angle in the identity frame and apply F2. -/
theorem circle (n : ℕ) (hn : 0 < n) :
    pi (c (2*n)) = r n ∧ c (2*n) ^ n = -1 ∧ C (2*n) = pre (Z n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : pi (c (2*n)) = r n := by
    rw [c, pi_polar, (frames axis unitAxis _).2.1 1 rfl, one_mul, inv_one, mul_one]
    unfold r
    push_cast
    ring_nf
  have p : c (2*n) ^ n = -1 := by
    rw [power, show (n : ℝ) * (2 * π / ↑(2*n)) = π by push_cast; field_simp]
    apply Subtype.ext
    simp [polar]; rfl
  refine ⟨e,p,?_⟩
  have mem : (-1 : Q) ∈ C (2*n) := p ▸ Subgroup.npow_mem_zpowers _ _
  rw [full _ mem, C, MonoidHom.map_zpowers, e]

/-- grp.linear.finite-subgroups-of-su2. The second imaginary unit. -/
def j := polar (cyc.val.col 0) (by norm_num [cyc,Matrix.col,dotProduct,Fin.sum_univ_three]) (π/2)

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Standard, use the cyclic frame for the half turn and Q1 for inversion. -/
theorem jFacts : pi j = h ∧ j*j = -1 ∧ orderOf j = 4 ∧
    ∀ n, j * c n * j⁻¹ = (c n)⁻¹ := by
  have jj : j*j = -1 := by
    apply Subtype.ext
    change j.val * j.val = -(1 : ℍ₀)
    ext <;> norm_num [j,polar,SU2CoversSO3.vec,cyc,Matrix.col]
  have ne : (-1 : Q) ≠ 1 := (ne_neg 1).symm
  have inv : j⁻¹ = -j := inv_eq_of_mul_eq_one_right (by rw [mul_neg,jj,neg_neg])
  refine ⟨?_, jj, ?_, ?_⟩
  · unfold j
    rw [pi_polar, (frames _ _ _).2.1 cyc rfl, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply (mul_inv_eq_iff_eq_mul).mpr
    apply Subtype.ext
    change cyc.val * (diagBlock _).val = h.val * cyc.val
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [cyc,diagBlock,R,h,Matrix.mul_apply,Fin.sum_univ_three]
  · have four : j^4 = 1 := by rw [show 4 = 2+2 by rfl,pow_add,sq,jj,neg_mul_neg,one_mul]
    have dvd := orderOf_dvd_of_pow_eq_one four
    have nd : ¬orderOf j ∣ 2 := fun hd => ne (jj.symm.trans (by rw [← sq]; exact orderOf_dvd_iff_pow_eq_one.mp hd))
    have bound := Nat.le_of_dvd (by decide : 0 < 4) dvd
    revert dvd nd
    interval_cases orderOf j <;> decide
  · intro n
    rw [inv]
    apply Subtype.ext
    change j.val * (c n).val * (-j.val) = star (c n).val
    ext <;> norm_num [j,c,axis,cyc,polar,SU2CoversSO3.vec,Matrix.col]

/-- grp.linear.finite-subgroups-of-su2. Standard dicyclic subgroup. -/
abbrev B (n : ℕ) := pre (D n)

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Standard, unconditional two cosets and the defining standard pair of grp.zoo.dicn. -/
theorem binaryD (n : ℕ) (hn : 2 ≤ n) :
    (∀ y : Q, y ∈ B n ↔ y ∈ C (2*n) ∨ ∃ x ∈ C (2*n), y = x*j) ∧
    Nat.card (B n) = 4*n ∧ B n = Subgroup.closure {c (2*n), j} ∧
    orderOf (c (2*n)) = 2*n ∧ orderOf j = 4 ∧ j*c (2*n)*j⁻¹ = (c (2*n))⁻¹ := by
  have hn' : 0 < n := by omega
  have form (y : Q) : y ∈ B n ↔ y ∈ C (2*n) ∨ ∃ x ∈ C (2*n), y = x*j := by
    rw [(circle n hn').2.2]
    change (pi y ∈ Z n ∨ ∃ a ∈ Z n, pi y = a*h) ↔ _
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨a,ha,e⟩
      refine ⟨y*j⁻¹,show pi (y*j⁻¹) ∈ Z n by rw [map_mul,map_inv,jFacts.1,e,mul_inv_cancel_right]; exact ha,by simp⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨pi x,hx,by rw [map_mul,jFacts.1]⟩
  refine ⟨form,?_,?_,cOrder _ (by omega),jFacts.2.2.1,jFacts.2.2.2 _⟩
  · rw [B,(lifts _).2.2,(FiniteSubgroupsOfSO3.sizes n hn').2]; omega
  · apply le_antisymm
    · have le : C (2*n) ≤ Subgroup.closure {c (2*n),j} :=
        Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
      intro y hy
      rcases (form y).mp hy with hy|⟨x,hx,rfl⟩
      · exact le hy
      · exact Subgroup.mul_mem _ (le hx) (Subgroup.subset_closure (by simp))
    · apply (Subgroup.closure_le _).mpr
      rintro x (rfl|rfl)
      · exact (form _).mpr (.inl (Subgroup.mem_zpowers _))
      · exact (form _).mpr (.inr ⟨1,(C _).one_mem,(one_mul _).symm⟩)

/-- grp.linear.finite-subgroups-of-su2. Binary solid orders, conditional on the three actions. -/
theorem solids (ht : tetraAction) (hc : cubeAction) (hi : icoAction) :
    Nat.card (pre (Rot tetra)) = 24 ∧ Nat.card (pre (Rot cube)) = 48 ∧
    Nat.card (pre (Rot ico)) = 120 := by
  obtain ⟨t,u,v,_⟩ := catalogue ht hc hi
  simp only [(lifts _).2.2,t,u,v]
  norm_num

/-- grp.linear.false-su2-is-so3-times-c2.witness. Order two criterion. -/
theorem two {A : Type*} [Group A] {x : A} (ne : x ≠ 1) (p : x*x = 1) : orderOf x = 2 := by
  apply (orderOf_eq_iff (by decide : 0 < 2)).mpr
  refine ⟨by rwa [sq],fun k hk hk' => ?_⟩
  simpa [show k = 1 by omega] using ne

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Involution, Q8 via the factorisation in the division ring. No action hypotheses. -/
theorem only (q : Q) : orderOf q = 2 ↔ q = -1 := by
  constructor
  · intro e
    have p : q.val ^ 2 = 1 := by
      change (q^2 : Q).val = (1 : Q).val
      rw [← e,pow_orderOf_eq_one]
    rcases sq_eq_one_iff.mp p with a|a
    · have eq : q = 1 := Subtype.ext a
      simp [eq] at e
    · exact Subtype.ext a
  · rintro rfl
    exact two (ne_neg 1).symm (by simp)

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Involution, core step. Cauchy, then Q8, F2 and F1. Unconditional part 1. -/
theorem involution (G : Subgroup Q) [Finite G] (ev : Even (Nat.card G)) :
    (-1 : Q) ∈ G ∧ G = pre (G.map pi) ∧ Nat.card G = 2 * Nat.card (G.map pi) := by
  let := Fintype.ofFinite G
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := G) 2
    (by rw [← Nat.card_eq_fintype_card]; exact even_iff_two_dvd.mp ev)
  have e := (only x.val).mp ((orderOf_injective G.subtype G.subtype_injective x).trans hx)
  have neg : (-1 : Q) ∈ G := e ▸ x.property
  exact ⟨neg, full G neg, (congrArg (fun L : Subgroup Q => Nat.card L) (full G neg)).trans (lifts _).2.2⟩


/-- grp.linear.finite-subgroups-of-su2. Restrict π to its image. -/
def project (G : Subgroup Q) : G →* G.map pi :=
  (pi.comp G.subtype).codRestrict _ (fun x => ⟨x.val,x.property,rfl⟩)

/-- grp.linear.finite-subgroups-of-su2. Every image element has a lift in G. -/
theorem projSur (G : Subgroup Q) : Function.Surjective (project G) := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

/-- grp.linear.finite-subgroups-of-su2. Composition of conjugations. -/
theorem composeMove {A : Type*} [Group A] (a b : A) (L : Subgroup A) :
    move a (move b L) = move (a*b) L := by
  rw [move,move,move,Subgroup.map_map]
  congr 1
  ext x : 1
  simp [MulAut.conj_apply,mul_assoc]

/-- grp.linear.finite-subgroups-of-su2. Undo conjugation. -/
theorem undo {A : Type*} [Group A] (a : A) (L : Subgroup A) :
    move a⁻¹ (move a L) = L := by
  rw [composeMove,inv_mul_cancel]
  simp [move]; exact Subgroup.map_id _

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Odd and even, classify the image and lift the conjugating matrix. Conditional on the three actions. -/
theorem liftClass (ht : tetraAction) (hc : cubeAction) (hi : icoAction)
    (G : Subgroup Q) [Finite G] :
    ∃ (K : Subgroup S) (a : Q), FiniteSubgroupsOfSO3.Standard K ∧
      G.map pi = move (pi a) K ∧ (move a⁻¹ G).map pi = K := by
  have := Finite.of_surjective _ (projSur G)
  obtain ⟨K,⟨hk,A,e⟩,_⟩ := (FiniteSubgroupsOfSO3.finiteSubgroupsOfSO3.{0} (G.map pi) ht hc hi).2.1
  obtain ⟨a,rfl⟩ := SU2CoversSO3.onto A
  refine ⟨K,a,hk,e,?_⟩
  rw [imageMove,map_inv,e]
  exact undo _ _

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Odd, uniqueness of the subgroup of order m inside C₂ₘ. -/
theorem half (m : ℕ) (hm : 0 < m) (L : Subgroup Q) (le : L ≤ C (2*m))
    (size : Nat.card L = m) : L = C m := by
  have sqc : c (2*m)^2 = c m := by
    rw [power,c]
    push_cast
    ring_nf
  have sub : C m ≤ C (2*m) := Subgroup.zpowers_le.mpr
    (sqc ▸ Subgroup.npow_mem_zpowers _ _)
  let A := C (2*m)
  have f : Finite A := (Nat.card_pos_iff.mp (by
    change 0 < Nat.card (C (2*m))
    rw [(cyclicList _ (by omega : 0 < 2*m)).2.1]; omega)).2
  have eq : L.subgroupOf A = (C m).subgroupOf A := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe sub).toEquiv,size,(cyclicList m hm).2.1]
  exact (Subgroup.map_subgroupOf_eq_of_le le).symm.trans
    ((congrArg (Subgroup.map A.subtype) eq).trans (Subgroup.map_subgroupOf_eq_of_le sub))

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Odd, parts 2 and 3. Only the three solid actions are assumed. -/
theorem odd (ht : tetraAction) (hc : cubeAction) (hi : icoAction)
    (G : Subgroup Q) [Finite G] (ho : Odd (Nat.card G)) :
    Function.Injective (pi.comp G.subtype) ∧ IsCyclic G ∧
    ∃ a : Q, G.map pi = move (pi a) (Z (Nat.card G)) ∧ G = move a (C (Nat.card G)) := by
  have miss : (-1 : Q) ∉ G := by
    intro hm
    let x : G := ⟨-1,hm⟩
    have e : orderOf x = 2 := (orderOf_injective G.subtype G.subtype_injective x).symm.trans
      ((only _).mpr rfl)
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (e ▸ orderOf_dvd_natCard x))
  have inj : Function.Injective (pi.comp G.subtype) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    intro x hx
    rcases (kernel x.val).mp hx with e|e
    · exact Subgroup.mem_bot.mpr (Subtype.ext e)
    · exact False.elim (miss (e ▸ x.property))
  have bij : Function.Bijective (project G) :=
    ⟨fun _ _ e => inj (congrArg Subtype.val e),projSur G⟩
  have card := Nat.card_congr (Equiv.ofBijective _ bij)
  obtain ⟨K,a,hk,e,p⟩ := liftClass ht hc hi G
  have size : Nat.card K = Nat.card G := by
    rw [card,e,move,Subgroup.card_map_of_injective (MulAut.conj _).injective]
  obtain ⟨t,u,v,_⟩ := catalogue ht hc hi
  have eq : K = Z (Nat.card G) := by
    rcases hk with ⟨n,hn,rfl⟩|⟨n,hn,rfl⟩|rfl|rfl|rfl
    · rw [← size,(FiniteSubgroupsOfSO3.sizes n hn).1]
    · rw [(FiniteSubgroupsOfSO3.sizes n (by omega)).2] at size
      exact False.elim (Nat.not_even_iff_odd.mpr ho (size ▸ even_two_mul n))
    all_goals rw [← size] at ho; simp only [t,u,v,Nat.odd_iff] at ho; omega
  rw [eq] at p e
  have le : move a⁻¹ G ≤ C (2*Nat.card G) := by
    rw [(circle _ Nat.card_pos).2.2,← p]
    exact fun x hx => ⟨x,hx,rfl⟩
  have halfEq := half _ Nat.card_pos _ le (Subgroup.card_map_of_injective (MulAut.conj a⁻¹).injective)
  have back : G = move a (C (Nat.card G)) := by
    rw [← halfEq,composeMove,mul_inv_cancel]; simp [move]; exact (Subgroup.map_id _).symm
  refine ⟨inj,?_,a,e,back⟩
  generalize Nat.card G = m at back
  rw [back]
  exact ((C m).equivMapOfInjective _ (MulAut.conj a).injective).isCyclic.mp inferInstance

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Even, part 3. Only the three solid actions are assumed. -/
theorem even (ht : tetraAction) (hc : cubeAction) (hi : icoAction)
    (G : Subgroup Q) [Finite G] (ev : Even (Nat.card G)) :
    ∃ (K : Subgroup S) (a : Q), FiniteSubgroupsOfSO3.Standard K ∧
      G.map pi = move (pi a) K ∧ G = move a (pre K) := by
  obtain ⟨K,a,hk,e,p⟩ := liftClass ht hc hi G
  have mem : (-1 : Q) ∈ move a⁻¹ G :=
    ⟨-1,(involution G ev).1,by simp⟩
  have f := full _ mem
  rw [p] at f
  refine ⟨K,a,hk,e,?_⟩
  rw [← f,composeMove,mul_inv_cancel]; simp [move]; exact (Subgroup.map_id _).symm


/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Distinct, identify the two kernels by preservation of the unique involution.
Apply the first isomorphism theorem twice. No classification needed. -/
theorem images {G L : Subgroup Q} [Finite G] [Finite L]
    (eg : Even (Nat.card G)) (el : Even (Nat.card L)) (f : G ≃* L) :
    Nonempty (G.map pi ≃* L.map pi) := by
  let z : G := ⟨-1,(involution G eg).1⟩
  let w : L := ⟨-1,(involution L el).1⟩
  have fixed : f z = w := by
    apply Subtype.ext
    apply (only _).mp
    exact (orderOf_injective L.subtype L.subtype_injective (f z)).trans
      ((f.orderOf_eq z).trans ((orderOf_injective G.subtype G.subtype_injective z).symm.trans
      ((only _).mpr rfl)))
  let g := (project L).comp f.toMonoidHom
  have eq : (project G).ker = g.ker := by
    ext x
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← Subtype.val_inj,← Subtype.val_inj (a := g x)]
    change pi x.val = 1 ↔ pi (f x).val = 1
    rw [kernel,kernel]
    change (x.val = (1 : G).val ∨ x.val = z.val) ↔
      ((f x).val = (1 : L).val ∨ (f x).val = w.val)
    simp only [Subtype.val_inj,← fixed,← map_one f,f.injective.eq_iff]
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective _ (projSur G)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective g ((projSur L).comp f.surjective)))⟩

/-- grp.linear.finite-subgroups-of-su2. The table, with C₂ₙ written as pre (Z n). -/
def Standard (L : Subgroup Q) : Prop :=
  (∃ m : ℕ, 0 < m ∧ Odd m ∧ L = C m) ∨
    ∃ K : Subgroup S, FiniteSubgroupsOfSO3.Standard K ∧ L = pre K

/-- grp.linear.finite-subgroups-of-su2. Conjugation induces an isomorphism. -/
def moveIso (a : Q) (G : Subgroup Q) : G ≃* move a G :=
  G.equivMapOfInjective _ (MulAut.conj a).injective

/-- grp.linear.finite-subgroups-of-su2. The table gives a representative,
conditional on the three actions. -/
theorem rep (ht : tetraAction) (hc : cubeAction) (hi : icoAction)
    (G : Subgroup Q) [Finite G] : ∃ L, Standard L ∧ ∃ a : Q, G = move a L := by
  rcases Nat.even_or_odd (Nat.card G) with ev|ho
  · obtain ⟨K,a,hk,_,e⟩ := even ht hc hi G ev
    exact ⟨_,.inr ⟨K,hk,rfl⟩,a,e⟩
  · obtain ⟨_,_,a,_,e⟩ := odd ht hc hi G ho
    exact ⟨_,.inl ⟨_,Nat.card_pos,ho,rfl⟩,a,e⟩

/-- grp.linear.finite-subgroups-of-su2. Standard subgroups are finite,
using the three actions for the solid orders. -/
theorem stdFinite (ht : tetraAction) (hc : cubeAction) (hi : icoAction)
    {G : Subgroup Q} (hg : Standard G) : Finite G := by
  apply (Nat.card_pos_iff.mp ?_).2
  obtain ⟨t,u,v⟩ := solids ht hc hi
  rcases hg with ⟨m,hm,_,rfl⟩|⟨K,hk,rfl⟩
  · rwa [(cyclicList m hm).2.1]
  rcases hk with ⟨n,hn,rfl⟩|⟨n,hn,rfl⟩|rfl|rfl|rfl
  · rw [← (circle n hn).2.2,(cyclicList _ (by omega : 0 < 2*n)).2.1]; omega
  · rw [(binaryD n hn).2.1]; omega
  all_goals omega

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Distinct, use part 3 in SO(3) after comparing images. Conditional on the three actions. -/
theorem distinct (ht : tetraAction) (hc : cubeAction) (hi : icoAction)
    {G L : Subgroup Q} (hg : Standard G) (hl : Standard L) (f : G ≃* L) : G = L := by
  have fg := stdFinite ht hc hi hg
  have fl := stdFinite ht hc hi hl
  have size := Nat.card_congr f.toEquiv
  rcases hg with ⟨m,hm,om,rfl⟩|⟨K,hk,rfl⟩ <;> rcases hl with ⟨n,hn,on',rfl⟩|⟨J,hj,rfl⟩
  · rw [(cyclicList m hm).2.1,(cyclicList n hn).2.1] at size
    rw [size]
  · rw [(cyclicList m hm).2.1,(lifts J).2.2] at size
    rw [Nat.odd_iff] at om; omega
  · rw [(cyclicList n hn).2.1,(lifts K).2.2] at size
    rw [Nat.odd_iff] at on'; omega
  · have iso := images (by rw [(lifts K).2.2]; exact even_two_mul _)
      (by rw [(lifts J).2.2]; exact even_two_mul _) f
    rw [(lifts K).2.1,(lifts J).2.1] at iso
    have d := (FiniteSubgroupsOfSO3.finiteSubgroupsOfSO3.{0} ⊥ ht hc hi).2.2.2.2.1
    rw [d K J hk hj iso]

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Distinct, uniqueness and conjugacy, conditional on the three actions. -/
theorem uniqueRep (ht : tetraAction) (hc : cubeAction) (hi : icoAction)
    (G : Subgroup Q) [Finite G] :
    (∃! L, Standard L ∧ ∃ a : Q, G = move a L) ∧
    ∀ (H : Subgroup Q) [Finite H], Nonempty (G ≃* H) ↔ ∃ b : Q, H = move b G := by
  obtain ⟨L,hl,a,e⟩ := rep ht hc hi G
  constructor
  · refine ⟨L,⟨hl,a,e⟩,?_⟩
    rintro J ⟨hj,b,p⟩
    exact distinct ht hc hi hj hl ((moveIso b J).trans
      ((MulEquiv.subgroupCongr (p.symm.trans e)).trans (moveIso a L).symm))
  intro H _
  constructor
  · rintro ⟨f⟩
    obtain ⟨J,hj,b,p⟩ := rep ht hc hi H
    have eq := distinct ht hc hi hl hj ((moveIso a L).trans
      ((MulEquiv.subgroupCongr e.symm).trans
        (f.trans ((MulEquiv.subgroupCongr p).trans (moveIso b J).symm))))
    exact ⟨b*a⁻¹,by rw [e,composeMove,inv_mul_cancel_right,eq,p]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨moveIso b G⟩

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Abstract, identify the dicyclic model by the standard pair. This instantiates
grp.zoo.dicn-uniqueness by matching the two normal forms aⁱ and j aⁱ. -/
theorem dicyclic (n : ℕ) (hn : 2 ≤ n) : Nonempty (QuaternionGroup n ≃* B n) := by
  have : NeZero n := ⟨by omega⟩
  have pos : 0 < 2*n := by omega
  obtain ⟨form,size,_,_,_,rel⟩ := binaryD n hn
  let g : C (2*n) := ⟨c (2*n),Subgroup.mem_zpowers _⟩
  have gen (x : C (2*n)) : x ∈ Subgroup.zpowers g := by
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨k,Subtype.ext (by
      rw [Subgroup.coe_zpow]; exact hk)⟩
  let e := zmodMulEquivOfGenerator gen (cyclicList _ pos).2.1
  let a (i : ZMod (2*n)) : Q := (e (Multiplicative.ofAdd i)).val
  have am (i) : a i ∈ C (2*n) := (e _).property
  have add (i k) : a (i+k) = a i * a k :=
    congrArg Subtype.val (map_mul e (Multiplicative.ofAdd i) (Multiplicative.ofAdd k))
  have sub (k i) : a (k-i) = (a i)⁻¹ * a k := by
    rw [sub_eq_neg_add,add]
    exact congrArg (· * a k) (congrArg Subtype.val (map_inv e (Multiplicative.ofAdd i)))
  have an : a n = -1 := by
    have ep := zmodMulEquivOfGenerator_apply_ofAdd_intCast gen (cyclicList _ pos).2.1 (n : ℤ)
    push_cast at ep
    exact (congrArg Subtype.val ep).trans (by
      rw [zpow_natCast,Subgroup.coe_pow]; exact (circle n (by omega)).2.1)
  have slide {x : Q} (hx : x ∈ C (2*n)) : j*x = x⁻¹*j := by
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    apply (mul_inv_eq_iff_eq_mul).mp
    have p : MulAut.conj j (c (2*n)) = (c (2*n))⁻¹ := rel
    change MulAut.conj j (c (2*n)^k) = _
    rw [map_zpow,p,_root_.inv_zpow]
  let f : QuaternionGroup n → B n
    | .a i => ⟨a i,(form _).mpr (.inl (am i))⟩
    | .xa i => ⟨j*a i,(form _).mpr (.inr ⟨_,(C _).inv_mem (am i),slide (am i)⟩)⟩
  have sur : Function.Surjective f := by
    rintro ⟨x,hx⟩
    rcases (form x).mp hx with h1|⟨b,hb,rfl⟩
    · obtain ⟨i,hi⟩ := e.surjective ⟨x,h1⟩
      exact ⟨.a i.toAdd,Subtype.ext (show a i.toAdd = x from congrArg Subtype.val hi)⟩
    · obtain ⟨i,hi⟩ := e.surjective ⟨b⁻¹,(C _).inv_mem hb⟩
      refine ⟨.xa i.toAdd,Subtype.ext ?_⟩
      change j * a i.toAdd = b * j
      rw [show a i.toAdd = b⁻¹ from congrArg Subtype.val hi,slide ((C _).inv_mem hb),inv_inv]
  have bij := (Nat.bijective_iff_surjective_and_card f).mpr
    ⟨sur,by rw [size,Nat.card_eq_fintype_card,QuaternionGroup.card]⟩
  refine ⟨{ Equiv.ofBijective f bij with map_mul' := ?_ }⟩
  intro x y
  cases x <;> cases y <;> apply Subtype.ext
  · exact add _ _
  · rename_i i k
    change j * a (k-i) = a i * (j * a k)
    rw [sub,← mul_assoc,slide ((C _).inv_mem (am i)),inv_inv,mul_assoc]
  · rename_i i k
    change j * a (i+k) = j * a i * a k
    rw [add,mul_assoc]
  · rename_i i k
    change a (n+k-i) = j * a i * (j * a k)
    rw [add_sub_assoc,add,an,sub,slide (am i),mul_assoc,← mul_assoc j j,jFacts.2.1]
    simp

/-- grp.linear.finite-subgroups-of-su2. Abstract list, using Mathlib's dicyclic model. -/
def Listed (K : Type*) [Group K] : Prop :=
  IsCyclic K ∨ (∃ n ≥ 2, Nonempty (K ≃* QuaternionGroup n)) ∨
    Nonempty (K ≃* pre (Rot tetra)) ∨ Nonempty (K ≃* pre (Rot cube)) ∨
    Nonempty (K ≃* pre (Rot ico))

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Abstract, part 4 conditional only on the three actions. -/
theorem abstractGroups (ht : tetraAction) (hc : cubeAction) (hi : icoAction)
    (K : Type*) [Group K] [Finite K] :
    (∃ G : Subgroup Q, Nonempty (K ≃* G)) ↔ Listed K := by
  constructor
  · rintro ⟨G,⟨e⟩⟩
    have := Finite.of_surjective _ e.surjective
    obtain ⟨L,hl,a,rfl⟩ := rep ht hc hi G
    let f := e.trans (moveIso a L).symm
    rcases hl with ⟨m,_,_,rfl⟩|⟨J,hj,rfl⟩
    · exact .inl (f.isCyclic.mpr inferInstance)
    rcases hj with ⟨n,hn,rfl⟩|⟨n,hn,rfl⟩|rfl|rfl|rfl
    · apply Or.inl
      apply f.isCyclic.mpr
      rw [← (circle n hn).2.2]
      infer_instance
    · exact .inr (.inl ⟨n,hn,⟨f.trans (Classical.choice (dicyclic n hn)).symm⟩⟩)
    · exact .inr (.inr (.inl ⟨f⟩))
    · exact .inr (.inr (.inr (.inl ⟨f⟩)))
    · exact .inr (.inr (.inr (.inr ⟨f⟩)))
  · unfold Listed
    rintro (cy|⟨n,hn,⟨e⟩⟩|e|e|e)
    · exact ⟨C (Nat.card K),⟨mulEquivOfCyclicCardEq (cyclicList _ Nat.card_pos).2.1.symm⟩⟩
    · exact ⟨B n,⟨e.trans (Classical.choice (dicyclic n hn))⟩⟩
    all_goals exact ⟨_,e⟩


/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Nocopy, two distinct diagonal half turns. -/
theorem turns : orderOf d₁ = 2 ∧ orderOf d₂ = 2 ∧ d₁ ≠ d₂ := by
  have p := FiniteSubgroupsOfSO3.generatorOrder 2 (by decide)
  have e : r 2 = d₁ := by
    apply Subtype.ext
    ext i k
    fin_cases i <;> fin_cases k <;> simp [r,diagBlock,R,d₁]
  rw [e] at p
  refine ⟨p,two ?_ (FiniteSubgroupsOfSO3.flip 2).1,?_⟩
  · intro eq
    exact (FiniteSubgroupsOfSO3.flip 2).2.2 (show d₂ ∈ Z 2 by rw [eq]; exact (Z 2).one_mem)
  · intro eq
    exact (FiniteSubgroupsOfSO3.flip 2).2.2 (show d₂ ∈ Z 2 by
      rw [← eq,← e]; exact Subgroup.mem_zpowers _)

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Nocopy, the two sign changes preserve all three vertex sets, without action hypotheses. -/
theorem signChanges : ∀ X ∈ ({tetra,cube,ico} : Set (Set V)), d₁ ∈ Rot X ∧ d₂ ∈ Rot X := by
  have t : d₁ ∈ Rot tetra ∧ d₂ ∈ Rot tetra := by
    constructor <;> apply RotationGroupsOfSolids.onto (by simp [tetra])
    all_goals
      rintro x (rfl|rfl|rfl|rfl) <;>
        norm_num [tetra,d₁,d₂,funext_iff,Fin.forall_fin_succ,mulVec,dotProduct,Fin.sum_univ_three]
  have sub : Rot tetra ≤ Rot cube := by
    intro g hg
    rw [memRot,← corners,Set.image_union,Set.image_image]
    have eq := (memRot _ _).mp hg
    rw [eq,show (fun x => g.val *ᵥ (-x)) = (fun x => -(g.val *ᵥ x)) by
      funext x; exact Matrix.mulVec_neg _ _,← Set.image_image,eq]
  rintro X (rfl|rfl|rfl)
  · exact t
  · exact ⟨sub t.1,sub t.2⟩
  · exact ⟨onI (by simp [gens]),onI (by simp [gens])⟩

/-- grp.linear.finite-subgroups-of-su2. A pair of involutions in an ambient group. -/
def Pair {A : Type*} [Group A] (L : Subgroup A) : Prop :=
  ∃ x ∈ L, ∃ y ∈ L, orderOf x = 2 ∧ orderOf y = 2 ∧ x ≠ y

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Nocopy, h and rₙ h lie outside the rotation circle. -/
theorem flips (n : ℕ) (hn : 2 ≤ n) : Pair (D n) := by
  have pos : 0 < n := by omega
  have a : h ∈ D n := Or.inr ⟨1,(Z _).one_mem,(one_mul _).symm⟩
  have rmem : r n ∈ Z n := Subgroup.mem_zpowers _
  have b : r n * h ∈ D n := Or.inr ⟨_,rmem,rfl⟩
  have out := (FiniteSubgroupsOfSO3.flip n).2.2
  have ord := ((FiniteSubgroupsOfSO3.standard n pos).2.2.2 hn).2.2.2
  refine ⟨_,a,_,b,ord _ a out,ord _ b (fun eq => out ?_),?_⟩
  · simpa using (Z n).mul_mem ((Z n).inv_mem rmem) eq
  · intro e
    have eq : r n = 1 := mul_right_cancel (e.symm.trans (one_mul h).symm)
    have size := FiniteSubgroupsOfSO3.generatorOrder n pos
    rw [eq,orderOf_one] at size
    omega

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Nocopy, every injective homomorphism preserves element orders. -/
theorem exclude {A : Type*} [Group A] (x y : A)
    (hx : orderOf x = 2) (hy : orderOf y = 2) (ne : x ≠ y)
    (f : A →* Q) (inj : Function.Injective f) : False := by
  have p := (only _).mp ((orderOf_injective f inj x).trans hx)
  have q := (only _).mp ((orderOf_injective f inj y).trans hy)
  exact ne (inj (p.trans q.symm))

/-- grp.linear.finite-subgroups-of-su2. Part 5, including infinite subgroups. -/
def NoCopy : Prop :=
  (∀ G : Subgroup Q, ¬Pair G) ∧
  (∀ n ≥ 2, Pair (D n)) ∧ (∀ X ∈ ({tetra,cube,ico} : Set (Set V)), Pair (Rot X)) ∧
  (∀ L : Subgroup S, Pair L → ∀ G : Subgroup Q, ¬Nonempty (L ≃* G)) ∧
  (∀ G : Subgroup Q, ¬Nonempty (S ≃* G)) ∧
  (∀ G : Subgroup Q, ¬Function.Bijective (pi.comp G.subtype)) ∧
  (∀ σ : S →* Q, pi.comp σ ≠ MonoidHom.id S) ∧
  ∀ G : Subgroup Q, ¬G.IsComplement' pi.ker

/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Nocopy, unconditional. The two diagonal involutions obstruct a section and complement. -/
theorem nocopy : NoCopy := by
  have no (G : Subgroup Q) : ¬Nonempty (S ≃* G) := by
    rintro ⟨f⟩
    exact exclude _ _ turns.1 turns.2.1 turns.2.2 (G.subtype.comp f.toMonoidHom)
      (G.subtype_injective.comp f.injective)
  have nb (G : Subgroup Q) (b : Function.Bijective (pi.comp G.subtype)) : False :=
    no G ⟨(MulEquiv.ofBijective _ b).symm⟩
  refine ⟨?_,flips,?_,?_,no,nb,?_,?_⟩
  · rintro G ⟨x,_,y,_,hx,hy,ne⟩
    exact ne (((only _).mp hx).trans ((only _).mp hy).symm)
  · intro X hX
    obtain ⟨a,b⟩ := signChanges X hX
    exact ⟨_,a,_,b,turns⟩
  · rintro L ⟨x,hx,y,hy,ox,oy,ne⟩ G ⟨f⟩
    exact exclude (⟨x,hx⟩ : L) ⟨y,hy⟩
      ((orderOf_injective L.subtype L.subtype_injective _).symm.trans ox)
      ((orderOf_injective L.subtype L.subtype_injective _).symm.trans oy)
      (fun e => ne (congrArg Subtype.val e)) (G.subtype.comp f.toMonoidHom)
      (G.subtype_injective.comp f.injective)
  · intro σ e
    have left : Function.LeftInverse pi σ := fun x => DFunLike.congr_fun e x
    exact no σ.range ⟨MonoidHom.ofInjective left.injective⟩
  · intro G comp
    apply nb G
    constructor
    · apply (MonoidHom.ker_eq_bot_iff _).mp
      apply eq_bot_iff.mpr
      intro x hx
      exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.disjoint_def.mp comp.disjoint x.property hx))
    · intro A
      obtain ⟨q,rfl⟩ := SU2CoversSO3.onto A
      obtain ⟨⟨x,y⟩,e,_⟩ := Subgroup.IsComplement.existsUnique comp q
      refine ⟨x,?_⟩
      change pi x.val = pi q
      change x.val * y.val = q at e
      rw [← e,map_mul,show pi y.val = 1 from y.property,mul_one]

/-- grp.linear.false-su2-is-so3-times-c2.witness. Nonidentity of C₂. -/
def z : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- grp.linear.false-su2-is-so3-times-c2.witness. Unconditional count on the two sides. -/
theorem witness :
    (∀ q : Q, orderOf q = 2 ↔ q = -1) ∧
    (let x : S × Multiplicative (ZMod 2) := (d₁,1)
     let y : S × Multiplicative (ZMod 2) := (1,z)
     let w : S × Multiplicative (ZMod 2) := (d₁,z)
     orderOf x = 2 ∧ orderOf y = 2 ∧ orderOf w = 2 ∧ x ≠ y ∧ x ≠ w ∧ y ≠ w) ∧
    ¬Nonempty (Q ≃* (S × Multiplicative (ZMod 2))) := by
  have dn : d₁ ≠ 1 := by intro e; have p := turns.1; simp [e] at p
  have dd : d₁*d₁ = 1 := by rw [← sq,← turns.1,pow_orderOf_eq_one]
  have zn : z ≠ 1 := by decide
  have zz : z*z = 1 := by decide
  have x : orderOf (d₁,(1 : Multiplicative (ZMod 2))) = 2 :=
    two (by simp [dn]) (Prod.ext dd (one_mul _))
  have y : orderOf ((1 : S),z) = 2 := two (by simp [zn]) (Prod.ext (one_mul _) zz)
  have w : orderOf (d₁,z) = 2 := two (by simp [dn]) (Prod.ext dd zz)
  have ne : (d₁,(1 : Multiplicative (ZMod 2))) ≠ (1,z) := by simp [dn]
  refine ⟨only,⟨x,y,w,ne,by simp [zn.symm],by simp [dn.symm]⟩,?_⟩
  rintro ⟨f⟩
  exact exclude _ _ x y ne f.symm.toMonoidHom f.symm.injective


/-- grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Standard, n = 2 gives the signed basis subgroup Q8 by i j = k. -/
theorem small : B 2 = q8 := by
  have ci : (c 4).val = SU2CoversSO3.basis 0 := by
    have e : 2 * π / (4 : ℝ) = π/2 := by ring
    ext <;> norm_num [c,polar,e,axis,SU2CoversSO3.basis,SU2CoversSO3.vec,Matrix.col,Pi.single_apply]
  have jj : j.val = SU2CoversSO3.basis 1 := by
    ext <;> norm_num [j,polar,cyc,SU2CoversSO3.basis,SU2CoversSO3.vec,Matrix.col,Pi.single_apply]
  have ij : (c 4 * j).val = SU2CoversSO3.basis 2 := by
    change (c 4).val * j.val = _
    rw [ci,jj]
    exact basisFacts.2.2.2.1
  have eq : B 2 = Subgroup.closure {c 4,j} := (binaryD 2 (by decide)).2.2.1
  apply le_antisymm
  · rw [eq]
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl|rfl)
    · change (c 4).val ∈ signedBasis
      simp [ci,signedBasis]
    · change j.val ∈ signedBasis
      simp [jj,signedBasis]
  · have a : c 4 ∈ B 2 := by rw [eq]; exact Subgroup.subset_closure (by simp)
    have b : j ∈ B 2 := by rw [eq]; exact Subgroup.subset_closure (by simp)
    have d := (B 2).mul_mem a b
    have neg {x : Q} (hx : x ∈ B 2) : -x ∈ B 2 := by
      simpa using (B 2).mul_mem (lifts (D 2)).1 hx
    intro x hx
    change x.val ∈ signedBasis at hx
    simp only [signedBasis,Set.mem_insert_iff,Set.mem_singleton_iff,← ci,← jj,← ij] at hx
    have useVal (y : Q) (hy : y ∈ B 2) (e : x.val = y.val) : x ∈ B 2 :=
      (Subtype.ext e : x = y).symm ▸ hy
    rcases hx with e|e|e|e|e|e|e|e
    · exact useVal _ (B 2).one_mem e
    · exact useVal _ (neg (B 2).one_mem) e
    · exact useVal _ a e
    · exact useVal _ (neg a) e
    · exact useVal _ b e
    · exact useVal _ (neg b) e
    · exact useVal _ d e
    · exact useVal _ (neg d) e

/-- grp.linear.finite-subgroups-of-su2. Unconditional F1 to F3. -/
def PreimageFacts : Prop :=
  (∀ K : Subgroup S, (-1 : Q) ∈ pre K ∧ (pre K).map pi = K ∧
    Nat.card (pre K) = 2 * Nat.card K) ∧
  (∀ G : Subgroup Q, (-1 : Q) ∈ G → G = pre (G.map pi)) ∧
  ∀ a : Q, ∀ G : Subgroup Q, (move a G).map pi = move (pi a) (G.map pi)

/-- grp.linear.finite-subgroups-of-su2. Standard subgroups. Only the last
three orders use tetraAction, cubeAction and icoAction. -/
def StandardFacts : Prop :=
  (∀ n : ℕ, 0 < n → IsCyclic (C n) ∧ Nat.card (C n) = n ∧ orderOf (c n) = n ∧
    ∀ x : Q, x ∈ C n ↔ ∃ k : ℕ, k < n ∧ x = polar axis unitAxis (k * (2 * π / n))) ∧
  (∀ n : ℕ, 0 < n → pi (c (2*n)) = r n ∧ c (2*n) ^ n = -1 ∧ C (2*n) = pre (Z n)) ∧
  (∀ n : ℕ, 2 ≤ n →
    (∀ y : Q, y ∈ B n ↔ y ∈ C (2*n) ∨ ∃ x ∈ C (2*n), y = x*j) ∧
    Nat.card (B n) = 4*n ∧ B n = Subgroup.closure {c (2*n), j} ∧
    orderOf (c (2*n)) = 2*n ∧ orderOf j = 4 ∧ j*c (2*n)*j⁻¹ = (c (2*n))⁻¹) ∧
  B 2 = q8 ∧ Nat.card (pre (Rot tetra)) = 24 ∧ Nat.card (pre (Rot cube)) = 48 ∧
    Nat.card (pre (Rot ico)) = 120

/-- grp.linear.finite-subgroups-of-su2 and
grp.linear.finite-subgroups-of-su2.proof-only-one-element-of-order-two.
Parts 1–5 for SU2CoversSO3.Q. The extra hypotheses tetraAction, cubeAction
and icoAction supply the SO(3) classification and the solid orders. Part 1,
part 5, preimages, cyclic and dicyclic computations are independent of them.
The closing infinite cyclic example and SL₂ identification are outside this theorem. -/
theorem finiteSubgroupsOfSU2 (G : Subgroup Q) [Finite G]
    (ht : tetraAction) (hc : cubeAction) (hi : icoAction) :
    PreimageFacts ∧ StandardFacts ∧
    (Even (Nat.card G) → (-1 : Q) ∈ G ∧ G = pre (G.map pi) ∧
      Nat.card G = 2 * Nat.card (G.map pi)) ∧
    (Odd (Nat.card G) → Function.Injective (pi.comp G.subtype) ∧ IsCyclic G ∧
      ∃ a : Q, G.map pi = move (pi a) (Z (Nat.card G)) ∧ G = move a (C (Nat.card G))) ∧
    (Even (Nat.card G) → ∃ (K : Subgroup S) (a : Q), FiniteSubgroupsOfSO3.Standard K ∧
      G.map pi = move (pi a) K ∧ G = move a (pre K)) ∧
    (∀ L J, Standard L → Standard J → Nonempty (L ≃* J) → L = J) ∧
    (∃! L, Standard L ∧ ∃ a : Q, G = move a L) ∧
    (∀ (H : Subgroup Q) [Finite H], Nonempty (G ≃* H) ↔ ∃ b : Q, H = move b G) ∧
    (∀ (K : Type*) [Group K] [Finite K], (∃ L : Subgroup Q, Nonempty (K ≃* L)) ↔ Listed K) ∧
    NoCopy := by
  -- preimage
  have f : PreimageFacts := ⟨lifts,full,imageMove⟩
  -- standard
  have s : StandardFacts := ⟨cyclicList,circle,binaryD,small,solids ht hc hi⟩
  -- involution (core)
  have i := involution G
  -- odd
  have o := odd ht hc hi G
  -- even
  have e := even ht hc hi G
  -- distinct
  have d := uniqueRep ht hc hi G
  -- abstract
  have a := abstractGroups ht hc hi
  -- nocopy
  exact ⟨f,s,i,o,e,fun _ _ hl hj iso => distinct ht hc hi hl hj (Classical.choice iso),
    d.1,d.2,a,nocopy⟩

end
end Arche.Lessons.Linear.FiniteSubgroupsOfSU2
