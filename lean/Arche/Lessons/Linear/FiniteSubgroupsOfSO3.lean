import Mathlib
import Arche.Lessons.Linear.PolesOfRotationGroup
import Arche.Lessons.Linear.PoleCountingEquation
import Arche.Lessons.Linear.RotationGroupsOfSolids

namespace Arche.Lessons.Linear.FiniteSubgroupsOfSO3
open Matrix Real PolesOfRotationGroup PoleCountingEquation RotationGroupsOfSolids
noncomputable section
local notation "S" => specialOrthogonalGroup (Fin 3) ℝ
local notation "V" => Fin 3 → ℝ
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

/-- grp.linear.finite-subgroups-of-so3. Standard generator. -/
def r (n : ℕ) : S := diagBlock (R (2 * π / n))

/-- grp.linear.finite-subgroups-of-so3. Half turn about the second coordinate. -/
def h : S := ⟨!![-1,0,0; 0,1,0; 0,0,-1], by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · norm_num [det_fin_three]⟩

/-- grp.linear.finite-subgroups-of-so3. Standard cyclic group. -/
abbrev Z (n : ℕ) := Subgroup.zpowers (r n)

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Standard, rule R1 iterated. -/
theorem powers (n k : ℕ) : r n ^ k = diagBlock (R (k * (2 * π / n))) := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply Subtype.ext
    change (1 : M) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagBlock, R]
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul]
    apply Subtype.ext
    change (diagBlock _).val * (r n).val = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [r, diagBlock, R, Matrix.mul_apply, Fin.sum_univ_succ, cos_add, sin_add] <;> ring

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Standard, integer turns and exact order. -/
theorem generatorOrder (n : ℕ) (hn : 0 < n) : orderOf (r n) = n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e (k : ℕ) : r n ^ k = 1 ↔ ∃ z : ℤ, (z : ℝ) * n = k := by
    rw [powers]
    let p : V := (1 : S).val.col 0
    have hp : p ⬝ᵥ p = 1 := by
      change (1 : M).col 0 ⬝ᵥ (1 : M).col 0 = 1
      simp [dotProduct, Fin.sum_univ_succ, Matrix.col]
    obtain ⟨_, f, t⟩ := (polesOfRotationGroup ⊥).1 p hp (k * (2 * π / n))
    rw [f 1 rfl, one_mul, inv_one, mul_one] at t
    rw [t]
    apply exists_congr
    intro z
    have hπ := Real.pi_pos
    constructor <;> intro eq <;> field_simp at eq ⊢ <;> linarith
  apply (orderOf_eq_iff hn).mpr
  refine ⟨(e n).mpr ⟨1, by simp⟩, ?_⟩
  intro k hk hk' eq
  obtain ⟨z,hz⟩ := (e k).mp eq
  have hz' : z * (n : ℤ) = k := by exact_mod_cast hz
  rcases le_or_gt z 0 with hz0 | hz0
  · have := mul_nonpos_of_nonpos_of_nonneg hz0 (Int.natCast_nonneg n)
    omega
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) (Int.natCast_nonneg n)
    omega

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Standard, matrix multiplication gives inversion. -/
theorem flip (n : ℕ) : h * h = 1 ∧ h * r n * h = (r n)⁻¹ ∧ h ∉ Z n := by
  have hh : h * h = 1 := by
    apply Subtype.ext
    change h.val * h.val = (1 : M)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨hh, ?_, ?_⟩
  · apply Subtype.ext
    change h.val * (r n).val * h.val = (r n).valᵀ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, r, R, diagBlock, Matrix.mul_apply, Fin.sum_univ_succ]
  · let p : V := ![1,0,0]
    have sub : Z n ≤ stab ⊤ p := Subgroup.zpowers_le.mpr ⟨Subgroup.mem_top _, by
      funext i
      fin_cases i <;> simp [act, r, R, diagBlock, p, mulVec, dotProduct, Fin.sum_univ_succ]⟩
    intro he
    have bad := congrFun (sub he).2 0
    norm_num [act, h, p, mulVec, dotProduct, Fin.sum_univ_succ] at bad

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Standard, slide h through any power. -/
theorem slide {n : ℕ} {x : S} (hx : x ∈ Z n) : h * x = x⁻¹ * h := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hi : h⁻¹ = h := inv_eq_of_mul_eq_one_right (flip n).1
  have he : MulAut.conj h (r n) = (r n)⁻¹ := by
    rw [MulAut.conj_apply, hi, (flip n).2.1]
  have hw := map_zpow (MulAut.conj h) (r n) k
  rw [he, MulAut.conj_apply, hi, _root_.inv_zpow] at hw
  rw [← hw, mul_assoc _ h h, (flip n).1, mul_one]

/-- grp.linear.finite-subgroups-of-so3. The two cosets, closed by the inversion relation. -/
def D (n : ℕ) : Subgroup S where
  carrier := {x | x ∈ Z n ∨ ∃ a ∈ Z n, x = a * h}
  one_mem' := Or.inl (Z n).one_mem
  mul_mem' := by
    rintro x y (hx | ⟨a,ha,rfl⟩) (hy | ⟨b,hb,rfl⟩)
    · exact Or.inl ((Z n).mul_mem hx hy)
    · exact Or.inr ⟨_, (Z n).mul_mem hx hb, (mul_assoc ..).symm⟩
    · exact Or.inr ⟨_, (Z n).mul_mem ha ((Z n).inv_mem hy), by rw [mul_assoc, slide hy, mul_assoc]⟩
    · left
      rw [← mul_assoc, mul_assoc a h b, slide hb, ← mul_assoc, mul_assoc _ h h,
        (flip n).1, mul_one]
      exact (Z n).mul_mem ha ((Z n).inv_mem hb)
  inv_mem' := by
    rintro x (hx | ⟨a,ha,rfl⟩)
    · exact Or.inl ((Z n).inv_mem hx)
    · exact Or.inr ⟨a,ha, by rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right (flip n).1,
        slide ((Z n).inv_mem ha), inv_inv]⟩


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Standard, count the disjoint cosets. -/
theorem sizes (n : ℕ) (hn : 0 < n) : Nat.card (Z n) = n ∧ Nat.card (D n) = 2*n := by
  have cz : Nat.card (Z n) = n := (Nat.card_zpowers _).trans (generatorOrder n hn)
  have := Nat.finite_of_card_ne_zero (show Nat.card (Z n) ≠ 0 by omega)
  have f : (Z n : Set S).Finite := Set.toFinite _
  have un : (D n : Set S) = (Z n : Set S) ∪ (· * h) '' (Z n : Set S) := by
    ext x
    change (_ ∨ ∃ a ∈ Z n, x = a * h) ↔ _ ∨ ∃ a ∈ Z n, a * h = x
    simp [eq_comm]
  have dis : Disjoint (Z n : Set S) ((· * h) '' (Z n : Set S)) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨a, ha, rfl⟩
    exact (flip n).2.2 (by simpa using (Z n).mul_mem ((Z n).inv_mem ha) hx)
  refine ⟨cz, ?_⟩
  change Nat.card ↥(D n : Set S) = 2*n
  rw [Nat.card_coe_set_eq (D n : Set S), un, Set.ncard_union_eq dis f (f.image _),
      Set.ncard_image_of_injective _ (fun _ _ => mul_right_cancel),
      ← Nat.card_coe_set_eq, two_mul]
  exact congrArg₂ (· + ·) cz cz

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Standard, recognition in the two normal forms of
grp.zoo.dihedral-generator-recognition. The relations give the homomorphism
and the cardinality upgrades surjectivity to bijectivity. -/
theorem recognize (n : ℕ) (hn : 2 ≤ n) : Nonempty (DihedralGroup n ≃* D n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨cz, cd⟩ := sizes n (by omega)
  let e : Multiplicative (ZMod n) ≃* Z n := mulEquivOfCyclicCardEq (by
    rw [cz, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  let a (i : ZMod n) : S := (e (Multiplicative.ofAdd i)).val
  have am (i : ZMod n) : a i ∈ Z n := (e _).property
  have add (i j : ZMod n) : a (i+j) = a i * a j :=
    congrArg Subtype.val (map_mul e (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
  have sub (j i : ZMod n) : a (j-i) = (a i)⁻¹ * a j := by
    rw [sub_eq_neg_add, add]
    exact congrArg (· * a j) (congrArg Subtype.val (map_inv e (Multiplicative.ofAdd i)))
  let f : DihedralGroup n → D n
    | .r i => ⟨a i, Or.inl (am i)⟩
    | .sr i => ⟨h * a i, Or.inr ⟨_, (Z n).inv_mem (am i), slide (am i)⟩⟩
  have sur : Function.Surjective f := by
    rintro ⟨x, hx | ⟨b,hb,rfl⟩⟩
    · obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨.r i.toAdd, Subtype.ext (show a i.toAdd = x from congrArg Subtype.val hi)⟩
    · obtain ⟨i,hi⟩ := e.surjective ⟨b⁻¹,(Z n).inv_mem hb⟩
      refine ⟨.sr i.toAdd, Subtype.ext ?_⟩
      change h * a i.toAdd = b * h
      rw [show a i.toAdd = b⁻¹ from congrArg Subtype.val hi, slide ((Z n).inv_mem hb), inv_inv]
  have bij := (Nat.bijective_iff_surjective_and_card f).mpr
    ⟨sur, DihedralGroup.nat_card.trans cd.symm⟩
  refine ⟨{ Equiv.ofBijective f bij with map_mul' := ?_ }⟩
  intro x y
  cases x <;> cases y <;> apply Subtype.ext
  · exact add _ _
  · rename_i i j
    change h * a (j-i) = a i * (h * a j)
    rw [sub, ← mul_assoc, slide ((Z n).inv_mem (am i)), inv_inv, mul_assoc]
  · rename_i i j
    change h * a (i+j) = h * a i * a j
    rw [add, mul_assoc]
  · rename_i i j
    change a (j-i) = h * a i * (h * a j)
    rw [sub, slide (am i), mul_assoc, ← mul_assoc h h, (flip n).1, one_mul]

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Standard, including all elements of the second coset. -/
theorem standard (n : ℕ) (hn : 0 < n) :
    IsCyclic (Z n) ∧ Nat.card (Z n) = n ∧ orderOf (r n) = n ∧
    (2 ≤ n → Nat.card (D n) = 2*n ∧ h * r n * h⁻¹ = (r n)⁻¹ ∧
      Nonempty (DihedralGroup n ≃* D n) ∧ ∀ x ∈ D n, x ∉ Z n → orderOf x = 2) := by
  refine ⟨inferInstance, (sizes n hn).1, generatorOrder n hn, fun hn' =>
    ⟨(sizes n hn).2, by rw [inv_eq_of_mul_eq_one_right (flip n).1, (flip n).2.1],
      recognize n hn', ?_⟩⟩
  rintro x (hx | ⟨a,ha,rfl⟩) he
  · contradiction
  refine orderOf_eq_prime ?_ (fun eq => he (by rw [eq]; exact (Z n).one_mem))
  rw [sq, ← mul_assoc, mul_assoc a h a, slide ha, ← mul_assoc, mul_inv_cancel, one_mul,
    (flip n).1]


open MulAction
attribute [local instance] RotationGroupsOfSolids.action PoleCountingEquation.poleAction
  PoleCountingEquation.finitePoles PoleCountingEquation.orbitEnum

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tools, orthogonality preserves heights. -/
theorem dot (g : S) (x y : V) : act g x ⬝ᵥ act g y = x ⬝ᵥ y := by
  have he := (mem_orthogonalGroup_iff' _ _).mp
    (mem_specialOrthogonalGroup_iff.mp g.property).1
  unfold act
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, he, one_mulVec]

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tools, a nonidentity fixing p fixes only its two ends. -/
theorem ends {G : Subgroup S} [Finite G] {g : S} (hg : g ∈ G) (ne : g ≠ 1)
    {p x : V} (hp : p ∈ fixed g) (hx : x ∈ fixed g) : x = p ∨ x = -p := by
  obtain ⟨u,_,e⟩ := (polesOfRotationGroup G).2.1.1 g hg ne
  rw [e] at hp hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hx
  rcases hp with rfl | rfl <;> simp_all [or_comm]

variable (G : Subgroup S) [Finite G]

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tools F1, F2 and F3. F2 is stated pointwise on the invariant set. -/
theorem tools (p : V) (hp : p ⬝ᵥ p = 1) :
    let m := Nat.card (stab G p)
    (∀ P : S, P.val.col 0 = p → stab G p = (Z m).map (MulAut.conj P).toMonoidHom) ∧
    (∀ X : Set V, (∀ g ∈ stab G p, Set.MapsTo (act g) X X) →
      p ∉ X → -p ∉ X → ∀ x ∈ X, x ⬝ᵥ x = 1 →
      orbit (stab G p) x ⊆ X ∧ Nat.card (orbit (stab G p) x) = m ∧
      ∀ y ∈ orbit (stab G p) x, y ⬝ᵥ p = x ⬝ᵥ p) ∧
    (p ∈ poles G → (∀ x ∈ poles G, Nat.card (stab G x) = m → x ∈ orbit G p) →
      -p ∈ orbit G p) := by
  have facts := polesOfRotationGroup G
  have cyc := facts.2.2.2.1 p hp
  refine ⟨?_, ?_, ?_⟩
  · intro P he
    rw [Z, MonoidHom.map_zpowers]
    exact cyc.2.1.trans (congrArg Subgroup.zpowers ((facts.1 p hp _).2.1 P he))
  · intro X hX hn hn' x hx hu
    have trivial : stabilizer (stab G p) x = ⊥ := by
      apply eq_bot_iff.mpr
      intro g hg
      change g = 1
      apply Subtype.ext
      by_contra he
      rcases ends g.property.1 he ⟨hp,g.property.2⟩ (x := x) ⟨hu,hg⟩ with rfl | rfl
      · exact hn hx
      · exact hn' hx
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨g,rfl⟩
      exact hX g g.property hx
    · have eq := Nat.card_congr (orbitProdStabilizerEquivGroup (stab G p) x)
      rwa [Nat.card_prod, trivial, Subgroup.card_bot, mul_one] at eq
    · rintro _ ⟨g,rfl⟩
      exact (congrArg (act g.val x ⬝ᵥ ·) g.property.2.symm).trans (dot _ _ _)
  · intro hpol unique
    exact unique _ (facts.2.1.2.2.2 p hpol) (by rw [cyc.2.2.2])

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tools, get the chosen stabiliser directly from a table entry. -/
theorem pick {n : ℕ} (hn : n ∈ sortedOrders G) :
    ∃ p ∈ poles G, Nat.card (stab G p) = n := by
  rw [sortedOrders, Multiset.mem_sort, Multiset.mem_map] at hn
  obtain ⟨q,_,rfl⟩ := hn
  let e : stabilizer G q.out ≃ stab G q.out.val :=
    { toFun := fun a => ⟨a.val.val, a.val.property,
        congrArg Subtype.val (show a.val • q.out = q.out from a.property)⟩
      invFun := fun a => ⟨⟨a.val, a.property.1⟩, Subtype.ext a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨_,q.out.property,(Nat.card_congr e).symm⟩

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Cyclic, positive completion from the private frame lemma of PolesOfRotationGroup. -/
private theorem frame (u : V) (hu : u ⬝ᵥ u = 1) : ∃ P : M, P ∈ S ∧ P.col 0 = u := by
  let x := u 0
  let y := u 1
  let z := u 2
  have he : x^2 + y^2 + z^2 = 1 := by
    simp [dotProduct, Fin.sum_univ_succ] at hu
    unfold x y z
    linarith
  by_cases h : x^2 + y^2 = 0
  · have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    have hz : z * z = 1 := by nlinarith
    refine ⟨!![x, 1, 0; y, 0, z; z, 0, 0], ?_, by funext i; fin_cases i <;> rfl⟩
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hx, hy, Matrix.mul_apply, Fin.sum_univ_succ, hz]
    · simp [hx, hy, det_fin_three, hz]
  let r := √(x^2 + y^2)
  have hr : r ^ 2 = x^2 + y^2 := Real.sq_sqrt (by positivity)
  have hn : r ≠ 0 := by intro e; apply h; rw [← hr, e]; norm_num
  refine ⟨!![x, -y/r, -z*x/r; y, x/r, -z*y/r; z, 0, r], ?_,
    by funext i; fin_cases i <;> rfl⟩
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> grind
  · simp [det_fin_three]
    field_simp
    grind

omit [Finite G] in
/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tools, the trivial case. -/
theorem trivialCase (hG : Nat.card G = 1) : G = Z 1 :=
  (Subgroup.card_eq_one.mp hG).trans (Subgroup.card_eq_one.mp (sizes 1 one_pos).1).symm

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Cyclic row. A singleton orbit means the stabiliser has full order. -/
theorem cyclic (row : sortedOrders G = [Nat.card G, Nat.card G]) :
    ∃ (p : V) (P : S), P.val.col 0 = p ∧ poles G = {p,-p} ∧
      G = stab G p ∧ G = (Z (Nat.card G)).map (MulAut.conj P).toMonoidHom := by
  obtain ⟨p,hp,card⟩ := pick G (n := Nat.card G) (by simp [row])
  obtain ⟨_,_,_,unit,_⟩ := id hp
  have eq : G = stab G p :=
    (Subgroup.eq_of_le_of_card_ge (H := stab G p) (K := G) (fun _ hx => hx.1) card.ge).symm
  obtain ⟨P,hP,col⟩ := frame p unit
  refine ⟨p,⟨P,hP⟩,col,?_,eq,eq.trans ?_⟩
  · apply Set.Subset.antisymm
    · rintro x ⟨g,hg,ne,hx⟩
      exact ends hg ne ⟨unit,(show g ∈ stab G p from eq ▸ hg).2⟩ hx
    · exact Set.insert_subset hp (Set.singleton_subset_iff.mpr
        ((polesOfRotationGroup G).2.1.2.2.2 p hp))
  · simpa only [card] using (tools G p unit).1 ⟨P,hP⟩ col

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Dihedral, the normal stabiliser fixes both points, even for n = 2. -/
theorem pair {p : V} (hp : p ∈ poles G) (idx : Nat.card G = 2 * Nat.card (stab G p)) :
    ∀ g ∈ G, g ∉ stab G p → act g p = -p := by
  let H := stabilizer G p
  let e : H ≃ stab G p :=
    { toFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
      invFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hi : H.index = 2 := by
    rw [← Nat.card_congr e] at idx
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (H.index_mul_card.trans idx)
  have hn : H.Normal := Subgroup.normal_of_index_eq_two hi
  obtain ⟨k,hk,ne,hu,hfix⟩ := hp
  intro g hg out
  let a : G := ⟨g,hg⟩
  have same : stabilizer G (a • p) = H :=
    (stabilizer_smul_eq_stabilizer_map_conj a p).trans (Subgroup.Normal.map_conj_eq H a)
  have hk' : (⟨k,hk⟩ : G) ∈ stabilizer G (a • p) := same.symm ▸ (show (⟨k,hk⟩ : G) ∈ H from hfix)
  exact (ends hk ne (p := p) ⟨hu,hfix⟩ (x := act g p)
    ⟨(dot g p p).trans hu,hk'⟩).resolve_left (fun he => out ⟨hg,he⟩)

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Dihedral, perpendicularity of each outside axis. -/
theorem perpendicular {p u : V} {g : S} (gp : act g p = -p) (gu : act g u = u) :
    p ⬝ᵥ u = 0 := by
  have eq := dot g p u
  rw [gp,gu,neg_dotProduct] at eq
  linarith

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Dihedral, complete p,u to a positive frame by their cross product. -/
theorem complete {p u : V} (hp : p ⬝ᵥ p = 1) (hu : u ⬝ᵥ u = 1) (he : p ⬝ᵥ u = 0) :
    ∃ P : S, P.val.col 0 = p ∧ P.val.col 1 = u := by
  let w := p ⨯₃ u
  have hw : w ⬝ᵥ w = 1 := by unfold w; rw [cross_dot_cross,hp,hu,he]; ring
  have hwp : p ⬝ᵥ w = 0 := dot_self_cross p u
  have hwu : u ⬝ᵥ w = 0 := dot_cross_self p u
  let B : M := ![p,u,w]
  refine ⟨⟨Bᵀ,?_⟩,rfl,rfl⟩
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff', transpose_transpose, det_transpose]
  constructor
  · ext i j
    change B i ⬝ᵥ B j = (1 : M) i j
    fin_cases i <;> fin_cases j <;>
      simp [B,hp,hu,hw,he,hwp,hwu,dotProduct_comm u p,dotProduct_comm w p,dotProduct_comm w u]
  · change Matrix.det ![p,u,w] = 1
    rw [← triple_product_eq_det, ← triple_product_permutation w p u]
    exact hw

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Dihedral, the first two columns force the third by orthogonality and determinant. -/
theorem diagonal (B : S) (c₀ : B.val.col 0 = ![-1,0,0]) (c₁ : B.val.col 1 = ![0,1,0]) :
    B = h := by
  obtain ⟨ho,hd⟩ := mem_specialOrthogonalGroup_iff.mp B.property
  have eq := (mem_orthogonalGroup_iff' _ _).mp ho
  have x := congrFun (congrFun eq 0) 2
  have y := congrFun (congrFun eq 1) 2
  have a : B.val 0 0 = -1 := congrFun c₀ 0
  have b : B.val 1 0 = 0 := congrFun c₀ 1
  have c : B.val 2 0 = 0 := congrFun c₀ 2
  have d : B.val 0 1 = 0 := congrFun c₁ 0
  have e : B.val 1 1 = 1 := congrFun c₁ 1
  have f : B.val 2 1 = 0 := congrFun c₁ 2
  simp [Matrix.mul_apply, Fin.sum_univ_succ, a,b,c,d,e,f,det_fin_three] at x y hd
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h,a,b,c,d,e,f,x,y]
  linarith


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Dihedral, put the outside rotation in the frame just constructed. -/
theorem halfTurn {p u : V} {g : S} (hp : p ⬝ᵥ p = 1) (gp : act g p = -p)
    (hu : u ∈ fixed g) : ∃ P : S, P.val.col 0 = p ∧ P.val.col 1 = u ∧ MulAut.conj P h = g := by
  obtain ⟨P,hp',hu'⟩ := complete hp hu.1 (perpendicular gp hu.2)
  let B := P⁻¹ * g * P
  have he : P.val * B.val = g.val * P.val :=
    congrArg Subtype.val (show P * B = g * P by unfold B; group)
  have hc (i : Fin 3) : P.val *ᵥ B.val.col i = g.val *ᵥ P.val.col i := by
    rw [← col_mul_eq_mulVec_col, ← col_mul_eq_mulVec_col, he]
  have inj : Function.Injective P.val.mulVec := MulAction.injective P
  have col₀ : B.val.col 0 = ![-1,0,0] := by
    apply inj
    rw [hc, hp', show g.val *ᵥ p = -p from gp, ← hp']
    funext i
    simp [mulVec, dotProduct, Fin.sum_univ_succ, Matrix.col]
  have col₁ : B.val.col 1 = ![0,1,0] := by
    apply inj
    rw [hc, hu', show g.val *ᵥ u = u from hu.2, ← hu']
    funext i
    simp [mulVec, dotProduct, Fin.sum_univ_succ, Matrix.col]
  refine ⟨P,hp',hu',?_⟩
  rw [← diagonal B col₀ col₁, MulAut.conj_apply]
  unfold B
  group

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Dihedral, recover the row data and use the two right cosets. -/
theorem dihedral (n : ℕ) (hn : 2 ≤ n) (hN : 2 ≤ Nat.card G)
    (row : sortedOrders G = [2,2,n]) :
    ∃ (p : V) (P : S), p ∈ poles G ∧ P.val.col 0 = p ∧ Nat.card (stab G p) = n ∧
      G = (D n).map (MulAut.conj P).toMonoidHom ∧
      (poles G \ {p,-p}).ncard = 2*n ∧ ∀ x ∈ poles G \ {p,-p}, p ⬝ᵥ x = 0 := by
  obtain ⟨p,hp,card⟩ := pick G (n := n) (by simp [row])
  obtain ⟨_,_,_,unit,_⟩ := id hp
  have table := (poleCountingEquation G hN).2.2.2
  rw [row] at table
  simp only [Table, List.cons.injEq, reduceCtorEq, false_and, false_or,
    and_false, true_and] at table
  have data : Nat.card G = 2*n ∧ Nat.card (poles G) = 2*n + 2 := by grind
  have flipP := pair G hp (by rw [card,data.1])
  have ex : ∃ g ∈ G, g ∉ stab G p := by
    by_contra! hle
    have eq : G = stab G p := le_antisymm hle (fun _ hx => hx.1)
    have := congrArg (fun H : Subgroup S => Nat.card H) eq
    change Nat.card G = Nat.card (stab G p) at this
    omega
  obtain ⟨g,hg,out⟩ := ex
  have ne : g ≠ 1 := fun e => out (e.symm ▸ (stab G p).one_mem)
  obtain ⟨u,_,hu⟩ := (polesOfRotationGroup G).2.1.1 g hg ne
  obtain ⟨P,col,_,hh⟩ := halfTurn unit (flipP g hg out)
    (show u ∈ fixed g by rw [hu]; simp)
  have f1 := (tools G p unit).1 P col
  rw [card] at f1
  refine ⟨p,P,hp,col,card,?_,?_,?_⟩
  · have coset (x : S) (hx : x ∈ G) (ho : x ∉ stab G p) : x * g⁻¹ ∈ stab G p := by
      have hi : act g⁻¹ p = -p := flipP _ (G.inv_mem hg)
        (fun he => out (by simpa using (stab G p).inv_mem he))
      refine ⟨G.mul_mem hx (G.inv_mem hg),?_⟩
      change (x.val * (g⁻¹).val) *ᵥ p = p
      rw [← mulVec_mulVec, show (g⁻¹).val *ᵥ p = -p from hi, mulVec_neg,
        show x.val *ᵥ p = -p from flipP x hx ho, neg_neg]
    apply le_antisymm
    · intro x hx
      by_cases he : x ∈ stab G p
      · rw [f1] at he
        obtain ⟨a,ha,eq⟩ := he
        exact ⟨a,Or.inl ha,eq⟩
      have hm := coset x hx he
      rw [f1] at hm
      obtain ⟨a,ha,eq⟩ := hm
      refine ⟨a*h,Or.inr ⟨a,ha,rfl⟩,?_⟩
      rw [map_mul, eq, show (MulAut.conj P).toMonoidHom h = g from hh, inv_mul_cancel_right]
    · have sub (a : S) (ha : a ∈ Z n) : (MulAut.conj P).toMonoidHom a ∈ G :=
        (show (MulAut.conj P).toMonoidHom a ∈ stab G p by rw [f1]; exact ⟨a,ha,rfl⟩).1
      rintro _ ⟨x,hx | ⟨a,ha,rfl⟩,rfl⟩
      · exact sub x hx
      · rw [map_mul, show (MulAut.conj P).toMonoidHom h = g from hh]
        exact G.mul_mem (sub a ha) hg
  · have neq : p ≠ -p := by
      intro he
      have e := congrArg (p ⬝ᵥ ·) he
      rw [dotProduct_neg,unit] at e
      norm_num at e
    have sub : ({p,-p} : Set V) ⊆ poles G := Set.insert_subset hp
      (Set.singleton_subset_iff.mpr ((polesOfRotationGroup G).2.1.2.2.2 p hp))
    rw [Set.ncard_sdiff sub, Set.ncard_pair neq, ← Nat.card_coe_set_eq, data.2]
    omega
  · rintro x ⟨⟨a,ha,na,hx⟩,hout⟩
    exact perpendicular (flipP a ha (fun hfix => hout (ends ha na ⟨unit,hfix.2⟩ hx))) hx.2


/-- grp.linear.finite-subgroups-of-so3. The five families with the specified lower bounds. -/
def Standard (H : Subgroup S) : Prop :=
  (∃ n ≥ 1, H = Z n) ∨ (∃ n ≥ 2, H = D n) ∨ H = Rot tetra ∨ H = Rot cube ∨ H = Rot ico

/-- grp.linear.finite-subgroups-of-so3. Conjugacy with a specified source. -/
def Moved (H K : Subgroup S) : Prop :=
  ∃ A : S, H = K.map (MulAut.conj A).toMonoidHom

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Distinct, recover the group from its pair. -/
def decode (N m : ℕ) : Subgroup S :=
  if N = m then Z m else if N = 2*m then D m else
  if N = 12 then Rot tetra else if N = 24 then Rot cube else Rot ico

/-- grp.linear.finite-subgroups-of-so3. Explicit order pairs, part 3. -/
def Pairs : Prop :=
  (∀ n ≥ 1, Nat.card (Z n) = n ∧ IsGreatest (orders (Z n)) n) ∧
  (∀ n ≥ 2, Nat.card (D n) = 2*n ∧ IsGreatest (orders (D n)) n) ∧
  (Nat.card (Rot tetra) = 12 ∧ IsGreatest (orders (Rot tetra)) 3) ∧
  (Nat.card (Rot cube) = 24 ∧ IsGreatest (orders (Rot cube)) 4) ∧
  (Nat.card (Rot ico) = 60 ∧ IsGreatest (orders (Rot ico)) 5)

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Distinct, compute the maximum and check the pair in each case.
The solid spectra come from rotationGroupsOfSolids with its three action hypotheses. -/
theorem pairs (ht : tetraAction) (hc : cubeAction) (hi : icoAction)
    : Pairs := by
  obtain ⟨_,_,⟨_,ct⟩,⟨_,_,_,cc⟩,⟨_,_,ci⟩,⟨ot,oc,oi⟩,_⟩ := rotationGroupsOfSolids ht hc hi
  refine ⟨?_,?_,⟨ct,?_⟩,⟨cc,?_⟩,⟨ci,?_⟩⟩
  · intro n hn
    have card := (sizes n hn).1
    have := Nat.finite_of_card_ne_zero (show Nat.card (Z n) ≠ 0 by omega)
    refine ⟨card,⟨⟨r n,Subgroup.zpowers_le.mp le_rfl⟩,?_⟩,?_⟩
    · rw [← Subgroup.orderOf_coe]
      exact generatorOrder n hn
    · rintro _ ⟨x,rfl⟩
      exact (orderOf_le_card (x := x)).trans card.le
  · intro n hn
    obtain ⟨_,_,hr,hd⟩ := standard n (by omega)
    obtain ⟨card,_,_,outside⟩ := hd hn
    refine ⟨card,⟨⟨r n,Or.inl (Subgroup.zpowers_le.mp le_rfl)⟩,?_⟩,?_⟩
    · rw [← Subgroup.orderOf_coe]
      exact hr
    · rintro _ ⟨x,rfl⟩
      rw [← Subgroup.orderOf_coe]
      by_cases hx : x.val ∈ Z n
      · have dv : orderOf x.val ∣ orderOf (r n) := orderOf_dvd_of_mem_zpowers hx
        rw [hr] at dv
        exact Nat.le_of_dvd (by omega) dv
      · rw [outside _ x.property hx]
        exact hn
  · rw [ot]
    norm_num [IsGreatest, upperBounds]
  · rw [oc]
    norm_num [IsGreatest, upperBounds]
  · rw [oi]
    norm_num [IsGreatest, upperBounds]

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Distinct, decode each pair. -/
theorem signature (ht : tetraAction) (hc : cubeAction) (hi : icoAction)
    {H : Subgroup S} (hs : Standard H) :
    ∃ m, IsGreatest (orders H) m ∧ H = decode (Nat.card H) m := by
  obtain ⟨z,d,⟨ct,ot⟩,⟨cc,oc⟩,⟨ci,oi⟩⟩ := pairs ht hc hi
  rcases hs with ⟨n,hn,rfl⟩ | ⟨n,hn,rfl⟩ | rfl | rfl | rfl
  · exact ⟨n,(z n hn).2,by simp [decode,(z n hn).1]⟩
  · exact ⟨n,(d n hn).2,by simp [decode,(d n hn).1,show 2*n ≠ n by omega]⟩
  · exact ⟨3,ot,by norm_num [decode,ct]⟩
  · exact ⟨4,oc,by norm_num [decode,cc]⟩
  · exact ⟨5,oi,by norm_num [decode,ci]⟩

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Distinct, conjugation gives an isomorphism. -/
theorem movedIso {H K : Subgroup S} (hm : Moved H K) : Nonempty (K ≃* H) := by
  obtain ⟨A,rfl⟩ := hm
  exact ⟨K.equivMapOfInjective _ (MulAut.conj A).injective⟩

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Distinct, uniqueness and part 3 for subgroups with standard representatives. -/
theorem distinct (ht : tetraAction) (hc : cubeAction) (hi : icoAction)
    {H K U W : Subgroup S} (hU : Standard U) (hW : Standard W)
    (hu : Moved H U) (hw : Moved K W) :
    (Nonempty (H ≃* K) → U = W) ∧ (Nonempty (H ≃* K) ↔ Moved K H) := by
  have unique : Nonempty (H ≃* K) → U = W := by
    rintro ⟨f⟩
    obtain ⟨a⟩ := movedIso hu
    obtain ⟨b⟩ := movedIso hw
    let e := (a.trans f).trans b.symm
    obtain ⟨m,hm,em⟩ := signature ht hc hi hU
    obtain ⟨n,hn,en⟩ := signature ht hc hi hW
    rw [transfer e] at hm
    rw [Nat.card_congr e.toEquiv, hm.unique hn] at em
    exact em.trans en.symm
  refine ⟨unique,fun iso => ?_,movedIso⟩
  obtain rfl := unique iso
  obtain ⟨A,rfl⟩ := hu
  obtain ⟨B,rfl⟩ := hw
  refine ⟨B*A⁻¹,?_⟩
  rw [Subgroup.map_map]
  apply congrArg (fun f : S →* S => U.map f)
  ext1 x
  change B*x*B⁻¹ = B*A⁻¹*(A*x*A⁻¹)*(B*A⁻¹)⁻¹
  group


local notation "Ω" => orbitRel.Quotient G (poles G)

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tools, read the stabiliser order of any pole in the table. -/
theorem atPole (hN : 2 ≤ Nat.card G) (p : poles G) :
    Nat.card (stab G p.val) = orderAt G (⟦p⟧ : Ω) := by
  let q : Ω := ⟦p⟧
  have hp : p ∈ orbit G q.out := Quotient.exact q.out_eq.symm
  let e : stabilizer G p ≃ stab G p.val :=
    { toFun := fun a => ⟨a.val.val, a.val.property,
        congrArg Subtype.val (show a.val • p = p from a.property)⟩
      invFun := fun a => ⟨⟨a.val, a.property.1⟩, Subtype.ext a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e.symm).trans (((poleCountingEquation G hN).1 q).1 p hp)

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Octahedron and icosahedron, apply F3 for rows with distinct orders. -/
theorem opposite (hN : 2 ≤ Nat.card G) (nd : (sortedOrders G).Nodup)
    {p : V} (hp : p ∈ poles G) : -p ∈ orbit G p := by
  obtain ⟨_,_,_,unit,_⟩ := id hp
  apply (tools G p unit).2.2 hp
  intro x hx eq
  have nm : ((sortedOrders G : List ℕ) : Multiset ℕ).Nodup := nd
  rw [sortedOrders,Multiset.sort_eq] at nm
  let a : poles G := ⟨x,hx⟩
  let b : poles G := ⟨p,hp⟩
  have same : (⟦a⟧ : Ω) = ⟦b⟧ := Multiset.inj_on_of_nodup_map nm _ (by simp) _ (by simp)
    ((atPole G hN a).symm.trans (eq.trans (atPole G hN b)))
  obtain ⟨g,hg⟩ := (show a ∈ orbit G b from Quotient.exact same)
  exact ⟨g,congrArg Subtype.val hg⟩

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. The part of an orbit off the axis is invariant, so F2 applies. -/
theorem offAxis {p : V} (hp : p ⬝ᵥ p = 1) {x : V} (hx : x ∈ orbit G p \ {p,-p}) :
    orbit (stab G p) x ⊆ orbit G p \ {p,-p} ∧
    (orbit (stab G p) x).ncard = Nat.card (stab G p) ∧
    ∀ y ∈ orbit (stab G p) x, y ⬝ᵥ p = x ⬝ᵥ p := by
  have inv : ∀ g ∈ stab G p, Set.MapsTo (act g) (orbit G p \ {p,-p}) (orbit G p \ {p,-p}) := by
    rintro g hg y ⟨hy,ne⟩
    refine ⟨mem_orbit_of_mem_orbit (⟨g,hg.1⟩ : G) hy,?_⟩
    have inj : Function.Injective (act g) := MulAction.injective g
    rintro (he | he)
    · exact ne (Or.inl (inj (he.trans hg.2.symm)))
    · have hneg : act g (-p) = -p := by unfold act; rw [mulVec_neg, show g.val *ᵥ p = p from hg.2]
      exact ne (Or.inr (inj (Eq.trans he hneg.symm)))
  have unit : x ⬝ᵥ x = 1 := by
    obtain ⟨g,rfl⟩ := hx.1
    exact (dot g.val p p).trans hp
  rw [← Nat.card_coe_set_eq]
  exact (tools G p hp).2.1 _ inv (by simp) (by simp) x hx unit


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tools, unit and antipode are distinct. -/
theorem antipodes {p : V} (hp : p ⬝ᵥ p = 1) : p ≠ -p := by
  intro he
  have eq := congrArg (p ⬝ᵥ ·) he
  rw [dotProduct_neg,hp] at eq
  norm_num at eq

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. The end of each solid case, invariance and equality of orders.
Transport is the corresponding lemma in RotationGroupsOfSolids. -/
theorem solid {p : V} {X : Set V} {A : S} {c : ℝ} (hc : c ≠ 0)
    (shape : orbit G p = (fun x => c • act A x) '' X)
    (size : Nat.card (Rot X) = Nat.card G) :
    G = Rot (orbit G p) ∧ G = (Rot X).map (MulAut.conj A).toMonoidHom := by
  have sub : G ≤ Rot (orbit G p) := by
    intro g hg
    apply onto (Set.finite_range (fun a : G => a • p))
    exact fun _ hx => mem_orbit_of_mem_orbit (⟨g,hg⟩ : G) hx
  have eq : Rot (orbit G p) = (Rot X).map (MulAut.conj A).toMonoidHom := by
    rw [shape]
    ext g
    obtain ⟨b,hb,iff⟩ := transport X A.val (mem_specialOrthogonalGroup_iff.mp A.property).1 c hc g
    have eb : b = A⁻¹ * g * A := Subtype.ext hb
    have eg : (MulAut.conj A).toMonoidHom b = g := by
      change A * b * A⁻¹ = g
      rw [eb]
      group
    exact iff.trans ⟨fun h => ⟨b,h,eg⟩,by
      rintro ⟨a,ha,ea⟩
      have : a = b := (MulAut.conj A).injective (ea.trans eg.symm)
      exact this ▸ ha⟩
  have card : Nat.card (Rot (orbit G p)) = Nat.card G := by
    rw [eq,← Nat.card_congr ((Rot X).equivMapOfInjective _ (MulAut.conj A).injective).toEquiv]
    exact size
  have := Nat.finite_of_card_ne_zero (show Nat.card (Rot (orbit G p)) ≠ 0 by
    rw [card]; exact Nat.card_pos.ne')
  have e := Subgroup.eq_of_le_of_card_ge sub card.le
  exact ⟨e,e.trans eq⟩

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Octahedron, a constant height on four antipodally paired points is zero. -/
theorem equator (size : Nat.card G = 24) (row : sortedOrders G = [2,3,4])
    {p : V} (hp : p ∈ poles G) (card : Nat.card (stab G p) = 4) :
    ∀ x ∈ orbit G p \ {p,-p}, x ⬝ᵥ p = 0 := by
  have opp := opposite G (by omega) (by rw [row]; decide) hp
  have no := countOrbit G p
  rw [card,size,Nat.card_coe_set_eq] at no
  obtain ⟨_,_,_,unit,_⟩ := id hp
  have sub : ({p,-p} : Set V) ⊆ orbit G p := Set.insert_subset (mem_orbit_self _)
    (Set.singleton_subset_iff.mpr opp)
  have fin : (orbit G p).Finite := Set.finite_range (fun a : G => a • p)
  intro x hx
  obtain ⟨le,num,ht⟩ := offAxis G unit hx
  have eq := Set.eq_of_subset_of_ncard_le le (by
    rw [Set.ncard_sdiff sub, Set.ncard_pair (antipodes unit),num,card]; omega) (fin.sdiff)
  have neg : -x ∈ orbit G p := by
    obtain ⟨g,rfl⟩ := hx.1
    have e : -(g • p) = g • (-p) := (mulVec_neg p g.val.val).symm
    rw [e]
    exact mem_orbit_of_mem_orbit g opp
  have he := ht (-x) (by
    rw [eq]
    refine ⟨neg,?_⟩
    have ne := hx.2
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,neg_eq_iff_eq_neg,neg_neg] at *
    tauto)
  rw [neg_dotProduct] at he
  linarith

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Octahedron, correct the sign of the third column if needed. -/
theorem orient {p q t : V} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (ht : t ⬝ᵥ t = 1)
    (pq : q ⬝ᵥ p = 0) (pt : t ⬝ᵥ p = 0) (qt : t ⬝ᵥ q = 0) :
    ∃ A : S, A.val.col 0 = p ∧ A.val.col 1 = q ∧ (A.val.col 2 = t ∨ A.val.col 2 = -t) := by
  let B (x : V) : M := ![p,q,x]
  have orth (x : V) (hu : x ⬝ᵥ x = 1) (hx : x ⬝ᵥ p = 0) (hy : x ⬝ᵥ q = 0) :
      (B x)ᵀ ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff',transpose_transpose]
    ext i j
    change (![p,q,x] : M) i ⬝ᵥ (![p,q,x] : M) j = (1 : M) i j
    fin_cases i <;> fin_cases j <;> simp [hp,hq,hu,pq,hx,hy,dotProduct_comm p q,
      dotProduct_comm p x,dotProduct_comm q x]
  have ho := orth t ht pt qt
  have hd := congrArg Matrix.det ((mem_orthogonalGroup_iff' _ _).mp ho)
  rw [det_mul,det_transpose,det_transpose,det_one,← sq,sq_eq_one_iff] at hd
  rcases hd with hd | hd
  · exact ⟨⟨_,mem_specialOrthogonalGroup_iff.mpr ⟨ho,by rw [det_transpose,hd]⟩⟩,rfl,rfl,Or.inl rfl⟩
  · have ho' := orth (-t) (by simp [ht]) (by simp [pt]) (by simp [qt])
    refine ⟨⟨_,mem_specialOrthogonalGroup_iff.mpr ⟨ho',?_⟩⟩,rfl,rfl,Or.inr rfl⟩
    rw [det_transpose]
    change Matrix.det ![p,q,-t] = 1
    change Matrix.det ![p,q,t] = -1 at hd
    rw [← triple_product_eq_det, map_neg, dotProduct_neg, triple_product_eq_det,hd]
    norm_num

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Octahedron, the six signed basis vectors. -/
theorem octCard : oct.ncard = 6 := by
  let f (z : Bool × Fin 3) := if z.1 then e z.2 else -e z.2
  have eq : oct = Set.range f := by
    ext x
    constructor
    · rintro ⟨i,rfl | rfl⟩
      · exact ⟨(true,i),rfl⟩
      · exact ⟨(false,i),rfl⟩
    · rintro ⟨⟨b,i⟩,rfl⟩
      cases b
      · exact ⟨i,Or.inr rfl⟩
      · exact ⟨i,Or.inl rfl⟩
  have inj : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ he
    have same := congrFun he i
    by_cases h : i = j
    · subst j
      cases a <;> cases b <;> first | rfl | norm_num [f,e] at same
    · cases a <;> cases b <;> simp [f,e,h] at same
  rw [eq,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
  simp


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Octahedron, build a signed orthonormal frame from the orbit. -/
theorem octahedron (size : Nat.card G = 24) (row : sortedOrders G = [2,3,4])
    (cubeSize : Nat.card (Rot cube) = 24) {p : V} (hp : p ∈ poles G)
    (card : Nat.card (stab G p) = 4) :
    ∃ A : S, orbit G p = act A '' oct ∧ G = Rot (orbit G p) ∧
      G = (Rot cube).map (MulAut.conj A).toMonoidHom := by
  let X := orbit G p
  have fin : X.Finite := Set.finite_range (fun g : G => g • p)
  have no := countOrbit G p
  rw [card,size,Nat.card_coe_set_eq] at no
  have six : X.ncard = 6 := by unfold X; omega
  have info (x : V) (hx : x ∈ X) :
      x ⬝ᵥ x = 1 ∧ -x ∈ X ∧ ∀ y ∈ X \ {x,-x}, y ⬝ᵥ x = 0 := by
    have eq : orbit G x = X := orbit_eq_iff.mpr hx
    have pole : x ∈ poles G := by
      obtain ⟨a,rfl⟩ := hx
      exact (polesOfRotationGroup G).2.2.1.1 a a.property p hp
    obtain ⟨_,_,_,hu,_⟩ := id pole
    have cnt := countOrbit G x
    rw [eq,Nat.card_coe_set_eq,six,size] at cnt
    rw [← eq]
    exact ⟨hu,opposite G (by omega) (by rw [row]; decide) pole,
      equator G size row pole (by omega)⟩
  have pp : p ∈ X := mem_orbit_self _
  obtain ⟨pu,pn,perp⟩ := info p pp
  let Y := X \ {p,-p}
  have four : Y.ncard = 4 := by
    rw [Set.ncard_sdiff (Set.insert_subset pp (Set.singleton_subset_iff.mpr pn)),
      six,Set.ncard_pair (antipodes pu)]
  obtain ⟨q,hq⟩ := (Set.ncard_pos (show Y.Finite from fin.sdiff)).mp (by omega)
  obtain ⟨qu,qn,perq⟩ := info q hq.1
  have pos : 0 < (Y \ {q,-q}).ncard := by
    have := Set.le_ncard_sdiff {q,-q} Y
    rw [Set.ncard_pair (antipodes qu)] at this
    omega
  obtain ⟨t,ht,ht'⟩ := (Set.ncard_pos (Set.finite_of_ncard_pos pos)).mp pos
  obtain ⟨tu,tn,_⟩ := info t ht.1
  obtain ⟨A,a,b,d⟩ := orient pu qu tu (perp q hq) (perp t ht) (perq t ⟨ht.1,ht'⟩)
  have sub : act A '' oct ⊆ X := by
    have cols (i : Fin 3) : A.val.col i ∈ X ∧ -A.val.col i ∈ X := by
      fin_cases i
      · exact a.symm ▸ (show p ∈ X ∧ -p ∈ X from ⟨pp,pn⟩)
      · exact b.symm ▸ (show q ∈ X ∧ -q ∈ X from ⟨hq.1,qn⟩)
      · change A.val.col 2 ∈ X ∧ -A.val.col 2 ∈ X
        rcases d with d|d <;> simp [d,ht.1,tn]
    rintro _ ⟨_,⟨i,rfl | rfl⟩,rfl⟩
    · simpa only [act,e,mulVec_single_one] using (cols i).1
    · simpa only [act,e,mulVec_neg,mulVec_single_one] using (cols i).2
  have sh := Set.eq_of_subset_of_ncard_le sub (by
    rw [six,Set.ncard_image_of_injective _ (show Function.Injective (act A) from
      MulAction.injective A),octCard]) fin
  refine ⟨A,sh.symm,?_⟩
  rw [cubeStep.1] at cubeSize ⊢
  apply solid G (c := 1) one_ne_zero _ (cubeSize.trans size.symm)
  simpa only [one_smul] using sh.symm


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tetrahedron (a,b), the other three points form a single orbit. -/
theorem otherThree {p : V} (hp : p ⬝ᵥ p = 1) (card : Nat.card (stab G p) = 3)
    (size : (orbit G p).ncard = 4) :
    ∀ x ∈ orbit G p, x ≠ p → ∀ y ∈ orbit G p, y ≠ p → y ⬝ᵥ p = x ⬝ᵥ p := by
  let X := orbit G p
  have fin : X.Finite := Set.finite_range (fun g : G => g • p)
  let Y := X \ {p,-p}
  have fy : Y.Finite := fin.sdiff
  have no : -p ∉ X := by
    intro hn
    have two : Y.ncard = 2 := by
      rw [Set.ncard_sdiff (Set.insert_subset (show p ∈ X from mem_orbit_self _)
        (Set.singleton_subset_iff.mpr hn)),Set.ncard_pair (antipodes hp)]
      exact congrArg (· - 2) size
    obtain ⟨x,hx⟩ := (Set.ncard_pos fy).mp (by omega)
    obtain ⟨sub,num,_⟩ := offAxis G hp hx
    have le := Set.ncard_le_ncard sub fy
    change (orbit (stab G p) x).ncard ≤ Y.ncard at le; omega
  have eq : Y = X \ {p} := by unfold Y; grind
  have three : Y.ncard = 3 := by
    rw [eq,Set.ncard_sdiff_singleton_of_mem (show p ∈ X from mem_orbit_self _)]
    exact congrArg (· - 1) size
  intro x hx ne y hy ne'
  obtain ⟨sub,num,ht⟩ := offAxis G hp (x := x) (show x ∈ Y by rw [eq]; exact ⟨hx,ne⟩)
  have he := Set.eq_of_subset_of_ncard_le sub (by rw [num,card]; exact three.le) fy
  apply ht
  change orbit (stab G p) x = Y at he
  rw [he,eq]
  exact ⟨hy,ne'⟩

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tetrahedron (c), a nonzero invariant sum would have a unit direction
whose stabiliser order is absent from the table. -/
theorem noFixed (size : Nat.card G = 12) (row : sortedOrders G = [2,3,3])
    (s : V) (hs : ∀ g ∈ G, act g s = s) : s = 0 := by
  by_contra ne
  have pos : 0 < s ⬝ᵥ s := by simpa using (dotProduct_self_star_pos_iff.mpr ne)
  let v := (√(s ⬝ᵥ s))⁻¹ • s
  have hv : v ⬝ᵥ v = 1 := by
    unfold v
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
      inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  have eq : stab G v = G := by
    refine le_antisymm (fun _ hx => hx.1) (fun g hg => ⟨hg,?_⟩)
    unfold v act
    rw [mulVec_smul,show g.val *ᵥ s = s from hs g hg]
  have pole : v ∈ poles G := ((polesOfRotationGroup G).2.2.2.1 v hv).2.2.1.mpr
    (by rw [eq,size]; omega)
  have mem : Nat.card (stab G v) ∈ sortedOrders G := by
    rw [atPole G (by omega) ⟨v,pole⟩,sortedOrders,Multiset.mem_sort,Multiset.mem_map]
    exact ⟨_,by simp,rfl⟩
  rw [eq,size,row] at mem
  norm_num at mem


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tetrahedron (b,c), symmetry of heights and vanishing centroid. -/
theorem tetraGram (size : Nat.card G = 12) (row : sortedOrders G = [2,3,3])
    {p : V} (hp : p ∈ poles G) (card : Nat.card (stab G p) = 3)
    (o : Fin 4 ≃ orbit G p) :
    (∑ i, (o i).val) = 0 ∧ ∀ i j, (o i).val ⬝ᵥ (o j).val = if i = j then 1 else -1/3 := by
  have info (i : Fin 4) : (o i).val ⬝ᵥ (o i).val = 1 ∧ Nat.card (stab G (o i).val) = 3 ∧
      (orbit G (o i).val).ncard = 4 := by
    have eq : orbit G (o i).val = orbit G p := orbit_eq_iff.mpr (o i).property
    have hu : (o i).val ⬝ᵥ (o i).val = 1 := by
      obtain ⟨_,_,_,unit,_⟩ := hp
      obtain ⟨g,hg⟩ := (o i).property
      rw [← hg]
      exact (dot g.val p p).trans unit
    have co := countOrbit G p
    have ci := countOrbit G (o i).val
    rw [eq,size] at ci
    rw [card,size] at co
    have four : Nat.card (orbit G p) = 4 := by omega
    rw [four] at ci
    rw [eq,← Nat.card_coe_set_eq]
    exact ⟨hu,by omega,four⟩
  have same (i j k : Fin 4) (hj : j ≠ i) (hk : k ≠ i) :
      (o k).val ⬝ᵥ (o i).val = (o j).val ⬝ᵥ (o i).val := by
    have mem (a : Fin 4) : (o a).val ∈ orbit G (o i).val := by
      have eq : orbit G (o i).val = orbit G p := orbit_eq_iff.mpr (o i).property
      rw [eq]; exact (o a).property
    obtain ⟨hu,hc,hn⟩ := info i
    exact otherThree G hu hc hn _ (mem j) (fun e => hj (o.injective (Subtype.ext e)))
      _ (mem k) (fun e => hk (o.injective (Subtype.ext e)))
  have zero : (∑ i, (o i).val) = 0 := by
    apply noFixed G size row
    intro g hg
    let a : G := ⟨g,hg⟩
    let f (i : Fin 4) := o.symm ⟨a • (o i).val,mem_orbit_of_mem_orbit a (o i).property⟩
    have fe (i : Fin 4) : (o (f i)).val = act g (o i).val := by
      unfold f; rw [o.apply_symm_apply]; rfl
    have inj : Function.Injective f := by
      intro i j eq
      apply o.injective
      apply Subtype.ext
      apply (show Function.Injective (act g) from MulAction.injective g)
      rw [← fe,← fe,eq]
    unfold act
    rw [mulVec_sum]
    exact Fintype.sum_equiv (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj))
      _ _ (fun i => (fe i).symm)
  refine ⟨zero,?_⟩
  intro i j
  split
  · subst j; exact (info i).1
  rename_i ne
  let c := (o i).val ⬝ᵥ (o j).val
  have line (k : Fin 4) : (o j).val ⬝ᵥ (o k).val = (if k = j then 1-c else 0) + c := by
    rw [dotProduct_comm]
    split
    · subst k; rw [(info j).1]; ring
    · rw [same j i k ne ‹_›,zero_add]
  have eq := congrArg ((o j).val ⬝ᵥ ·) zero
  simp only [dotProduct_sum,line,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    dotProduct_zero] at eq
  change c = _
  norm_num at eq
  linarith

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tetrahedron (d), the first three normalized vertices as columns. -/
def base : M := (√3 : ℝ)⁻¹ • !![1,1,-1;1,-1,1;1,-1,-1]

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tetrahedron (d), the basis map is orthogonal by its Gram matrix. -/
theorem matchBasis (a b c : V) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1)
    (ab : a ⬝ᵥ b = -1/3) (ac : a ⬝ᵥ c = -1/3) (bc : b ⬝ᵥ c = -1/3) :
    ∃ B : M, B ∈ orthogonalGroup (Fin 3) ℝ ∧ B * base = (![a,b,c] : M)ᵀ := by
  let C : M := (![a,b,c] : M)ᵀ
  have h3 : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : (√3 : ℝ) ≠ 0 := by positivity
  have det : IsUnit base.det := by
    rw [isUnit_iff_ne_zero]
    simp [base,det_fin_three]
    positivity
  have gram : Cᵀ * C = baseᵀ * base := by
    ext i j
    change (![a,b,c] : M) i ⬝ᵥ (![a,b,c] : M) j = _
    fin_cases i <;> fin_cases j <;>
      simp [ha,hb,hc,ab,ac,bc,dotProduct_comm b a,dotProduct_comm c a,dotProduct_comm c b,
        base,Matrix.mul_apply,Fin.sum_univ_succ] <;> field_simp <;> linarith
  refine ⟨C * base⁻¹,?_,by rw [Matrix.mul_assoc,nonsing_inv_mul _ det,mul_one]⟩
  rw [mem_orthogonalGroup_iff',transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Cᵀ,gram,
    Matrix.mul_assoc baseᵀ,mul_nonsing_inv _ det,mul_one,← transpose_mul,
    mul_nonsing_inv _ det,transpose_one]


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tetrahedron (d), the reflection with normal (0,1,1) swaps the
first two vertices and fixes the last two. -/
theorem correctSign (B : M) (ho : B ∈ orthogonalGroup (Fin 3) ℝ) :
    ∃ A : S, A.val.mulVec '' tetra = B.mulVec '' tetra := by
  have hd := congrArg Matrix.det ((mem_orthogonalGroup_iff' _ _).mp ho)
  rw [det_mul,det_transpose,det_one,← sq,sq_eq_one_iff] at hd
  rcases hd with hd | hd
  · exact ⟨⟨B,mem_specialOrthogonalGroup_iff.mpr ⟨ho,hd⟩⟩,rfl⟩
  let F : M := !![1,0,0;0,0,-1;0,-1,0]
  have hf : F ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F,Matrix.mul_apply,Fin.sum_univ_succ]
  have flipF (x y z : ℝ) : F *ᵥ ![x,y,z] = ![x,-z,-y] := by
    funext i
    fin_cases i <;> simp [F,mulVec,dotProduct,Fin.sum_univ_succ]
  have perm : F.mulVec '' tetra = tetra := by
    simp only [tetra,Set.image_insert_eq,Set.image_singleton,flipF,neg_neg]
    rw [Set.insert_comm]
  refine ⟨⟨B*F,mem_specialOrthogonalGroup_iff.mpr ⟨mul_mem ho hf,?_⟩⟩,?_⟩
  · norm_num [det_mul,hd,F,det_fin_three]
  · change (B*F).mulVec '' tetra = _
    calc
      _ = B.mulVec '' (F.mulVec '' tetra) := by rw [Set.image_image]; simp only [mulVec_mulVec]
      _ = _ := by rw [perm]

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tetrahedron (d), identify the fourth vertex by the zero sum. -/
theorem tetraShape {X : Set V} (o : Fin 4 ≃ X) (zero : (∑ i, (o i).val) = 0)
    (gram : ∀ i j, (o i).val ⬝ᵥ (o j).val = if i = j then 1 else -1/3) :
    ∃ A : S, X = (fun x => (√3 : ℝ)⁻¹ • act A x) '' tetra := by
  obtain ⟨B,ho,hb⟩ := matchBasis (o 0).val (o 1).val (o 2).val (by simp [gram])
    (by simp [gram]) (by simp [gram]) (by simp [gram]) (by simp [gram]) (by simp [gram])
  let f (x : V) := (√3 : ℝ)⁻¹ • (B *ᵥ x)
  have col (i : Fin 3) := congrArg (fun C : M => C.col i) hb
  have f0 : f ![1,1,1] = (o 0).val := by
    unfold f; rw [← mulVec_smul,show (√3 : ℝ)⁻¹ • (![1,1,1] : V) = base.col 0 by
      funext i; fin_cases i <;> simp [base,Matrix.col],← col_mul_eq_mulVec_col]; exact col 0
  have f1 : f ![1,-1,-1] = (o 1).val := by
    unfold f; rw [← mulVec_smul,show (√3 : ℝ)⁻¹ • (![1,-1,-1] : V) = base.col 1 by
      funext i; fin_cases i <;> simp [base,Matrix.col],← col_mul_eq_mulVec_col]; exact col 1
  have f2 : f ![-1,1,-1] = (o 2).val := by
    unfold f; rw [← mulVec_smul,show (√3 : ℝ)⁻¹ • (![-1,1,-1] : V) = base.col 2 by
      funext i; fin_cases i <;> simp [base,Matrix.col],← col_mul_eq_mulVec_col]; exact col 2
  have f3 : f ![-1,-1,1] = (o 3).val := by
    rw [Fin.sum_univ_four,← f0,← f1,← f2] at zero
    have e : (![-1,-1,1] : V) = -(![1,1,1] + ![1,-1,-1] + ![-1,1,-1]) := by
      funext i; fin_cases i <;> norm_num
    rw [e]
    unfold f at *
    rw [mulVec_neg,mulVec_add,mulVec_add,smul_neg,smul_add,smul_add]
    exact (neg_eq_of_add_eq_zero_right zero)
  have shape : f '' tetra = X := by
    simp only [tetra,Set.image_insert_eq,Set.image_singleton,f0,f1,f2,f3]
    apply Set.Subset.antisymm
    · simp [Set.insert_subset_iff,(o _).property]
    · intro x hx
      obtain ⟨i,hi⟩ := o.surjective ⟨x,hx⟩
      rw [← show (o i).val = x from congrArg Subtype.val hi]
      fin_cases i <;> simp
  obtain ⟨A,eq⟩ := correctSign B ho
  refine ⟨A,?_⟩
  have he := congrArg (Set.image (fun x : V => (√3 : ℝ)⁻¹ • x)) eq
  simp only [Set.image_image] at he
  exact shape.symm.trans he.symm

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Tetrahedron (a) through (e), for either four-point orbit. -/
theorem tetrahedron (size : Nat.card G = 12) (row : sortedOrders G = [2,3,3])
    (tetraSize : Nat.card (Rot tetra) = 12) {p : V} (hp : p ∈ poles G)
    (card : Nat.card (stab G p) = 3) :
    ∃ A : S, orbit G p = (fun x => (√3 : ℝ)⁻¹ • act A x) '' tetra ∧
      G = Rot (orbit G p) ∧ G = (Rot tetra).map (MulAut.conj A).toMonoidHom := by
  have count := countOrbit G p
  rw [card,size] at count
  have four : Nat.card (orbit G p) = 4 := by omega
  have := Nat.finite_of_card_ne_zero (show Nat.card (orbit G p) ≠ 0 by omega)
  let _ := Fintype.ofFinite (orbit G p)
  rw [Nat.card_eq_fintype_card] at four
  let o := (Fintype.equivFinOfCardEq four).symm
  obtain ⟨zero,gram⟩ := tetraGram G size row hp card o
  obtain ⟨A,shape⟩ := tetraShape o zero gram
  exact ⟨A,shape,solid G (by positivity) shape (tetraSize.trans size.symm)⟩


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (a), every unit stabiliser has size at most five. -/
theorem bound (size : Nat.card G = 60) (row : sortedOrders G = [2,3,5])
    (p : V) (hp : p ⬝ᵥ p = 1) : Nat.card (stab G p) ≤ 5 := by
  by_contra! h
  have pole := ((polesOfRotationGroup G).2.2.2.1 p hp).2.2.1.mpr (by omega)
  have mem : Nat.card (stab G p) ∈ sortedOrders G := by
    rw [atPole G (by omega) ⟨p,pole⟩,sortedOrders,Multiset.mem_sort,Multiset.mem_map]
    exact ⟨_,by simp,rfl⟩
  simp [row] at mem
  omega

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (a), the sign homomorphism on an invariant line. -/
theorem noLine (size : Nat.card G = 60) (row : sortedOrders G = [2,3,5])
    (L : Submodule ℝ V) (dim : Module.finrank ℝ L = 1)
    (inv : ∀ g ∈ G, ∀ x ∈ L, act g x ∈ L) : False := by
  classical
  obtain ⟨v,hv,span⟩ := finrank_eq_one_iff'.mp dim
  let x := v.val
  have ne : x ≠ 0 := fun e => hv (Subtype.ext e)
  have pos : 0 < x ⬝ᵥ x := by simpa using (dotProduct_self_star_pos_iff.mpr ne)
  let u := (√(x ⬝ᵥ x))⁻¹ • x
  have unit : u ⬝ᵥ u = 1 := by
    unfold u
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
      inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  have signs (g : G) : act g.val u = u ∨ act g.val u = -u := by
    obtain ⟨c,hc⟩ := span ⟨act g.val x,inv g g.property x v.property⟩
    have e : act g.val x = c • x := congrArg Subtype.val hc.symm
    have eq := dot g.val x x
    rw [e,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at eq
    have cs : c^2 = 1 := mul_right_cancel₀ pos.ne' (by rw [sq,eq,one_mul])
    change act g.val u = u ∨ act g.val u = -u
    unfold u
    rw [show act g.val ((√(x ⬝ᵥ x))⁻¹ • x) = (√(x ⬝ᵥ x))⁻¹ • act g.val x from
      mulVec_smul _ _ _,e]
    rcases sq_eq_one_iff.mp cs with h|h <;> simp [h]
  let f : G →* ℤˣ :=
    { toFun := fun g => if act g.val u = u then 1 else -1
      map_one' := by rw [show act (1 : G).val u = u from one_mulVec u]; simp
      map_mul' := by
        intro a b
        have en : act a.val (-u) = -(act a.val u) := mulVec_neg _ _
        have hn := (antipodes unit).symm
        rw [show act (a*b).val u = act a.val (act b.val u) from (mulVec_mulVec u a.val.val b.val.val).symm]
        rcases signs b with hb|hb <;> rcases signs a with ha|ha <;>
          simp [hb,en,ha,hn] }
  have lo : 30 ≤ Nat.card f.ker := by
    have e := Subgroup.card_ker_mul_card_range f
    have le := f.range.card_le_card_group
    rw [show Nat.card ℤˣ = 2 from Nat.card_eq_fintype_card.trans Fintype.card_units_int] at le
    have := Nat.mul_le_mul_left (Nat.card f.ker) le
    rw [e,size] at this
    omega
  let j : f.ker → stab G u := fun g => ⟨g.val.val,g.val.property,by
    have hg : (if act g.val.val u = u then (1 : ℤˣ) else -1) = 1 := g.property
    split at hg
    · exact ‹act g.val.val u = u›
    · exact False.elim (by have := congrArg Units.val hg; norm_num at this)⟩
  have inj : Function.Injective j := fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : stab G u => z.val) he))
  have fin := Nat.finite_of_card_ne_zero (show Nat.card (stab G u) ≠ 0 from by
    have : Finite (stab G u) := Finite.of_injective (fun a : stab G u => (⟨a.val,a.property.1⟩ : G))
      (fun _ _ h => Subtype.ext (congrArg (fun z : G => z.val) h))
    exact Nat.card_pos.ne')
  exact (by omega : ¬30 ≤ 5) (lo.trans ((Nat.card_le_card_of_injective j inj).trans
    (bound G size row u unit)))

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (a), a real cubic has a root. An invariant proper
eigenspace or its orthogonal complement would supply a line. -/
theorem scalar (size : Nat.card G = 60) (row : sortedOrders G = [2,3,5])
    (B : M) (comm : ∀ g ∈ G, ∀ x, B *ᵥ act g x = act g (B *ᵥ x)) :
    ∃ t : ℝ, B = t • (1 : M) := by
  let f := B.mulVecLin
  obtain ⟨t,ht⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := f.charpoly)
    (by rw [LinearMap.charpoly_natDegree,Module.finrank_pi,Fintype.card_fin]; decide)
  let E := Module.End.eigenspace f t
  have nz : E ≠ ⊥ := Module.End.hasEigenvalue_iff.mp
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly f t).mpr ht)
  have inv (g : S) (hg : g ∈ G) (x : V) (hx : x ∈ E) : act g x ∈ E := by
    have e : B *ᵥ x = t • x := Module.End.mem_eigenspace_iff.mp hx
    apply Module.End.mem_eigenspace_iff.mpr
    change B *ᵥ act g x = _
    rw [comm g hg,e]; exact mulVec_smul _ _ _
  have full : E = ⊤ := by
    by_contra he
    have lb := Submodule.one_le_finrank_iff.mpr nz
    have ub := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr he)
    rw [finrank_top,Module.finrank_pi,Fintype.card_fin] at ub
    by_cases dim : Module.finrank ℝ E = 1
    · exact noLine G size row E dim inv
    let d : LinearMap.BilinForm ℝ V := dotProductBilin ℝ ℝ
    have nd : d.Nondegenerate := ⟨fun x hx => dotProduct_self_eq_zero.mp (hx x),
      fun x hx => dotProduct_self_eq_zero.mp (hx x)⟩
    apply noLine G size row (d.orthogonal E)
    · rw [LinearMap.BilinForm.finrank_orthogonal nd,Module.finrank_pi,Fintype.card_fin]
      omega
    intro g hg x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
    intro y hy
    have h := hx _ (inv _ (G.inv_mem hg) y hy)
    change act g⁻¹ y ⬝ᵥ x = 0 at h
    change y ⬝ᵥ act g x = 0
    have e : act g (act g⁻¹ y) = y := smul_inv_smul g y
    simpa only [e] using (dot g (act g⁻¹ y) x).trans h
  refine ⟨t,mulVec_injective ?_⟩
  funext x
  rw [smul_mulVec,one_mulVec]
  exact Module.End.mem_eigenspace_iff.mp (show x ∈ E by rw [full]; trivial)


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (a), the second moment, its trace and quadratic form. -/
theorem moment (size : Nat.card G = 60) (row : sortedOrders G = [2,3,5])
    (X : Finset V) (num : X.card = 12) (unit : ∀ x ∈ X, x ⬝ᵥ x = 1)
    (inv : ∀ g ∈ G, ∀ x ∈ X, act g x ∈ X) :
    ∀ y : V, ∑ x ∈ X, (x ⬝ᵥ y)^2 = 4 * (y ⬝ᵥ y) := by
  let B := ∑ x ∈ X, vecMulVec x x
  have action (y : V) : B *ᵥ y = ∑ x ∈ X, (x ⬝ᵥ y) • x := by
    unfold B
    rw [sum_mulVec]
    apply Finset.sum_congr rfl
    intro x _
    funext i
    rw [vecMulVec_mulVec]
    exact mul_comm _ _
  have comm (g : S) (hg : g ∈ G) (y : V) : B *ᵥ act g y = act g (B *ᵥ y) := by
    rw [action,action]
    unfold act
    rw [mulVec_sum]
    symm
    apply Finset.sum_bij (fun x _ => act g x)
    · exact inv g hg
    · exact fun _ _ _ _ h => (show Function.Injective (act g) from MulAction.injective g) h
    · intro x hx
      exact ⟨_,inv _ (G.inv_mem hg) x hx,smul_inv_smul g x⟩
    · intro x _
      rw [mulVec_smul,show act g x ⬝ᵥ g.val *ᵥ y = x ⬝ᵥ y from dot g x y]
      rfl
  obtain ⟨t,eq⟩ := scalar G size row B comm
  have tr : B.trace = 12 := by
    unfold B
    rw [trace_sum,Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
      (fun x hx => (trace_vecMulVec x x).trans (unit x hx))]
    simp [num]
  rw [eq,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at tr
  have ht : t = 4 := by norm_num at tr; linarith
  intro y
  have e := congrArg (y ⬝ᵥ ·) (action y)
  rw [eq,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,ht,dotProduct_sum] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro x _
  rw [dotProduct_smul,smul_eq_mul,dotProduct_comm y x,sq]


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (b), split the ten points into two five-point
orbits of constant height and evaluate (a) there. -/
theorem rings (size : Nat.card G = 60) (row : sortedOrders G = [2,3,5])
    {p : V} (hp : p ∈ poles G) (card : Nat.card (stab G p) = 5) :
    let Y := orbit G p \ {p,-p}
    ∃ a ∈ Y, ∃ b ∈ Y, b ∉ orbit (stab G p) a ∧
      (∀ x ∈ Y, x ∈ orbit (stab G p) a ∨ x ∈ orbit (stab G p) b) ∧
      (a ⬝ᵥ p)^2 + (b ⬝ᵥ p)^2 = 2/5 := by
  classical
  intro Y
  obtain ⟨_,_,_,unit,_⟩ := id hp
  have neg := opposite G (by omega) (by rw [row]; decide) hp
  have fin : (orbit G p).Finite := Set.finite_range (fun g : G => g • p)
  have fy : Y.Finite := fin.sdiff
  have count := countOrbit G p
  rw [card,size,Nat.card_coe_set_eq] at count
  have twelve : (orbit G p).ncard = 12 := by omega
  have ten : Y.ncard = 10 := by
    unfold Y
    rw [Set.ncard_sdiff (Set.insert_subset (show p ∈ orbit G p from mem_orbit_self p)
      (Set.singleton_subset_iff.mpr neg)),Set.ncard_pair (antipodes unit),twelve]
  obtain ⟨a,ha⟩ := (Set.ncard_pos fy).mp (by omega)
  obtain ⟨sa,na,ta⟩ := offAxis G unit ha
  have fa := fy.subset sa
  have rest : (Y \ orbit (stab G p) a).ncard = 5 := by
    rw [Set.ncard_sdiff sa fa,na,card,ten]
  obtain ⟨b,hb,out⟩ := (Set.ncard_pos (show (Y \ orbit (stab G p) a).Finite from
    fy.sdiff)).mp (by omega)
  obtain ⟨sb,nb,tb⟩ := offAxis G unit hb
  have eq : orbit (stab G p) b = Y \ orbit (stab G p) a := by
    apply Set.eq_of_subset_of_ncard_le _ (by rw [rest,nb,card]) fy.sdiff
    intro x hx
    refine ⟨sb hx,fun he => out ?_⟩
    exact orbit_eq_iff.mp ((orbit_eq_iff.mpr hx).symm.trans (orbit_eq_iff.mpr he))
  refine ⟨a,ha,b,hb,out,?_,?_⟩
  · intro x hx
    rw [eq]
    exact or_iff_not_imp_left.mpr fun h => ⟨hx,h⟩
  let f (x : V) := (x ⬝ᵥ p)^2
  have sum : ∑ x ∈ fin.toFinset, f x = 4 := by
    have e := moment G size row fin.toFinset ((Set.ncard_eq_toFinset_card _ fin).symm.trans twelve)
      (by
        intro x hx
        obtain ⟨g,rfl⟩ := fin.mem_toFinset.mp hx
        exact (dot g.val p p).trans unit)
      (fun g hg _ hx => fin.mem_toFinset.mpr
        (mem_orbit_of_mem_orbit (⟨g,hg⟩ : G) (fin.mem_toFinset.mp hx))) p
    rwa [unit,mul_one] at e
  have sy : ∑ x ∈ fy.toFinset, f x = 2 := by
    have sub : ({p,-p} : Finset V) ⊆ fin.toFinset := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Set.Finite.mem_toFinset]
      exact ⟨mem_orbit_self _,neg⟩
    have ey : fy.toFinset = fin.toFinset \ {p,-p} := by ext; simp [Y]
    rw [ey,Finset.sum_sdiff_eq_sub sub,sum]
    norm_num [f,antipodes unit,unit]
  have sub : fa.toFinset ⊆ fy.toFinset := fun _ h => fy.mem_toFinset.mpr (sa (fa.mem_toFinset.mp h))
  have ca := (Set.ncard_eq_toFinset_card _ fa).symm.trans (na.trans card)
  have cb := Finset.card_sdiff_of_subset sub
  rw [← Set.ncard_eq_toFinset_card _ fy,ten,ca] at cb
  have s := Finset.sum_sdiff (f := f) sub
  have first : ∑ x ∈ fa.toFinset, f x = 5 * f a := by
    rw [Finset.sum_congr rfl (g := fun _ => f a) (fun x hx =>
      congrArg (· ^ 2) (ta x (fa.mem_toFinset.mp hx))),Finset.sum_const,ca]
    norm_num
  have second : ∑ x ∈ fy.toFinset \ fa.toFinset, f x = 5 * f b := by
    rw [Finset.sum_congr rfl (g := fun _ => f b) (fun x hx =>
      congrArg (· ^ 2) (tb x (by rw [eq]; simpa using hx))),Finset.sum_const,cb]
    norm_num
  rw [first,second,sy] at s
  unfold f at s
  linarith


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (b), negation exchanges the two orbits, fixing the heights. -/
theorem heights (size : Nat.card G = 60) (row : sortedOrders G = [2,3,5])
    {p : V} (hp : p ∈ poles G) (card : Nat.card (stab G p) = 5) :
    ∃ q : V, q ⬝ᵥ q = 1 ∧ q ⬝ᵥ p = (√5 : ℝ)⁻¹ ∧
      orbit G p = {p,-p} ∪ orbit (stab G p) q ∪ orbit (stab G p) (-q) := by
  let Y := orbit G p \ {p,-p}
  let H := stab G p
  have neg := opposite G (by omega) (by rw [row]; decide) hp
  obtain ⟨_,_,_,unit,_⟩ := id hp
  obtain ⟨a,ha,b,hb,out,cover,sum⟩ := rings G size row hp card
  have minus {x : V} (hx : x ∈ Y) : -x ∈ Y := by
    refine ⟨?_,?_⟩
    · obtain ⟨g,rfl⟩ := hx.1
      rw [show -(g • p) = g • (-p) from (mulVec_neg p g.val.val).symm]
      exact mem_orbit_of_mem_orbit g neg
    · have ne := hx.2
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,neg_eq_iff_eq_neg,neg_neg] at ne ⊢
      tauto
  have flipO {x y : V} (h : x ∈ orbit H y) : -x ∈ orbit H (-y) := by
    obtain ⟨g,rfl⟩ := h
    exact ⟨g,mulVec_neg y g.val.val⟩
  have exchange : orbit H (-a) = orbit H b := by
    rcases cover _ (minus ha) with h|h
    · have other : -b ∈ orbit H b := by
        rcases cover _ (minus hb) with he|he
        · have hh := flipO he
          rw [neg_neg,show orbit H (-a) = orbit H a from orbit_eq_iff.mpr h] at hh
          contradiction
        exact he
      have ea := (offAxis G unit ha).2.2 _ h
      have eb := (offAxis G unit hb).2.2 _ other
      rw [neg_dotProduct] at ea eb
      have za : a ⬝ᵥ p = 0 := by linarith
      have zb : b ⬝ᵥ p = 0 := by linarith
      rw [za,zb] at sum
      norm_num at sum
    · exact orbit_eq_iff.mpr h
  have heights' := (offAxis G unit hb).2.2 (-a) (by rw [← exchange]; exact mem_orbit_self _)
  rw [neg_dotProduct] at heights'
  have square : (a ⬝ᵥ p)^2 = ((√5 : ℝ)⁻¹)^2 := by
    rw [← heights'] at sum
    rw [inv_pow,Real.sq_sqrt (by norm_num)]
    linarith
  have shape : orbit G p = {p,-p} ∪ orbit H a ∪ orbit H (-a) := by
    rw [exchange]
    apply Set.Subset.antisymm
    · intro x hx
      by_cases he : x ∈ ({p,-p} : Set V)
      · exact Or.inl (Or.inl he)
      exact (cover x ⟨hx,he⟩).imp_left Or.inr
    · exact Set.union_subset (Set.union_subset
        (Set.insert_subset (mem_orbit_self _) (Set.singleton_subset_iff.mpr neg))
        (fun _ hx => ((offAxis G unit ha).1 hx).1)) (fun _ hx => ((offAxis G unit hb).1 hx).1)
  have ua : a ⬝ᵥ a = 1 := by
    obtain ⟨g,rfl⟩ := ha.1
    exact (dot g.val p p).trans unit
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with he|he
  · exact ⟨a,ua,he,shape⟩
  · refine ⟨-a,by simp [ua],by rw [neg_dotProduct,he,neg_neg],?_⟩
    rw [neg_neg,shape,Set.union_right_comm]

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (c), the fixed twelve-point model in the positive frame. -/
def Y : Set V :=
  let q : V := ![(√5 : ℝ)⁻¹,2*(√5 : ℝ)⁻¹,0]
  {e 0,-e 0} ∪ Set.range (fun j : Fin 5 => act (r 5 ^ j.val) q) ∪
    Set.range (fun j : Fin 5 => act (r 5 ^ j.val) (-q))

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (c), construct the transverse unit vector and frame. -/
theorem icoFrame (p q : V) (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1)
    (ht : q ⬝ᵥ p = (√5 : ℝ)⁻¹) :
    ∃ P : S, P.val.col 0 = p ∧ act P ![(√5 : ℝ)⁻¹,2*(√5 : ℝ)⁻¹,0] = q := by
  let c := (√5 : ℝ)⁻¹
  let v := (2*c)⁻¹ • (q - c • p)
  have hn : c ≠ 0 := by unfold c; positivity
  have hc : c^2 = 1/5 := by unfold c; rw [inv_pow,Real.sq_sqrt (by norm_num),one_div]
  have hv : v ⬝ᵥ v = 1 := by
    unfold v
    rw [smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,dotProduct_sub,
      dotProduct_smul,smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_comm p q,
      hp,hq,ht]
    simp only [smul_eq_mul,← show c = (√5 : ℝ)⁻¹ from rfl]
    field_simp
    linarith
  have perp : p ⬝ᵥ v = 0 := by
    unfold v
    rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,hp,dotProduct_comm,ht]
    simp [c]
  obtain ⟨P,a,b⟩ := complete hp hv perp
  refine ⟨P,a,?_⟩
  have eq : act P ![c,2*c,0] = c • p + (2*c) • v := by
    rw [← a,← b]
    funext i
    simp [act,mulVec,dotProduct,Fin.sum_univ_succ,Matrix.col,mul_comm]
  change act P ![c,2*c,0] = q
  rw [eq,show (2*c) • v = q - c • p from smul_inv_smul₀ (by positivity) _,add_sub_cancel]


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (c), transport the five rotations through the frame. -/
theorem coordinates (size : Nat.card G = 60) (row : sortedOrders G = [2,3,5])
    {p : V} (hp : p ∈ poles G) (card : Nat.card (stab G p) = 5) :
    ∃ P : S, orbit G p = act P '' Y ∧ G ≤ Rot (act P '' Y) := by
  obtain ⟨q,hq,ht,shape⟩ := heights G size row hp card
  obtain ⟨_,_,_,unit,_⟩ := hp
  obtain ⟨P,col,vec⟩ := icoFrame p q unit hq ht
  have list := ((polesOfRotationGroup G).2.2.2.1 p unit).1
  rw [card] at list
  have rotations (g : S) : g ∈ stab G p ↔
      ∃ j : Fin 5, g = MulAut.conj P (r 5 ^ j.val) := by
    rw [list]
    have e (k : ℕ) : rho p unit (k * (2 * π / (↑(5 : ℕ)))) = MulAut.conj P (r 5 ^ k) := by
      rw [powers]
      exact ((polesOfRotationGroup G).1 p unit _).2.1 P col
    exact ⟨fun ⟨k,hk,hg⟩ => ⟨⟨k,hk⟩,hg.trans (e k)⟩,
      fun ⟨j,hg⟩ => ⟨j.val,j.isLt,hg.trans (e j.val).symm⟩⟩
  have ringEq (x : V) : orbit (stab G p) (act P x) =
      act P '' Set.range (fun j : Fin 5 => act (r 5 ^ j.val) x) := by
    have mov (j : Fin 5) :
        act (MulAut.conj P (r 5 ^ j.val)) (act P x) = act P (act (r 5 ^ j.val) x) := by
      have mul (a b : S) (v : V) : act a (act b v) = act (a*b) v :=
        mulVec_mulVec v a.val b.val
      rw [mul,mul,MulAut.conj_apply,inv_mul_cancel_right]
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨g,hg⟩,rfl⟩
      obtain ⟨j,rfl⟩ := (rotations g).mp hg
      exact ⟨_,⟨j,rfl⟩,(mov j).symm⟩
    · rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨⟨_,(rotations _).mpr ⟨j,rfl⟩⟩,mov j⟩
  have image : orbit G p = act P '' Y := by
    have ep : act P (e 0) = p := (mulVec_single_one P.val 0).trans col
    have en (x : V) : act P (-x) = -act P x := mulVec_neg _ _
    simp only [Y,Set.image_union,Set.image_insert_eq,Set.image_singleton,← ringEq,
      en,ep,vec,shape]
  refine ⟨P,image,?_⟩
  rw [← image]
  intro g hg
  exact onto (Set.finite_range (fun a : G => a • p)) g
    (fun _ hx => mem_orbit_of_mem_orbit (⟨g,hg⟩ : G) hx)

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (d,e), a cyclic subgroup has a generator of its full order. -/
theorem smallCyclic (spec : orders (Rot ico) = {1,2,3,5}) {H : Subgroup S}
    (le : H ≤ Rot ico) (cy : IsCyclic H) : Nat.card H ≤ 5 := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  let b : Rot ico := ⟨a.val,le a.property⟩
  have mem : orderOf b ∈ orders (Rot ico) := ⟨b,rfl⟩
  rw [spec,← Subgroup.orderOf_coe b,show b.val = a.val from rfl,Subgroup.orderOf_coe,ha] at mem
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
  omega

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (d), the standard group has the same row. -/
theorem icoRow (size : Nat.card (Rot ico) = 60) (spec : orders (Rot ico) = {1,2,3,5}) :
    letI := Nat.finite_of_card_ne_zero (show Nat.card (Rot ico) ≠ 0 by omega)
    sortedOrders (Rot ico) = [2,3,5] := by
  have := Nat.finite_of_card_ne_zero (show Nat.card (Rot ico) ≠ 0 by omega)
  rcases (poleCountingEquation (Rot ico) (by omega)).2.2.2 with
    ⟨row,_⟩|⟨n,_,row,hn,_⟩|⟨_,h,_⟩|⟨_,h,_⟩|⟨row,_⟩
  · obtain ⟨p,_,_,hp,eq,_⟩ := cyclic (Rot ico) row
    have cy : IsCyclic (Rot ico) := by
      obtain ⟨_,_,_,unit,_⟩ := (show p ∈ poles (Rot ico) by rw [hp]; simp)
      have := ((polesOfRotationGroup (Rot ico)).2.2.2.1 p unit).2.1
      rw [eq.trans this]
      infer_instance
    have := smallCyclic spec le_rfl cy
    omega
  · obtain ⟨p,hp,card⟩ := poleSize (Rot ico) n (by simp [row])
    have cy : IsCyclic (stab (Rot ico) p) := by
      rw [((polesOfRotationGroup (Rot ico)).2.2.2.1 p hp).2.1]
      infer_instance
    have := smallCyclic spec (H := stab (Rot ico) p) (fun _ hx => hx.1) cy
    omega
  · omega
  · omega
  · exact row

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (e), the first axis and two consecutive ring points span. -/
theorem spansY : Submodule.span ℝ Y = ⊤ := by
  let L := Submodule.span ℝ Y
  let c := (√5 : ℝ)⁻¹
  let q : V := ![c,2*c,0]
  have hc : c ≠ 0 := by unfold c; positivity
  have h0 : e 0 ∈ L := Submodule.subset_span (Or.inl (Or.inl (Or.inl rfl)))
  have hq : q ∈ L := by
    apply Submodule.subset_span
    exact Or.inl (Or.inr ⟨0,by change act (r 5 ^ 0) q = q; rw [pow_zero]; exact one_mulVec _⟩)
  have hy : act (r 5) q ∈ L := by
    apply Submodule.subset_span
    exact Or.inl (Or.inr ⟨1,by change act (r 5 ^ 1) q = _; rw [pow_one]⟩)
  have h1 : e 1 ∈ L := by
    have he : q - c • e 0 = (2*c) • e 1 := by funext i; fin_cases i <;> simp [q,e]
    have h := L.sub_mem hq (L.smul_mem c h0)
    rw [he] at h
    exact (L.smul_mem_iff (by positivity : 2*c ≠ 0)).mp h
  let t := 2*π/(↑(5 : ℕ))
  have hs : 0 < sin t := Real.sin_pos_of_pos_of_lt_pi (by unfold t; positivity)
    (by unfold t; norm_num; linarith [Real.pi_pos])
  have h2 : e 2 ∈ L := by
    have he : act (r 5) q - c • e 0 - (2*c*cos t) • e 1 = (2*c*sin t) • e 2 := by
      funext i
      fin_cases i <;> simp [act,r,R,diagBlock,q,e,t]
    have h := L.sub_mem (L.sub_mem hy (L.smul_mem c h0)) (L.smul_mem (2*c*cos t) h1)
    rw [he] at h
    exact (L.smul_mem_iff (by positivity : 2*c*sin t ≠ 0)).mp h
  apply top_unique
  rw [← (Pi.basisFun ℝ (Fin 3)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]
  change e i ∈ L
  fin_cases i <;> assumption


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (e), exclude cyclic and dihedral overgroups by the
index bound for the intersection with the cyclic stabiliser. -/
theorem fullIco (size : Nat.card (Rot ico) = 60) (spec : orders (Rot ico) = {1,2,3,5})
    (P : S) (sub : Rot ico ≤ Rot (act P '' Y)) : Rot ico = Rot (act P '' Y) := by
  let K := Rot (act P '' Y)
  have fy : Y.Finite := ((Set.finite_singleton _ |>.insert _).union
    (Set.finite_range _)).union (Set.finite_range _)
  have span : Submodule.span ℝ (act P '' Y) = ⊤ := by
    change Submodule.span ℝ (P.val.mulVecLin '' Y) = ⊤
    rw [← Submodule.map_span,spansY,Submodule.map_top,LinearMap.range_eq_top]
    exact (MulAction.bijective P).surjective
  have fin : Finite K := finiteRot (fy.image _) span
  have lb : 60 ≤ Nat.card K := size.ge.trans (Subgroup.card_le_of_le sub)
  apply Subgroup.eq_of_le_of_card_ge sub
  change Nat.card K ≤ Nat.card (Rot ico)
  rw [size]
  rcases (poleCountingEquation K (by omega)).2.2.2 with
    ⟨row,_⟩|⟨n,hn,row,card,_⟩|⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩
  · obtain ⟨p,_,_,hp,eq,_⟩ := cyclic K row
    obtain ⟨_,_,_,unit,_⟩ := (show p ∈ poles K by rw [hp]; simp)
    have cy : IsCyclic K := by
      rw [eq.trans ((polesOfRotationGroup K).2.2.2.1 p unit).2.1]
      infer_instance
    have := smallCyclic spec le_rfl (Subgroup.isCyclic_of_le sub)
    omega
  · obtain ⟨p,hp,c⟩ := poleSize K n (by simp [row])
    let C := stab K p
    have cy : IsCyclic C := by
      unfold C
      rw [((polesOfRotationGroup K).2.2.2.1 p hp).2.1]
      infer_instance
    have idx := C.relIndex_mul_card K
    rw [inf_eq_left.mpr (show C ≤ K from fun _ hx => hx.1),card] at idx
    have two : C.relIndex K = 2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n)
      (by rw [← c]; exact idx.trans (by rw [c]))
    have le := Subgroup.relIndex_le_of_le_right sub (show C.relIndex K ≠ 0 by omega)
    rw [two] at le
    have hi : IsCyclic (C ⊓ Rot ico : Subgroup S) := Subgroup.isCyclic_of_le inf_le_left
    have small := smallCyclic spec inf_le_right hi
    have prod := C.relIndex_mul_card (Rot ico)
    have := Nat.mul_le_mul le small
    rw [prod,size] at this
    omega
  all_goals omega


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (f), scaling to the unit sphere. -/
def scaleI := (√(goldenRatio + 2))⁻¹

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (f), the vertex-axis fact of grp.zoo.a5-icosahedron.
Use turnI and turnOrder at the first vertex and carry it round the vertices
using the rotations from RotationGroupsOfSolids. -/
theorem vertices (size : Nat.card G = 60) (row : sortedOrders G = [2,3,5])
    (std : G = Rot ico) :
    let v := scaleI • u 0
    v ∈ poles G ∧ Nat.card (stab G v) = 5 ∧
      orbit G v = (fun x => scaleI • x) '' ico := by
  intro v
  have pos := Real.goldenRatio_pos
  have hu : u 0 ⬝ᵥ u 0 = goldenRatio + 2 := by
    simp [u,dotProduct,Fin.sum_univ_succ]
    linarith [Real.goldenRatio_sq]
  have unit : v ⬝ᵥ v = 1 := by
    unfold v scaleI
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hu,← mul_assoc,← sq,
      inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  have ht : turn ∈ G := std.symm ▸ onI (by simp [gens])
  have fixedV : act turn v = v := by
    unfold act v
    rw [mulVec_smul,turnI]; rfl
  have fin : (stab G v : Set S).Finite :=
    (Set.toFinite (G : Set S)).subset (fun _ hx => hx.1)
  have lower := (stab G v).orderOf_le_card fin (x := turn) ⟨ht,fixedV⟩
  rw [turnOrder] at lower
  have pole := ((polesOfRotationGroup G).2.2.2.1 v unit).2.2.1.mpr (by omega)
  refine ⟨pole,le_antisymm (bound G size row v unit) lower,?_⟩
  have neg := opposite G (by omega) (by rw [row]; decide) pole
  have trans (i : Fin 6) : scaleI • u i ∈ orbit G v := by
    have h5 : scaleI • u 5 ∈ orbit G v := by
      refine ⟨⟨cyc,std.symm ▸ onI (by simp [gens])⟩,?_⟩
      change cyc.val *ᵥ (scaleI • u 0) = _
      rw [mulVec_smul]
      congr 1
      funext j
      fin_cases j <;> simp [cyc,u,mulVec,dotProduct,Fin.sum_univ_three]
    have next (j : Fin 6) (h : scaleI • u j ∈ orbit G v) :
        scaleI • u (nextI j) ∈ orbit G v := by
      have m := mem_orbit_of_mem_orbit (⟨turn,ht⟩ : G) h
      change turn.val *ᵥ (scaleI • u j) ∈ orbit G v at m
      rwa [mulVec_smul,turnI] at m
    have h1 : scaleI • u 1 ∈ orbit G v := next 5 h5
    have h2 : scaleI • u 2 ∈ orbit G v := next 1 h1
    have h3 : scaleI • u 3 ∈ orbit G v := next 2 h2
    have h4 : scaleI • u 4 ∈ orbit G v := next 3 h3
    fin_cases i
    · exact mem_orbit_self v
    all_goals assumption
  apply Set.Subset.antisymm
  · rintro _ ⟨g,rfl⟩
    have m := ((memRot _ ico).mp (show g.val ∈ Rot ico by rw [← std]; exact g.property)).le (show g.val.val *ᵥ u 0 ∈ g.val.val.mulVec '' ico
      from ⟨_,Or.inl ⟨0,rfl⟩,rfl⟩)
    exact ⟨_,m,(mulVec_smul _ _ _).symm⟩
  · rintro _ ⟨_,(⟨i,rfl⟩ | ⟨i,rfl⟩),rfl⟩
    · exact trans i
    · obtain ⟨g,hg⟩ := trans i
      change scaleI • (-u i) ∈ orbit G v
      change g • v = scaleI • u i at hg
      rw [smul_neg,← hg,show -(g • v) = g • (-v) from (mulVec_neg v g.val.val).symm]
      exact mem_orbit_of_mem_orbit g neg

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Icosahedron (a) through (f), using the standard orbit as the intermediary. -/
theorem icosahedron (size : Nat.card G = 60) (row : sortedOrders G = [2,3,5])
    (sizeI : Nat.card (Rot ico) = 60) (spec : orders (Rot ico) = {1,2,3,5})
    {p : V} (hp : p ∈ poles G) (card : Nat.card (stab G p) = 5) :
    ∃ A : S, orbit G p = (fun x => scaleI • act A x) '' ico ∧
      G = Rot (orbit G p) ∧ G = (Rot ico).map (MulAut.conj A).toMonoidHom := by
  -- (a) through (c)
  obtain ⟨P,shape,_⟩ := coordinates G size row hp card
  -- (d) and the standard vertex orbit from (f)
  have := Nat.finite_of_card_ne_zero (show Nat.card (Rot ico) ≠ 0 by omega)
  have rowI := icoRow sizeI spec
  obtain ⟨pole,count,vs⟩ := vertices (Rot ico) sizeI rowI rfl
  obtain ⟨Q,shapeI,sub⟩ := coordinates (Rot ico) sizeI rowI pole count
  -- (e)
  have full := fullIco sizeI spec Q sub
  -- (f)
  let A := P * Q⁻¹
  have eq : orbit G p = act A '' (act Q '' Y) := by
    have e (x : V) : act A (act Q x) = act P x := by
      change A.val *ᵥ Q.val *ᵥ x = _
      rw [mulVec_mulVec,show A.val * Q.val = P.val from
        congrArg Subtype.val (show A * Q = P from inv_mul_cancel_right P Q)]
      rfl
    simp only [Set.image_image,e,shape]
  have equal := solid G (A := A) (X := act Q '' Y) (p := p) (c := 1) one_ne_zero
    (by simpa only [one_smul] using eq) (by rw [← full,sizeI,size])
  rw [← full] at equal
  refine ⟨A,?_,equal⟩
  rw [eq,← shapeI,vs,Set.image_image]
  simp only [act,mulVec_smul]


/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Standard, the explicit list of powers using the order proved above. -/
theorem listZ (n : ℕ) (hn : 0 < n) (g : S) :
    g ∈ Z n ↔ ∃ k : ℕ, k < n ∧ g = r n ^ k := by
  classical
  have he := generatorOrder n hn
  have fin : IsOfFinOrder (r n) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,hn,(orderOf_eq_iff hn).mp he |>.1⟩
  rw [Z,fin.mem_zpowers_iff_mem_range_orderOf,he,Finset.mem_image]
  simp only [Finset.mem_range,eq_comm]

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Standard, the small dihedral case in coordinates. -/
theorem klein : (D 2 : Set S) = {1,d₁,d₂,d₃} := by
  have hr : r 2 = d₁ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [r,diagBlock,R,d₁]
  have hh : h = d₂ := rfl
  have hd : d₁ * d₂ = d₃ := by
    apply Subtype.ext
    change d₁.val * d₂.val = d₃.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d₁,d₂,d₃,Matrix.mul_apply,Fin.sum_univ_succ]
  have z (x : S) : x ∈ Z 2 ↔ x = 1 ∨ x = d₁ := by
    rw [listZ 2 (by decide),hr]
    constructor
    · rintro ⟨k,hk,rfl⟩; interval_cases k <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0,by decide,by simp⟩
      · exact ⟨1,by decide,by simp⟩
  ext x
  change (x ∈ Z 2 ∨ ∃ a ∈ Z 2, x = a*h) ↔ _
  simp only [z,hh,Set.mem_insert_iff,Set.mem_singleton_iff]
  grind


/-- grp.linear.finite-subgroups-of-so3. A maximal-stabiliser orbit is the moved solid, and its rotation
group is G. The quantifier lets the two tetrahedral orbits use different frames. -/
def SolidRow (m : ℕ) (X : Set V) (c : ℝ) (H : Subgroup S) : Prop :=
  ∀ p ∈ poles G, Nat.card (stab G p) = m →
    ∃ A : S, orbit G p = (fun x => c • act A x) '' X ∧
      G = Rot (orbit G p) ∧ G = H.map (MulAut.conj A).toMonoidHom

/-- grp.linear.finite-subgroups-of-so3. The table in part 2, including both the representative and the geometry. -/
def Rows : Prop :=
  (Nat.card G = 1 ∧ G = Z 1) ∨
  (2 ≤ Nat.card G ∧
   ((sortedOrders G = [Nat.card G,Nat.card G] ∧
      ∃ (p : V) (P : S), P.val.col 0 = p ∧ poles G = {p,-p} ∧
        G = stab G p ∧ G = (Z (Nat.card G)).map (MulAut.conj P).toMonoidHom) ∨
    (∃ n ≥ 2, sortedOrders G = [2,2,n] ∧
      ∃ (p : V) (P : S), p ∈ poles G ∧ P.val.col 0 = p ∧ Nat.card (stab G p) = n ∧
        G = (D n).map (MulAut.conj P).toMonoidHom ∧
        (poles G \ {p,-p}).ncard = 2*n ∧ ∀ x ∈ poles G \ {p,-p}, p ⬝ᵥ x = 0) ∨
    (sortedOrders G = [2,3,3] ∧ SolidRow G 3 tetra (√3 : ℝ)⁻¹ (Rot tetra)) ∨
    (sortedOrders G = [2,3,4] ∧ SolidRow G 4 oct 1 (Rot cube)) ∨
    (sortedOrders G = [2,3,5] ∧ SolidRow G 5 ico scaleI (Rot ico))))

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Steps tools through icosahedron, applying the pole table in order. -/
theorem rows (ht : tetraAction) (hc : cubeAction) (hi : icoAction) : Rows G := by
  obtain ⟨_,_,⟨_,ct⟩,⟨_,_,_,cc⟩,⟨_,_,ci⟩,⟨_,_,oi⟩,_⟩ := rotationGroupsOfSolids ht hc hi
  -- tools
  by_cases hN : 2 ≤ Nat.card G
  · refine Or.inr ⟨hN,?_⟩
    rcases (poleCountingEquation G hN).2.2.2 with
      ⟨row,_⟩|⟨n,hn,row,_⟩|⟨row,size,_⟩|⟨row,size,_⟩|⟨row,size,_⟩
    -- cyclic
    · exact Or.inl ⟨row,cyclic G row⟩
    -- dihedral
    · exact Or.inr (Or.inl ⟨n,hn,row,dihedral G n hn hN row⟩)
    -- tetrahedron
    · exact Or.inr (Or.inr (Or.inl ⟨row,fun _ hp h => tetrahedron G size row ct hp h⟩))
    -- octahedron
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨row,?_⟩)))
      intro p hp h
      simpa only [one_smul] using octahedron G size row cc hp h
    -- icosahedron
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨row,fun _ hp h => icosahedron G size row ci oi hp h⟩)))
  · have pos : 0 < Nat.card G := Nat.card_pos
    exact Or.inl ⟨by omega,trivialCase G (by omega)⟩

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. The five rows supply representatives, including at a tie for largest order. -/
theorem representative (cases : Rows G) : ∃ U, Standard U ∧ Moved G U := by
  rcases cases with ⟨_,eq⟩ | ⟨hn,cases⟩
  · refine ⟨Z 1,Or.inl ⟨1,le_rfl,rfl⟩,1,?_⟩
    rw [show (MulAut.conj (1 : S)).toMonoidHom = MonoidHom.id S by ext1 x; simp,Subgroup.map_id,eq]
  rcases cases with ⟨_,p,P,_,_,_,eq⟩ | ⟨n,h,_,p,P,_,_,_,eq,_⟩ |
    ⟨row,shape⟩ | ⟨row,shape⟩ | ⟨row,shape⟩
  · exact ⟨_,Or.inl ⟨Nat.card G,by omega,rfl⟩,P,eq⟩
  · exact ⟨_,Or.inr (Or.inl ⟨n,h,rfl⟩),P,eq⟩
  · obtain ⟨p,hp,c⟩ := pick G (n := 3) (by simp [row])
    obtain ⟨A,_,_,eq⟩ := shape p hp c
    exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),A,eq⟩
  · obtain ⟨p,hp,c⟩ := pick G (n := 4) (by simp [row])
    obtain ⟨A,_,_,eq⟩ := shape p hp c
    exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inl rfl))),A,eq⟩
  · obtain ⟨p,hp,c⟩ := pick G (n := 5) (by simp [row])
    obtain ⟨A,_,_,eq⟩ := shape p hp c
    exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inr rfl))),A,eq⟩

/-- grp.linear.finite-subgroups-of-so3. Abstract list in part 4. -/
def Listed (K : Type*) [Group K] : Prop :=
  IsCyclic K ∨ (∃ n ≥ 2, Nonempty (K ≃* DihedralGroup n)) ∨
    Nonempty (K ≃* alternatingGroup (Fin 4)) ∨ Nonempty (K ≃* Equiv.Perm (Fin 4)) ∨
    Nonempty (K ≃* alternatingGroup (Fin 5))

/-- grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles. Abstract, pass to a standard group and conversely use its realization. -/
theorem abstractGroups (ht : tetraAction) (hc : cubeAction) (hi : icoAction)
    (K : Type*) [Group K] [Finite K] :
    (∃ H : Subgroup S, Nonempty (K ≃* H)) ↔ Listed K := by
  obtain ⟨t,_⟩ := id ht
  obtain ⟨c,_⟩ := id hc
  obtain ⟨i,_⟩ := id hi
  constructor
  · rintro ⟨H,⟨e⟩⟩
    have := Finite.of_surjective e e.surjective
    obtain ⟨U,hu,m⟩ := representative H (rows H ht hc hi)
    obtain ⟨a⟩ := movedIso m
    let f := e.trans a.symm
    rcases hu with ⟨n,_,rfl⟩|⟨n,hn,rfl⟩|rfl|rfl|rfl
    · exact Or.inl (f.isCyclic.mpr inferInstance)
    · obtain ⟨d⟩ := recognize n hn
      exact Or.inr (Or.inl ⟨n,hn,⟨f.trans d.symm⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨f.trans t⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f.trans c⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f.trans i⟩)))
  · unfold Listed
    rintro (cy|⟨n,hn,⟨e⟩⟩|e|e|e)
    · exact ⟨Z (Nat.card K),⟨mulEquivOfCyclicCardEq (sizes _ Nat.card_pos).1.symm⟩⟩
    · obtain ⟨d⟩ := recognize n hn
      exact ⟨D n,⟨e.trans d⟩⟩
    · exact ⟨Rot tetra,⟨(Classical.choice e).trans t.symm⟩⟩
    · exact ⟨Rot cube,⟨(Classical.choice e).trans c.symm⟩⟩
    · exact ⟨Rot ico,⟨(Classical.choice e).trans i.symm⟩⟩


/-- grp.linear.finite-subgroups-of-so3. Standard groups, including the two dualities and the exceptional n = 2 model. -/
def StandardFacts : Prop :=
  (∀ n ≥ 1, IsCyclic (Z n) ∧ Nat.card (Z n) = n ∧ orderOf (r n) = n ∧
    (∀ g : S, g ∈ Z n ↔ ∃ k : ℕ, k < n ∧ g = r n ^ k) ∧
    (2 ≤ n → Nat.card (D n) = 2*n ∧ h * r n * h⁻¹ = (r n)⁻¹ ∧
      Nonempty (DihedralGroup n ≃* D n) ∧ ∀ x ∈ D n, x ∉ Z n → orderOf x = 2)) ∧
  (D 2 : Set S) = {1,d₁,d₂,d₃} ∧ Rot cube = Rot oct ∧ Rot ico = Rot dod ∧
  Nonempty (Rot tetra ≃* alternatingGroup (Fin 4)) ∧
  Nonempty (Rot cube ≃* Equiv.Perm (Fin 4)) ∧ Nonempty (Rot ico ≃* alternatingGroup (Fin 5))

/-- grp.linear.finite-subgroups-of-so3 and grp.linear.finite-subgroups-of-so3.proof-build-the-solid-from-an-orbit-of-poles.
The standard groups and parts 1–4, conditional on exactly the three catalogue
actions used by rotationGroupsOfSolids. The poles and table are imported theorems.
No claim about the concluding comparison with O(3). -/
theorem finiteSubgroupsOfSO3 (ht : tetraAction) (hc : cubeAction) (hi : icoAction) :
    StandardFacts ∧
    (∃! U, Standard U ∧ Moved G U) ∧ Rows G ∧
    Pairs ∧ (∀ U W, Standard U → Standard W → Nonempty (U ≃* W) → U = W) ∧
    (∀ (H : Subgroup S) [Finite H], Nonempty (G ≃* H) ↔ Moved H G) ∧
    ∀ (K : Type*) [Group K] [Finite K], (∃ H : Subgroup S, Nonempty (K ≃* H)) ↔ Listed K := by
  -- standard
  have facts : StandardFacts := by
    obtain ⟨_,_,⟨⟨t,_⟩,_⟩,⟨co,_,⟨c,_⟩,_⟩,⟨idod,⟨i,_⟩,_⟩,_⟩ := rotationGroupsOfSolids ht hc hi
    refine ⟨?_,klein,co,idod,⟨t⟩,⟨c⟩,⟨i⟩⟩
    intro n hn
    obtain ⟨z,card,gen,d⟩ := standard n hn
    exact ⟨z,card,gen,listZ n hn,d⟩
  -- tools, cyclic, dihedral, tetrahedron, octahedron, icosahedron (see rows)
  have cases := rows G ht hc hi
  obtain ⟨U,hu,gu⟩ := representative G cases
  -- distinct
  have unique : ∃! W, Standard W ∧ Moved G W := by
    refine ⟨U,⟨hu,gu⟩,?_⟩
    rintro W ⟨hw,gw⟩
    exact (distinct ht hc hi hw hu gw gu).1 ⟨MulEquiv.refl G⟩
  have rigid (U W : Subgroup S) (a : Standard U) (b : Standard W)
      (e : Nonempty (U ≃* W)) : U = W := by
    have self (H : Subgroup S) : Moved H H := by
      exact ⟨1,by rw [show (MulAut.conj (1 : S)).toMonoidHom = MonoidHom.id S by
        ext1 x; simp,Subgroup.map_id]⟩
    exact (distinct ht hc hi a b (self U) (self W)).1 e
  have iff (H : Subgroup S) [Finite H] : Nonempty (G ≃* H) ↔ Moved H G := by
    obtain ⟨W,hw,gw⟩ := representative H (rows H ht hc hi)
    exact (distinct ht hc hi hu hw gu gw).2
  -- abstract
  exact ⟨facts,unique,cases,pairs ht hc hi,rigid,iff,abstractGroups ht hc hi⟩

end
end Arche.Lessons.Linear.FiniteSubgroupsOfSO3

