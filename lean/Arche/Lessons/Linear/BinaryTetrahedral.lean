import Mathlib
import Arche.Lessons.Linear.SU2CoversSO3
import Arche.Lessons.Linear.RotationGroupsOfSolids

namespace Arche.Lessons.Linear.BinaryTetrahedral

open Matrix SU2CoversSO3 RotationGroupsOfSolids Quaternion
noncomputable section
local notation "H" => Quaternion ℝ
local notation "F" => ZMod 3
local notation "M" => Matrix (Fin 2) (Fin 2) F
local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) F

set_option maxHeartbeats 1500000

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. The three imaginary generators. -/
def axis (n : Fin 3) : Q := ⟨basis n, by
  rw [unit_iff]; fin_cases n <;> norm_num [basis, SU2CoversSO3.vec, normSq_def', Pi.single_apply]⟩
local notation "ii" => axis 0
local notation "jj" => axis 1
local notation "kk" => axis 2

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. The positive half-sign unit. -/
def ω : Q := ⟨⟨1/2,1/2,1/2,1/2⟩, by rw [unit_iff]; norm_num [normSq_def']⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. The two possible half coordinates. -/
def signs : Set ℝ := {1/2, -(1/2)}

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. Independent signs in four coordinates. -/
def half (x : H) := x.re ∈ signs ∧ x.imI ∈ signs ∧ x.imJ ∈ signs ∧ x.imK ∈ signs

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. The real quaternion set, before imposing norm one. -/
def H24 : Set H := signedBasis ∪ {x | half x}

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. The same set in the unit group. -/
def units24 : Set Q := {x | x.val ∈ H24}

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
All sixteen sign choices have norm one. -/
theorem unit24 {x : H} (hx : x ∈ H24) : x ∈ unitary H := by
  rcases hx with hx|hx
  · exact basisFacts.2.2.2.2.2.2.2.2.2 x hx
  have sq (t : ℝ) (ht : t ∈ signs) : t^2 = 1/4 := by
    simp only [signs, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with h|h <;> rw [h] <;> norm_num
  change half x at hx
  rw [unit_iff, normSq_def', sq _ hx.1, sq _ hx.2.1, sq _ hx.2.2.1, sq _ hx.2.2.2]
  norm_num

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Express imported Q5 in unit coordinates. -/
theorem eight : (q8 : Set Q) = {1,-1,ii,-ii,jj,-jj,kk,-kk} := by
  ext x
  change x.val ∈ signedBasis ↔ _
  simp only [signedBasis, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  rfl

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The eight signed basis vectors are distinct. -/
theorem eightCard : (q8 : Set Q).ncard = 8 := by
  rw [eight]
  have aux : ∀ (x : Q) (s : Set Q), s.Finite → x ∉ s → (insert x s).ncard = s.ncard + 1 :=
    fun _ _ f h => Set.ncard_insert_of_notMem h f
  repeat' rw [aux _ _ (by toFinite_tac) (by norm_num [Subtype.ext_iff, axis, basis, SU2CoversSO3.vec,
        Quaternion.ext_iff, Pi.single_apply, show ∀ x : Q, (-x).val = -x.val from fun _ => rfl,
        show (1 : Q).val = (1 : H) from rfl])]
  rw [Set.ncard_singleton]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Omega powers. -/
theorem powers : (ω^2 : Q).val = (⟨-(1/2),1/2,1/2,1/2⟩ : H) ∧ ω^3 = -1 := by
  constructor
  · rw [sq]
    change ω.val * ω.val = _
    ext <;> norm_num [ω]
  · rw [pow_succ,sq]
    apply Subtype.ext
    change ω.val * ω.val * ω.val = (-1 : H)
    ext <;> norm_num [ω]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Left multiplication permutes coordinates with signs. -/
theorem permute {x g : Q} (hx : half x.val) (hg : g ∈ q8) : half (g*x).val := by
  have neg (t : ℝ) : -t ∈ signs ↔ t ∈ signs := by
    simp [signs, neg_eq_iff_eq_neg, or_comm]
  change g ∈ (q8 : Set Q) at hg
  rw [eight] at hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  change half (g.val * x.val)
  unfold half at *
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [show ∀ z : Q, (-z).val = -z.val from fun _ => rfl,
      axis, basis, SU2CoversSO3.vec, neg,
      hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Right translates of Q. -/
def layer (r : ℕ) := (fun g : Q => g * ω^r) '' (q8 : Set Q)

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Q is disjoint from the half signs. -/
theorem separate {x : Q} (h : x ∈ q8) : ¬half x.val := by
  change x.val ∈ signedBasis at h
  simp only [signedBasis, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] <;>
    norm_num [half, signs, basis, SU2CoversSO3.vec, Pi.single_apply]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Step cosets, count the two translates inside the four sign choices. -/
theorem cosets : units24 = (q8 : Set Q) ∪ (layer 1 ∪ layer 2) ∧
    Disjoint (layer 1) (layer 2) ∧ units24.ncard = 24 := by
  let B : Set Q := {x | half x.val}
  let f : Q → ℝ × ℝ × ℝ × ℝ := fun x => (x.val.re,x.val.imI,x.val.imJ,x.val.imK)
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    simpa only [f, Prod.mk.injEq, Quaternion.ext_iff] using he
  have maps : Set.MapsTo f B (signs ×ˢ signs ×ˢ signs ×ˢ signs) := fun _ h => h
  have fs : signs.Finite := by unfold signs; toFinite_tac
  have ft := fs.prod (fs.prod (fs.prod fs))
  have fb := Set.Finite.of_injOn maps inj.injOn ft
  have bound := Set.ncard_le_ncard_of_injOn f maps inj.injOn ft
  have ns : signs.ncard = 2 := Set.ncard_pair (by norm_num)
  rw [Set.ncard_prod,Set.ncard_prod,Set.ncard_prod,ns] at bound
  have hw : half ω.val := by norm_num [half, signs, ω]
  have hw2 : half (ω^2 : Q).val := by rw [powers.1]; norm_num [half, signs]
  have dis : Disjoint (layer 1) (layer 2) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨g,hg,rfl⟩ ⟨k,hk,he⟩
    simp only [sq, pow_one, ← mul_assoc] at he
    have eq := mul_right_cancel he
    have bad : ω ∈ q8 := by
      rw [← inv_mul_eq_iff_eq_mul.mpr eq.symm]
      exact q8.mul_mem (q8.inv_mem hk) hg
    exact separate bad hw
  have sub : layer 1 ∪ layer 2 ⊆ B := by
    rintro x (⟨g,hg,rfl⟩|⟨g,hg,rfl⟩)
    · rw [pow_one]; exact permute hw hg
    · exact permute hw2 hg
  have size (r : ℕ) : (layer r).ncard = 8 :=
    (Set.ncard_image_of_injective _ (mul_left_injective _)).trans eightCard
  have fin (r : ℕ) := Set.finite_of_ncard_pos (show 0 < (layer r).ncard by rw [size]; decide)
  have count := Set.ncard_union_eq dis (fin 1) (fin 2)
  rw [size,size] at count
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [count]; exact bound) fb
  have split : units24 = (q8 : Set Q) ∪ B := rfl
  refine ⟨by rw [split,eq],dis,?_⟩
  have d : Disjoint (q8 : Set Q) B := Set.disjoint_left.mpr fun _ h => separate h
  rw [split,Set.ncard_union_eq d (Set.finite_of_ncard_pos (by rw [eightCard]; decide)) fb,
      eightCard,← eq,count]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The first two products determine the third by ij = k. -/
theorem cycle : ω*ii*ω⁻¹ = jj ∧ ω*jj*ω⁻¹ = kk ∧ ω*kk*ω⁻¹ = ii := by
  have a : ω*ii*ω⁻¹ = jj := by
    rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    change ω.val * (ii).val = (jj).val * ω.val
    ext <;> norm_num [ω,axis,basis,SU2CoversSO3.vec,Pi.single_apply]
  have b : ω*jj*ω⁻¹ = kk := by
    rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    change ω.val * (jj).val = (kk).val * ω.val
    ext <;> norm_num [ω,axis,basis,SU2CoversSO3.vec,Pi.single_apply]
  have ij : ii*jj = kk := Subtype.ext basisFacts.2.2.2.1
  have jk : jj*kk = ii := Subtype.ext basisFacts.2.2.2.2.2.1
  refine ⟨a,b,?_⟩
  calc
    _ = (ω*ii*ω⁻¹)*(ω*jj*ω⁻¹) := by rw [← ij]; group
    _ = ii := by rw [a,b,jk]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Conjugation by omega preserves Q. -/
theorem normalizes : ω ∈ Subgroup.normalizer (q8 : Set Q) := by
  let : Finite (q8 : Set Q) := (Set.finite_of_ncard_pos (by rw [eightCard]; decide)).to_subtype
  apply Subgroup.mem_normalizer_fintype
  rw [eight]
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [cycle.1,cycle.2.1,cycle.2.2]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Normal forms with bounded exponent. -/
theorem form {x : Q} : x ∈ units24 ↔ ∃ g ∈ q8, ∃ r : ℕ, r < 3 ∧ g*ω^r = x := by
  rw [cosets.1]
  constructor
  · rintro (h|⟨g,h,rfl⟩|⟨g,h,rfl⟩)
    · exact ⟨x,h,0,by decide,by simp⟩
    · exact ⟨g,h,1,by decide,rfl⟩
    · exact ⟨g,h,2,by decide,rfl⟩
  · rintro ⟨g,h,r,hr,rfl⟩
    interval_cases r
    · left; simpa using h
    · exact Or.inr (Or.inl ⟨g,h,rfl⟩)
    · exact Or.inr (Or.inr ⟨g,h,rfl⟩)

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The product formula and reduction of the exponent by three. -/
theorem closed {x y : Q} (hx : x ∈ units24) (hy : y ∈ units24) : x*y ∈ units24 := by
  obtain ⟨g,hg,r,hr,rfl⟩ := form.mp hx
  obtain ⟨k,hk,s,hs,rfl⟩ := form.mp hy
  have hc := (Subgroup.mem_normalizer_iff.mp
    ((Subgroup.normalizer (q8 : Set Q)).pow_mem normalizes r) k).mp hk
  have ht := q8.mul_mem hg hc
  rw [show g*ω^r*(k*ω^s) = g*(ω^r*k*(ω^r)⁻¹)*ω^(r+s) by rw [pow_add]; group]
  apply form.mpr
  by_cases h : r+s < 3
  · exact ⟨_,ht,_,h,rfl⟩
  have hm : (-1 : Q) ∈ q8 := by change (-1 : H) ∈ signedBasis; simp [signedBasis]
  refine ⟨_,q8.mul_mem ht hm,r+s-3,by omega,?_⟩
  rw [mul_assoc, ← powers.2, ← pow_add, Nat.add_sub_of_le (by omega : 3 ≤ r+s)]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Step group. On the finite set, left multiplication is onto, so inverses exist. -/
def group24 : Subgroup Q where
  carrier := units24
  one_mem' := Or.inl q8.one_mem
  mul_mem' := closed
  inv_mem' := by
    intro x hx
    have fin := Set.finite_of_ncard_pos (show 0 < units24.ncard by rw [cosets.2.2]; decide)
    have m : Set.MapsTo (x * ·) units24 units24 := fun _ h => closed hx h
    obtain ⟨y,hy,he⟩ := ((fin.injOn_iff_bijOn_of_mapsTo m).mp
      (mul_right_injective x).injOn).surjOn (show (1 : Q) ∈ units24 from Or.inl q8.one_mem)
    exact (inv_eq_of_mul_eq_one_right he).symm ▸ hy

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Normality follows from the normal forms. -/
theorem normal : (q8.subgroupOf group24).Normal := by
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer (show q8 ≤ group24 from
    fun _ h => Or.inl h)).mpr
  intro x hx
  obtain ⟨g,hg,r,_,rfl⟩ := form.mp hx
  exact Subgroup.mul_mem _ (Subgroup.le_normalizer hg) (Subgroup.pow_mem _ normalizes r)

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. The angle description of the coordinate half turns (P3). -/
theorem halfTurns (n : Fin 3) :
    ∃ h : e n ⬝ᵥ e n = 1, pi (axis n) = PolesOfRotationGroup.rho (e n) h Real.pi := by
  have h : e n ⬝ᵥ e n = 1 := by simp [e]
  have eq : axis n = polar (e n) h (Real.pi/2) := by
    apply Subtype.ext
    simp [axis,polar,basis,e]
  refine ⟨h,?_⟩
  rw [eq,pi_polar,mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The three columns of the vertex rotation come from the conjugation cycle. -/
theorem vertex : pi ω = cyc ∧ orderOf (pi ω) = 3 ∧
    (pi ω).val *ᵥ ![1,1,1] = ![1,1,1] := by
  have eq : pi ω = cyc := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro n
    apply Function.LeftInverse.injective part_vec
    rw [pi_apply]
    change (ω * axis n * ω⁻¹).val = _
    fin_cases n
    · change (ω * ii * ω⁻¹).val = _
      rw [cycle.1]
      ext <;> norm_num [axis,basis,SU2CoversSO3.vec,cyc,Pi.single_apply]
    · change (ω * jj * ω⁻¹).val = _
      rw [cycle.2.1]
      ext <;> norm_num [axis,basis,SU2CoversSO3.vec,cyc,Pi.single_apply]
    · change (ω * kk * ω⁻¹).val = _
      rw [cycle.2.2]
      ext <;> norm_num [axis,basis,SU2CoversSO3.vec,cyc,Pi.single_apply]
  rw [eq]
  refine ⟨rfl,cycOrder,?_⟩
  norm_num [funext_iff,Fin.forall_fin_succ,cyc,mulVec,dotProduct,Fin.sum_univ_three]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The four generator matrices under conjugation. -/
theorem actions : pi ii = d₁ ∧ pi jj = d₂ ∧ pi kk = d₃ ∧ pi ω = cyc := by
  have inj := Function.LeftInverse.injective part_vec
  refine ⟨?_,?_,?_,vertex.1⟩
  all_goals
    apply Subtype.ext
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    apply inj
    rw [pi_apply]
    ext <;> norm_num [axis,basis,SU2CoversSO3.vec,d₁,d₂,d₃,mulVec,dotProduct,
      Fin.sum_univ_three,Pi.single_apply]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Two sign changes or a cyclic permutation preserve the vertices. -/
theorem preserve : d₁ ∈ Rot tetra ∧ d₂ ∈ Rot tetra ∧ d₃ ∈ Rot tetra ∧ cyc ∈ Rot tetra := by
  have ft : tetra.Finite := by unfold tetra; toFinite_tac
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply RotationGroupsOfSolids.onto ft
    rintro x (rfl|rfl|rfl|rfl)
    all_goals norm_num [tetra,funext_iff,Fin.forall_fin_succ,d₁,d₂,d₃,cyc,mulVec,
      dotProduct,Fin.sum_univ_three]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The generator inclusion needs no tetrahedral order assumption. -/
theorem into : group24 ≤ (Rot tetra).comap pi := by
  have h8 : q8 ≤ (Rot tetra).comap pi := by
    intro x h
    change x ∈ (q8 : Set Q) at h
    rw [eight] at h
    have hm : pi (-1) = 1 := (kernel _).mpr (Or.inr rfl)
    have neg (y : Q) : pi (-y) = pi y := by
      rw [← neg_one_mul y, map_mul, hm, one_mul]
    change pi x ∈ Rot tetra
    obtain ⟨a,b,c,_⟩ := preserve
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [neg,map_one,actions.1,actions.2.1,actions.2.2.1] <;> first
      | assumption
      | exact (Rot tetra).one_mem
  intro x hx
  obtain ⟨g,hg,r,_,rfl⟩ := form.mp hx
  change pi (g*ω^r) ∈ Rot tetra
  rw [map_mul,map_pow,actions.2.2.2]
  exact (Rot tetra).mul_mem (h8 hg) ((Rot tetra).pow_mem preserve.2.2.2 r)

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Step solid, conditional on tetraAction as in catalogue.
The two lifts of each rotation exhaust the preimage. -/
theorem solid (ht : tetraAction) : group24 = (Rot tetra).comap pi := by
  obtain ⟨ft,_⟩ := ht
  have size : Nat.card (Rot tetra) = 12 := by
    rw [Nat.card_congr ft.toEquiv,nat_card_alternatingGroup,Nat.card_fin]; rfl
  let T := (Rot tetra).comap pi
  let lift (g : Rot tetra) := (SU2CoversSO3.onto g.val).choose
  have spec (g : Rot tetra) : pi (lift g) = g.val := (SU2CoversSO3.onto g.val).choose_spec
  let f : Rot tetra × Bool → Q := fun p => if p.2 then lift p.1 else -lift p.1
  have sub : (T : Set Q) ⊆ Set.range f := by
    intro x hx
    let g : Rot tetra := ⟨pi x,hx⟩
    rcases (fibers x (lift g)).mp (spec g).symm with h|h
    · exact ⟨(g,true),h.symm⟩
    · exact ⟨(g,false),h.symm⟩
  let : Finite (Rot tetra) := Finite.of_injective ft ft.injective
  have bound := Set.ncard_le_ncard sub (Set.finite_range f)
  apply SetLike.ext'
  apply Set.eq_of_subset_of_ncard_le into _ ((Set.finite_range f).subset sub)
  change (T : Set Q).ncard ≤ units24.ncard
  rw [cosets.2.2]
  rw [← Set.image_univ] at bound
  refine bound.trans ((Set.ncard_image_le (Set.finite_univ)).trans ?_)
  rw [Set.ncard_univ]
  rw [Nat.card_prod,size,Nat.card_eq_fintype_card (α := Bool)]
  decide

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Dyadic coordinates, represented inside the reals. -/
def D : Subring ℝ where
  carrier := {x | ∃ (m : ℤ) (n : ℕ), x * 2^n = (m : ℝ)}
  zero_mem' := ⟨0,0,by norm_num⟩
  one_mem' := ⟨1,0,by norm_num⟩
  neg_mem' := by
    rintro x ⟨m,n,h⟩
    exact ⟨-m,n,by rw [neg_mul,h,Int.cast_neg]⟩
  add_mem' := by
    rintro x y ⟨m,n,h⟩ ⟨k,l,g⟩
    refine ⟨m*2^l+k*2^n,n+l,?_⟩
    push_cast
    rw [← h,← g,pow_add]; ring
  mul_mem' := by
    rintro x y ⟨m,n,h⟩ ⟨k,l,g⟩
    refine ⟨m*k,n+l,?_⟩
    rw [Int.cast_mul,← h,← g,pow_add]; ring

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The reduction formula is independent of the chosen numerator and exponent. -/
theorem uniqueRed (x : ℝ) (hx : x ∈ D) :
    ∃ y : F, ∀ (m : ℤ) (n : ℕ), x * 2^n = (m : ℝ) → y * 2^n = (m : F) := by
  obtain ⟨k,l,h⟩ := hx
  refine ⟨(k : F)/2^l,?_⟩
  intro m n hm
  have eq : k*2^n = m*2^l := by
    have r : (k : ℝ)*2^n = (m : ℝ)*2^l := by rw [← h,← hm]; ring
    exact_mod_cast r
  have e := congrArg (Int.cast : ℤ → F) eq
  push_cast at e
  rw [div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ (by decide : (2 : F) ≠ 0))]
  exact e

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Reduction on D, extended by zero off D only for coordinate notation. -/
def red (x : ℝ) : F := by
  classical
  exact if h : x ∈ D then (uniqueRed x h).choose else 0

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Clearing a power of two uniquely determines the residue. -/
theorem redSpec {x : ℝ} (m : ℤ) (n : ℕ) (h : x * 2^n = (m : ℝ)) :
    red x * 2^n = (m : F) := by
  have hx : x ∈ D := ⟨m,n,h⟩
  unfold red
  rw [dite_eq_left hx]
  exact (uniqueRed x hx).choose_spec m n h

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Step reduce (a), the ring homomorphism on the concrete subring. -/
def reduction : D →+* F where
  toFun x := red x.val
  map_zero' := by simpa using redSpec (x := 0) 0 0 (by norm_num)
  map_one' := by simpa using redSpec (x := 1) 1 0 (by norm_num)
  map_add' := by
    rintro ⟨x,m,n,h⟩ ⟨y,k,l,g⟩
    change red (x+y) = red x + red y
    have e := redSpec (x := x+y) (m*2^l+k*2^n) (n+l) (by
      push_cast; rw [← h,← g,pow_add]; ring)
    push_cast at e
    apply mul_right_cancel₀ (pow_ne_zero (n+l) (by decide : (2 : F) ≠ 0))
    rw [e,← redSpec m n h,← redSpec k l g,pow_add]; ring
  map_mul' := by
    rintro ⟨x,m,n,h⟩ ⟨y,k,l,g⟩
    change red (x*y) = red x * red y
    have e := redSpec (x := x*y) (m*k) (n+l) (by
      rw [Int.cast_mul,← h,← g,pow_add]; ring)
    apply mul_right_cancel₀ (pow_ne_zero (n+l) (by decide : (2 : F) ≠ 0))
    rw [e,Int.cast_mul,← redSpec m n h,← redSpec k l g,pow_add]; ring

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. R is a subring by the coordinate formulas (reduce b). -/
def R : Subring H where
  carrier := {x | x.re ∈ D ∧ x.imI ∈ D ∧ x.imJ ∈ D ∧ x.imK ∈ D}
  zero_mem' := ⟨D.zero_mem,D.zero_mem,D.zero_mem,D.zero_mem⟩
  one_mem' := ⟨D.one_mem,D.zero_mem,D.zero_mem,D.zero_mem⟩
  neg_mem' := by
    rintro x ⟨h,i,j,k⟩
    exact ⟨D.neg_mem h,D.neg_mem i,D.neg_mem j,D.neg_mem k⟩
  add_mem' := by
    rintro x y ⟨h,i,j,k⟩ ⟨u,v,w,z⟩
    exact ⟨D.add_mem h u,D.add_mem i v,D.add_mem j w,D.add_mem k z⟩
  mul_mem' := by
    rintro x y ⟨h,i,j,k⟩ ⟨u,v,w,z⟩
    simp only [Set.mem_ofPred_eq,re_mul,imI_mul,imJ_mul,imK_mul]
    repeat' first | apply And.intro | assumption | apply D.sub_mem | apply D.add_mem | apply D.mul_mem

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. Matrix a. -/
def A : M := !![0,1;-1,0]
/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. Matrix b. -/
def B : M := !![1,1;1,-1]
/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. Matrix c. -/
def C : M := !![1,-1;-1,-1]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The four rules of reduce (c). Basis.lift_mul expands bilinearly
and uses the five remaining products derived by associativity in QuaternionBasis. -/
def table : QuaternionAlgebra.Basis M (-1 : F) 0 (-1) where
  i := A
  j := B
  k := C
  i_mul_i := by decide
  j_mul_j := by decide
  i_mul_j := by decide
  j_mul_i := by decide

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Coordinate reduction before substituting the basis matrices. -/
def coords (x : H) : Quaternion F := ⟨red x.re,red x.imI,red x.imJ,red x.imK⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. Phi on R, written on ambient coordinates. -/
def Φ (x : H) : M := table.lift (coords x)

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The explicit linear combination. -/
theorem expansion (x : H) : Φ x =
    red x.re • (1 : M) + red x.imI • A + red x.imJ • B + red x.imK • C := by
  rw [Φ,QuaternionAlgebra.Basis.lift,Algebra.algebraMap_eq_smul_one]; rfl

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Additivity on dyadics. -/
theorem radd {x y : ℝ} (h : x ∈ D) (k : y ∈ D) : red (x+y) = red x + red y :=
  map_add reduction ⟨x,h⟩ ⟨y,k⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Subtraction on dyadics. -/
theorem rsub {x y : ℝ} (h : x ∈ D) (k : y ∈ D) : red (x-y) = red x - red y :=
  map_sub reduction ⟨x,h⟩ ⟨y,k⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Multiplication on dyadics. -/
theorem rmul {x y : ℝ} (h : x ∈ D) (k : y ∈ D) : red (x*y) = red x * red y :=
  map_mul reduction ⟨x,h⟩ ⟨y,k⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Reduce (d), the signed structure constants survive coordinate reduction. -/
theorem bilinear {x y : H} (hx : x ∈ R) (hy : y ∈ R) :
    Φ (x+y) = Φ x + Φ y ∧ Φ (x*y) = Φ x * Φ y := by
  obtain ⟨h,i,j,k⟩ := hx
  obtain ⟨u,v,w,z⟩ := hy
  unfold Φ
  rw [← table.lift_add,← table.lift_mul]
  constructor <;> apply congrArg table.lift <;> apply Quaternion.ext
  all_goals
    simp (disch := repeat' first | assumption | apply D.sub_mem | apply D.add_mem | apply D.mul_mem)
      [coords,radd,rsub,rmul]
  all_goals ring

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Reduce (e), the four entries used again in the kernel calculation. -/
theorem entries (x : H) : Φ x =
    !![red x.re + red x.imJ + red x.imK, red x.imI + red x.imJ - red x.imK;
       -red x.imI + red x.imJ - red x.imK, red x.re - red x.imJ - red x.imK] := by
  rw [expansion]
  ext i j; fin_cases i <;> fin_cases j <;> simp [A,B,C,sub_eq_add_neg]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Step reduce. The coefficient -2 is 1 in the residue field. -/
theorem reduce : (∀ x ∈ R, ∀ y ∈ R, Φ (x+y) = Φ x + Φ y ∧ Φ (x*y) = Φ x * Φ y) ∧
    ∀ x ∈ R, (Φ x).det = red (normSq x) := by
  refine ⟨fun _ h _ k => bilinear h k,?_⟩
  rintro x ⟨h,i,j,k⟩
  rw [entries,det_fin_two,normSq_def']
  simp (disch := repeat' first | assumption | apply D.add_mem | apply D.mul_mem)
    [sq,radd,rmul]
  generalize red x.re = u
  generalize red x.imI = v
  generalize red x.imJ = w
  generalize red x.imK = z
  have two : (-2 : F) = 1 := by decide
  linear_combination (w^2+z^2) * two

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The allowed coordinates. -/
def small (x : ℝ) := x = 0 ∨ x = 1 ∨ x = -1 ∨ x = 1/2 ∨ x = -(1/2)

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Residues of the five allowed coordinates. -/
theorem residues : red 0 = 0 ∧ red 1 = 1 ∧ red (-1) = -1 ∧
    red (1/2) = -1 ∧ red (-(1/2)) = 1 := by
  have h : red (1/2) = -1 := by
    apply mul_right_cancel₀ (pow_ne_zero 1 (by decide : (2 : F) ≠ 0))
    rw [redSpec 1 1 (by norm_num)]; decide
  have neg (x : ℝ) (hx : x ∈ D) : red (-x) = -red x := map_neg reduction ⟨x,hx⟩
  have o : red 1 = 1 := map_one reduction
  exact ⟨map_zero reduction,o,by rw [neg 1 D.one_mem,o],h,by
    rw [neg _ (show (1/2 : ℝ) ∈ D from ⟨1,1,by norm_num⟩),h,neg_neg]⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. Phi with its exact domain. -/
def phiRing : R →+* M where
  toFun x := Φ x.val
  map_zero' := by change Φ 0 = 0; rw [expansion]; simp [residues.1]
  map_one' := by change Φ 1 = 1; rw [expansion]; simp [residues.1,residues.2.1]
  map_add' x y := (bilinear x.property y.property).1
  map_mul' x y := (bilinear x.property y.property).2

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Each coordinate is dyadic and only zero reduces to zero. -/
theorem faithful {x : ℝ} (h : small x) : x ∈ D ∧ (red x = 0 → x = 0) := by
  have f : (1/2 : ℝ) ∈ D := ⟨1,1,by norm_num⟩
  obtain ⟨a,b,c,d,e⟩ := residues
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    simp only [a,b,c,d,e,f,D.one_mem,D.zero_mem,D.neg_mem f,D.neg_mem D.one_mem] <;> simp

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The coordinate bound on H24. -/
theorem bounds {x : H} (h : x ∈ H24) :
    small x.re ∧ small x.imI ∧ small x.imJ ∧ small x.imK := by
  rcases h with h|h
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [small,basis,SU2CoversSO3.vec,Pi.single_apply]
  · have aux (t : ℝ) (ht : t ∈ signs) : small t := Or.inr (Or.inr (Or.inr ht))
    change half x at h
    exact ⟨aux _ h.1,aux _ h.2.1,aux _ h.2.2.1,aux _ h.2.2.2⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. Inclusion in the domain. -/
theorem domain : H24 ⊆ R := by
  intro x h
  obtain ⟨a,b,c,d⟩ := bounds h
  exact ⟨(faithful a).1,(faithful b).1,(faithful c).1,(faithful d).1⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The matrix homomorphism restricted to the 24 units. -/
def phiHom : group24 →* SL where
  toFun x := ⟨Φ x.val.val,by rw [reduce.2 _ (domain x.property),norm_one,residues.2.1]⟩
  map_one' := Subtype.ext (map_one phiRing)
  map_mul' x y := Subtype.ext (bilinear (domain x.property) (domain y.property)).2

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Solve the diagonal and off-diagonal equations, cancelling two. -/
theorem solve {x : H} (he : Φ x = 1) :
    red x.re = 1 ∧ red x.imI = 0 ∧ red x.imJ = 0 ∧ red x.imK = 0 := by
  rw [entries] at he
  have a := congrArg (fun m : M => m 0 0) he
  have b := congrArg (fun m : M => m 1 1) he
  have c := congrArg (fun m : M => m 0 1) he
  have d := congrArg (fun m : M => m 1 0) he
  simp at a b c d
  have cancel (t : F) (e : 2*t = 0) : t = 0 := (mul_eq_zero.mp e).resolve_left (by decide)
  have s : red x.imJ + red x.imK = 0 := by apply cancel; linear_combination a - b
  have r : red x.re = 1 := by linear_combination a - s
  have i : red x.imI = 0 := by apply cancel; linear_combination c - d
  have t : red x.imJ = red x.imK := by linear_combination c - i
  have j : red x.imJ = 0 := by apply cancel; linear_combination s + t
  exact ⟨r,i,j,t.symm.trans j⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Trivial kernel on H24 via the five possible coordinates. -/
theorem trivialKernel : Function.Injective phiHom := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have eq : Φ x.val.val = 1 := congrArg Subtype.val hx
  obtain ⟨r,i,j,k⟩ := solve eq
  have h : x.val.val ∈ H24 := x.property
  obtain ⟨_,u,v,w⟩ := bounds h
  have a := (faithful u).2 i
  have b := (faithful v).2 j
  have c := (faithful w).2 k
  have n := norm_one x.val
  rw [normSq_def',a,b,c] at n
  have scalar : x.val.val.re = 1 ∨ x.val.val.re = -1 := by
    apply sq_eq_one_iff.mp
    simpa using n
  rcases scalar with h1|h1
  · apply Subtype.ext
    apply Subtype.ext
    exact Quaternion.ext_iff.mpr ⟨h1,a,b,c⟩
  · rw [h1,residues.2.2.1] at r
    exact absurd r (by decide)

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Step injective. The quoted SL order via Matrix.card_SL_field. -/
def iso : group24 ≃* SL := by
  have sz : Nat.card group24 = 24 := (Nat.card_coe_set_eq units24).trans cosets.2.2
  have order : Nat.card SL = 24 := by
    rw [Matrix.card_SL_field,ZMod.card,Fin.prod_univ_two]; decide
  let : Finite group24 :=
    (Set.finite_of_ncard_pos (show 0 < units24.ncard by rw [cosets.2.2]; decide)).to_subtype
  let : Fintype group24 := Fintype.ofFinite _
  apply MulEquiv.ofBijective phiHom
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨trivialKernel,by rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,sz,order]⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. The generator and signed basis images. -/
theorem images : Φ (-1) = -1 ∧ Φ (basis 0) = A ∧ Φ (basis 1) = B ∧ Φ (basis 2) = C ∧
    Φ ω.val = !![0,-1;1,1] ∧ Φ '' signedBasis = {1,-1,A,-A,B,-B,C,-C} := by
  obtain ⟨z,o,m,h,_⟩ := residues
  have w : Φ ω.val = !![0,-1;1,1] := by
    rw [expansion]
    change red (1/2) • (1 : M) + red (1/2) • A + red (1/2) • B + red (1/2) • C = _
    rw [h]; decide
  refine ⟨?_,?_,?_,?_,w,?_⟩ <;>
    simp [signedBasis,expansion,basis,SU2CoversSO3.vec,z,o,m]

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. Part 4, the isomorphism really is the restriction of Phi. -/
theorem restrict (x : group24) : (iso x).val = Φ x.val.val := rfl

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The restricted covering. -/
def cover : group24 →* Rot tetra where
  toFun x := ⟨pi x.val,into x.property⟩
  map_one' := Subtype.ext (map_one pi)
  map_mul' x y := Subtype.ext (map_mul pi x.val y.val)

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The kernel consists of the two scalar lifts. -/
theorem signKernel (x : group24) : x ∈ cover.ker ↔ x.val = 1 ∨ x.val = -1 := by
  rw [MonoidHom.mem_ker,← kernel]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. The image of the sign subgroup in SL. -/
def scalars : Subgroup SL := cover.ker.map iso.toMonoidHom

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. Normality transported by the isomorphism. -/
instance scalarNormal : scalars.Normal :=
  Subgroup.Normal.map (inferInstance : cover.ker.Normal) _ iso.surjective

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The sign subgroup maps exactly onto the two scalar matrices. -/
theorem scalarSet (y : SL) : y ∈ scalars ↔ y = 1 ∨ y = -1 := by
  have neg (x : group24) (h : x.val = -1) : iso x = -1 := by
    apply Subtype.ext
    rw [restrict,h]
    exact images.1
  constructor
  · rintro ⟨x,h,rfl⟩
    change iso x = 1 ∨ iso x = -1
    rcases (signKernel x).mp h with h|h
    · left; rw [show x = 1 from Subtype.ext h,map_one]
    · exact Or.inr (neg x h)
  · rintro (rfl|rfl)
    · exact scalars.one_mem
    · let n : group24 := ⟨-1,Or.inl (show (-1 : H) ∈ signedBasis by simp [signedBasis])⟩
      exact ⟨n,(signKernel n).mpr (Or.inr rfl),neg n rfl⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
The quotient isomorphism induced by Phi. -/
def induced : group24 ⧸ cover.ker ≃* SL ⧸ scalars :=
  QuotientGroup.congr _ _ iso rfl

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Step quotient. Conditional on tetraAction for the full preimage
and the final identification. QuotientGroup.quotientKerEquivOfSurjective is the first
isomorphism theorem for the restricted cover. -/
theorem quotientStep (ht : tetraAction) :
    Nonempty (SL ⧸ scalars ≃* group24 ⧸ cover.ker) ∧
    Nonempty (group24 ⧸ cover.ker ≃* Rot tetra) ∧
    Nonempty (Rot tetra ≃* alternatingGroup (Fin 4)) := by
  have surj : Function.Surjective cover := by
    intro g
    obtain ⟨x,h⟩ := SU2CoversSO3.onto g.val
    have mem : x ∈ group24 := by
      rw [solid ht,Subgroup.mem_comap,h]
      exact g.property
    exact ⟨⟨x,mem⟩,Subtype.ext h⟩
  obtain ⟨f,_⟩ := ht
  exact ⟨⟨induced.symm⟩,⟨QuotientGroup.quotientKerEquivOfSurjective cover surj⟩,⟨f⟩⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. The real set is precisely the underlying set of group24. -/
theorem realSet : (fun q : Q => q.val) '' (group24 : Set Q) = H24 := by
  ext x
  exact ⟨by rintro ⟨q,h,rfl⟩; exact h,fun h => ⟨⟨x,unit24 h⟩,h,rfl⟩⟩

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3. Part 1, without any solid action assumption. -/
theorem groupStep : H24.ncard = 24 ∧ Nat.card group24 = 24 ∧ q8 ≤ group24 ∧
    (q8.subgroupOf group24).Normal ∧ ω^3 = -1 ∧
    ω*ii*ω⁻¹ = jj ∧ ω*jj*ω⁻¹ = kk ∧ ω*kk*ω⁻¹ = ii := by
  have n : Nat.card group24 = 24 := (Nat.card_coe_set_eq units24).trans cosets.2.2
  refine ⟨?_,n,fun _ h => Or.inl h,normal,powers.2,cycle⟩
  rw [← realSet,Set.ncard_image_of_injective _ Subtype.val_injective,← Nat.card_coe_set_eq]
  exact n

/-- grp.linear.binary-tetrahedral-group-is-sl2-f3 and
grp.linear.binary-tetrahedral-group-is-sl2-f3.proof-reduce-the-coordinates-modulo-three.
Parts 1, 3 and 4 are unconditional. Only parts 2 and 5 use the quoted
tetraAction hypothesis. The quotient subgroups are identified by their elements. -/
theorem binaryTetrahedral (ht : tetraAction) :
    (units24 = (q8 : Set Q) ∪ (layer 1 ∪ layer 2) ∧ Disjoint (layer 1) (layer 2) ∧
      units24.ncard = 24) ∧
    ((fun q : Q => q.val) '' (group24 : Set Q) = H24 ∧ H24.ncard = 24 ∧
      Nat.card group24 = 24 ∧ q8 ≤ group24 ∧ (q8.subgroupOf group24).Normal ∧
      ω^3 = -1 ∧ ω*ii*ω⁻¹ = jj ∧ ω*jj*ω⁻¹ = kk ∧ ω*kk*ω⁻¹ = ii) ∧
    (group24 = (Rot tetra).comap pi ∧
      (∀ n : Fin 3, ∃ h : e n ⬝ᵥ e n = 1, pi (axis n) = PolesOfRotationGroup.rho (e n) h Real.pi) ∧
      pi ii = d₁ ∧ pi jj = d₂ ∧ pi kk = d₃ ∧
      pi ω = cyc ∧ orderOf (pi ω) = 3 ∧ (pi ω).val *ᵥ ![1,1,1] = ![1,1,1]) ∧
    (H24 ⊆ R ∧ (∀ x ∈ R, ∀ y ∈ R, Φ (x+y) = Φ x + Φ y ∧ Φ (x*y) = Φ x * Φ y) ∧
      ∀ x ∈ R, (Φ x).det = red (normSq x)) ∧
    ((∃ f : group24 ≃* SL, ∀ x : group24, (f x).val = Φ x.val.val) ∧
      Φ (-1) = -1 ∧ Φ (basis 0) = A ∧ Φ (basis 1) = B ∧ Φ (basis 2) = C ∧
      Φ ω.val = !![0,-1;1,1] ∧ Φ '' signedBasis = {1,-1,A,-A,B,-B,C,-C}) ∧
    ((∀ x : group24, x ∈ cover.ker ↔ x.val = 1 ∨ x.val = -1) ∧
      (∀ y : SL, y ∈ scalars ↔ y = 1 ∨ y = -1) ∧
      Nonempty (SL ⧸ scalars ≃* group24 ⧸ cover.ker) ∧
      Nonempty (group24 ⧸ cover.ker ≃* Rot tetra) ∧
      Nonempty (Rot tetra ≃* alternatingGroup (Fin 4))) := by
  -- cosets
  have decomposition := cosets
  -- group
  have subgroup := groupStep
  -- solid
  have preimage := solid ht
  -- reduce (core)
  have laws := reduce
  -- injective
  have identification : ∃ f : group24 ≃* SL, ∀ x : group24, (f x).val = Φ x.val.val :=
    ⟨iso,restrict⟩
  -- quotient
  have quotients := quotientStep ht
  exact ⟨decomposition,⟨realSet,subgroup⟩,
    ⟨preimage,halfTurns,actions.1,actions.2.1,actions.2.2.1,vertex⟩,
    ⟨domain,laws⟩,⟨identification,images⟩,⟨signKernel,scalarSet,quotients⟩⟩


end
end Arche.Lessons.Linear.BinaryTetrahedral
