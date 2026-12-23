import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Arche.Lessons.Galois.Correspondence
import Arche.Lessons.InverseGalois.Discriminant
/-! The proof of fld.inverse-galois.resolvent: three ways to pair four roots. -/
namespace Arche.Lessons.InverseGalois.Resolvent
noncomputable section
open Polynomial Module Shared Equiv Equiv.Perm MulAction

section Pairings

/-- The three pairings of four numbers. -/
def pairing : Fin 3 → Finset (Finset (Fin 4)) :=
  ![{{0,1},{2,3}},{{0,2},{1,3}},{{0,3},{1,2}}]

/-- The number of the pairing to which a permutation moves a pairing. -/
def place (π : Perm (Fin 4)) (i : Fin 3) : Fin 3 :=
  if (pairing i).image (·.image π) = pairing 0 then 0
  else if (pairing i).image (·.image π) = pairing 1 then 1 else 2

set_option maxRecDepth 100000 in
lemma place_spec : ∀ (π : Perm (Fin 4)) (i : Fin 3),
    pairing (place π i) = (pairing i).image (·.image π) := by decide +kernel

lemma pairing_injective : Function.Injective pairing := by decide +kernel

lemma place_mul (π ρ : Perm (Fin 4)) (i : Fin 3) : place (π*ρ) i = place π (place ρ i) := by
  apply pairing_injective
  rw [place_spec,place_spec,place_spec,Finset.image_image]
  refine Finset.image_congr fun s _ => ?_
  change s.image _ = (s.image ρ).image π
  rw [Finset.image_image]; rfl

lemma place_one (i : Fin 3) : place 1 i = i := by revert i; decide +kernel

/-- The homomorphism from the permutations of four numbers to those of the three pairings. -/
def toThree : Perm (Fin 4) →* Perm (Fin 3) where
  toFun π := ⟨place π,place π⁻¹,
    fun i => by rw [← place_mul,inv_mul_cancel,place_one],
    fun i => by rw [← place_mul,mul_inv_cancel,place_one]⟩
  map_one' := Equiv.ext place_one
  map_mul' π ρ := Equiv.ext (place_mul π ρ)

/-- The identity and the three products of two disjoint transpositions. -/
def V : Subgroup (Perm (Fin 4)) where
  carrier := {π | π = 1 ∨ π = swap 0 1 * swap 2 3 ∨ π = swap 0 2 * swap 1 3 ∨
    π = swap 0 3 * swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl|rfl|rfl|rfl) (rfl|rfl|rfl|rfl) <;> decide +kernel
  inv_mem' := by rintro _ (rfl|rfl|rfl|rfl) <;> decide +kernel

lemma mem_V {π : Perm (Fin 4)} : π ∈ V ↔ π = 1 ∨ π = swap 0 1 * swap 2 3 ∨
    π = swap 0 2 * swap 1 3 ∨ π = swap 0 3 * swap 1 2 := Iff.rfl

instance : DecidablePred (· ∈ V) := fun _ => decidable_of_iff _ mem_V.symm

lemma card_V : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma V_trans : ∀ i j : Fin 4, ∃ π ∈ V, π i = j := by decide +kernel

lemma V_even : V ≤ alternatingGroup (Fin 4) := by
  rintro _ (rfl|rfl|rfl|rfl) <;> rw [mem_alternatingGroup] <;> decide +kernel

/-- Three transpositions exchange two pairings each. -/
lemma toThree_onto : Function.Surjective toThree := by
  rw [← MonoidHom.range_eq_top,eq_top_iff,← closure_isSwap,Subgroup.closure_le]
  have h01 : toThree (swap 1 2) = swap 0 1 := by decide +kernel
  have h02 : toThree (swap 0 2) = swap 0 2 := by decide +kernel
  have h12 : toThree (swap 0 1) = swap 1 2 := by decide +kernel
  rintro _ ⟨x,y,ne,rfl⟩
  fin_cases x <;> fin_cases y <;> first
    | exact absurd rfl ne
    | exact ⟨_,h01⟩
    | exact ⟨_,h02⟩
    | exact ⟨_,h12⟩
    | exact ⟨_,h01.trans (swap_comm _ _)⟩
    | exact ⟨_,h02.trans (swap_comm _ _)⟩
    | exact ⟨_,h12.trans (swap_comm _ _)⟩

lemma card_four : Nat.card (Perm (Fin 4)) = 24 := by
  simp [Nat.card_eq_fintype_card,Fintype.card_perm,Nat.factorial]
lemma card_three : Nat.card (Perm (Fin 3)) = 6 := by
  simp [Nat.card_eq_fintype_card,Fintype.card_perm,Nat.factorial]

/-- The kernel has 24 : 6 = 4 elements, so it is `V`. -/
lemma ker_eq : toThree.ker = V := by
  have le : V ≤ toThree.ker := by
    rintro _ (rfl|rfl|rfl|rfl) <;> rw [MonoidHom.mem_ker] <;> decide +kernel
  have c := toThree.ker.index_mul_card
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr toThree_onto,Subgroup.card_top,card_three,
    card_four] at c
  exact (Subgroup.eq_of_le_of_card_ge le (by rw [card_V]; omega)).symm
end Pairings

section Groups
variable (G : Subgroup (Perm (Fin 4)))

lemma four_dvd (tr : ∀ i j, ∃ π ∈ G, π i = j) :
    Nat.card G = 4 * Nat.card (stabilizer G (0 : Fin 4)) := by
  have : IsPretransitive G (Fin 4) := ⟨fun x y => by
    obtain ⟨g,hg,e⟩ := tr x y; exact ⟨⟨g,hg⟩,e⟩⟩
  rw [← (stabilizer G (0 : Fin 4)).index_mul_card,index_stabilizer_of_transitive]
  simp

/-- A subgroup with 12 elements contains all squares, so all cycles of length 3. -/
lemma alternating_of_card (h : Nat.card G = 12) : G = alternatingGroup (Fin 4) := by
  have idx : G.index = 2 := by
    have := G.index_mul_card
    rw [h,card_four] at this; omega
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · rw [← closure_three_cycles_eq_alternating,Subgroup.closure_le]
    intro c hc
    have e : c = (c^2)^2 := by
      have : c^3 = 1 := by rw [← hc.orderOf]; exact pow_orderOf_eq_one c
      rw [← pow_mul,show 2*2 = 3+1 from rfl,pow_succ,this,one_mul]
    rw [e]
    exact Subgroup.sq_mem_of_index_two idx _
  · rw [h,nat_card_alternatingGroup]; norm_num [Nat.factorial]

/-- The symmetries of a square as permutations of its corners. -/
def square : DihedralGroup 4 →* Perm (Fin 4) where
  toFun
    | .r i => Equiv.addLeft (i : ZMod 4)
    | .sr i => (Equiv.addLeft (i : ZMod 4)).trans (Equiv.neg (ZMod 4))
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

lemma square_injective : Function.Injective square := by decide +kernel

/-- A subgroup with 8 elements is a Sylow subgroup, so it is conjugate to the group of the square. -/
lemma dihedral_of_card (h : Nat.card G = 8) : Nonempty (G ≃* DihedralGroup 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have fac : 2 ^ (Nat.card (Perm (Fin 4))).factorization 2 = 8 := by
    rw [card_four,show 24 = 2^3*3 from rfl,Nat.factorization_mul (by decide) (by decide),
      Nat.Prime.factorization_pow Nat.prime_two]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide)]
  have card : Nat.card square.range = 8 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective square_injective).toEquiv,DihedralGroup.nat_card]
  let P : Sylow 2 (Perm (Fin 4)) := Sylow.ofCard G (h.trans fac.symm)
  let Q : Sylow 2 (Perm (Fin 4)) := Sylow.ofCard square.range (card.trans fac.symm)
  exact ⟨(Sylow.equiv P Q).trans (MonoidHom.ofInjective square_injective).symm⟩

/-- A permutation without fixed points that is not in `V` moves 0 through all four numbers. -/
lemma four_cycle : ∀ g : Perm (Fin 4), (∀ x, g x ≠ x) → g ∉ V →
    (∀ x, ∃ i : Fin 4, (g^i.val) 0 = x) ∧ g^2 ≠ 1 ∧ g^4 = 1 := by decide +kernel

/-- A transitive group with 4 elements that is not `V` is generated by a cycle of length 4. -/
lemma cyclic_of_card (tr : ∀ i j, ∃ π ∈ G, π i = j) (h : Nat.card G = 4) (ne : G ≠ V) :
    IsCyclic G := by
  have : IsPretransitive G (Fin 4) := ⟨fun x y => by
    obtain ⟨g,hg,e⟩ := tr x y; exact ⟨⟨g,hg⟩,e⟩⟩
  -- Only the identity has a fixed point.
  have triv (x : Fin 4) (g : Perm (Fin 4)) (hg : g ∈ G) (hx : g x = x) : g = 1 := by
    have c := (stabilizer G x).index_mul_card
    rw [index_stabilizer_of_transitive,h,Nat.card_eq_fintype_card (α := Fin 4),
      Fintype.card_fin] at c
    have one : stabilizer G x = ⊥ := Subgroup.eq_bot_of_card_eq _ (by omega)
    have : (⟨g,hg⟩ : G) ∈ stabilizer G x := hx
    rw [one] at this
    exact congrArg Subtype.val (Subgroup.mem_bot.mp this)
  have out : ¬ G ≤ V := fun le => ne (Subgroup.eq_of_le_of_card_ge le (by rw [card_V,h]))
  obtain ⟨g,hg,gV⟩ := not_le_iff_exists_mem_notMem.mp out
  have g1 : g ≠ 1 := fun e => gV (e ▸ one_mem V)
  obtain ⟨_,two,four⟩ := four_cycle g (fun x hx => g1 (triv x g hg hx)) gV
  have ord : orderOf g = 4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using two) (by simpa using four)
  exact isCyclic_of_orderOf_eq_card (⟨g,hg⟩ : G) (by rw [Subgroup.orderOf_mk,ord,h])
end Groups

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The three roots of the resolvent. -/
def beta (α : Fin 4 → L) : Fin 3 → L :=
  ![α 0*α 1+α 2*α 3,α 0*α 2+α 1*α 3,α 0*α 3+α 1*α 2]

/-- Step 1. -/
lemma beta_injective {α : Fin 4 → L} (h : Function.Injective α) : Function.Injective (beta α) := by
  have n (i j : Fin 4) (ne : i ≠ j) : α i - α j ≠ 0 := sub_ne_zero.mpr (h.ne ne)
  have h01 : beta α 0 ≠ beta α 1 := by
    apply sub_ne_zero.mp
    rw [show beta α 0 - beta α 1 = (α 0-α 3)*(α 1-α 2) by simp [beta]; ring]
    exact mul_ne_zero (n _ _ (by decide)) (n _ _ (by decide))
  have h02 : beta α 0 ≠ beta α 2 := by
    apply sub_ne_zero.mp
    rw [show beta α 0 - beta α 2 = (α 0-α 2)*(α 1-α 3) by simp [beta]; ring]
    exact mul_ne_zero (n _ _ (by decide)) (n _ _ (by decide))
  have h12 : beta α 1 ≠ beta α 2 := by
    apply sub_ne_zero.mp
    rw [show beta α 1 - beta α 2 = (α 0-α 1)*(α 2-α 3) by simp [beta]; ring]
    exact mul_ne_zero (n _ _ (by decide)) (n _ _ (by decide))
  intro i j e
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd e h01
    | exact absurd e h02
    | exact absurd e h12
    | exact absurd e.symm h01
    | exact absurd e.symm h02
    | exact absurd e.symm h12

/-- The coefficients of a product of four linear factors. -/
lemma vieta {R : Type*} [CommRing R] (α : Fin 4 → R) {a b c d : R}
    (h : (X^4+C a*X^3+C b*X^2+C c*X+C d : R[X]) = ∏ i, (X - C (α i))) :
    a = -(α 0+α 1+α 2+α 3) ∧
    b = α 0*α 1+α 0*α 2+α 0*α 3+α 1*α 2+α 1*α 3+α 2*α 3 ∧
    c = -(α 0*α 1*α 2+α 0*α 1*α 3+α 0*α 2*α 3+α 1*α 2*α 3) ∧ d = α 0*α 1*α 2*α 3 := by
  have e : ∏ i, (X - C (α i)) = X^4 + C (-(α 0+α 1+α 2+α 3))*X^3 +
      C (α 0*α 1+α 0*α 2+α 0*α 3+α 1*α 2+α 1*α 3+α 2*α 3)*X^2 +
      C (-(α 0*α 1*α 2+α 0*α 1*α 3+α 0*α 2*α 3+α 1*α 2*α 3))*X + C (α 0*α 1*α 2*α 3) := by
    rw [Fin.prod_univ_four]
    simp only [map_add,map_neg,map_mul]
    ring
  rw [e] at h
  have co (k : ℕ) := congrArg (fun q : R[X] => q.coeff k) h
  have c0 := co 0
  have c1 := co 1
  have c2 := co 2
  have c3 := co 3
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at c0 c1 c2 c3
  norm_num at c0 c1 c2 c3
  exact ⟨by linear_combination c3,by linear_combination c2,by linear_combination c1,
    by linear_combination c0⟩

/-- Step 1. The sum of the `β i`, of their products in pairs, and their product. -/
lemma cubic {R : Type*} [CommRing R] (α : Fin 4 → R) {a b c d : R}
    (h : (X^4+C a*X^3+C b*X^2+C c*X+C d : R[X]) = ∏ i, (X - C (α i))) (β : Fin 3 → R)
    (hβ : β = ![α 0*α 1+α 2*α 3,α 0*α 2+α 1*α 3,α 0*α 3+α 1*α 2]) :
    X^3-C b*X^2+C (a*c-4*d)*X-C (a^2*d-4*b*d+c^2) = ∏ i, (X - C (β i)) := by
  obtain ⟨ha,hb,hc,hd⟩ := vieta α h
  have s1 : β 0+β 1+β 2 = b := by rw [hb,hβ]; simp; ring
  have s2 : β 0*β 1+β 0*β 2+β 1*β 2 = a*c-4*d := by rw [ha,hc,hd,hβ]; simp; ring
  have s3 : β 0*β 1*β 2 = a^2*d-4*b*d+c^2 := by rw [ha,hb,hc,hd,hβ]; simp; ring
  rw [← s3,← s2,← s1,Fin.prod_univ_three]
  simp only [map_add,map_mul]
  ring

/-- Step 2. An automorphism permutes the `β i` as it permutes the pairings. -/
lemma beta_eq_sum (α : Fin 4 → L) (i : Fin 3) :
    beta α i = ∑ s ∈ pairing i, ∏ j ∈ s, α j := by
  fin_cases i
  · change _ = ∑ s ∈ ({{0,1},{2,3}} : Finset (Finset (Fin 4))), _
    rw [Finset.sum_pair (by decide),Finset.prod_pair (by decide),Finset.prod_pair (by decide)]; rfl
  · change _ = ∑ s ∈ ({{0,2},{1,3}} : Finset (Finset (Fin 4))), _
    rw [Finset.sum_pair (by decide),Finset.prod_pair (by decide),Finset.prod_pair (by decide)]; rfl
  · change _ = ∑ s ∈ ({{0,3},{1,2}} : Finset (Finset (Fin 4))), _
    rw [Finset.sum_pair (by decide),Finset.prod_pair (by decide),Finset.prod_pair (by decide)]; rfl

variable {f : K[X]} {α : Fin 4 → L}

lemma beta_moves (h : Roots f α) (σ : L ≃ₐ[K] L) (i : Fin 3) :
    σ (beta α i) = beta α (toThree (toPerm h σ) i) := by
  change _ = beta α (place (toPerm h σ) i)
  rw [beta_eq_sum,beta_eq_sum,place_spec,map_sum,
    Finset.sum_image (fun _ _ _ _ e => Finset.image_injective (toPerm h σ).injective e)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_prod,Finset.prod_image (fun _ _ _ _ e => (toPerm h σ).injective e)]
  exact Finset.prod_congr rfl fun j _ => (acts h σ j).symm

/-- The field of the resolvent. -/
def M (K : Type*) [Field K] [Algebra K L] (α : Fin 4 → L) : IntermediateField K L :=
  IntermediateField.adjoin K (Set.range (beta α))

/-- Step 2. An automorphism fixes `M` exactly if it keeps all pairings. -/
lemma fixes_iff (h : Roots f α) (σ : L ≃ₐ[K] L) :
    σ ∈ (M K α).fixingSubgroup ↔ toPerm h σ ∈ V := by
  rw [← ker_eq,MonoidHom.mem_ker,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro fix
    refine Equiv.ext fun i => beta_injective h.inj ?_
    rw [← beta_moves]
    exact fix _ (IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩)
  · intro e x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [beta_moves h,e]; rfl
    | algebraMap => exact AlgEquiv.commutes _ _
    | add _ _ _ _ h k => rw [map_add,h,k]
    | mul _ _ _ _ h k => rw [map_mul,h,k]
    | inv _ _ h => rw [map_inv₀,h]

/-- Step 2. The order of the group, and the possible degrees. -/
lemma orders [IsSplittingField K L f] (sep : f.Separable) (h : Roots f α) :
    finrank K (M K α) ∣ 6 ∧
    Nat.card (group h) = finrank K (M K α) * Nat.card (group h ⊓ V : Subgroup _) := by
  have := IsSplittingField.finiteDimensional L f
  have : IsGalois K L := IsGalois.of_separable_splitting_field sep
  have cor := Galois.Correspondence.correspondence (K := K) (L := L)
  have deg : finrank K (M K α) = (M K α).fixingSubgroup.index := by
    rw [← (cor.2.2.2.2 _).2.2,cor.2.1 (M K α)]
  have ker : (M K α).fixingSubgroup = (toThree.comp (toPerm h)).ker := by
    ext σ
    rw [fixes_iff h,← ker_eq,MonoidHom.mem_ker,MonoidHom.mem_ker]; rfl
  have img : (M K α).fixingSubgroup.map (toPerm h) = group h ⊓ V := by
    ext π
    constructor
    · rintro ⟨σ,hs,rfl⟩
      exact ⟨⟨σ,rfl⟩,(fixes_iff h σ).mp hs⟩
    · rintro ⟨⟨σ,rfl⟩,hv⟩
      exact ⟨σ,(fixes_iff h σ).mpr hv,rfl⟩
  constructor
  · -- The degree is the order of the image in the group of the three pairings.
    rw [deg,ker,Subgroup.index_ker,← card_three]
    exact Subgroup.card_subgroup_dvd_card _
  · rw [← img,deg,Nat.card_congr (groupEquiv h).symm.toEquiv,
      Subgroup.card_map_of_injective (faithful h),Subgroup.index_mul_card]

/-- Step 4. The polynomial is irreducible over `M` exactly if `G ∩ V = V`. -/
lemma irreducible_over [IsSplittingField K L f] (mon : f.Monic) (sep : f.Separable)
    (h : Roots f α) :
    Irreducible (f.map (algebraMap K (M K α))) ↔ Nat.card (group h ⊓ V : Subgroup _) = 4 := by
  have h' : Roots (f.map (algebraMap K (M K α))) α := h.extend _ mon
  rw [Discriminant.irreducible_iff h' (mon.map _) sep.map]
  constructor
  · intro tr
    have trans : ∀ i j, ∃ π ∈ group h ⊓ V, π i = j := by
      intro i j
      obtain ⟨σ,hs⟩ := tr i j
      let τ : L ≃ₐ[K] L := σ.restrictScalars K
      have fix : τ ∈ (M K α).fixingSubgroup :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => σ.commutes ⟨x,hx⟩
      exact ⟨toPerm h τ,⟨⟨τ,rfl⟩,(fixes_iff h τ).mp fix⟩,h.inj ((acts h τ i).trans hs)⟩
    have four := four_dvd _ trans
    have le := Subgroup.card_le_of_le (inf_le_right : group h ⊓ V ≤ V)
    rw [card_V] at le
    have pos : 0 < Nat.card (group h ⊓ V : Subgroup _) := Nat.card_pos
    omega
  · intro card i j
    have eq : group h ⊓ V = V := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [card,card_V])
    obtain ⟨π,hv,e⟩ := V_trans i j
    obtain ⟨σ,rfl⟩ : π ∈ group h := (show π ∈ group h ⊓ V by rw [eq]; exact hv).1
    have fix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp ((fixes_iff h σ).mpr hv)
    exact ⟨AlgEquiv.ofCommutes σ.toRingEquiv fun x : M K α => fix x.1 x.2,
      (acts h σ i).symm.trans (by rw [e])⟩

/-- The remark. The two discriminants are equal. -/
theorem same_discriminant (α : Fin 4 → L) :
    Discriminant.delta (beta α) ^ 2 = Discriminant.delta α ^ 2 := by
  have e3 : Discriminant.delta (beta α) =
      (beta α 0 - beta α 1)*(beta α 0 - beta α 2)*(beta α 1 - beta α 2) := by
    simp [Discriminant.delta,Fin.prod_univ_three,show Finset.Ioi (0:Fin 3) = {1,2} by decide,
      show Finset.Ioi (1:Fin 3) = {2} by decide,show Finset.Ioi (2:Fin 3) = ∅ by decide]
  have e4 : Discriminant.delta α = (α 0-α 1)*(α 0-α 2)*(α 0-α 3)*(α 1-α 2)*(α 1-α 3)*(α 2-α 3) := by
    simp [Discriminant.delta,Fin.prod_univ_four,show Finset.Ioi (0:Fin 4) = {1,2,3} by decide,
      show Finset.Ioi (1:Fin 4) = {2,3} by decide,show Finset.Ioi (2:Fin 4) = {3} by decide,
      show Finset.Ioi (3:Fin 4) = ∅ by decide]
    left; ring
  rw [e3,e4]
  simp only [beta,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

/-- fld.inverse-galois.resolvent.proof -/
theorem resolvent (a b c d : K) (f : K[X]) (hf : f = X^4+C a*X^3+C b*X^2+C c*X+C d)
    (irr : Irreducible f) (sep : f.Separable) [IsSplittingField K L f]
    (α : Fin 4 → L) (h : Roots f α) :
    ((X^3-C b*X^2+C (a*c-4*d)*X-C (a^2*d-4*b*d+c^2)).map (algebraMap K L) =
      ∏ i, (X - C (beta α i))) ∧ Function.Injective (beta α) ∧
    (finrank K (M K α) ∈ ({1,2,3,6} : Set ℕ)) ∧
    (finrank K (M K α) = 6 → group h = ⊤) ∧
    (finrank K (M K α) = 3 → group h = alternatingGroup (Fin 4)) ∧
    (finrank K (M K α) = 1 → ∀ π, π ∈ group h ↔ π = 1 ∨ π = swap 0 1 * swap 2 3 ∨
      π = swap 0 2 * swap 1 3 ∨ π = swap 0 3 * swap 1 2) ∧
    (finrank K (M K α) = 2 →
      (Irreducible (f.map (algebraMap K (M K α))) → Nonempty (group h ≃* DihedralGroup 4)) ∧
      (¬ Irreducible (f.map (algebraMap K (M K α))) →
        IsCyclic (group h) ∧ Nat.card (group h) = 4)) := by
  have mon : f.Monic := by rw [hf]; monicity!
  have fac := factorisation h mon sep
  have part1 := cubic α (a := algebraMap K L a) (b := algebraMap K L b) (c := algebraMap K L c)
    (d := algebraMap K L d) (by rw [← fac,hf]; simp) (beta α) rfl
  -- The group is transitive, so its order is divisible by 4.
  have tr : ∀ i j, ∃ π ∈ group h, π i = j := by
    intro i j
    obtain ⟨σ,hs⟩ := (Discriminant.irreducible_iff h mon sep).mp irr i j
    exact ⟨_,⟨σ,rfl⟩,h.inj ((acts h σ i).trans hs)⟩
  have four := four_dvd _ tr
  obtain ⟨dv,ord⟩ := orders sep h
  have irrM := irreducible_over mon sep h
  have small : Nat.card (group h ⊓ V : Subgroup _) ∣ 4 :=
    (Subgroup.card_dvd_of_le inf_le_right).trans card_V.dvd
  have ks : Nat.card (group h ⊓ V : Subgroup _) ≤ 4 := Nat.le_of_dvd (by decide) small
  have kp : 0 < Nat.card (group h ⊓ V : Subgroup _) := Nat.card_pos
  refine ⟨?_,beta_injective h.inj,?_,?_,?_,?_,?_⟩
  · rw [← part1]; simp [map_ofNat (algebraMap K L) 4]
  · have := Nat.le_of_dvd (by decide) dv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    interval_cases finrank K (M K α) <;> simp_all
  · intro m
    rw [m] at ord
    have cases : Nat.card (group h) = 12 ∨ Nat.card (group h) = 24 := by omega
    rcases cases with e|e
    · -- With 12 elements the group is `A₄`, which contains `V`: a contradiction.
      have alt := alternating_of_card _ e
      rw [inf_eq_right.mpr (alt ▸ V_even),card_V,e] at ord
      omega
    · exact Subgroup.eq_top_of_card_eq _ (e.trans card_four.symm)
  · intro m
    rw [m] at ord
    exact alternating_of_card _ (by omega)
  · intro m
    rw [m,one_mul] at ord
    have le : group h ≤ V := inf_eq_left.mp
      (Subgroup.eq_of_le_of_card_ge inf_le_left ord.le)
    have eq : group h = V := Subgroup.eq_of_le_of_card_ge le (by rw [card_V]; omega)
    intro π
    rw [eq]; exact mem_V
  · intro m
    rw [m] at ord
    refine ⟨fun i => dihedral_of_card _ (by rw [ord,irrM.mp i]),fun n => ?_⟩
    have k4 : Nat.card (group h ⊓ V : Subgroup _) ≠ 4 := fun e => n (irrM.mpr e)
    have card : Nat.card (group h) = 4 := by omega
    exact ⟨cyclic_of_card _ tr card fun e => k4 (by rw [e,inf_idem,card_V]),card⟩

end
end Arche.Lessons.InverseGalois.Resolvent
