import Mathlib

namespace Arche.Lessons.Cosets.GroupBlocks

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

-- grp.cosets.abelian-all-normal.proof-conjugation-is-trivial
theorem trivialConjugation (G : Type*) [Group G] :
    ((⊥ : Subgroup G).Normal ∧ (⊤ : Subgroup G).Normal) ∧
    (∀ H : Subgroup G, (∀ x ∈ H, ∀ g : G, g * x = x * g) → H.Normal) ∧
    (center G).Normal ∧ (∀ H : Subgroup G, H ≤ center G → H.Normal) ∧
    ((∀ x y : G, x * y = y * x) → ∀ H : Subgroup G, H.Normal) := by
  have s1 : (⊥ : Subgroup G).Normal ∧ (⊤ : Subgroup G).Normal := by
    refine ⟨⟨?_⟩, ⟨fun _ _ _ => mem_top _⟩⟩
    intro x hx g
    simp [mem_bot.mp hx]
  have s2 (H : Subgroup G) (h : ∀ x ∈ H, ∀ g : G, g * x = x * g) : H.Normal := by
    have fixed (g : G) : (fun x => g * x * g⁻¹) '' (H : Set G) = H := by
      refine (Set.image_congr (g := id) ?_).trans (Set.image_id _)
      intro x hx
      rw [h x hx g, mul_inv_cancel_right]
      rfl
    refine ⟨fun x hx g => ?_⟩
    exact (fixed g).subset ⟨x, hx, rfl⟩
  have inside (H : Subgroup G) (h : H ≤ center G) :=
    s2 H fun _ hx => mem_center_iff.mp (h hx)
  -- s3
  exact ⟨s1, s2, inside _ le_rfl, inside, fun comm H => s2 H fun x _ g => comm g x⟩

def Compatible (R : Setoid G) : Prop :=
  ∀ ⦃a b c d⦄, R.r a b → R.r c d → R.r (a * c) (b * d)

def block (R : Setoid G) (a : G) : Set G := {b | R.r a b}

/-- Both inverse identities are extensional. The quotient uses the very same setoid,
so the descended multiplication can be compared on arbitrary quotient elements. -/
def FromClasses (G : Type*) [Group G] : Prop :=
  ∀ R : Setoid G, Compatible R → ∃ N : Subgroup G, N.Normal ∧
    (N : Set G) = block R 1 ∧ R = QuotientGroup.leftRel N ∧
    ∀ x : G, block R x = x • (N : Set G) ∧ block R x = op x • (N : Set G)

def FromNormal (G : Type*) [Group G] : Prop :=
  ∀ N : Subgroup G, ∀ _ : N.Normal, ∃ h : Compatible (QuotientGroup.leftRel N),
    block (QuotientGroup.leftRel N) 1 = (N : Set G) ∧
    ∀ a b : G ⧸ N, Quotient.map₂ (· * ·) (fun _ _ e _ _ f => h e f) a b = a * b

private theorem descend (N : Subgroup G) [N.Normal]
    (h : Compatible (QuotientGroup.leftRel N)) :
    block (QuotientGroup.leftRel N) 1 = (N : Set G) ∧
    ∀ a b : G ⧸ N, Quotient.map₂ (· * ·) (fun _ _ e _ _ f => h e f) a b = a * b := by
  constructor
  · ext x
    change QuotientGroup.leftRel N 1 x ↔ x ∈ N
    rw [QuotientGroup.leftRel_apply]
    simp
  · intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    rfl

private theorem translate (R : Setoid G) (h : Compatible R) :
    ∀ x y, R.r x y → ∀ g, R.r (g * x) (g * y) ∧ R.r (x * g) (y * g) :=
  fun _ _ e g => ⟨h (R.refl g) e, h e (R.refl g)⟩

private theorem difference (R : Setoid G)
    (t : ∀ x y, R.r x y → ∀ g, R.r (g * x) (g * y) ∧ R.r (x * g) (y * g))
    (x y : G) : R.r x y ↔ R.r (x⁻¹ * y) 1 := by
  constructor
  · intro e
    simpa only [inv_mul_cancel] using R.symm (t x y e x⁻¹).1
  · intro e
    simpa only [mul_inv_cancel_left, mul_one] using R.symm (t _ _ e x).1

-- Direct subgroup construction and conjugation, s3 and s4 of both element proofs.
private def kernelBlock (R : Setoid G) (h : Compatible R) : Subgroup G where
  carrier := {x | R.r x 1}
  one_mem' := R.refl 1
  mul_mem' := by
    intro x y hx hy
    change R.r (x * y) 1
    simpa only [one_mul] using h hx hy
  inv_mem' := by
    intro x hx
    change R.r x⁻¹ 1
    simpa only [inv_mul_cancel, mul_one] using R.symm (translate R h x 1 hx x⁻¹).1

private theorem conjugate (R : Setoid G) (h : Compatible R) : (kernelBlock R h).Normal := by
  constructor
  intro x hx g
  change R.r (g * x * g⁻¹) 1
  have left := (translate R h x 1 hx g).1
  simpa only [mul_one, mul_inv_cancel] using (translate R h _ _ left g⁻¹).2

private theorem identify (R : Setoid G) (h : Compatible R)
    (hn : (kernelBlock R h).Normal) (d : ∀ x y, R.r x y ↔ R.r (x⁻¹ * y) 1) :
    ∃ N : Subgroup G, N.Normal ∧ (N : Set G) = block R 1 ∧ R = QuotientGroup.leftRel N ∧
      ∀ x : G, block R x = x • (N : Set G) ∧ block R x = op x • (N : Set G) := by
  refine ⟨kernelBlock R h, hn, Set.ext fun _ => ⟨R.symm, R.symm⟩, ?_, ?_⟩
  · apply Setoid.ext
    intro x y
    rw [QuotientGroup.leftRel_apply]
    exact d x y
  intro x
  rw [← eq_cosets_of_normal _ hn x]
  apply and_self_iff.mpr
  ext y
  rw [mem_leftCoset_iff]
  exact d x y

-- grp.cosets.compatible-partition-is-normal-cosets.proof-block-of-the-identity
theorem identityBlock (G : Type*) [Group G] : FromNormal G ∧ FromClasses G := by
  constructor
  · -- s1: changing representatives introduces a conjugate and a second factor in N.
    intro N hn
    have comp : Compatible (QuotientGroup.leftRel N) := by
      intro a b c d e f
      rw [QuotientGroup.leftRel_apply] at e f ⊢
      have m := hn.conj_mem (a⁻¹ * b) e c⁻¹
      rw [inv_inv] at m
      rw [show (a * c)⁻¹ * (b * d) = c⁻¹ * (a⁻¹ * b) * c * (c⁻¹ * d) by group]
      exact N.mul_mem m f
    exact ⟨comp, descend N comp⟩
  · intro R h
    have s2 := translate R h
    -- s3, s4: kernelBlock and conjugate
    have s4 := conjugate R h
    -- s5
    exact identify R h s4 (difference R s2)

#print axioms trivialConjugation
#print axioms identityBlock

-- grp.order.congruence-on-group.proof-class-of-the-identity
theorem identityClass (G : Type*) [Group G] : FromClasses G ∧ FromNormal G := by
  constructor
  · intro R h
    have s1 := translate R h
    have s2 := difference R s1
    -- s3: use the direct proof of closure and inverses in kernelBlock.
    have s4 := conjugate R h
    -- s5 and the first inverse identity of s7
    exact identify R h s4 s2
  · -- s6: change one argument at a time in the coset equivalence.
    intro N hn
    let R := QuotientGroup.leftRel N
    have right (x y z : G) (e : R.r x y) : R.r (x * z) (y * z) := by
      unfold R at e ⊢
      rw [QuotientGroup.leftRel_apply] at e ⊢
      rw [show (x * z)⁻¹ * (y * z) = z⁻¹ * (x⁻¹ * y) * z by group]
      simpa only [inv_inv] using hn.conj_mem (x⁻¹ * y) e z⁻¹
    have left (x y z : G) (e : R.r x y) : R.r (z * x) (z * y) := by
      unfold R at e ⊢
      rw [QuotientGroup.leftRel_apply] at e ⊢
      rw [show (z * x)⁻¹ * (z * y) = x⁻¹ * y by group]
      exact e
    have comp : Compatible R :=
      fun {a b c d} e f => R.trans (right a b c e) (left c d b f)
    -- s7
    exact ⟨comp, descend N comp⟩

-- s1: the containing class is necessarily the class of xy.
private theorem criterion (R : Setoid G) :
    Compatible R ↔ ∀ x y, block R x * block R y ⊆ block R (x * y) := by
  constructor
  · intro h x y z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hz
    exact h ha hb
  · intro h a b c d e f
    exact h a c (Set.mem_mul.mpr ⟨b, e, d, f, rfl⟩)

private theorem bySets (G : Type*) [Group G] : FromClasses G := by
  intro R h
  let S := block R 1
  have prod := (criterion R).mp h
  -- s2
  have ss : S * S ⊆ S := by simpa only [one_mul] using prod 1 1
  have xl (x : G) : x • S ⊆ block R x := by
    have p := prod x 1
    rw [mul_one] at p
    intro y hy
    obtain ⟨n, hn, rfl⟩ := Set.mem_smul_set.mp hy
    exact p (Set.mem_mul.mpr ⟨x, R.refl x, n, hn, rfl⟩)
  have xr (x : G) : op x • S ⊆ block R x := by
    have p := prod 1 x
    rw [one_mul] at p
    intro y hy
    obtain ⟨n, hn, rfl⟩ := Set.mem_smul_set.mp hy
    exact p (Set.mem_mul.mpr ⟨n, hn, x, R.refl x, rfl⟩)
  have l (x : G) : block R x⁻¹ * block R x ⊆ S := by
    simpa only [inv_mul_cancel] using prod x⁻¹ x
  have r (x : G) : block R x * block R x⁻¹ ⊆ S := by
    simpa only [mul_inv_cancel] using prod x x⁻¹
  -- s3
  have L (x : G) : block R x = x • S := by
    refine Set.Subset.antisymm ?_ (xl x)
    intro y hy
    exact (mem_leftCoset_iff x).mpr (l x (Set.mem_mul.mpr ⟨_, R.refl _, y, hy, rfl⟩))
  have D (x : G) : block R x = op x • S := by
    refine Set.Subset.antisymm ?_ (xr x)
    intro y hy
    exact (mem_rightCoset_iff x).mpr (r x (Set.mem_mul.mpr ⟨y, hy, _, R.refl _, rfl⟩))
  -- s4: the inverse class contains 1.
  let N : Subgroup G := {
    carrier := S
    one_mem' := R.refl 1
    mul_mem' := fun {x y} hx hy => ss (Set.mem_mul.mpr ⟨x, hx, y, hy, rfl⟩)
    inv_mem' := by
      intro n hn
      have hit : (1 : G) ∈ block R n⁻¹ := by
        rw [L]
        exact Set.mem_smul_set.mpr ⟨n, hn, inv_mul_cancel n⟩
      exact R.symm hit }
  refine ⟨N, normal_of_eq_cosets N (fun x => (L x).symm.trans (D x)), rfl, ?_,
    fun x => ⟨L x, D x⟩⟩
  apply Setoid.ext
  intro x y
  rw [QuotientGroup.leftRel_apply]
  change y ∈ block R x ↔ x⁻¹ * y ∈ S
  rw [L, mem_leftCoset_iff]

-- s5
private theorem multiply (N : Subgroup G) (hn : N.Normal) (x y : G) :
    block (QuotientGroup.leftRel N) x * block (QuotientGroup.leftRel N) y =
      block (QuotientGroup.leftRel N) (x * y) := by
  let S : Set G := N
  have move : S * {y} = {y} * S := by
    rw [Set.mul_singleton, Set.singleton_mul]
    exact (eq_cosets_of_normal N hn y).symm
  have ss : S * S = S := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hz
      exact N.mul_mem ha hb
    · exact fun hz => Set.mem_mul.mpr ⟨1, N.one_mem, z, hz, one_mul z⟩
  have coset (a : G) : block (QuotientGroup.leftRel N) a = {a} * S := by
    rw [Set.singleton_mul]
    ext b
    change QuotientGroup.leftRel N a b ↔ b ∈ a • S
    rw [QuotientGroup.leftRel_apply, mem_leftCoset_iff]
    rfl
  rw [coset, coset, coset]
  calc
    _ = {x} * (S * {y}) * S := by simp only [mul_assoc]
    _ = {x} * ({y} * S) * S := by rw [move]
    _ = ({x} * {y}) * (S * S) := by simp only [mul_assoc]
    _ = _ := by rw [Set.singleton_mul_singleton, ss]

-- grp.order.congruence-on-group.proof-set-product-of-cosets
theorem setProduct (G : Type*) [Group G] :
    FromClasses G ∧ FromNormal G ∧
    ∀ R : Setoid G, Compatible R → ∀ x y, block R x * block R y = block R (x * y) := by
  refine ⟨bySets G, ?_, ?_⟩
  · intro N hn
    have s5 := (criterion (QuotientGroup.leftRel N)).mpr fun x y => (multiply N hn x y).subset
    -- s6
    exact ⟨s5, descend N s5⟩
  · intro R h
    obtain ⟨N, hn, _, e, _⟩ := bySets G R h
    rw [e]
    exact multiply N hn

#print axioms identityClass
#print axioms setProduct

end Arche.Lessons.Cosets.GroupBlocks
