import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Rings.Remainders

open Ideal.Quotient (mk)

section
variable {R : Type*} [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]

/-- ring.crt.kernel.proof step 1. Check each coordinate of the map. -/
def remainder : R →+* (R ⧸ I) × (R ⧸ J) where
  toFun r := (mk I r, mk J r)
  map_one' := Prod.ext (map_one (mk I)) (map_one (mk J))
  map_zero' := Prod.ext (map_zero (mk I)) (map_zero (mk J))
  map_add' r s := Prod.ext (map_add (mk I) r s) (map_add (mk J) r s)
  map_mul' r s := Prod.ext (map_mul (mk I) r s) (map_mul (mk J) r s)

/-- ring.crt.kernel step 2. Both zero tests must hold. -/
theorem kernel : (∀ r, remainder I J r = (mk I r, mk J r)) ∧
    RingHom.ker (remainder I J) = I ⊓ J := by
  refine ⟨fun _ => rfl, ?_⟩
  ext r
  change (mk I r, mk J r) = ((0 : R ⧸ I), (0 : R ⧸ J)) ↔ r ∈ I ∧ r ∈ J
  rw [Prod.mk.injEq, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
end

section
variable {R : Type*} [Ring R] (I J : Ideal R)

/-- ring.crt.preimage.proof step 1. Subtract one for any splitting. -/
theorem offsets : ∀ a ∈ I, ∀ b ∈ J, a + b = 1 →
    b - 1 = -a ∧ b - 1 ∈ I ∧ a - 1 = -b ∧ a - 1 ∈ J := by
  intro a ha b hb hab
  have p : b - 1 = -a := by rw [← hab]; abel
  have q : a - 1 = -b := by rw [← hab]; abel
  exact ⟨p, p.symm ▸ I.neg_mem ha, q, q.symm ▸ J.neg_mem hb⟩

/-- ring.crt.preimage.proof step 1. Only existence uses the sum condition. -/
theorem coordinates (h : I ⊔ J = ⊤) :
    (∃ a ∈ I, ∃ b ∈ J, a + b = 1) ∧
    ∀ a ∈ I, ∀ b ∈ J, a + b = 1 →
      b - 1 = -a ∧ b - 1 ∈ I ∧ a - 1 = -b ∧ a - 1 ∈ J := by
  refine ⟨Submodule.mem_sup.mp (show (1 : R) ∈ I ⊔ J by rw [h]; trivial), ?_⟩
  exact offsets I J

variable {I J} {a b : R} (ha : a ∈ I) (hb : b ∈ J) (hab : a + b = 1)
include ha hb hab in
/-- ring.crt.preimage.proof step 2. The coefficients act on the left. -/
theorem combine (r s : R) :
    (r*b + s*a) - r = r*(b - 1) + s*a ∧ (r*b + s*a) - r ∈ I ∧
    (r*b + s*a) - s = r*b + s*(a - 1) ∧ (r*b + s*a) - s ∈ J := by
  obtain ⟨_, hi, _, hj⟩ := offsets I J a ha b hb hab
  have p : r*b + s*a - r = r*(b - 1) + s*a := by rw [mul_sub, mul_one]; abel
  have q : r*b + s*a - s = r*b + s*(a - 1) := by rw [mul_sub, mul_one]; abel
  exact ⟨p, p.symm ▸ I.add_mem (I.mul_mem_left r hi) (I.mul_mem_left s ha),
    q, q.symm ▸ J.add_mem (J.mul_mem_left r hb) (J.mul_mem_left s hj)⟩

variable [I.IsTwoSided] [J.IsTwoSided]
include ha hb hab in
/-- ring.crt.preimage.proof step 3. Lift arbitrary coordinates. -/
theorem surjective :
    (∀ r s, remainder I J (r*b + s*a) = (mk I r, mk J s)) ∧
    Function.Surjective (remainder I J) := by
  have formula (r s : R) : remainder I J (r*b + s*a) = (mk I r, mk J s) := by
    obtain ⟨_, hi, _, hj⟩ := combine ha hb hab r s
    exact Prod.ext (Ideal.Quotient.eq.mpr hi) (Ideal.Quotient.eq.mpr hj)
  refine ⟨formula, ?_⟩
  rintro ⟨u, v⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact ⟨_, formula r s⟩

include ha hb in
/-- ring.crt.preimage.proof step 4. Check both products in both ideals. -/
theorem well_defined {r r' s s' : R} (hr : r - r' ∈ I) (hs : s - s' ∈ J) :
    (r*b + s*a) - (r'*b + s'*a) = (r - r')*b + (s - s')*a ∧
    (r - r')*b ∈ I ⊓ J ∧ (s - s')*a ∈ I ⊓ J ∧
    (r*b + s*a) - (r'*b + s'*a) ∈ I ⊓ J := by
  have p : (r*b + s*a) - (r'*b + s'*a) = (r - r')*b + (s - s')*a := by
    rw [sub_mul, sub_mul]; abel
  have x : (r - r')*b ∈ I ⊓ J := ⟨I.mul_mem_right _ hr, J.mul_mem_left _ hb⟩
  have y : (s - s')*a ∈ I ⊓ J := ⟨I.mul_mem_left _ ha, J.mul_mem_right _ hs⟩
  exact ⟨p, x, y, p.symm ▸ (I ⊓ J).add_mem x y⟩

/-- ring.crt.preimage.proof step 5. The intersection inherits two-sidedness. -/
local instance infTwoSided : (I ⊓ J).IsTwoSided :=
  (kernel I J).2 ▸ (inferInstance : (RingHom.ker (remainder I J)).IsTwoSided)

/-- ring.crt.preimage.proof step 5. Descend through the kernel. -/
def induced (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided] :
    R ⧸ (I ⊓ J) →+* (R ⧸ I) × (R ⧸ J) := by
  have hk := (kernel I J).2
  exact Ideal.Quotient.lift _ (remainder I J) fun r hr =>
    RingHom.mem_ker.mp (hk.symm ▸ hr)

/-- ring.crt.preimage.proof step 4 applied to the inverse on classes. -/
def solve (ha : a ∈ I) (hb : b ∈ J) : (R ⧸ I) × (R ⧸ J) → R ⧸ (I ⊓ J) :=
  fun p => Quotient.liftOn₂ p.1 p.2 (fun r s => mk (I ⊓ J) (r*b + s*a))
    fun _ _ _ _ hr hs => Ideal.Quotient.eq.mpr
      (well_defined ha hb (Ideal.Quotient.eq.mp (Quotient.sound hr))
        (Ideal.Quotient.eq.mp (Quotient.sound hs))).2.2.2

/-- ring.crt.preimage.proof step 4 on representatives. -/
theorem solve_mk (r s : R) :
    solve ha hb (mk I r, mk J s) = mk (I ⊓ J) (r*b + s*a) := rfl

include hab

/-- ring.crt.preimage.proof step 6. Recombine equal representatives. -/
theorem solve_induced (u : R ⧸ (I ⊓ J)) : solve ha hb (induced I J u) = u := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
  change solve ha hb (mk I r, mk J r) = _
  rw [solve_mk, ← mul_add, add_comm b a, hab, mul_one]

/-- ring.crt.preimage.proof step 6. Recover both prescribed classes. -/
theorem induced_solve (v : (R ⧸ I) × (R ⧸ J)) : induced I J (solve ha hb v) = v := by
  obtain ⟨u, w⟩ := v
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [solve_mk]
  exact (surjective ha hb hab).1 r s

/-- ring.crt.preimage.proof step 7. Apply the inverse to map_mul. -/
theorem solve_mul (u v : (R ⧸ I) × (R ⧸ J)) :
    solve ha hb u * solve ha hb v = solve ha hb (u * v) := by
  have p := map_mul (induced I J) (solve ha hb u) (solve ha hb v)
  rw [induced_solve ha hb hab, induced_solve ha hb hab] at p
  have q := congrArg (solve ha hb) p
  rw [solve_induced ha hb hab] at q
  exact q

/-- ring.crt.preimage.proof step 7. Apply the inverse to map_add. -/
theorem solve_add (u v : (R ⧸ I) × (R ⧸ J)) :
    solve ha hb u + solve ha hb v = solve ha hb (u + v) := by
  have p := map_add (induced I J) (solve ha hb u) (solve ha hb v)
  rw [induced_solve ha hb hab, induced_solve ha hb hab] at p
  have q := congrArg (solve ha hb) p
  rw [solve_induced ha hb hab] at q
  exact q

/-- ring.crt.preimage.proof step 7. Apply the inverse to map_one. -/
theorem solve_one : solve ha hb 1 = 1 := by
  have p := congrArg (solve ha hb) (map_one (induced I J))
  rw [solve_induced ha hb hab] at p
  exact p.symm

/-- ring.crt.preimage.proof steps 6–7. Bundle the explicit inverse. -/
def remainderEquiv (ha : a ∈ I) (hb : b ∈ J) (hab : a + b = 1) :
    R ⧸ (I ⊓ J) ≃+* (R ⧸ I) × (R ⧸ J) where
  toFun := induced I J
  invFun := solve ha hb
  left_inv := solve_induced ha hb hab
  right_inv := induced_solve ha hb hab
  map_mul' := map_mul _
  map_add' := map_add _

/-- ring.crt.preimage.proof step 6 implies independence of the splitting. -/
theorem choice_free {a' b' : R} (ha' : a' ∈ I) (hb' : b' ∈ J) (h' : a' + b' = 1) :
    solve ha hb = solve ha' hb' := by
  funext v
  calc
    _ = solve ha hb (induced I J (solve ha' hb' v)) := by rw [induced_solve ha' hb' h']
    _ = _ := solve_induced ha hb hab _
end

section
variable {R : Type*} [Ring R] (I J : Ideal R)

/-- ring.crt.preimage.proof step 8. Every difference belongs to the whole ideal. -/
theorem whole (h : I = ⊤) :
    (1 : R) ∈ I ∧ (0 : R) ∈ J ∧ (1 : R) + 0 = 1 ∧
    (∀ r s : R, r*0 + s*1 = s) ∧ Subsingleton (R ⧸ I) := by
  refine ⟨by rw [h]; trivial, J.zero_mem, add_zero _, fun r s => by simp, ⟨?_⟩⟩
  intro u v
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I u
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective I v
  apply (Submodule.Quotient.eq I).mpr
  rw [h]
  trivial

/-- ring.crt.preimage.proof step 8. The right coordinate is forced. -/
theorem whole_right (h : J = ⊤) :
    (0 : R) ∈ I ∧ (1 : R) ∈ J ∧ (0 : R) + 1 = 1 ∧
    (∀ r s : R, r*1 + s*0 = r) ∧ Subsingleton (R ⧸ J) := by
  obtain ⟨one, zero, _, _, sub⟩ := whole J I h
  exact ⟨zero, one, zero_add _, fun r s => by simp, sub⟩

/-- ring.crt.preimage.proof step 8. Both coordinates are forced. -/
theorem whole_both (hi : I = ⊤) (hj : J = ⊤) :
    ∀ r s x : R, x - r ∈ I ∧ x - s ∈ J := by
  simp [hi, hj]

attribute [local instance] infTwoSided
/-- ring.crt.preimage steps 1–8. Only part 2 requires two-sided ideals. -/
theorem preimage (h : I ⊔ J = ⊤) :
    (∃ a ∈ I, ∃ b ∈ J, a + b = 1) ∧
    (∀ a ∈ I, ∀ b ∈ J, a + b = 1 →
      (∀ r s : R, (r*b + s*a) - r ∈ I ∧ (r*b + s*a) - s ∈ J) ∧
      (∀ [I.IsTwoSided] [J.IsTwoSided],
        Function.Surjective (remainder I J) ∧
        ∃ e : R ⧸ (I ⊓ J) ≃+* (R ⧸ I) × (R ⧸ J),
          (∀ r, e (mk _ r) = (mk I r, mk J r)) ∧
          (∀ r s, e.symm (mk I r, mk J s) = mk _ (r*b + s*a)) ∧
          (∀ u, e.symm (e u) = u) ∧ (∀ v, e (e.symm v) = v))) ∧
    (I = ⊤ → (1 : R) ∈ I ∧ (0 : R) ∈ J ∧ (1 : R) + 0 = 1 ∧
      (∀ r s : R, r*0 + s*1 = s) ∧ Subsingleton (R ⧸ I)) ∧
    (J = ⊤ → (0 : R) ∈ I ∧ (1 : R) ∈ J ∧ (0 : R) + 1 = 1 ∧
      (∀ r s : R, r*1 + s*0 = r) ∧ Subsingleton (R ⧸ J)) ∧
    (I = ⊤ → J = ⊤ → ∀ r s x : R, x - r ∈ I ∧ x - s ∈ J) := by
  refine ⟨(coordinates I J h).1, ?_, whole I J, whole_right I J, whole_both I J⟩
  intro a ha b hb hab
  constructor
  · intro r s
    obtain ⟨_, hi, _, hj⟩ := combine ha hb hab r s
    exact ⟨hi, hj⟩
  · intro _ _
    exact ⟨(surjective ha hb hab).2, remainderEquiv ha hb hab, fun _ => rfl,
      solve_mk ha hb, solve_induced ha hb hab, induced_solve ha hb hab⟩
end

attribute [local instance] infTwoSided

section
variable {R : Type*} [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]

omit [I.IsTwoSided] in
/-- ring.crt.product step 1. Negatives of generators are products too, via (-i)*j. -/
theorem mem_product :
    (I * J).IsTwoSided ∧ ∀ x : R, x ∈ I * J ↔
      x ∈ AddSubgroup.closure {z | ∃ i ∈ I, ∃ j ∈ J, z = i * j} := by
  refine ⟨inferInstance, ?_⟩
  intro x
  let S : Set R := {z | ∃ i ∈ I, ∃ j ∈ J, z = i * j}
  constructor
  · intro hx
    exact Submodule.mul_induction_on hx
      (fun i hi j hj => AddSubgroup.subset_closure (k := S) ⟨i, hi, j, hj, rfl⟩)
      (fun _ _ hp hq => (AddSubgroup.closure S).add_mem hp hq)
  · have le : AddSubgroup.closure S ≤ (I * J).toAddSubgroup := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨i, hi, j, hj, rfl⟩
      exact Ideal.mul_mem_mul hi hj
    exact fun hx => le hx

omit [I.IsTwoSided] in
/-- ring.crt.product.proof, sums. Generate finite sums, allowing the empty sum. -/
theorem product_sums (x : R) :
    x ∈ I * J ↔ ∃ (k : ℕ) (a b : Fin k → R),
      (∀ i, a i ∈ I) ∧ (∀ i, b i ∈ J) ∧ x = ∑ i, a i * b i := by
  rw [(mem_product I J).2]
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      exact ⟨1, fun _ => a, fun _ => b, fun _ => ha, fun _ => hb, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, a, b, ha, hb, rfl⟩ := hx
      obtain ⟨n, c, d, hc, hd, rfl⟩ := hy
      refine ⟨m+n, Fin.append a c, Fin.append b d, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.addCases <;> simp [ha, hc]
      · intro i
        cases i using Fin.addCases <;> simp [hb, hd]
      · simp [Fin.sum_univ_add]
    | neg x _ hx =>
      obtain ⟨k, a, b, ha, hb, rfl⟩ := hx
      exact ⟨k, fun i => -a i, b, fun i => I.neg_mem (ha i), hb, by simp [Finset.sum_neg_distrib]⟩
  · rintro ⟨k, a, b, ha, hb, rfl⟩
    exact AddSubgroup.sum_mem _ fun i _ =>
      AddSubgroup.subset_closure ⟨a i, ha i, b i, hb i, rfl⟩

/-- ring.crt.product.proof step 1. Each order uses both absorption laws. -/
theorem products : I*J ⊔ J*I ≤ I ⊓ J :=
  sup_le (Ideal.mul_le.mpr fun x hx y hy => ⟨I.mul_mem_right y hx, J.mul_mem_left x hy⟩)
    (Ideal.mul_le.mpr fun y hy x hx => ⟨I.mul_mem_left y hx, J.mul_mem_right x hy⟩)

omit [I.IsTwoSided] [J.IsTwoSided] in
/-- ring.crt.product.proof step 2. Multiply the splitting on the left by x. -/
theorem split {a b x : R} (ha : a ∈ I) (hb : b ∈ J) (hab : a + b = 1)
    (hx : x ∈ I ⊓ J) :
    x = x*a + x*b ∧ x*a ∈ J*I ∧ x*b ∈ I*J ∧ x ∈ I*J ⊔ J*I := by
  have p : x = x*a + x*b := by rw [← mul_add, hab, mul_one]
  have u : x*a ∈ J*I := Ideal.mul_mem_mul hx.2 ha
  have v : x*b ∈ I*J := Ideal.mul_mem_mul hx.1 hb
  exact ⟨p, u, v, Submodule.mem_sup.mpr ⟨_, v, _, u, (add_comm _ _).trans p.symm⟩⟩

omit [I.IsTwoSided] [J.IsTwoSided] in
/-- ring.crt.product.proof step 3. Compare individual generators. -/
theorem commutative (c : ∀ x y : R, x*y = y*x) : J*I = I*J := by
  apply le_antisymm
  · exact Ideal.mul_le.mpr fun y hy x hx => by rw [c]; exact Ideal.mul_mem_mul hx hy
  · exact Ideal.mul_le.mpr fun x hx y hy => by rw [c]; exact Ideal.mul_mem_mul hy hx

/-- ring.crt.product steps 1–4. Transport the maps along the ideal equality. -/
theorem product (h : I ⊔ J = ⊤) :
    I ⊓ J = I*J ⊔ J*I ∧
    ((∀ x y : R, x*y = y*x) →
      I ⊓ J = I*J ∧
      ∀ a ∈ I, ∀ b ∈ J, a + b = 1 →
        ∃ e : R ⧸ (I*J) ≃+* (R ⧸ I) × (R ⧸ J),
          (∀ r, e (mk _ r) = (mk I r, mk J r)) ∧
          (∀ r s, e.symm (mk I r, mk J s) = mk _ (r*b + s*a))) := by
  have both : I ⊓ J = I*J ⊔ J*I := by
    obtain ⟨a, ha, b, hb, hab⟩ := (preimage I J h).1
    exact le_antisymm (fun _ hx => (split I J ha hb hab hx).2.2.2) (products I J)
  refine ⟨both, fun c => ?_⟩
  have eq : I ⊓ J = I*J := by rw [both, commutative I J c, sup_idem]
  refine ⟨eq, ?_⟩
  intro a ha b hb hab
  let transport := Ideal.quotEquivOfEq eq.symm
  exact ⟨transport.trans (remainderEquiv ha hb hab), fun _ => rfl, fun _ _ => rfl⟩
end

section
variable (k : Type*) [Field k]

/-- ring.crt.false-product-any-ring.witness step 1. The triangular subring. -/
def upper : Subring (Matrix (Fin 2) (Fin 2) k) where
  carrier := {m | m 1 0 = 0}
  zero_mem' := rfl
  one_mem' := by change (1 : Matrix (Fin 2) (Fin 2) k) 1 0 = 0; simp
  add_mem' {m n} hm hn := show m 1 0 + n 1 0 = 0 from
    (congrArg₂ (· + ·) hm hn).trans (zero_add _)
  neg_mem' {m} hm := show -m 1 0 = 0 from (congrArg Neg.neg hm).trans neg_zero
  mul_mem' {m n} hm hn := by
    change m 1 0 = 0 at hm
    change n 1 0 = 0 at hn
    change (m*n) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hm, hn]

/-- ring.crt.false-product-any-ring.witness step 1. Diagonal multiplication. -/
theorem diagonal (m n : upper k) :
    (m*n).val 0 0 = m.val 0 0 * n.val 0 0 ∧
    (m*n).val 1 1 = m.val 1 1 * n.val 1 1 := by
  have hm : m.val 1 0 = 0 := m.property
  have hn : n.val 1 0 = 0 := n.property
  constructor
  · change (m.val*n.val) 0 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, hn]
  · change (m.val*n.val) 1 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, hm]

/-- ring.crt.false-product-any-ring.witness step 1. Vanishing diagonal entry 1. -/
def I₁ : Ideal (upper k) where
  carrier := {m | m.val 0 0 = 0}
  zero_mem' := rfl
  add_mem' {m n} hm hn := show m.val 0 0 + n.val 0 0 = 0 from
    (congrArg₂ (· + ·) hm hn).trans (zero_add _)
  smul_mem' r m hm := by
    change m.val 0 0 = 0 at hm
    change (r*m).val 0 0 = 0
    rw [(diagonal k r m).1, hm, mul_zero]

/-- ring.crt.false-product-any-ring.witness step 1. Right absorption for I₁. -/
instance : (I₁ k).IsTwoSided where
  mul_mem_of_left {m} r hm := by
    change m.val 0 0 = 0 at hm
    change (m*r).val 0 0 = 0
    rw [(diagonal k m r).1, hm, zero_mul]

/-- ring.crt.false-product-any-ring.witness step 1. Vanishing diagonal entry 2. -/
def J₂ : Ideal (upper k) where
  carrier := {m | m.val 1 1 = 0}
  zero_mem' := rfl
  add_mem' {m n} hm hn := show m.val 1 1 + n.val 1 1 = 0 from
    (congrArg₂ (· + ·) hm hn).trans (zero_add _)
  smul_mem' r m hm := by
    change m.val 1 1 = 0 at hm
    change (r*m).val 1 1 = 0
    rw [(diagonal k r m).2, hm, mul_zero]

/-- ring.crt.false-product-any-ring.witness step 1. Right absorption for J₂. -/
instance : (J₂ k).IsTwoSided where
  mul_mem_of_left {m} r hm := by
    change m.val 1 1 = 0 at hm
    change (m*r).val 1 1 = 0
    rw [(diagonal k m r).2, hm, zero_mul]

/-- ring.crt.false-product-any-ring.witness step 1. Matrix unit e11. -/
def e11 : upper k := ⟨!![1, 0; 0, 0], rfl⟩

/-- ring.crt.false-product-any-ring.witness step 1. Matrix unit e12. -/
def e12 : upper k := ⟨!![0, 1; 0, 0], rfl⟩

/-- ring.crt.false-product-any-ring.witness step 1. Matrix unit e22. -/
def e22 : upper k := ⟨!![0, 0; 0, 1], rfl⟩

/-- ring.crt.false-product-any-ring.witness step 2. Split the identity. -/
theorem comaximal : I₁ k ⊔ J₂ k = ⊤ := by
  have sum : e22 k + e11 k = 1 := by
    apply Subtype.ext
    change (e22 k).val + (e11 k).val = (1 : Matrix (Fin 2) (Fin 2) k)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e22, e11]
  exact (Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr ⟨_, rfl, _, rfl, sum⟩)

/-- ring.crt.false-product-any-ring.witness step 3. Every entry vanishes. -/
theorem product_zero (m : upper k) (hm : m ∈ I₁ k) (n : upper k) (hn : n ∈ J₂ k) :
    m*n = 0 := by
  change m.val 0 0 = 0 at hm
  change n.val 1 1 = 0 at hn
  have p : m.val 1 0 = 0 := m.property
  have q : n.val 1 0 = 0 := n.property
  apply Subtype.ext
  change m.val*n.val = 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hm, hn, p, q]

/-- ring.crt.false-product-any-ring.witness step 3. Pass to sums. -/
theorem zero_ideal : I₁ k * J₂ k = ⊥ :=
  bot_unique (Ideal.mul_le.mpr fun m hm n hn => product_zero k m hm n hn)

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

/-- ring.crt.false-product-any-ring.witness step 4. A nonzero kernel class. -/
theorem failure :
    e12 k ∈ I₁ k ⊓ J₂ k ∧ e12 k ≠ 0 ∧ mk (I₁ k * J₂ k) (e12 k) ≠ 0 ∧
    (mk (I₁ k) (e12 k), mk (J₂ k) (e12 k)) = 0 ∧
    (∀ f : upper k ⧸ (I₁ k * J₂ k) →+* (upper k ⧸ I₁ k) × (upper k ⧸ J₂ k),
      (∀ r, f (mk _ r) = (mk _ r, mk _ r)) → ¬ Function.Injective f) ∧
    (∃ f : upper k ⧸ (I₁ k * J₂ k) →+* (upper k ⧸ I₁ k) × (upper k ⧸ J₂ k),
      ∀ r, f (mk _ r) = (mk _ r, mk _ r)) ∧
    (¬ ∃ e : upper k ⧸ (I₁ k * J₂ k) ≃+* (upper k ⧸ I₁ k) × (upper k ⧸ J₂ k),
      ∀ r, e (mk _ r) = (mk _ r, mk _ r)) := by
  have mem : e12 k ∈ I₁ k ⊓ J₂ k := ⟨rfl, rfl⟩
  have nz : e12 k ≠ 0 := fun h =>
    one_ne_zero (show (1 : k) = 0 from congrArg (fun m : upper k => m.val 0 1) h)
  have cls : mk (I₁ k * J₂ k) (e12 k) ≠ 0 := by
    intro h
    have p := Ideal.Quotient.eq_zero_iff_mem.mp h
    rw [zero_ideal] at p
    exact nz p
  have pair : (mk (I₁ k) (e12 k), mk (J₂ k) (e12 k)) = 0 :=
    Prod.ext (Ideal.Quotient.eq_zero_iff_mem.mpr mem.1) (Ideal.Quotient.eq_zero_iff_mem.mpr mem.2)
  have bad (f : upper k ⧸ (I₁ k * J₂ k) →+* (upper k ⧸ I₁ k) × (upper k ⧸ J₂ k))
      (hf : ∀ r, f (mk _ r) = (mk _ r, mk _ r)) : ¬ Function.Injective f :=
    fun inj => cls (inj ((hf _).trans (pair.trans (map_zero f).symm)))
  have vanishes (r : upper k) (hr : r ∈ I₁ k * J₂ k) :
      remainder (I₁ k) (J₂ k) r = 0 := by
    rw [zero_ideal] at hr
    exact (congrArg (remainder (I₁ k) (J₂ k)) (show r = 0 from hr)).trans (map_zero _)
  refine ⟨mem, nz, cls, pair, bad, ⟨Ideal.Quotient.lift _ _ vanishes, fun _ => rfl⟩, ?_⟩
  rintro ⟨e, he⟩
  exact bad e.toRingHom he e.injective

/-- ring.crt.false-product-any-ring.witness step 5. Only the upper right entry survives. -/
theorem other_order (m : upper k) (hm : m ∈ I₁ k ⊓ J₂ k) :
    m.val = m.val 0 1 • (e12 k).val ∧ e11 k * m = m := by
  have p : m.val 0 0 = 0 := hm.1
  have q : m.val 1 1 = 0 := hm.2
  have t : m.val 1 0 = 0 := m.property
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [e12, p, q, t]
  · apply Subtype.ext
    change (e11 k).val * m.val = m.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e11, Matrix.mul_apply, Fin.sum_univ_two, q, t]

/-- ring.crt.false-product-any-ring.witness steps 1–5. The reverse order fills the kernel. -/
theorem product_fails :
    (∀ m : upper k, m ∈ I₁ k ↔ m.val 0 0 = 0) ∧
    (∀ m : upper k, m ∈ J₂ k ↔ m.val 1 1 = 0) ∧
    I₁ k ⊔ J₂ k = ⊤ ∧ I₁ k * J₂ k = ⊥ ∧
    e12 k ∈ I₁ k ⊓ J₂ k ∧ e12 k ≠ 0 ∧ mk (I₁ k * J₂ k) (e12 k) ≠ 0 ∧
    (mk (I₁ k) (e12 k), mk (J₂ k) (e12 k)) = 0 ∧
    (∀ f : upper k ⧸ (I₁ k * J₂ k) →+* (upper k ⧸ I₁ k) × (upper k ⧸ J₂ k),
      (∀ r, f (mk _ r) = (mk _ r, mk _ r)) → ¬ Function.Injective f) ∧
    (∃ f : upper k ⧸ (I₁ k * J₂ k) →+* (upper k ⧸ I₁ k) × (upper k ⧸ J₂ k),
      ∀ r, f (mk _ r) = (mk _ r, mk _ r)) ∧
    (¬ ∃ e : upper k ⧸ (I₁ k * J₂ k) ≃+* (upper k ⧸ I₁ k) × (upper k ⧸ J₂ k),
      ∀ r, e (mk _ r) = (mk _ r, mk _ r)) ∧
    e11 k * e12 k = e12 k ∧ (∀ m ∈ I₁ k ⊓ J₂ k, e11 k * m = m) ∧
    I₁ k ⊓ J₂ k = J₂ k * I₁ k := by
  obtain ⟨mem, nz, cls, pair, bad, existsMap, noEquiv⟩ := failure k
  have fixes (m : upper k) (hm : m ∈ I₁ k ⊓ J₂ k) := (other_order k m hm).2
  refine ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, comaximal k, zero_ideal k,
    mem, nz, cls, pair, bad, existsMap, noEquiv, fixes _ mem, fixes, le_antisymm ?_ ?_⟩
  · intro m hm
    rw [← fixes m hm]
    exact Ideal.mul_mem_mul (show e11 k ∈ J₂ k from rfl) hm.1
  · exact Ideal.mul_le.mpr fun y hy x hx =>
      ⟨(I₁ k).mul_mem_left y hx, (J₂ k).mul_mem_right x hy⟩
end

end Arche.Lessons.Rings.Remainders
