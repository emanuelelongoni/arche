import Mathlib

namespace Arche.Lessons.Cosets.DoubleCosetFibres

variable {G : Type*} [Group G]

/-- Source: grp.cosets.double-coset-fibres. Conjugate using the inverse conjugation comap. -/
def overlap (H K : Subgroup G) (g : G) : Subgroup G :=
  H ⊓ K.comap ((MulAut.conj g).symm.toMonoidHom)

/-- Source: grp.cosets.double-coset-fibres. The image of this map is HgK. -/
def productMap (H K : Subgroup G) (g : G) (p : H × K) : G :=
  (p.1 : G) * g * (p.2 : G)

/-- Source: grp.cosets.double-coset-fibres.proof-solve-for-the-overlap, step 1. -/
theorem correction_mem_left {H : Subgroup G} (h h' : H) :
    (h : G)⁻¹ * (h' : G) ∈ H :=
  H.mul_mem (H.inv_mem h.property) h'.property

/-- Source: grp.cosets.double-coset-fibres.proof-solve-for-the-overlap, step 2. -/
theorem correction_conjugate {H K : Subgroup G} (g : G) (p q : H × K)
    (he : productMap H K g p = productMap H K g q) :
    (p.1 : G)⁻¹ * (q.1 : G) = g * ((p.2 : G) * (q.2 : G)⁻¹) * g⁻¹ := by
  calc
    _ = (p.1 : G)⁻¹ * productMap H K g q * ((q.2 : G)⁻¹ * g⁻¹) := by
      unfold productMap
      group
    _ = (p.1 : G)⁻¹ * productMap H K g p * ((q.2 : G)⁻¹ * g⁻¹) := by rw [he]
    _ = _ := by unfold productMap; group

/-- Source: grp.cosets.double-coset-fibres.proof-solve-for-the-overlap, steps 2–3. -/
theorem solveCorrection {H K : Subgroup G} (g : G) (p q : H × K)
    (he : productMap H K g p = productMap H K g q) :
    let x := (p.1 : G)⁻¹ * (q.1 : G)
    x ∈ overlap H K g ∧
      (q.1 : G) = (p.1 : G) * x ∧
      (q.2 : G) = g⁻¹ * x⁻¹ * g * (p.2 : G) := by
  let x := (p.1 : G)⁻¹ * (q.1 : G)
  have hc : x = g * ((p.2 : G) * (q.2 : G)⁻¹) * g⁻¹ :=
    correction_conjugate g p q he
  refine ⟨⟨correction_mem_left p.1 q.1, ?_⟩, ?_, ?_⟩
  · change g⁻¹ * x * g ∈ K
    rw [show g⁻¹ * x * g = (p.2 : G) * (q.2 : G)⁻¹ by rw [hc]; group]
    exact K.mul_mem p.2.property (K.inv_mem q.2.property)
  · group
  · change (q.2 : G) = g⁻¹ * x⁻¹ * g * (p.2 : G)
    rw [hc]
    group

/-- Source: grp.cosets.double-coset-fibres.proof-solve-for-the-overlap, step 4.
Move a pair by an overlap element and keep its product. -/
def move {H K : Subgroup G} (g : G) (p : H × K) (x : overlap H K g) :
    {q : H × K // productMap H K g q = productMap H K g p} := by
  have hx : (x : G) ∈ H := x.property.1
  have hk : g⁻¹ * (x : G)⁻¹ * g ∈ K := ((overlap H K g).inv_mem x.property).2
  refine ⟨(⟨(p.1 : G) * (x : G), H.mul_mem p.1.property hx⟩,
    ⟨g⁻¹ * (x : G)⁻¹ * g * (p.2 : G), K.mul_mem hk p.2.property⟩), ?_⟩
  unfold productMap
  group

/-- Source: grp.cosets.double-coset-fibres.proof-solve-for-the-overlap, step 5.
The first coordinate forces the correction factor. -/
theorem correction_unique (h h' x : G) (he : h' = h * x) : x = h⁻¹ * h' := by
  rw [he]
  group

/-- Source: grp.cosets.double-coset-fibres and
grp.cosets.double-coset-fibres.proof-solve-for-the-overlap, steps 1–5. -/
theorem fibreCharacterisation {H K : Subgroup G} (g : G) (p q : H × K) :
    productMap H K g p = productMap H K g q ↔
      ∃! x : G, x ∈ overlap H K g ∧
        (q.1 : G) = (p.1 : G) * x ∧ (q.2 : G) = g⁻¹ * x⁻¹ * g * (p.2 : G) := by
  constructor
  · intro he
    exact ⟨(p.1 : G)⁻¹ * (q.1 : G), solveCorrection g p q he,
      fun x hx => correction_unique (p.1 : G) (q.1 : G) x hx.2.1⟩
  · rintro ⟨x, ⟨hx, hh, hk⟩, _⟩
    have eq : q = (move g p ⟨x, hx⟩).val :=
      Prod.ext (Subtype.ext hh) (Subtype.ext hk)
    exact ((congrArg (productMap H K g) eq).trans (move g p ⟨x, hx⟩).property).symm

/-- Source: grp.cosets.double-coset-fibres and
grp.cosets.double-coset-fibres.proof-solve-for-the-overlap, step 5.
The inverse sends a pair q to the solved correction p.1⁻¹ * q.1. -/
def fibreThrough {H K : Subgroup G} (g : G) (p : H × K) :
    overlap H K g ≃ {q : H × K // productMap H K g q = productMap H K g p} where
  toFun := move g p
  invFun q := ⟨(p.1 : G)⁻¹ * (q.val.1 : G), (solveCorrection g p q.val q.property.symm).1⟩
  left_inv x := Subtype.ext (correction_unique (p.1 : G) _ (x : G) rfl).symm
  right_inv q := by
    obtain ⟨_, hh, hk⟩ := solveCorrection g p q.val q.property.symm
    exact Subtype.ext (Prod.ext (Subtype.ext hh.symm) (Subtype.ext hk.symm))

/-- Source: grp.cosets.double-coset-fibres.proof-solve-for-the-overlap, steps 5–6.
Choose a product expression for an arbitrary image point and use its fibre equivalence. -/
noncomputable def fibreAt {H K : Subgroup G} (g : G)
    (y : Set.range (productMap H K g)) :
    {q : H × K // productMap H K g q = y} ≃ overlap H K g := by
  let p := Classical.choose y.property
  have hp : productMap H K g p = y := Classical.choose_spec y.property
  rw [← hp]
  exact (fibreThrough g p).symm

/-- Source: grp.order.uniform-fibres and
grp.cosets.double-coset-fibres.proof-solve-for-the-overlap, step 6.
To keep this certificate independently compilable, replay the product-of-fibres
count using Mathlib's sigma equivalences for the same pairing. The family of
fibre equivalences is already available, so no choice from cardinalities is needed. -/
private theorem countByUniformFibres {X Y F : Type*} (f : X → Y)
    (β : (y : Set.range f) → {x // f x = y} ≃ F) :
    Nat.card X = Nat.card (Set.range f) * Nat.card F := by
  let imageMap (x : X) : Set.range f := ⟨f x, ⟨x, rfl⟩⟩
  let relabel (y : Set.range f) : {x // imageMap x = y} ≃ {x // f x = y} :=
    Equiv.subtypeEquivRight fun _ => ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
  have e : X ≃ Set.range f × F :=
    (Equiv.sigmaFiberEquiv imageMap).symm.trans
      (Equiv.sigmaEquivProdOfEquiv fun y => (relabel y).trans (β y))
  simpa only [Nat.card_prod] using Nat.card_congr e

/-- Source: grp.cosets.double-coset-fibres and
grp.cosets.double-coset-fibres.proof-solve-for-the-overlap, step 6.
Only H and K are assumed finite. Return both the product equality and the quotient. -/
theorem finiteSize (H K : Subgroup G) [Finite H] [Finite K] (g : G) :
    Nat.card H * Nat.card K =
        Nat.card (Set.range (productMap H K g)) * Nat.card (overlap H K g) ∧
      Nat.card (Set.range (productMap H K g)) =
        Nat.card H * Nat.card K / Nat.card (overlap H K g) := by
  let : Finite (overlap H K g) :=
    Finite.of_injective (fun x : overlap H K g => (⟨x, x.property.1⟩ : H))
      (fun _ _ h => Subtype.ext (congrArg (fun z : H => (z : G)) h))
  have count := countByUniformFibres (productMap H K g) (fibreAt g)
  rw [Nat.card_prod] at count
  have positive : 0 < Nat.card (overlap H K g) :=
    Finite.card_pos
  exact ⟨count, by rw [count, Nat.mul_div_cancel _ positive]⟩

/-- Source: grp.cosets.false-double-coset-size-divides-order.witness.
Labels 0,1,2 in Fin 3 stand for 1,2,3 in the prose. -/
def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Source: grp.cosets.false-double-coset-size-divides-order.witness. -/
def swap13 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-- Source: grp.cosets.false-double-coset-size-divides-order.witness.
The subgroup generated by (1 2) is exactly the identity and (1 2). -/
theorem mem_swap12_subgroup (p : Equiv.Perm (Fin 3)) :
    p ∈ Subgroup.zpowers swap12 ↔ p = 1 ∨ p = swap12 := by
  have ord : orderOf swap12 = 2 := orderOf_eq_prime (by decide) (by decide)
  rw [mem_zpowers_iff_mem_range_orderOf, ord, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    interval_cases k <;> decide
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩

/-- Source: grp.cosets.false-double-coset-size-divides-order.witness.
The four listed products exhaust the image. -/
theorem swap13_doubleCoset :
    Set.range (productMap (Subgroup.zpowers swap12) (Subgroup.zpowers swap12) swap13) =
      (↑({swap13, swap12 * swap13, swap13 * swap12, swap12 * swap13 * swap12} :
        Finset (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by
  ext p
  simp only [Set.mem_range, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨h, hh⟩, ⟨k, hk⟩⟩, rfl⟩
    rcases (mem_swap12_subgroup h).mp hh with (rfl | rfl) <;>
      rcases (mem_swap12_subgroup k).mp hk with (rfl | rfl) <;> simp [productMap]
  · have one_mem : (1 : Equiv.Perm (Fin 3)) ∈ Subgroup.zpowers swap12 :=
      (Subgroup.zpowers swap12).one_mem
    have swap_mem : swap12 ∈ Subgroup.zpowers swap12 :=
      (mem_swap12_subgroup swap12).mpr (Or.inr rfl)
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(⟨1, one_mem⟩, ⟨1, one_mem⟩), by simp [productMap]⟩
    · exact ⟨(⟨swap12, swap_mem⟩, ⟨1, one_mem⟩), by simp [productMap]⟩
    · exact ⟨(⟨1, one_mem⟩, ⟨swap12, swap_mem⟩), by simp [productMap]⟩
    · exact ⟨(⟨swap12, swap_mem⟩, ⟨swap12, swap_mem⟩), rfl⟩

/-- Source: grp.cosets.false-double-coset-size-divides-order and
grp.cosets.false-double-coset-size-divides-order.witness. The specified four
elements give the failure of divisibility in the permutation group on three letters. -/
theorem swap13_counterexample :
    Nat.card (Set.range (productMap (Subgroup.zpowers swap12) (Subgroup.zpowers swap12)
      swap13)) = 4 ∧ Nat.card (Equiv.Perm (Fin 3)) = 6 ∧ ¬ 4 ∣ (6 : ℕ) := by
  refine ⟨?_, ?_, by decide⟩
  · rw [swap13_doubleCoset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide

/-- Source: grp.cosets.false-double-coset-size-divides-order.
The universal divisibility claim already fails within S3. -/
theorem falseDivisibilityInS3 :
    ¬ ∀ (H K : Subgroup (Equiv.Perm (Fin 3))) (g : Equiv.Perm (Fin 3)),
      Nat.card (Set.range (productMap H K g)) ∣ Nat.card (Equiv.Perm (Fin 3)) := by
  intro divides
  have special := divides (Subgroup.zpowers swap12) (Subgroup.zpowers swap12) swap13
  obtain ⟨coset_size, group_size, not_divides⟩ := swap13_counterexample
  rw [coset_size, group_size] at special
  exact not_divides special

end Arche.Lessons.Cosets.DoubleCosetFibres
