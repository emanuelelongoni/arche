import Arche.Lessons.Rings.WittConclusion
import Arche.Lessons.CertFour.AbFinite.FieldCyclic
import Mathlib.Analysis.Quaternion

/-! Finite groups of nonzero elements of a division ring. If a prime number is zero in the ring,
the sums of the elements form a finite division ring and the group is cyclic. The eight
quaternions `±1, ±i, ±j, ±k` show that it fails in characteristic zero. -/

namespace Arche.Lessons.Next.N3Finite.CyclicAgain
open scoped Quaternion

universe u

section Sums
variable {D : Type u} [DivisionRing D] (G : Subgroup Dˣ) [Fintype G]

/-- The sums `∑ m_g g` with whole numbers `m_g` are closed under differences. -/
def sumsGroup : AddSubgroup D where
  carrier := {x | ∃ m : G → ℤ, x = ∑ g, m g • ((g : Dˣ) : D)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩
    exact ⟨m + m', by simp [add_smul, Finset.sum_add_distrib]⟩
  neg_mem' := by
    rintro _ ⟨m, rfl⟩
    exact ⟨-m, by simp⟩

lemma element_mem (g : G) : ((g : Dˣ) : D) ∈ sumsGroup G := by
  classical
  exact ⟨Pi.single g 1, by simp [Pi.single_apply, ite_smul]⟩

/-- Step 1. The sums form a subring: `1 ∈ G`, and `G` is closed under products. -/
def sums : Subring D where
  __ := sumsGroup G
  one_mem' := element_mem G 1
  mul_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩
    change _ ∈ sumsGroup G
    rw [Finset.sum_mul_sum]
    refine sum_mem fun g _ => sum_mem fun h _ => ?_
    rw [smul_mul_smul_comm]
    exact zsmul_mem (element_mem G (g * h)) _

lemma mem_sums {x : D} : x ∈ sums G ↔ ∃ m : G → ℤ, x = ∑ g, m g • ((g : Dˣ) : D) := Iff.rfl

/-- Step 1. If `p · 1 = 0`, only the coefficients modulo `p` matter. So there are at most
`p ^ |G|` sums. -/
lemma finite_sums {p : ℕ} (hp : p.Prime) (h : (p : D) = 0) :
    Finite (sums G) ∧ Nat.card (sums G) ≤ p ^ Nat.card G := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let f : (G → ZMod p) → sums G := fun m =>
    ⟨∑ g, ((m g).val : ℤ) • ((g : Dˣ) : D), fun g => (m g).val, rfl⟩
  have surj : Function.Surjective f := by
    rintro ⟨_, m, rfl⟩
    refine ⟨fun g => (m g : ZMod p), Subtype.ext (Finset.sum_congr rfl fun g _ => ?_)⟩
    have e : m g = (((m g : ZMod p)).val : ℤ) + p * (m g / p) := by
      rw [ZMod.val_intCast, Int.emod_add_mul_ediv]
    conv_rhs => rw [e]
    rw [add_smul, zsmul_eq_mul _ ((p : ℤ) * (m g / p)), Int.cast_mul, Int.cast_natCast, h, zero_mul, zero_mul,
      add_zero]
  refine ⟨Finite.of_surjective f surj, (Nat.card_le_card_of_surjective f surj).trans ?_⟩
  rw [Nat.card_fun, Nat.card_zmod]

/-- Step 2. In a finite subring of a division ring every nonzero element has an inverse. -/
lemma inverse (R : Subring D) [Finite R] (x : R) (hx : x ≠ 0) : ∃ y : R, x * y = 1 ∧ y * x = 1 := by
  have hx' : (x : D) ≠ 0 := fun e => hx (Subtype.ext e)
  have inj : Function.Injective (fun y : R => x * y) := by
    intro y z hyz
    exact Subtype.ext (mul_left_cancel₀ hx' (congrArg Subtype.val hyz))
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective inj 1
  refine ⟨y, hy, Subtype.ext ?_⟩
  -- `y` is the inverse of `x` in `D`
  have e : (y : D) = (x : D)⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Subtype.val hy)
  change (y : D) * x = 1
  rw [e, inv_mul_cancel₀ hx']

/-- Step 3. The ring of sums commutes, so it is a field that contains the group. -/
lemma cyclic {p : ℕ} (hp : p.Prime) (h : (p : D) = 0) : IsCyclic G := by
  have := (finite_sums G hp h).1
  have unit (x : sums G) (hx : x ≠ 0) : IsUnit x := by
    obtain ⟨y, h1, h2⟩ := inverse (sums G) x hx
    exact ⟨⟨x, y, h1, h2⟩, rfl⟩
  have comm := Arche.Witt.wedderburn unit
  have field : IsField (sums G) := ⟨⟨0, 1, zero_ne_one⟩, comm, fun {x} hx =>
    (inverse (sums G) x hx).imp fun _ => And.left⟩
  let : Field (sums G) := field.toField
  let ι : G →* (sums G)ˣ :=
    { toFun := fun g => ⟨⟨_, element_mem G g⟩, ⟨_, element_mem G g⁻¹⟩,
        Subtype.ext (by simp), Subtype.ext (by simp)⟩
      map_one' := Units.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Units.ext (Subtype.ext rfl) }
  have inj : Function.Injective ι := fun a b hab =>
    Subtype.ext (Units.ext (congrArg (fun v : (sums G)ˣ => ((v : sums G) : D)) hab))
  have := (Arche.Lessons.CertFour.AbFinite.FieldCyclic.by_counting (sums G)).1 ι.range
    inferInstance
  exact isCyclic_of_injective ι.rangeRestrict fun a b hab => inj (congrArg Subtype.val hab)

end Sums

section Quaternions

def I : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def J : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
def K : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- The eight quaternions. -/
def Eight : Set ℍ[ℝ] := {1, -1, I, -I, J, -J, K, -K}

lemma table : I * I = -1 ∧ J * J = -1 ∧ K * K = -1 ∧ I * J = K ∧ J * I = -K ∧ J * K = I ∧
    K * J = -I ∧ K * I = J ∧ I * K = -J := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [I, J, K]

lemma eight_mul {x y : ℍ[ℝ]} (hx : x ∈ Eight) (hy : y ∈ Eight) : x * y ∈ Eight := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := table
  simp only [Eight, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [Eight, h1, h2, h3, h4, h5, h6, h7, h8, h9]

lemma eight_inv {x : ℍ[ℝ]} (hx : x ∈ Eight) : ∃ y ∈ Eight, x * y = 1 := by
  obtain ⟨h1, h2, h3, -⟩ := table
  simp only [Eight, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by simp [Eight], by simp⟩
  · exact ⟨-1, by simp [Eight], by simp⟩
  · exact ⟨-I, by simp [Eight], by simp [h1]⟩
  · exact ⟨I, by simp [Eight], by simp [h1]⟩
  · exact ⟨-J, by simp [Eight], by simp [h2]⟩
  · exact ⟨J, by simp [Eight], by simp [h2]⟩
  · exact ⟨-K, by simp [Eight], by simp [h3]⟩
  · exact ⟨K, by simp [Eight], by simp [h3]⟩

/-- The group of the eight quaternions. -/
def Q : Subgroup ℍ[ℝ]ˣ where
  carrier := {u | (u : ℍ[ℝ]) ∈ Eight}
  one_mem' := by simp [Eight]
  mul_mem' := fun hx hy => by simpa using eight_mul hx hy
  inv_mem' := fun {u} hu => by
    obtain ⟨y, hy, e⟩ := eight_inv hu
    have : ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) = y := Units.inv_eq_of_mul_eq_one_right e
    change _ ∈ Eight
    rwa [this]

lemma eight_card : Eight.ncard = 8 := by
  unfold Eight
  have r1 : ¬ (1 : ℝ) = -1 := by norm_num
  repeat rw [Set.ncard_insert_of_notMem (by simp [I, J, K, Quaternion.ext_iff, r1])]
  simp

lemma q_card : Nat.card Q = 8 := by
  rw [← eight_card, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun u : Q => (⟨u.1, u.2⟩ : Eight)) ⟨?_, ?_⟩)
  · intro a b h
    exact Subtype.ext (Units.ext (congrArg Subtype.val h))
  · rintro ⟨x, hx⟩
    obtain ⟨y, -, e⟩ := eight_inv hx
    exact ⟨⟨Units.mk0 x (left_ne_zero_of_mul_eq_one e), hx⟩, rfl⟩

instance : Finite Q := Nat.finite_of_card_ne_zero (by rw [q_card]; norm_num)

noncomputable instance : Fintype Q := Fintype.ofFinite Q

lemma not_zero {m : ℕ} (hm : 1 ≤ m) : (m : ℍ[ℝ]) ≠ 0 := by
  intro h
  have := congrArg QuaternionAlgebra.re h
  simp at this
  omega

/-- Step 4. `ij = -ji ≠ ji`. -/
lemma not_commuting : ∃ u ∈ Q, ∃ v ∈ Q, ((u : ℍ[ℝ]) = I ∧ (v : ℍ[ℝ]) = J) ∧
    ((u * v : ℍ[ℝ]) = -(v * u)) ∧ u * v ≠ v * u := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := table
  have hI : I ≠ 0 := fun h => by simp [h] at h1
  have hJ : J ≠ 0 := fun h => by simp [h] at h2
  refine ⟨Units.mk0 I hI, ?_, Units.mk0 J hJ, ?_, ⟨rfl, rfl⟩, ?_, ?_⟩
  · change I ∈ Eight; simp [Eight]
  · change J ∈ Eight; simp [Eight]
  · change I * J = -(J * I); rw [h4, h5, neg_neg]
  · intro h
    have e : I * J = J * I := congrArg Units.val h
    rw [h4, h5] at e
    have := congrArg QuaternionAlgebra.imK e
    simp only [K, QuaternionAlgebra.imK_neg] at this
    norm_num at this

/-- Step 4. The sums with whole coefficients are infinitely many. -/
lemma infinite_sums : Infinite (sums Q) := by
  refine Infinite.of_injective (fun n : ℕ => (n : sums Q)) fun a b h => ?_
  have := congrArg (fun x : sums Q => (x : ℍ[ℝ]).re) h
  simpa using this

end Quaternions

/-- x.fld.power.cyclic-again.solution. (a) If `p · 1 = 0` in a division ring for a prime `p`, every
finite subgroup of the group of nonzero elements is cyclic. (b) In the quaternions no multiple
`m · 1` with `m ≥ 1` is `0`. There the eight elements `±1, ±i, ±j, ±k` form a group in which
`ij = -ji ≠ ji`, so it is not cyclic, and the sums `∑ m_g g` of step 1 are infinitely many. -/
theorem cyclic_again :
    (∀ (D : Type u) [DivisionRing D] (G : Subgroup Dˣ) [Finite G] (p : ℕ), p.Prime →
      (p : D) = 0 → IsCyclic G) ∧
    (∀ m : ℕ, 1 ≤ m → (m : ℍ[ℝ]) ≠ 0) ∧
    ∃ G : Subgroup ℍ[ℝ]ˣ, (∀ u : ℍ[ℝ]ˣ, u ∈ G ↔ (u : ℍ[ℝ]) ∈
        ({1, -1, I, -I, J, -J, K, -K} : Set ℍ[ℝ])) ∧ Nat.card G = 8 ∧
      (∃ u ∈ G, ∃ v ∈ G, ((u : ℍ[ℝ]) = I ∧ (v : ℍ[ℝ]) = J) ∧
        ((u * v : ℍ[ℝ]) = -(v * u)) ∧ u * v ≠ v * u) ∧
      ¬ IsCyclic G ∧
      ∃ _ : Fintype G, {x : ℍ[ℝ] | ∃ m : G → ℤ, x = ∑ g, m g • ((g : ℍ[ℝ]ˣ) : ℍ[ℝ])}.Infinite := by
  refine ⟨fun D _ G _ p hp h => ?_, fun m => not_zero, Q, fun u => Iff.rfl, q_card,
    not_commuting, ?_, ?_⟩
  · have := Fintype.ofFinite G
    exact cyclic G hp h
  · intro hc
    obtain ⟨u, hu, v, hv, -, -, ne⟩ := not_commuting
    let := IsCyclic.commGroup (α := Q)
    exact ne (congrArg Subtype.val (mul_comm (⟨u, hu⟩ : Q) ⟨v, hv⟩))
  · exact ⟨inferInstance, Set.infinite_coe_iff.mp infinite_sums⟩

end Arche.Lessons.Next.N3Finite.CyclicAgain
