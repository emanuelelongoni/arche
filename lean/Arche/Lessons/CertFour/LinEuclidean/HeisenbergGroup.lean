import Mathlib

namespace Arche.Lessons.CertFour.LinEuclidean.HeisenbergGroup
open Matrix
open scoped commutatorElement

variable {R : Type*} [CommRing R]

/-- The matrix with rows `(1, a, c)`, `(0, 1, b)`, `(0, 0, 1)`. -/
def tri (a b c : R) : Matrix (Fin 3) (Fin 3) R := !![1, a, c; 0, 1, b; 0, 0, 1]

/-- Multiply two matrices once. -/
lemma tri_mul (a b c a' b' c' : R) :
    tri a b c * tri a' b' c' = tri (a + a') (b + b') (c + c' + a * b') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tri, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma tri_zero : tri (0 : R) 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tri]

lemma tri_inv_right (a b c : R) : tri a b c * tri (-a) (-b) (-c + a * b) = 1 := by
  rw [tri_mul, ← tri_zero]; congr 1 <;> ring

lemma tri_inv_left (a b c : R) : tri (-a) (-b) (-c + a * b) * tri a b c = 1 := by
  rw [tri_mul, ← tri_zero]; congr 1 <;> ring

/-- `(a, b, c)` as an invertible matrix. -/
def unit (a b c : R) : GL (Fin 3) R :=
  ⟨tri a b c, tri (-a) (-b) (-c + a * b), tri_inv_right a b c, tri_inv_left a b c⟩

/-- The Heisenberg group `H(R)`: the matrices with rows `(1, a, c)`, `(0, 1, b)`, `(0, 0, 1)`, under
matrix multiplication. -/
def heis (R : Type*) [CommRing R] : Subgroup (GL (Fin 3) R) where
  carrier := {g | ∃ a b c, (g : Matrix (Fin 3) (Fin 3) R) = tri a b c}
  mul_mem' := by
    rintro g h ⟨a, b, c, hg⟩ ⟨a', b', c', hh⟩
    exact ⟨_, _, _, by rw [Units.val_mul, hg, hh, tri_mul]⟩
  one_mem' := ⟨0, 0, 0, by rw [tri_zero]; rfl⟩
  inv_mem' := by
    rintro g ⟨a, b, c, hg⟩
    have : g = unit a b c := Units.ext hg
    exact ⟨_, _, _, by rw [this]; rfl⟩

/-- The element `(a, b, c)` of `H(R)`. -/
def el (a b c : R) : heis R := ⟨unit a b c, a, b, c, rfl⟩

lemma coe_el (a b c : R) : ((el a b c : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = tri a b c := rfl

lemma ext_el {g h : heis R}
    (e : ((g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = ((h : GL (Fin 3) R) : Matrix _ _ R)) :
    g = h := Subtype.ext (Units.ext e)

lemma exists_el (g : heis R) : ∃ a b c, g = el a b c :=
  let ⟨a, b, c, h⟩ := g.2; ⟨a, b, c, ext_el h⟩

lemma el_inj {a b c a' b' c' : R} : el a b c = el a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h : tri a b c = tri a' b' c' :=
      congrArg (fun g : heis R => ((g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)) h
    exact ⟨by simpa [tri] using congrFun (congrFun h 0) 1,
      by simpa [tri] using congrFun (congrFun h 1) 2, by simpa [tri] using congrFun (congrFun h 0) 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- The product rule. -/
lemma el_mul (a b c a' b' c' : R) :
    el a b c * el a' b' c' = el (a + a') (b + b') (c + c' + a * b') :=
  ext_el (tri_mul a b c a' b' c')

lemma el_one : (1 : heis R) = el 0 0 0 := ext_el tri_zero.symm

lemma el_inv (a b c : R) : (el a b c)⁻¹ = el (-a) (-b) (-c + a * b) := ext_el rfl

/-- `(0, 0, d)` commutes with everything. -/
lemma el_central (d a b c : R) : el 0 0 d * el a b c = el a b c * el 0 0 d := by
  rw [el_mul, el_mul, el_inj]; refine ⟨?_, ?_, ?_⟩ <;> ring

/-- `g h = (0, 0, ab' - a'b) h g`, so that is the commutator. -/
lemma el_comm (a b c a' b' c' : R) :
    ⁅el a b c, el a' b' c'⁆ = el 0 0 (a * b' - a' * b) := by
  have h : el a b c * el a' b' c' = el 0 0 (a * b' - a' * b) * (el a' b' c' * el a b c) := by
    rw [el_mul, el_mul, el_mul, el_inj]; refine ⟨?_, ?_, ?_⟩ <;> ring
  rw [commutatorElement_def, h]; group

/-- The set of the `(0, 0, c)` is a subgroup. -/
def corner (R : Type*) [CommRing R] : Subgroup (heis R) where
  carrier := {g | ∃ c, g = el 0 0 c}
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, by rw [el_mul, el_inj]; simp⟩
  one_mem' := ⟨0, el_one⟩
  inv_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨-c, by rw [el_inv, el_inj]; simp⟩

lemma mem_corner {g : heis R} : g ∈ corner R ↔ ∃ c, g = el 0 0 c := Iff.rfl

lemma center_eq : Subgroup.center (heis R) = corner R := by
  ext g
  rw [Subgroup.mem_center_iff, mem_corner]
  constructor
  · intro h
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    have key (a' b' : R) : a * b' - a' * b = 0 := by
      have e := el_comm a b c a' b' 0
      rw [commutatorElement_eq_one_iff_mul_comm.2 (h _).symm, el_one, el_inj] at e
      exact e.2.2.symm
    have hb : b = 0 := by simpa using key 1 0
    have ha : a = 0 := by simpa using key 0 1
    exact ⟨c, by rw [ha, hb]⟩
  · rintro ⟨d, rfl⟩ h
    obtain ⟨a, b, c, rfl⟩ := exists_el h
    exact (el_central d a b c).symm

lemma commutator_eq : commutator (heis R) = corner R := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    obtain ⟨a', b', c', rfl⟩ := exists_el h
    exact ⟨_, el_comm ..⟩
  · rintro _ ⟨c, rfl⟩
    have : el 0 0 c = ⁅el (1 : R) 0 0, el 0 c 0⁆ := by rw [el_comm, el_inj]; simp
    rw [this]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- `(a, b, c) ↦ (a, b)`. -/
def proj (R : Type*) [CommRing R] : heis R →* Multiplicative (R × R) where
  toFun g := .ofAdd ((g : GL (Fin 3) R).1 0 1, (g : GL (Fin 3) R).1 1 2)
  map_one' := by simp
  map_mul' g h := by
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    obtain ⟨a', b', c', rfl⟩ := exists_el h
    rw [el_mul, coe_el, coe_el, coe_el, ← ofAdd_add]
    simp [tri]

lemma proj_el (a b c : R) : proj R (el a b c) = .ofAdd (a, b) := by
  change Multiplicative.ofAdd (tri a b c 0 1, tri a b c 1 2) = _
  simp [tri]

lemma proj_surjective : Function.Surjective (proj R) := fun p =>
  ⟨el p.toAdd.1 p.toAdd.2 0, proj_el _ _ _⟩

lemma proj_ker : (proj R).ker = corner R := by
  ext g
  obtain ⟨a, b, c, rfl⟩ := exists_el g
  rw [MonoidHom.mem_ker, proj_el, mem_corner, ofAdd_eq_one, Prod.mk_eq_zero]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨d, h⟩
    exact ⟨(el_inj.1 h).1, (el_inj.1 h).2.1⟩

/-- grp.linear.heisenberg-group.proof-multiply-triples -/
theorem tripleLaws (R : Type*) [CommRing R] :
    -- `H(R)`, a subgroup of the invertible matrices, consists of the matrices `(a, b, c)`
    (∀ g : GL (Fin 3) R, g ∈ heis R ↔
      ∃ a b c, (g : Matrix (Fin 3) (Fin 3) R) = !![1, a, c; 0, 1, b; 0, 0, 1]) ∧
    (∀ a b c : R, ((el a b c : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      !![1, a, c; 0, 1, b; 0, 0, 1]) ∧
    -- identity, product, inverse, commutator
    (1 : heis R) = el 0 0 0 ∧
    (∀ a b c a' b' c' : R, el a b c * el a' b' c' = el (a + a') (b + b') (c + c' + a * b')) ∧
    (∀ a b c : R, (el a b c)⁻¹ = el (-a) (-b) (-c + a * b)) ∧
    (∀ a b c a' b' c' : R, ⁅el a b c, el a' b' c'⁆ = el 0 0 (a * b' - a' * b)) ∧
    -- centre and derived subgroup
    (∀ g : heis R, g ∈ Subgroup.center (heis R) ↔ ∃ c, g = el 0 0 c) ∧
    (∀ g : heis R, g ∈ commutator (heis R) ↔ ∃ c, g = el 0 0 c) ∧
    -- the quotient
    ∃ π : heis R →* Multiplicative (R × R), (∀ a b c, π (el a b c) = .ofAdd (a, b)) ∧
      Function.Surjective π ∧ π.ker = Subgroup.center (heis R) ∧
      ∃ e : heis R ⧸ Subgroup.center (heis R) ≃* Multiplicative (R × R), ∀ g : heis R, e g = π g := by
  refine ⟨fun _ => Iff.rfl, fun _ _ _ => rfl, el_one, el_mul, el_inv, el_comm,
    fun g => by rw [center_eq]; rfl, fun g => by rw [commutator_eq]; rfl,
    proj R, proj_el, proj_surjective, proj_ker.trans center_eq.symm, ?_⟩
  have hk : Subgroup.center (heis R) = (proj R).ker := center_eq.trans proj_ker.symm
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective (proj R) proj_surjective), fun g => rfl⟩

end Arche.Lessons.CertFour.LinEuclidean.HeisenbergGroup
