import Mathlib

/-! Certificate of `x.grp.products.complements-and-splitting.11.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.NoComplementHeisenberg

open Matrix

namespace Exercise60

/-- The integer matrix `M(a,b,c) = [[1,a,c],[0,1,b],[0,0,1]]`. -/
def mat (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, a, c; 0, 1, b; 0, 0, 1]

lemma mat_mul (a b c a' b' c' : ℤ) :
    mat a b c * mat a' b' c' = mat (a + a') (b + b') (c + c' + a * b') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma mat_zero : mat 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

/-- `M(a,b,c)` as a unit of the matrix ring, with explicit inverse. -/
noncomputable def M (a b c : ℤ) : GL (Fin 3) ℤ :=
  ⟨mat a b c, mat (-a) (-b) (a * b - c), by
    rw [mat_mul]
    have h1 : a + -a = 0 := by ring
    have h2 : b + -b = 0 := by ring
    have h3 : c + (a * b - c) + a * (-b) = 0 := by ring
    rw [h1, h2, h3, mat_zero], by
    rw [mat_mul]
    have h1 : -a + a = 0 := by ring
    have h2 : -b + b = 0 := by ring
    have h3 : (a * b - c) + c + (-a) * b = 0 := by ring
    rw [h1, h2, h3, mat_zero]⟩

lemma M_val (a b c : ℤ) : (M a b c : Matrix (Fin 3) (Fin 3) ℤ) = mat a b c := rfl

lemma M_mul (a b c a' b' c' : ℤ) :
    M a b c * M a' b' c' = M (a + a') (b + b') (c + c' + a * b') := by
  apply Units.ext
  exact mat_mul a b c a' b' c'

lemma M_zero : M 0 0 0 = 1 := by
  apply Units.ext
  exact mat_zero

lemma M_inj {a b c a' b' c' : ℤ} (h : M a b c = M a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have hval : (M a b c : Matrix (Fin 3) (Fin 3) ℤ) = (M a' b' c' : Matrix (Fin 3) (Fin 3) ℤ) :=
    congrArg Units.val h
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A 0 1) hval
    simpa [M_val, mat] using this
  · have := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A 1 2) hval
    simpa [M_val, mat] using this
  · have := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A 0 2) hval
    simpa [M_val, mat] using this

/-- The group `G` of all matrices `M(a,b,c)` under multiplication. -/
def Heis : Subgroup (GL (Fin 3) ℤ) where
  carrier := {g | ∃ a b c : ℤ, g = M a b c}
  one_mem' := ⟨0, 0, 0, M_zero.symm⟩
  mul_mem' := by
    rintro g h ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    exact ⟨a + a', b + b', c + c' + a * b', M_mul a b c a' b' c'⟩
  inv_mem' := by
    rintro g ⟨a, b, c, rfl⟩
    refine ⟨-a, -b, a * b - c, ?_⟩
    have hmul : M a b c * M (-a) (-b) (a * b - c) = 1 := by
      rw [M_mul]
      have h1 : a + -a = 0 := by ring
      have h2 : b + -b = 0 := by ring
      have h3 : c + (a * b - c) + a * (-b) = 0 := by ring
      rw [h1, h2, h3, M_zero]
    exact inv_eq_of_mul_eq_one_right hmul

/-- The element `M(a,b,c)` of `Heis`. -/
noncomputable def M_G (a b c : ℤ) : Heis := ⟨M a b c, ⟨a, b, c, rfl⟩⟩

lemma M_G_val (a b c : ℤ) : (M_G a b c : GL (Fin 3) ℤ) = M a b c := rfl

lemma M_G_mul (a b c a' b' c' : ℤ) :
    M_G a b c * M_G a' b' c' = M_G (a + a') (b + b') (c + c' + a * b') :=
  Subtype.ext (M_mul a b c a' b' c')

lemma M_G_inj {a b c a' b' c' : ℤ} (h : M_G a b c = M_G a' b' c') :
    a = a' ∧ b = b' ∧ c = c' :=
  M_inj (congrArg Subtype.val h)

lemma M_G_zero : M_G 0 0 0 = 1 :=
  Subtype.ext M_zero

lemma exists_repr (x : Heis) : ∃ a b c : ℤ, x = M_G a b c := by
  obtain ⟨a, b, c, h⟩ := x.2
  exact ⟨a, b, c, Subtype.ext h⟩

/-- The pair `(a,b)` attached to an element of `Heis`. -/
def ab (x : Heis) : ℤ × ℤ :=
  (((x : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 0 1,
   ((x : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 1 2)

lemma ab_M_G (a b c : ℤ) : ab (M_G a b c) = (a, b) := by
  simp [ab, M_G, M, mat]

/-- The homomorphism `theta : M(a,b,c) ↦ (a,b)` from `Heis` to `ℤ × ℤ`. -/
noncomputable def theta : Heis →* Multiplicative (ℤ × ℤ) where
  toFun x := Multiplicative.ofAdd (ab x)
  map_one' := by
    have h : ab (1 : Heis) = (0, 0) := by
      have h1 : (1 : Heis) = M_G 0 0 0 := M_G_zero.symm
      rw [h1, ab_M_G]
    rw [h]
    rfl
  map_mul' := by
    intro x y
    obtain ⟨a, b, c, rfl⟩ := exists_repr x
    obtain ⟨a', b', c', rfl⟩ := exists_repr y
    rw [M_G_mul, ab_M_G, ab_M_G, ab_M_G]
    rfl

lemma theta_M_G (a b c : ℤ) :
    theta (M_G a b c) = Multiplicative.ofAdd (a, b) := by
  simp [theta, ab_M_G]

lemma theta_surjective : Function.Surjective theta := by
  intro t
  refine ⟨M_G t.toAdd.1 t.toAdd.2 0, ?_⟩
  rw [theta_M_G]
  rfl

/-- The kernel `N = {M(0,0,c)}` of `theta`. -/
noncomputable def N : Subgroup Heis := theta.ker

instance N_normal : N.Normal := theta.normal_ker

lemma mem_N_iff (x : Heis) : x ∈ N ↔ ∃ c : ℤ, x = M_G 0 0 c := by
  constructor
  · intro hx
    rw [show N = theta.ker from rfl, MonoidHom.mem_ker] at hx
    obtain ⟨a, b, c, rfl⟩ := exists_repr x
    rw [theta_M_G] at hx
    have hpair : (a, b) = (0, 0) := by
      have := congrArg Multiplicative.toAdd hx
      simpa using this
    have ha : a = 0 := congrArg Prod.fst hpair
    have hb : b = 0 := congrArg Prod.snd hpair
    subst ha
    subst hb
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    rw [show N = theta.ker from rfl, MonoidHom.mem_ker, theta_M_G]
    rfl

/-- The commutator of the standard preimages of `(1,0)` and `(0,1)`. -/
lemma M_inv_GL (a b c : ℤ) : (M a b c)⁻¹ = M (-a) (-b) (a * b - c) := by
  apply inv_eq_of_mul_eq_one_right
  rw [M_mul]
  have h1 : a + -a = 0 := by ring
  have h2 : b + -b = 0 := by ring
  have h3 : c + (a * b - c) + a * (-b) = 0 := by ring
  rw [h1, h2, h3, M_zero]

lemma commutator_GL (c c' : ℤ) :
    M 1 0 c * M 0 1 c' * (M 1 0 c)⁻¹ * (M 0 1 c')⁻¹ = M 0 0 1 := by
  have h1 : (M 1 0 c)⁻¹ = M (-1) 0 (-c) := by
    rw [M_inv_GL]; norm_num
  have h2 : (M 0 1 c')⁻¹ = M 0 (-1) (-c') := by
    rw [M_inv_GL]; norm_num
  rw [h1, h2, M_mul, M_mul, M_mul]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, mat]
  ring

lemma M_G_inv (a b c : ℤ) : (M_G a b c)⁻¹ = M_G (-a) (-b) (a * b - c) :=
  Subtype.ext (M_inv_GL a b c)

lemma commutator_formula (c c' : ℤ) :
    M_G 1 0 c * M_G 0 1 c' * (M_G 1 0 c)⁻¹ * (M_G 0 1 c')⁻¹ = M_G 0 0 1 := by
  apply Subtype.ext
  exact commutator_GL c c'

lemma M_G_zero_zero_one_ne_one : M_G 0 0 1 ≠ 1 := by
  intro h
  have hgl : (M 0 0 1 : GL (Fin 3) ℤ) = 1 := by
    have h' : (M_G 0 0 1 : GL (Fin 3) ℤ) = ((1 : Heis) : GL (Fin 3) ℤ) :=
      congrArg Subtype.val h
    simpa [M_G_val] using h'
  have hmat : (M 0 0 1 : Matrix (Fin 3) (Fin 3) ℤ) = (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    simpa using congrArg (fun z : GL (Fin 3) ℤ => (z : Matrix (Fin 3) (Fin 3) ℤ)) hgl
  have := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A 0 2) hmat
  simp [M_val, mat] at this

lemma preimage_commutator {x y : Heis}
    (hx : theta x = Multiplicative.ofAdd (1, 0))
    (hy : theta y = Multiplicative.ofAdd (0, 1)) :
    x * y * x⁻¹ * y⁻¹ = M_G 0 0 1 := by
  obtain ⟨a, b, c, rfl⟩ := exists_repr x
  obtain ⟨a', b', c', rfl⟩ := exists_repr y
  rw [theta_M_G] at hx hy
  have hpair : (a, b) = (1, 0) := by
    have := congrArg Multiplicative.toAdd hx
    simpa using this
  have hpair' : (a', b') = (0, 1) := by
    have := congrArg Multiplicative.toAdd hy
    simpa using this
  have ha : a = 1 := congrArg Prod.fst hpair
  have hb : b = 0 := congrArg Prod.snd hpair
  have ha' : a' = 0 := congrArg Prod.fst hpair'
  have hb' : b' = 1 := congrArg Prod.snd hpair'
  subst ha
  subst hb
  subst ha'
  subst hb'
  exact commutator_formula c c'

lemma preimage_not_commute {x y : Heis}
    (hx : theta x = Multiplicative.ofAdd (1, 0))
    (hy : theta y = Multiplicative.ofAdd (0, 1)) :
    x * y ≠ y * x := by
  intro h
  have hc := preimage_commutator hx hy
  have h1 : x * y * x⁻¹ * y⁻¹ = 1 := by
    rw [h]
    group
  rw [hc] at h1
  exact M_G_zero_zero_one_ne_one h1

lemma N_central : ∀ x ∈ N, ∀ g : Heis, x * g = g * x := by
  intro x hx g
  obtain ⟨c, rfl⟩ := (mem_N_iff x).mp hx
  obtain ⟨a, b, c', rfl⟩ := exists_repr g
  rw [M_G_mul, M_G_mul]
  simp only [zero_add, add_zero, zero_mul, mul_zero]
  rw [add_comm c c']

lemma complement_theta_surj {K : Subgroup Heis} (hK : Subgroup.IsComplement' N K) :
    ∀ t : Multiplicative (ℤ × ℤ), ∃ k : K, theta (k : Heis) = t := by
  intro t
  obtain ⟨g, rfl⟩ := theta_surjective t
  obtain ⟨p, hp⟩ := hK.2 g
  have hp' : (p.1 : Heis) * (p.2 : Heis) = g := hp
  refine ⟨p.2, ?_⟩
  have hn : theta (p.1 : Heis) = 1 := by
    have hmem : (p.1 : Heis) ∈ theta.ker := p.1.2
    exact (MonoidHom.mem_ker).mp hmem
  calc theta (p.2 : Heis) = 1 * theta (p.2 : Heis) := by simp
    _ = theta (p.1 : Heis) * theta (p.2 : Heis) := by rw [hn]
    _ = theta ((p.1 : Heis) * (p.2 : Heis)) := by rw [map_mul]
    _ = theta g := by rw [hp']

lemma complement_theta_inj {K : Subgroup Heis} (hK : Subgroup.IsComplement' N K)
    {k : K} (hk : theta (k : Heis) = 1) : k = 1 := by
  have hkN : (k : Heis) ∈ N := by
    show (k : Heis) ∈ theta.ker
    rw [MonoidHom.mem_ker]
    exact hk
  let p : N × K := ⟨⟨(k : Heis), hkN⟩, 1⟩
  let q : N × K := ⟨1, k⟩
  have hp : (p.1 : Heis) * (p.2 : Heis) = (q.1 : Heis) * (q.2 : Heis) := by
    simp [p, q]
  have hpq : p = q := hK.1 hp
  have h2 : p.2 = q.2 := congrArg Prod.snd hpq
  simpa [p, q] using h2.symm

lemma complement_theta_eq {K : Subgroup Heis} (hK : Subgroup.IsComplement' N K)
    {k₁ k₂ : K} (h : theta (k₁ : Heis) = theta (k₂ : Heis)) : k₁ = k₂ := by
  have h1 : theta ((k₁ * k₂⁻¹ : K) : Heis) = 1 := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, h, mul_inv_cancel]
  have h2 : k₁ * k₂⁻¹ = 1 := complement_theta_inj hK h1
  have := congrArg (fun z : K => z * k₂) h2
  simpa using this

lemma complement_abelian {K : Subgroup Heis} (hK : Subgroup.IsComplement' N K)
    (k₁ k₂ : K) : k₁ * k₂ = k₂ * k₁ := by
  apply complement_theta_eq hK
  simp only [Subgroup.coe_mul, map_mul]
  exact mul_comm _ _

lemma complement_mem_M10 {K : Subgroup Heis} (hK : Subgroup.IsComplement' N K) :
    ∃ c : ℤ, M_G 1 0 c ∈ K := by
  obtain ⟨k, hk⟩ := complement_theta_surj hK (Multiplicative.ofAdd (1, 0))
  obtain ⟨a, b, c, hkc⟩ := exists_repr (k : Heis)
  rw [hkc, theta_M_G] at hk
  have hpair : (a, b) = (1, 0) := by
    have := congrArg Multiplicative.toAdd hk
    simpa using this
  have ha : a = 1 := congrArg Prod.fst hpair
  have hb : b = 0 := congrArg Prod.snd hpair
  have hkK : M_G a b c ∈ K := by
    rw [← hkc]
    exact k.2
  rw [ha, hb] at hkK
  exact ⟨c, hkK⟩

lemma complement_mem_M01 {K : Subgroup Heis} (hK : Subgroup.IsComplement' N K) :
    ∃ c : ℤ, M_G 0 1 c ∈ K := by
  obtain ⟨k, hk⟩ := complement_theta_surj hK (Multiplicative.ofAdd (0, 1))
  obtain ⟨a, b, c, hkc⟩ := exists_repr (k : Heis)
  rw [hkc, theta_M_G] at hk
  have hpair : (a, b) = (0, 1) := by
    have := congrArg Multiplicative.toAdd hk
    simpa using this
  have ha : a = 0 := congrArg Prod.fst hpair
  have hb : b = 1 := congrArg Prod.snd hpair
  have hkK : M_G a b c ∈ K := by
    rw [← hkc]
    exact k.2
  rw [ha, hb] at hkK
  exact ⟨c, hkK⟩

lemma no_complement : ¬ ∃ K : Subgroup Heis, Subgroup.IsComplement' N K := by
  rintro ⟨K, hK⟩
  obtain ⟨c, hc⟩ := complement_mem_M10 hK
  obtain ⟨c', hc'⟩ := complement_mem_M01 hK
  let x : K := ⟨M_G 1 0 c, hc⟩
  let y : K := ⟨M_G 0 1 c', hc'⟩
  have hcomm : x * y = y * x := complement_abelian hK x y
  have hcommG : (M_G 1 0 c) * (M_G 0 1 c') = (M_G 0 1 c') * (M_G 1 0 c) := by
    simpa [x, y] using congrArg (fun z : K => (z : Heis)) hcomm
  exact preimage_not_commute (theta_M_G 1 0 c) (theta_M_G 0 1 c') hcommG

lemma no_section :
    ¬ ∃ s : Multiplicative (ℤ × ℤ) →* Heis, theta.comp s = MonoidHom.id _ := by
  rintro ⟨s, hs⟩
  let t₁ : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (1, 0)
  let t₂ : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (0, 1)
  have hx : theta (s t₁) = t₁ := by
    have := congrArg (fun f : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) => f t₁) hs
    simpa using this
  have hy : theta (s t₂) = t₂ := by
    have := congrArg (fun f : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) => f t₂) hs
    simpa using this
  have hcomm : s t₁ * s t₂ = s t₂ * s t₁ := by
    calc s t₁ * s t₂ = s (t₁ * t₂) := (map_mul s t₁ t₂).symm
      _ = s (t₂ * t₁) := congrArg s (mul_comm t₁ t₂)
      _ = s t₂ * s t₁ := map_mul s t₂ t₁
  exact preimage_not_commute hx hy hcomm

end Exercise60

open Exercise60

theorem main :
    -- (C1) the universal assertion in the question is false
    ¬ (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
        Nonempty (G ⧸ N ≃* Multiplicative (ℤ × ℤ)) →
        ∃ K : Subgroup G, Subgroup.IsComplement' N K) ∧
    -- (C2) multiplication formula for the witness matrices
    (∀ a b c a' b' c' : ℤ,
        M a b c * M a' b' c' = M (a + a') (b + b') (c + c' + a * b')) ∧
    -- (C3) theta is the homomorphism M(a,b,c) ↦ (a,b)
    (∀ a b c : ℤ, theta (M_G a b c) = Multiplicative.ofAdd (a, b)) ∧
    -- (C4) theta is surjective onto Z × Z
    Function.Surjective theta ∧
    -- (C5) the kernel of N is {M(0,0,c)}
    (∀ x : Heis, x ∈ N ↔ ∃ c : ℤ, x = M_G 0 0 c) ∧
    -- (C6) N is normal
    N.Normal ∧
    -- (C7) Heis / N ≅ Z × Z
    Nonempty (Heis ⧸ N ≃* Multiplicative (ℤ × ℤ)) ∧
    -- (C8) any complement K is isomorphic to Heis/N and is abelian
    (∀ K : Subgroup Heis, Subgroup.IsComplement' N K →
        Nonempty (K ≃* (Heis ⧸ N)) ∧
        ∀ k₁ k₂ : K, k₁ * k₂ = k₂ * k₁) ∧
    -- (C9) any complement meets every coset of N and contains M(1,0,c), M(0,1,c')
    (∀ K : Subgroup Heis, Subgroup.IsComplement' N K →
        (∀ g : Heis, ∃ k : K, ∃ n ∈ N, n * (k : Heis) = g) ∧
        ∃ c c' : ℤ, M_G 1 0 c ∈ K ∧ M_G 0 1 c' ∈ K) ∧
    -- (C10) the two products
    (∀ c c' : ℤ,
        M_G 1 0 c * M_G 0 1 c' = M_G 1 1 (c + c' + 1) ∧
        M_G 0 1 c' * M_G 1 0 c = M_G 1 1 (c + c')) ∧
    -- (C11) the two products are unequal
    (∀ c c' : ℤ, M_G 1 1 (c + c' + 1) ≠ M_G 1 1 (c + c')) ∧
    -- (C12) N has no complement
    (¬ ∃ K : Subgroup Heis, Subgroup.IsComplement' N K) ∧
    -- (C13) images of the basis under any homomorphism commute
    (∀ s : Multiplicative (ℤ × ℤ) →* Heis,
        s (Multiplicative.ofAdd (1, 0)) * s (Multiplicative.ofAdd (0, 1)) =
        s (Multiplicative.ofAdd (0, 1)) * s (Multiplicative.ofAdd (1, 0))) ∧
    -- (C14) there is no homomorphic section
    (¬ ∃ s : Multiplicative (ℤ × ℤ) →* Heis, theta.comp s = MonoidHom.id _) ∧
    -- (C15) commutator of standard preimages
    (∀ c c' : ℤ,
        M_G 1 0 c * M_G 0 1 c' * (M_G 1 0 c)⁻¹ * (M_G 0 1 c')⁻¹ = M_G 0 0 1) ∧
    -- (C16) commutator for arbitrary preimages of the basis
    (∀ x y : Heis, theta x = Multiplicative.ofAdd (1, 0) →
        theta y = Multiplicative.ofAdd (0, 1) →
        x * y * x⁻¹ * y⁻¹ = M_G 0 0 1) ∧
    -- (C17) M(0,0,1) ≠ 1
    M_G 0 0 1 ≠ 1 ∧
    -- (C18) N is central
    (∀ x ∈ N, ∀ g : Heis, x * g = g * x) := by
  have hq : Nonempty (Heis ⧸ N ≃* Multiplicative (ℤ × ℤ)) :=
    ⟨QuotientGroup.quotientKerEquivOfSurjective theta theta_surjective⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro huniv
    exact no_complement (huniv Heis N hq)
  · intro a b c a' b' c'
    exact M_mul a b c a' b' c'
  · intro a b c
    exact theta_M_G a b c
  · exact theta_surjective
  · exact mem_N_iff
  · exact N_normal
  · exact hq
  · intro K hK
    constructor
    · exact ⟨(Subgroup.IsComplement'.symm hK).QuotientMulEquiv.symm⟩
    · intro k₁ k₂
      exact complement_abelian hK k₁ k₂
  · intro K hK
    refine ⟨?_, ?_⟩
    · intro g
      obtain ⟨p, hp⟩ := hK.2 g
      have hp' : (p.1 : Heis) * (p.2 : Heis) = g := hp
      exact ⟨p.2, p.1, p.1.2, hp'⟩
    · obtain ⟨c, hc⟩ := complement_mem_M10 hK
      obtain ⟨c', hc'⟩ := complement_mem_M01 hK
      exact ⟨c, c', hc, hc'⟩
  · intro c c'
    constructor
    · rw [M_G_mul]
      simp only [add_zero, zero_add, mul_one]
    · rw [M_G_mul]
      simp only [zero_add, add_zero, mul_zero]
      rw [add_comm c' c]
  · intro c c' h
    have hc := (M_G_inj h).2.2
    omega
  · exact no_complement
  · intro s
    calc s (Multiplicative.ofAdd (1, 0)) * s (Multiplicative.ofAdd (0, 1))
        = s (Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1)) :=
          (map_mul s _ _).symm
      _ = s (Multiplicative.ofAdd (0, 1) * Multiplicative.ofAdd (1, 0)) :=
          congrArg s (mul_comm _ _)
      _ = s (Multiplicative.ofAdd (0, 1)) * s (Multiplicative.ofAdd (1, 0)) :=
          map_mul s _ _
  · exact no_section
  · intro c c'
    exact commutator_formula c c'
  · intro x y hx hy
    exact preimage_commutator hx hy
  · exact M_G_zero_zero_one_ne_one
  · exact N_central

end Arche.Lessons.EasyPieces.NoComplementHeisenberg
