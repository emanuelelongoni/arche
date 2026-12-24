import Arche.Lessons.RootSystems.Extended
import Arche.Lessons.Induction.Support
import Arche.Lessons.Characters.DegreeDivides

/-!
`grp.root-systems.mckay.proof`: the McKay graph of a finite subgroup of `SU(2)` with more than one
element. The set `Irr ℂ G` of irreducible characters and the pairing
`pr a b = |G|⁻¹ ∑ a(g) b(g⁻¹)`, which is the usual inner product for characters, are those of
`Arche.Lessons.Induction.Support`.
-/
noncomputable section
namespace Arche.Lessons.RootSystems.McKay
open Representation Module Matrix
open Arche.Lessons.Induction.Support
open Arche.Lessons.RootSystems.Dynkin Arche.Lessons.RootSystems.Extended
open scoped Classical
/-- The order of the group: `n + 1`, `4 (n - 2)`, `24`, `48`, `120`. Here `n = k + 1` for `Ã_n` and
`n = k + 4` for `D̃_n`. -/
def order : Ext → ℕ
  | .A k => (k + 1) + 1
  | .D k => 4 * ((k + 4) - 2)
  | .E6 => 24
  | .E7 => 48
  | .E8 => 120

lemma order_eq : ∀ g : Ext, ∑ i, g.δ i ^ 2 = order g
  | .A k => by
      change ∑ i : Fin (k+1+1), 1 ^ 2 = _
      simp [order]
  | .D k => by
      change ∑ i : Fin (k+1) ⊕ (Fin 2 ⊕ Fin 2), (Sum.elim (fun _ => 2) (fun _ => 1) i) ^ 2 = _
      simp [Fintype.sum_sum_type, order]; omega
  | .E6 => by decide +kernel
  | .E7 => by decide +kernel
  | .E8 => by decide +kernel

attribute [local instance 2000] Fintype.ofFinite

section general
variable {G : Type*} [Group G] [Finite G]

/-! ### The known facts about characters -/

/-- The character of the regular representation. -/
def reg (G : Type*) [Group G] [Finite G] : G → ℂ := ind (⊥ : Subgroup G).subtype 1

lemma reg_mem : reg G ∈ Chars ℂ G := chars_ind _ chars_one

omit [Finite G] in
lemma chars_conj {f : G → ℂ} (hf : f ∈ Chars ℂ G) (g x : G) : f (g * x * g⁻¹) = f x := by
  obtain ⟨n, ρ, rfl⟩ := hf
  exact ρ.char_conj x g

lemma pr_reg {f : G → ℂ} (hf : f ∈ Chars ℂ G) : pr (reg G) f = f 1 := by
  rw [reg, reciprocity _ _ _ (chars_conj hf)]
  have h : ((default : (⊥ : Subgroup G)) : G) = 1 := Subgroup.mem_bot.mp (default : (⊥ : Subgroup G)).2
  simp [pr, h]

lemma pr_sum {ι : Type*} (F : Finset ι) (a : ι → G → ℂ) (b : G → ℂ) :
    pr (∑ s ∈ F, a s) b = ∑ s ∈ F, pr (a s) b := by
  induction F using Finset.induction_on with
  | empty => simp [pr]
  | insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pr_add, ih]

lemma pr_orth {a b : G → ℂ} (ha : a ∈ Irr ℂ G) (hb : b ∈ Irr ℂ G) (h : a ≠ b) : pr a b = 0 := by
  obtain ⟨n, ρ, _, rfl⟩ := ha
  obtain ⟨m, σ, _, rfl⟩ := hb
  exact pr_ne σ ρ h

/-- There are finitely many irreducible characters. -/
instance : Finite (Irr ℂ G) := by
  obtain ⟨n, ρ, hρ⟩ := reg_mem (G := G)
  obtain ⟨k, S, hS, h⟩ := splitChars ρ
  refine Set.Finite.subset (Set.finite_range fun i => (S i).toRepresentation.character) ?_
  intro f hf
  by_contra hne
  have h0 : pr (reg G) f = 0 := by
    rw [← hρ, h, pr_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hS i
    exact pr_orth (irr_mem _) hf fun e => hne ⟨i, e⟩
  rw [pr_reg (irr_sub hf)] at h0
  obtain ⟨d, hd, e⟩ := irr_one hf
  rw [e] at h0
  have : d = 0 := by exact_mod_cast h0
  omega

/-- A character is the sum of the irreducible characters with their multiplicities. -/
lemma decompose {a : G → ℂ} (ha : a ∈ Chars ℂ G) :
    a = ∑ f : Irr ℂ G, pr a f.1 • f.1 := by
  obtain ⟨n, ρ, rfl⟩ := ha
  obtain ⟨k, S, hS, h⟩ := splitChars ρ
  have one : ∀ s : Irr ℂ G, s.1 = ∑ f : Irr ℂ G, pr s.1 f.1 • f.1 := fun s => by
    rw [Finset.sum_eq_single s]
    · rw [pr_self s.2, one_smul]
    · intro b _ hb
      rw [pr_orth s.2 b.2 fun e => hb (Subtype.ext e.symm), zero_smul]
    · simp
  rw [h]
  have := fun i => one ⟨_, (have := hS i; irr_mem (S i).toRepresentation)⟩
  simp only [pr_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => this i

lemma pr_nat {a b : G → ℂ} (ha : a ∈ Chars ℂ G) (hb : b ∈ Chars ℂ G) : ∃ n : ℕ, pr a b = n := by
  obtain ⟨n, ρ, rfl⟩ := ha
  obtain ⟨m, σ, rfl⟩ := hb
  exact ⟨_, pr_char σ ρ⟩

/-- The degree of an irreducible character. -/
def deg (i : Irr ℂ G) : ℕ := (irr_one i.2).choose
omit [Finite G] in
lemma deg_pos (i : Irr ℂ G) : 1 ≤ deg i := (irr_one i.2).choose_spec.1
omit [Finite G] in
lemma deg_eq (i : Irr ℂ G) : i.1 1 = deg i := (irr_one i.2).choose_spec.2

/-- `∑ d_i² = |G|`. -/
lemma sum_sq : ∑ i : Irr ℂ G, deg i ^ 2 = Nat.card G := by
  have h := congrFun (decompose (reg_mem (G := G))) 1
  rw [Finset.sum_apply] at h
  have h1 : reg G 1 = Nat.card G := by
    rw [reg, ind_one _ (Subgroup.subtype_injective _)]; simp
  rw [h1] at h
  have h2 : ∀ i : Irr ℂ G, (pr (reg G) i.1 • i.1) 1 = (deg i : ℂ) ^ 2 := fun i => by
    rw [Pi.smul_apply, pr_reg (irr_sub i.2), deg_eq, smul_eq_mul, sq]
  simp only [h2] at h
  exact_mod_cast h.symm

lemma one_irr : (1 : G → ℂ) ∈ Irr ℂ G :=
  irr_of_norm (AddSubgroup.subset_closure chars_one) (by simp [pr]) (n := 1) (by simp)

/-- The trivial character. -/
def triv : Irr ℂ G := ⟨1, one_irr⟩

lemma deg_triv : deg (triv : Irr ℂ G) = 1 := by
  have := deg_eq (triv : Irr ℂ G)
  simp only [triv, Pi.one_apply] at this
  exact_mod_cast this.symm

lemma deg_dvd (i : Irr ℂ G) : deg i ∣ Nat.card G := by
  obtain ⟨n, ρ, _, h⟩ := i.2
  have h1 := Characters.DegreeDivides.degreeDivides ρ
  have h2 := deg_eq i
  rw [← h, char_one] at h2
  have h3 : finrank ℂ (Fin n → ℂ) = deg i := by exact_mod_cast h2
  rwa [h3] at h1

omit [Finite G] in
/-- A character of degree `1` is multiplicative. -/
lemma lin_mul (i : Irr ℂ G) (h : deg i = 1) (x y : G) : i.1 (x * y) = i.1 x * i.1 y := by
  obtain ⟨n, ρ, _, e⟩ := i.2
  have h2 := deg_eq i
  rw [← e, char_one, h] at h2
  have h3 : finrank ℂ (Fin n → ℂ) = 1 := by exact_mod_cast h2
  obtain ⟨L, hL⟩ := lin_of_degree ρ h3
  rw [← e, ← hL]
  simp only [character, map_mul]
  have t : ∀ T : End ℂ ℂ, LinearMap.trace ℂ ℂ T = T 1 := fun T => by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Basis.singleton Unit ℂ)]
    simp [Matrix.trace, LinearMap.toMatrix_apply]
  rw [t, t, t, mul_apply_eq_comp]
  conv_lhs => rw [show L y 1 = L y 1 • (1:ℂ) by simp, map_smul, smul_eq_mul, mul_comm]

end general

/-! ### The group `SU(2)` -/

abbrev SU2 := specialUnitaryGroup (Fin 2) ℂ

lemma coe_inv' (g : SU2) : ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = adjugate g.1 := by
  have h1 : (g⁻¹ : SU2).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have h2 : g.1 * adjugate g.1 = 1 := by
    rw [mul_adjugate, (mem_specialUnitaryGroup_iff.mp g.2).2, one_smul]
  calc _ = (g⁻¹ : SU2).1 * (g.1 * adjugate g.1) := by rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

lemma trace_inv (g : SU2) : ((g⁻¹ : SU2).1).trace = g.1.trace := by
  rw [coe_inv', adjugate_fin_two]; simp [Matrix.trace, add_comm]

/-- `tr(g²) = tr(g)² - 2`, since the two eigenvalues have the product `1`. -/
lemma trace_sq (g : SU2) : ((g * g : SU2).1).trace = g.1.trace ^ 2 - 2 := by
  have h := (mem_specialUnitaryGroup_iff.mp g.2).2
  rw [det_fin_two] at h
  change (g.1 * g.1).trace = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -2 * h

/-- An element with trace `2` is the identity. -/
lemma eq_one_of_trace (g : SU2) (h : g.1.trace = 2) : g = 1 := by
  have hs : star g.1 = adjugate g.1 := coe_inv' g
  have hd := (mem_specialUnitaryGroup_iff.mp g.2).2
  rw [det_fin_two] at hd
  rw [adjugate_fin_two] at hs
  have h00 := congrFun (congrFun hs 0) 0
  have h01 := congrFun (congrFun hs 1) 0
  simp [Matrix.star_apply] at h00 h01
  rw [Matrix.trace, Fin.sum_univ_two] at h
  simp only [Matrix.diag] at h
  rw [← h00] at h hd
  have h10 : g.1 1 0 = - (starRingEnd ℂ) (g.1 0 1) := by rw [h01]; ring
  rw [h10] at hd
  have re : (g.1 0 0).re = 1 := by
    have := congrArg Complex.re h
    simp at this; linarith
  have nm : (g.1 0 0).re ^ 2 + (g.1 0 0).im ^ 2 + (g.1 0 1).re ^ 2 + (g.1 0 1).im ^ 2 = 1 := by
    have := congrArg Complex.re hd
    simp at this; linarith
  rw [re] at nm
  have i0 : (g.1 0 0).im = 0 := by nlinarith [sq_nonneg (g.1 0 0).im, sq_nonneg (g.1 0 1).re, sq_nonneg (g.1 0 1).im]
  have r1 : (g.1 0 1).re = 0 := by nlinarith [sq_nonneg (g.1 0 0).im, sq_nonneg (g.1 0 1).re, sq_nonneg (g.1 0 1).im]
  have i1 : (g.1 0 1).im = 0 := by nlinarith [sq_nonneg (g.1 0 0).im, sq_nonneg (g.1 0 1).re, sq_nonneg (g.1 0 1).im]
  have a : g.1 0 0 = 1 := Complex.ext re i0
  have b : g.1 0 1 = 0 := Complex.ext r1 i1
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using a
  · simpa using b
  · simp [h10, b]
  · simp [← h00, a]

/-- An element of order `2` is `-e`. -/
lemma eq_neg_one (g : SU2) (h : g * g = 1) (h1 : g ≠ 1) : g.1 = -1 := by
  have hi : g⁻¹ = g := inv_eq_of_mul_eq_one_left h
  have ha := coe_inv' g
  rw [hi, adjugate_fin_two] at ha
  have hd := (mem_specialUnitaryGroup_iff.mp g.2).2
  rw [det_fin_two] at hd
  have h00 : g.1 0 0 = g.1 1 1 := by simpa using congrFun (congrFun ha 0) 0
  have h01 : g.1 0 1 = 0 := by
    have : g.1 0 1 = - g.1 0 1 := by simpa using congrFun (congrFun ha 0) 1
    linear_combination this / 2
  have h10 : g.1 1 0 = 0 := by
    have : g.1 1 0 = - g.1 1 0 := by simpa using congrFun (congrFun ha 1) 0
    linear_combination this / 2
  rw [← h00, h01, zero_mul, sub_zero, ← sq] at hd
  rcases sq_eq_one_iff.mp hd with h2 | h2
  · exfalso; apply h1; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, ← h00, h2]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, ← h00, h2]

variable (G : Subgroup SU2)

/-- The representation on `ℂ²`. -/
def std : Representation ℂ G (Fin 2 → ℂ) where
  toFun g := g.1.1.mulVecLin
  map_one' := by simp; rfl
  map_mul' g h := by simp; rfl

/-- Its character. -/
def χ (g : G) : ℂ := g.1.1.trace

lemma χ_eq : (std G).character = χ G := by
  funext g
  simp only [character, std, MonoidHom.coe_mk, OneHom.coe_mk, χ]
  exact Matrix.trace_mulVecLin_eq _

lemma χ_mem : χ G ∈ Chars ℂ G := by rw [← χ_eq]; exact char_mem _
lemma χ_one : χ G 1 = 2 := by simp [χ]

variable [Finite G]

lemma exists_mult (i j : Irr ℂ G) : ∃ n : ℕ, pr (χ G * i.1) j.1 = n :=
  pr_nat (chars_mul (χ_mem G) (irr_sub i.2)) (irr_sub j.2)

/-- The McKay graph: `mult G i j` is the multiplicity of `j` in `χ i`. -/
def mult (i j : Irr ℂ G) : ℕ := (exists_mult G i j).choose
lemma mult_eq (i j : Irr ℂ G) : pr (χ G * i.1) j.1 = mult G i j := (exists_mult G i j).choose_spec

/-- `χ χ_i = ∑ m_{ij} χ_j`. This describes the multiplicities. -/
theorem mult_sum (i : Irr ℂ G) : χ G * i.1 = ∑ j, (mult G i j : ℂ) • j.1 := by
  simp only [← mult_eq]
  exact decompose (chars_mul (χ_mem G) (irr_sub i.2))

/-- Step 1: `m_{ij} = m_{ji}`. -/
lemma mult_symm (i j : Irr ℂ G) : mult G i j = mult G j i := by
  have h : pr (χ G * i.1) j.1 = pr i.1 (χ G * j.1) := by
    unfold pr
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have : χ G g⁻¹ = χ G g := trace_inv g.1
    simp only [Pi.mul_apply, this]
    ring
  rw [pr_symm i.1, mult_eq, mult_eq] at h
  exact_mod_cast h

/-- Step 2, the case `-e ∈ G`. -/
lemma mult_self_of_neg (c : G) (hc : c.1.1 = -1) (i : Irr ℂ G) : pr (χ G * i.1) i.1 = 0 := by
  have hχ : ∀ g, χ G (c * g) = - χ G g := fun g => by
    change (c.1.1 * g.1.1).trace = _
    rw [hc]; simp [χ]
  have cc : c * c = 1 := by
    apply Subtype.ext; apply Subtype.ext
    change c.1.1 * c.1.1 = 1
    rw [hc]; simp
  have comm : ∀ g, c * g = g * c := fun g => by
    apply Subtype.ext; apply Subtype.ext
    change c.1.1 * g.1.1 = g.1.1 * c.1.1
    rw [hc]; simp
  -- `-e` acts as a number `ε` with `ε² = 1`
  obtain ⟨n, ρ, _, hρ⟩ := i.2
  let T : IntertwiningMap ρ ρ := ⟨ρ c, fun g => by
    change ρ c * ρ g = ρ g * ρ c
    rw [← map_mul, ← map_mul, comm]⟩
  obtain ⟨ε, hε⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 T
  have e : ρ c = ε • (1 : End ℂ (Fin n → ℂ)) := congrArg IntertwiningMap.toLinearMap hε.symm
  have hi : ∀ g, i.1 (c * g) = ε * i.1 g := fun g => by
    rw [← hρ, character, map_mul, e, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]; rfl
  have e2 : ε * ε = 1 := by
    have h1 := hi (c * 1)
    rw [← mul_assoc, cc, hi, one_mul, ← mul_assoc] at h1
    have h2 : i.1 1 ≠ 0 := by
      rw [deg_eq]; exact_mod_cast (Nat.pos_iff_ne_zero.mp (deg_pos i))
    exact mul_right_cancel₀ h2 (by rw [one_mul]; exact h1.symm)
  -- replace `g` by `-g`
  have key : ∑ g : G, (χ G * i.1) g * i.1 g⁻¹ = - ∑ g : G, (χ G * i.1) g * i.1 g⁻¹ := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft c)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : (c * g)⁻¹ = c * g⁻¹ := by
      rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_left cc, comm]
    simp only [Equiv.coe_mulLeft, Pi.mul_apply, this, hχ, hi]
    linear_combination (- χ G g * i.1 g * i.1 g⁻¹) * e2
  unfold pr
  rw [show ∑ g : G, (χ G * i.1) g * i.1 g⁻¹ = 0 by linear_combination key / 2, mul_zero]

/-- Step 2, the case `-e ∉ G`. Then `|G|` is odd, and `χ = ψ + ψ⁻¹` with a homomorphism `ψ`. -/
lemma mult_self_of_odd [Nontrivial G] (hc : ∀ c : G, c.1.1 ≠ -1) (i : Irr ℂ G) :
    pr (χ G * i.1) i.1 = 0 := by
  have odd : ¬ 2 ∣ Nat.card G := fun h => by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h
    refine hc x (eq_neg_one x.1 ?_ ?_)
    · have := pow_orderOf_eq_one x
      rw [hx, sq] at this
      exact congrArg Subtype.val this
    · intro h1
      have : x = 1 := Subtype.ext h1
      rw [this] at hx; simp at hx
  -- `ℂ²` is the sum of two lines
  obtain ⟨ψ, φ, h1, h2, hs⟩ : ∃ ψ φ : Irr ℂ G, deg ψ = 1 ∧ deg φ = 1 ∧ χ G = ψ.1 + φ.1 := by
    obtain ⟨n, S, hS, h⟩ := splitChars (std G)
    let s : Fin n → Irr ℂ G := fun k => ⟨_, (have := hS k; irr_mem (S k).toRepresentation)⟩
    have h' : χ G = ∑ k, (s k).1 := by rw [← χ_eq]; exact h
    have hd : ∑ k, deg (s k) = 2 := by
      have := congrFun h' 1
      rw [χ_one, Finset.sum_apply] at this
      simp only [deg_eq] at this
      exact_mod_cast this.symm
    have ne2 : ∀ k, deg (s k) ≠ 2 := fun k e => odd (by have := deg_dvd (s k); rwa [e] at this)
    have le : n ≤ 2 := by
      rw [← hd]
      simpa using Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => deg_pos (s k)
    interval_cases n
    · simp at hd
    · simp at hd; exact absurd hd (ne2 0)
    · rw [Fin.sum_univ_two] at hd h'
      have := deg_pos (s 0)
      have := deg_pos (s 1)
      exact ⟨s 0, s 1, by omega, by omega, h'⟩
  -- the product of the two eigenvalues is `1`
  have inv : ∀ g, ψ.1 g * φ.1 g = 1 := fun g => by
    have h3 : χ G (g * g) = χ G g ^ 2 - 2 := trace_sq g.1
    rw [hs] at h3
    simp only [Pi.add_apply, lin_mul ψ h1, lin_mul φ h2] at h3
    linear_combination -h3 / 2
  -- `G` is abelian
  have com : ∀ x y : G, x * y = y * x := fun x y => by
    have h3 : χ G (x * y * (y * x)⁻¹) = 2 := by
      have e : ∀ θ : Irr ℂ G, deg θ = 1 → θ.1 (x * y * (y * x)⁻¹) = 1 := fun θ h => by
        have h4 : θ.1 (y * x) * θ.1 (y * x)⁻¹ = 1 := by
          rw [← lin_mul θ h, mul_inv_cancel, deg_eq, h, Nat.cast_one]
        rw [lin_mul θ h, lin_mul θ h x y, mul_comm (θ.1 x), ← lin_mul θ h y x, h4]
      rw [hs, Pi.add_apply, e ψ h1, e φ h2]; norm_num
    have h4 : x * y * (y * x)⁻¹ = 1 := Subtype.ext (eq_one_of_trace _ h3)
    exact mul_inv_eq_one.mp h4
  have : IsMulCommutative G := ⟨⟨com⟩⟩
  have d1 : deg i = 1 := by
    obtain ⟨n, ρ, _, e⟩ := i.2
    have h3 := deg_eq i
    rw [← e, char_one, IsIrreducible.finrank_eq_one_of_isMulCommutative ρ] at h3
    exact_mod_cast h3.symm
  -- neither summand is `χ_i`
  have nt : ∀ ψ φ : Irr ℂ G, (∀ g, ψ.1 g * φ.1 g = 1) → χ G = ψ.1 + φ.1 →
      pr (ψ.1 * i.1) i.1 = 0 := by
    intro ψ φ inv hs
    have ne : ψ.1 ≠ (triv : Irr ℂ G).1 := fun e => by
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have h3 := inv g
      rw [e] at h3
      simp only [triv, Pi.one_apply, one_mul] at h3
      refine hg (Subtype.ext (eq_one_of_trace g.1 ?_))
      change χ G g = 2
      rw [hs, Pi.add_apply, e, h3]
      simp only [triv, Pi.one_apply]; norm_num
    rw [← pr_orth ψ.2 triv.2 ne]
    unfold pr
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have h4 : i.1 g * i.1 g⁻¹ = 1 := by
      rw [← lin_mul i d1, mul_inv_cancel, deg_eq, d1, Nat.cast_one]
    simp only [Pi.mul_apply, triv, Pi.one_apply]
    linear_combination ψ.1 g * h4
  rw [hs, add_mul, pr_add, nt ψ φ inv hs,
    nt φ ψ (fun g => by rw [mul_comm]; exact inv g) (by rw [hs, add_comm]), add_zero]

/-- Step 2: `m_{ii} = 0`. -/
lemma mult_self [Nontrivial G] (i : Irr ℂ G) : mult G i i = 0 := by
  have h : pr (χ G * i.1) i.1 = 0 := by
    by_cases h : ∃ c : G, c.1.1 = -1
    · obtain ⟨c, hc⟩ := h
      exact mult_self_of_neg G c hc i
    · push Not at h
      exact mult_self_of_odd G h i
  rw [mult_eq] at h
  exact_mod_cast h

/-- Step 3: the graph is connected. -/
lemma mult_conn : Conn (mult G) := by
  refine Ext.conn_of_root (mult_symm G) triv fun j => ?_
  by_contra hj
  let K : Set (Irr ℂ G) := {i | Relation.ReflTransGen (fun a b => mult G a b ≠ 0) triv i}
  let U : Submodule ℂ (G → ℂ) := Submodule.span ℂ ((fun i : Irr ℂ G => i.1) '' K)
  -- multiplication by `χ` preserves the combinations of the characters in `K`
  have stable : ∀ f ∈ U, χ G * f ∈ U := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [mult_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases h : mult G i k = 0
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hi.tail h, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  have pow : ∀ k : ℕ, χ G ^ k ∈ U := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact Submodule.subset_span ⟨triv, .refl, rfl⟩
    | succ k ih => rw [pow_succ']; exact stable _ ih
  have poly : ∀ p : Polynomial ℂ, (fun g => p.eval (χ G g)) ∈ U := by
    intro p
    have : (fun g => p.eval (χ G g)) = ∑ k ∈ Finset.range (p.natDegree+1), p.coeff k • χ G ^ k := by
      funext g
      simp [Polynomial.eval_eq_sum_range, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (pow k)
  have orth : ∀ f ∈ U, pr f j.1 = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact pr_orth i.2 j.2 fun e => hj (by rw [← Subtype.ext e]; exact hi)
    | zero => simp [pr]
    | add x y _ _ hx hy => rw [pr_add, hx, hy, add_zero]
    | smul a x _ hx => rw [pr_smul, hx, mul_zero]
  -- a polynomial with the value `1` at `2` and `0` at the other values of `χ`
  let Z : Finset ℂ := (Finset.univ.image (χ G)).erase 2
  let p : Polynomial ℂ := ∏ z ∈ Z, (Polynomial.C (2 - z)⁻¹ * (Polynomial.X - Polynomial.C z))
  have p2 : p.eval 2 = 1 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun z hz => ?_
    have : (2 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm
    simp [this]
  have p0 : ∀ g : G, g ≠ 1 → p.eval (χ G g) = 0 := by
    intro g hg
    rw [Polynomial.eval_prod]
    have : χ G g ≠ 2 := fun h => hg (Subtype.ext (eq_one_of_trace g.1 h))
    exact Finset.prod_eq_zero (i := χ G g)
      (Finset.mem_erase.mpr ⟨this, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) (by simp)
  have h := orth _ (poly p)
  unfold pr at h
  beta_reduce at h
  rw [Finset.sum_eq_single 1 (fun g _ hg => by rw [p0 g hg, zero_mul]) (by simp), χ_one, p2,
    inv_one, one_mul, deg_eq] at h
  have h1 : (Nat.card G : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.card_pos.ne')
  have h2 : (deg j : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp (deg_pos j))
  exact mul_ne_zero h1 h2 h

/-- `2 d_i = ∑ m_{ij} d_j`. -/
lemma deg_sum (i : Irr ℂ G) : 2 * deg i = ∑ j, mult G i j * deg j := by
  have h := congrFun (mult_sum G i) 1
  simp only [Pi.mul_apply, χ_one, deg_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  exact_mod_cast h

/-- `grp.root-systems.mckay.proof`. The McKay graph of a finite subgroup of `SU(2)` with more than
one element. -/
theorem mckay [Nontrivial G] :
    (∀ i j, mult G i j = mult G j i) ∧ (∀ i, mult G i i = 0) ∧ Conn (mult G) ∧
    ∃ (g : Ext) (e : g.V ≃ Irr ℂ G), (∀ i j, mult G (e i) (e j) = g.m i j) ∧
      (∀ i, deg (e i) = g.δ i) ∧ Nat.card G = ∑ i, g.δ i ^ 2 ∧ Nat.card G = order g ∧
      IsIso (small g).m (remove (mult G) triv) := by
  refine ⟨mult_symm G, mult_self G, mult_conn G, ?_⟩
  have nt : Nontrivial (Irr ℂ G) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h1 := sum_sq (G := G)
    rw [Fintype.sum_subsingleton _ triv, deg_triv] at h1
    have := Finite.one_lt_card (α := G)
    omega
  obtain ⟨g, e, he, c, hc⟩ := extended (m := mult G) (d := fun i => (deg i : ℝ)) (mult_symm G)
    (mult_self G) (mult_conn G) (fun i => by exact_mod_cast deg_pos i)
    (fun i => by exact_mod_cast deg_sum G i)
  -- `c` is an integer, and `1 = c δ_0`
  obtain ⟨k, hk⟩ := g.exists_one
  have h1 := hc k
  rw [hk, Nat.cast_one, mul_one] at h1
  have h2 : ∀ i, deg (e i) = deg (e k) * g.δ i := fun i => by
    have := hc i
    rw [← h1] at this
    exact_mod_cast this
  have h3 := h2 (e.symm triv)
  rw [e.apply_symm_apply, deg_triv] at h3
  have h4 := Nat.eq_one_of_mul_eq_one_right h3.symm
  have h5 := Nat.eq_one_of_mul_eq_one_left h3.symm
  have hd : ∀ i, deg (e i) = g.δ i := fun i => by
    rw [h2, h4, one_mul]
  have h0 : g.δ (e.symm triv) = 1 := h5
  have card : Nat.card G = ∑ i, g.δ i ^ 2 := by
    rw [← sum_sq, ← e.sum_comp]
    simp only [hd]
  refine ⟨g, e, he, hd, card, by rw [card, order_eq], ?_⟩
  obtain ⟨f, hf⟩ := remove_one g _ h0
  refine iso_remove (fun i => e (f i).1) (e.injective.comp (Subtype.val_injective.comp f.injective))
    (fun i h => (f i).2 ((e.symm_apply_apply _).symm.trans (congrArg e.symm h))) ?_ ?_
  · intro w hw
    refine ⟨f.symm ⟨e.symm w, fun h => hw (e.symm.injective h)⟩, ?_⟩
    simp
  · intro i j
    exact (he _ _).trans (hf i j)

/-- For `G = {e, -e}` the graph has two vertices with two edges. More generally this holds for every
group with two elements. -/
theorem mckay_two (h : Nat.card G = 2) : IsIso (Ext.A 0).m (mult G) := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨-, -, -, g, e, he, -, -, ho, -⟩ := mckay G
  rw [h] at ho
  rcases g with k | k | _ | _ | _ <;> simp only [order] at ho
  · obtain rfl : k = 0 := by omega
    exact ⟨e, he⟩
  all_goals omega

end Arche.Lessons.RootSystems.McKay

