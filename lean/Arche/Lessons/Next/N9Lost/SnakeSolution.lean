import Arche.Lessons.Next.N9Lost.IndexCount
import Arche.Lessons.Next.N9Lost.SnakeNatural

/-! Count with the snake (`x.mod.lost.snake`). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Lost.SnakeSolution

open Function
open SnakeNatural (Diagram IsConnecting)
open IndexCount (mul index_count)

noncomputable section

/-! ### Step 1 -/

/-- `ℤ → ℚ`. -/
def incl : ℤ →ₗ[ℤ] ℚ := (Int.castAddHom ℚ).toIntLinearMap

/-- `ℚ/ℤ`. -/
abbrev QZ : Type := ℚ ⧸ LinearMap.range incl

/-- `ℚ → ℚ/ℤ`. -/
def cls : ℚ →ₗ[ℤ] QZ := (LinearMap.range incl).mkQ

/-- Multiplication by `n` as a `ℤ`-linear map. -/
def times (n : ℕ) (X : Type) [AddCommGroup X] : X →ₗ[ℤ] X := (mul n X).toIntLinearMap

theorem times_apply (n : ℕ) (X : Type) [AddCommGroup X] (x : X) : times n X x = n • x := rfl

/-- The sequence `0 → ℤ → ℚ → ℚ/ℤ → 0`, multiplied by `n`. -/
def D (n : ℕ) : Diagram ℤ ℤ ℚ QZ ℤ ℚ QZ where
  f := incl
  g := cls
  f' := incl
  g' := cls
  α := times n ℤ
  β := times n ℚ
  γ := times n QZ
  top := LinearMap.exact_map_mkQ_range incl
  g_surjective := Submodule.mkQ_surjective _
  f'_injective := Int.cast_injective
  bottom := LinearMap.exact_map_mkQ_range incl
  left a := (map_nsmul incl n a).symm
  right b := (map_nsmul cls n b).symm

theorem cls_zero (y : ℚ) : cls y = 0 ↔ ∃ k : ℤ, (k : ℚ) = y :=
  Submodule.Quotient.mk_eq_zero _

/-- The elements that `n` kills are the classes of `k/n`. -/
theorem killed {n : ℕ} (hn : 1 ≤ n) (x : QZ) :
    x ∈ LinearMap.ker (times n QZ) ↔ ∃ k : ℤ, x = cls (k / n) := by
  have h0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [LinearMap.mem_ker, times_apply]
  constructor
  · obtain ⟨y, rfl⟩ := (D n).g_surjective x
    intro h
    change n • cls y = 0 at h
    rw [← map_nsmul, cls_zero] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, congrArg cls ?_⟩
    rw [hk, nsmul_eq_mul]
    field_simp
  · rintro ⟨k, rfl⟩
    rw [← map_nsmul, cls_zero]
    refine ⟨k, ?_⟩
    rw [nsmul_eq_mul]
    field_simp

/-- Step 1: a map that obeys the rule of the snake lemma sends the class of `k/n` to that of `k`. -/
theorem value {n : ℕ} (hn : 1 ≤ n) (δ) (hδ : IsConnecting (D n) δ) (k : ℤ) :
    δ ⟨cls (k / n), (killed hn _).mpr ⟨k, rfl⟩⟩ = (LinearMap.range (times n ℤ)).mkQ k := by
  have h0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  refine hδ _ (k / n : ℚ) k rfl ?_
  change (k : ℚ) = n • (k / n : ℚ)
  rw [nsmul_eq_mul]
  field_simp

/-- Step 1: the terms for `ℚ` are `0`, so by the snake lemma `δ` is an isomorphism. -/
theorem bijective {n : ℕ} (hn : 1 ≤ n) :
    ∃ δ, IsConnecting (D n) δ ∧ Bijective δ := by
  have h0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨s, t, w, z, δ, -, -, -, -, rule, -, h2, h3, -, -, -⟩ :=
    ExactSequences.Snake.canonical (D n).f (D n).g (D n).f' (D n).g' (D n).α (D n).β (D n).γ
      (D n).top (D n).g_surjective (D n).f'_injective (D n).bottom (D n).left (D n).right
  have k0 (y : LinearMap.ker (D n).β) : y = 0 := by
    have : n • (y : ℚ) = 0 := y.2
    rw [nsmul_eq_mul] at this
    exact Subtype.ext ((mul_eq_zero.mp this).resolve_left h0)
  have c0 (y : ℚ ⧸ LinearMap.range (D n).β) : y = 0 := by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨y / n, ?_⟩
    change n • (y / n : ℚ) = y
    rw [nsmul_eq_mul]
    field_simp
  refine ⟨δ, rule, (injective_iff_map_eq_zero δ).mpr fun c hc => ?_, fun d => (h3 d).mp (c0 _)⟩
  obtain ⟨y, rfl⟩ := (h2 c).mp hc
  rw [k0 y, map_zero]

/-! ### Steps 2 and 3 -/

/-- `ℤ ⊕ ℤ/6`. -/
abbrev G : Type := ℤ × ZMod 6

/-- The elements of finite order in `ℤ ⊕ ℤ/6` are those with first entry `0`. -/
theorem torsion_G : (AddMonoidHom.fst ℤ (ZMod 6)).ker = AddCommGroup.torsion G := by
  ext ⟨a, b⟩
  constructor
  · intro h
    obtain rfl : a = 0 := h
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨6, by norm_num, Prod.ext (by simp) ?_⟩
    revert b
    decide
  · intro h
    obtain ⟨m, hm, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
    have : m • a = 0 := congrArg Prod.fst h
    exact (smul_eq_zero.mp this).resolve_left hm.ne'

/-- Here `r = 1`. -/
theorem basis_G : Nonempty (Module.Basis (Fin 1) ℤ (G ⧸ AddCommGroup.torsion G)) := by
  let e : (G ⧸ AddCommGroup.torsion G) ≃+ ℤ :=
    (QuotientAddGroup.quotientAddEquivOfEq torsion_G.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ Prod.fst_surjective)
  exact ⟨(Module.Basis.singleton (Fin 1) ℤ).map e.symm.toIntLinearEquiv⟩

/-- `4(a, b) = 0` says `a = 0` and `b = 0` or `b = 3`. -/
theorem killed_G (x : G) : 4 • x = 0 ↔ x = (0, 0) ∨ x = (0, 3) := by
  obtain ⟨a, b⟩ := x
  have h : ∀ b : ZMod 6, 4 • b = 0 ↔ b = 0 ∨ b = 3 := by decide
  rw [Prod.smul_mk, Prod.mk_eq_zero, h, Prod.mk.injEq, Prod.mk.injEq]
  have : 4 • a = 0 ↔ a = 0 := by simp
  rw [this]
  tauto

theorem two_killed : Nat.card {x : G // 4 • x = 0} = 2 := by
  have : {x : G | 4 • x = 0} = {(0, 0), (0, 3)} := Set.ext killed_G
  change Nat.card ({x : G | 4 • x = 0} : Set G) = 2
  rw [this]
  exact Set.ncard_pair (by decide)

/-- Step 2, by `mod.lost.index-count`. -/
theorem eight : Nat.card (G ⧸ (mul 4 G).range) = 8 := by
  obtain ⟨b⟩ := basis_G
  have : AddGroup.FG G := Module.Finite.iff_addGroup_fg.mp inferInstance
  rw [((index_count.{0}.2.2 G).2 1 b 4 (by norm_num)).2.2, two_killed]
  norm_num

/-- Step 3, by `mod.lost.index-count`. -/
theorem rank {A : Type*} [AddCommGroup A] [AddGroup.FG A]
    (h : Nat.card (A ⧸ (mul 2 A).range) = 16) (h' : Nat.card {a : A // 2 • a = 0} = 4) {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (A ⧸ AddCommGroup.torsion A)) : r = 2 := by
  have e := ((index_count.2.2 A).2 r b 2 (by norm_num)).2.2
  rw [h, h'] at e
  have : 2 ^ r = 2 ^ 2 := by omega
  exact Nat.pow_right_injective le_rfl this

/-! ### Step 4 -/

section TwoOfThree

variable {R A B C A' B' C' : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']

/-- A linear map is an isomorphism exactly if its kernel and its cokernel are `0`. -/
theorem iso_iff {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (φ : X →ₗ[R] Y) :
    Bijective φ ↔ (∀ x : LinearMap.ker φ, x = 0) ∧ ∀ y : Y ⧸ LinearMap.range φ, y = 0 := by
  constructor
  · rintro ⟨i, s⟩
    refine ⟨fun x => Subtype.ext (i (x.2.trans (map_zero φ).symm)), fun y => ?_⟩
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (s y)
  · rintro ⟨k, c⟩
    exact ⟨(injective_iff_map_eq_zero φ).mpr fun x hx => congrArg Subtype.val (k ⟨x, hx⟩),
      fun y => (Submodule.Quotient.mk_eq_zero _).mp (c (Submodule.Quotient.mk y))⟩

/-- A term between two zeros is `0`. -/
theorem between {X Y Z : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z} (h : Exact f g)
    (hX : ∀ x : X, x = 0) (hZ : ∀ z : Z, z = 0) (y : Y) : y = 0 := by
  obtain ⟨x, rfl⟩ := (h y).mp (hZ _)
  rw [hX x, map_zero]

/-- Step 4: if two of the three vertical maps between short exact sequences are isomorphisms, so is
the third. -/
theorem third (D : Diagram R A B C A' B' C') (hf : Injective D.f) (hg' : Surjective D.g')
    (two : (Bijective D.α ∧ Bijective D.β) ∨ (Bijective D.α ∧ Bijective D.γ) ∨
      (Bijective D.β ∧ Bijective D.γ)) :
    Bijective D.α ∧ Bijective D.β ∧ Bijective D.γ := by
  obtain ⟨s, t, w, z, δ, -, -, -, -, -, h1, h2, h3, h4, h0, h5⟩ :=
    ExactSequences.Snake.canonical D.f D.g D.f' D.g' D.α D.β D.γ D.top D.g_surjective
      D.f'_injective D.bottom D.left D.right
  have hs := h0 hf
  have hz := h5 hg'
  rw [iso_iff, iso_iff, iso_iff] at two ⊢
  rcases two with ⟨a, b⟩ | ⟨a, c⟩ | ⟨b, c⟩
  · refine ⟨a, b, between h2 b.1 a.2, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hz y
    rw [b.2 x, map_zero]
  · exact ⟨a, ⟨between h1 a.1 c.1, between h4 a.2 c.2⟩, c⟩
  · exact ⟨⟨fun x => hs ((b.1 _).trans (map_zero s).symm), between h3 c.1 b.2⟩, b, c⟩

end TwoOfThree

/-- Certifies `x.mod.lost.snake.solution`: parts (a) to (d). -/
theorem solution :
    -- (a) the connecting map `δ` of the diagram `D n`
    (∀ (n : ℕ) (hn : 1 ≤ n),
      (∀ x : QZ, x ∈ LinearMap.ker (times n QZ) ↔ ∃ k : ℤ, x = cls (k / n)) ∧
      ∃! δ, IsConnecting (D n) δ ∧ Bijective δ ∧
        ∀ k : ℤ, δ ⟨cls (k / n), (killed hn _).mpr ⟨k, rfl⟩⟩ =
          (LinearMap.range (times n ℤ)).mkQ k) ∧
    -- (b)
    Nat.card (G ⧸ (mul 4 G).range) = 8 ∧
    -- (c)
    (∀ {A : Type*} [AddCommGroup A] [AddGroup.FG A],
      Nat.card (A ⧸ (mul 2 A).range) = 16 → Nat.card {a : A // 2 • a = 0} = 4 →
      ∀ {r : ℕ}, Module.Basis (Fin r) ℤ (A ⧸ AddCommGroup.torsion A) → r = 2) ∧
    -- (d)
    (∀ {R A B C A' B' C' : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
      [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A']
      [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
      (D : Diagram R A B C A' B' C'), Injective D.f → Surjective D.g' →
      (Bijective D.α ∧ Bijective D.β) ∨ (Bijective D.α ∧ Bijective D.γ) ∨
        (Bijective D.β ∧ Bijective D.γ) →
      Bijective D.α ∧ Bijective D.β ∧ Bijective D.γ) := by
  refine ⟨fun n hn => ⟨killed hn, ?_⟩, eight, fun {_ _ _} h h' {_} b => rank h h' b,
    fun D hf hg' two => third D hf hg' two⟩
  obtain ⟨δ, rule, bij⟩ := bijective hn
  exact ⟨δ, ⟨rule, bij, value hn δ rule⟩,
    fun δ' h => (SnakeNatural.existsUnique (D n)).unique h.1 rule⟩

end

end Arche.Lessons.Next.N9Lost.SnakeSolution
