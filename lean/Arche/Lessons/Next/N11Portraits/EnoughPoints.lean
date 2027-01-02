import Arche.Lessons.Next.N11Portraits.Relabelling
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Eight points in a circle

On a group itself all automorphisms are relabellings. For the group of the square the corners and
the midpoints of the sides are enough, and so are the corners of an octagon.
-/

namespace Arche.Lessons.Next.N11Portraits.EnoughPoints

open Equiv MulAction Relabelling

universe u

/-! ### Part (a): a group on itself -/

section Regular

variable (G : Type*) [Group G]

/-- The group of the permutations `x ↦ g x` of the set `G`. -/
def L : Subgroup (Perm G) := (MulAction.toPermHom G G).range

variable {G}

/-- The permutation `x ↦ g x`. -/
def left (g : G) : L G := ⟨MulAction.toPerm g, g, rfl⟩

lemma left_apply (g x : G) : (left g : Perm G) x = g * x := rfl

variable (G) in
/-- `G` is this group of permutations. -/
noncomputable def E : G ≃* L G :=
  MulEquiv.ofBijective
    ({ toFun := left
       map_one' := Subtype.ext (Equiv.ext fun x => one_mul x)
       map_mul' := fun a b => Subtype.ext (Equiv.ext fun x => mul_assoc a b x) } : G →* L G)
    ⟨fun a b h => by
        have h1 : (left a : Perm G) 1 = (left b : Perm G) 1 := by
          rw [show left a = left b from h]
        simpa [left_apply] using h1,
      by rintro ⟨_, g, rfl⟩; exact ⟨g, rfl⟩⟩

lemma E_apply (g x : G) : (E G g : Perm G) x = g * x := rfl

/-- An automorphism of `G`, as an automorphism of the group of permutations. -/
noncomputable def carry : MulAut G ≃* MulAut (L G) := MulAut.congr (E G)

lemma carry_E (α : MulAut G) (g : G) : carry α (E G g) = E G (α g) := by
  simp [carry, MulAut.congr]

/-- The action is transitive. -/
instance : IsPretransitive (L G) G :=
  ⟨fun x y => ⟨E G (y * x⁻¹), by change y * x⁻¹ * x = y; group⟩⟩

/-- All stabilisers are trivial. -/
theorem stab_trivial (x : G) : stabilizer (L G) x = ⊥ := by
  rw [eq_bot_iff]
  intro k hk
  obtain ⟨g, rfl⟩ := (E G).surjective k
  have h : g * x = x := hk
  rw [Subgroup.mem_bot, mul_eq_right.1 h, map_one]

/-- Every automorphism is visible. -/
theorem regular_visible (α : MulAut (L G)) : Visible α :=
  (visible_iff_stabilisers α).2 fun x => ⟨x, image_of_trivial stab_trivial α x x⟩

/-- The map `x ↦ α(x) c`. -/
def shifted (α : MulAut G) (c : G) : Perm G := α.toEquiv.trans (Equiv.mulRight c)

lemma shifted_apply (α : MulAut G) (c x : G) : shifted α c x = α x * c := rfl

/-- It satisfies `π(g x) = α(g) π(x)`, so it is a relabelling that gives `α`. -/
lemma shifted_gives (α : MulAut G) (c : G) : Gives (shifted α c) (carry α) := by
  rw [gives_iff]
  intro k x
  obtain ⟨g, rfl⟩ := (E G).surjective k
  rw [carry_E, E_apply, E_apply, shifted_apply, shifted_apply, map_mul, mul_assoc]

/-- The relabellings that give `α` are the maps `x ↦ α(x) c`. -/
theorem gives_carry_iff (α : MulAut G) (π : Perm G) :
    Gives π (carry α) ↔ ∃ c, ∀ x, π x = α x * c := by
  constructor
  · intro h
    -- there is exactly one relabelling that gives `α` and carries `e` to `c = π(e)`
    have u := step2 (image_of_trivial stab_trivial (carry α) (1 : G) (π 1))
    have := u.unique ⟨h, rfl⟩ ⟨shifted_gives α (π 1), by rw [shifted_apply, map_one, one_mul]⟩
    exact ⟨π 1, fun x => congrFun (congrArg _ this) x⟩
  · rintro ⟨c, h⟩
    rw [show π = shifted α c from Equiv.ext h]
    exact shifted_gives α c

/-- Part (a). -/
theorem partA : (∀ α : MulAut (L G), Visible α) ∧
    (∀ (α : MulAut G) (π : Perm G), Gives π (carry α) ↔ ∃ c, ∀ x, π x = α x * c) ∧
    ∀ π : Perm G, IsRelabelling (L G) π ↔ ∃ (α : MulAut G) (c : G), ∀ x, π x = α x * c := by
  refine ⟨regular_visible, gives_carry_iff, fun π => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨α, hα⟩ := carry.surjective (autOf π h)
    exact ⟨α, (gives_carry_iff α π).1 ⟨h, hα.symm⟩⟩
  · rintro ⟨α, h⟩
    exact ((gives_carry_iff α π).2 h).choose

end Regular

/-! ### Part (b): the square on eight points

The points on the way round the square are numbered by `ℤ/8`, the corners by the even numbers. -/

/-- The permutation `x ↦ x + b`, or `x ↦ -x + b` if `e` is true. -/
def o (e : Bool) (b : ZMod 8) : Perm (ZMod 8) :=
  if e then Equiv.subLeft b else Equiv.addRight b

lemma o_false (b x : ZMod 8) : o false b x = x + b := rfl
lemma o_true (b x : ZMod 8) : o true b x = b - x := rfl

/-- The sign that belongs to `e`. -/
def sg (e : Bool) : ZMod 8 := if e then -1 else 1

lemma o_apply (e : Bool) (b x : ZMod 8) : o e b x = sg e * x + b := by
  cases e
  · simp [o_false, sg]
  · simp [o_true, sg]; ring

lemma sg_xor (e f : Bool) : sg (xor e f) = sg e * sg f := by revert e f; decide

lemma o_mul (e f : Bool) (b c : ZMod 8) : o e b * o f c = o (xor e f) (sg e * c + b) := by
  ext1 x
  rw [Perm.mul_apply, o_apply, o_apply, o_apply, sg_xor]; ring

lemma o_one : o false 0 = 1 := by ext1 x; simp [o_false]

lemma o_inj {e f : Bool} {b c : ZMod 8} : o e b = o f c ↔ e = f ∧ b = c := by
  constructor
  · intro h
    have h0 : o e b 0 = o f c 0 := by rw [h]
    have h1 : o e b 1 = o f c 1 := by rw [h]
    simp only [o_apply] at h0 h1
    revert e f b c; decide
  · rintro ⟨rfl, rfl⟩; rfl

lemma o_inv (e : Bool) (b : ZMod 8) : (o e b)⁻¹ = o e (- (sg e * b)) := by
  rw [inv_eq_iff_mul_eq_one, o_mul, ← o_one, o_inj]
  revert e b; decide

/-- The group of the square on the eight points: the maps `x ↦ ± x + b` with `b` even. -/
def D : Subgroup (Perm (ZMod 8)) where
  carrier := {g | ∃ e b, g = o e (2 * b)}
  one_mem' := ⟨false, 0, by rw [mul_zero, o_one]⟩
  mul_mem' := by
    rintro _ _ ⟨e, b, rfl⟩ ⟨f, c, rfl⟩
    exact ⟨_, sg e * c + b, by rw [o_mul]; congr 1; ring⟩
  inv_mem' := by
    rintro _ ⟨e, b, rfl⟩
    exact ⟨e, - (sg e * b), by rw [o_inv]; congr 1; ring⟩

/-- The quarter turn `x ↦ x + 2`. -/
def ρ : D := ⟨o false 2, false, 1, by rw [mul_one]⟩

/-- The reflection `x ↦ -x`, at a diagonal. -/
def σ : D := ⟨o true 0, true, 0, by rw [mul_zero]⟩

lemma ρ_pow (n : ℕ) : ((ρ ^ n : D) : Perm (ZMod 8)) = o false (2 * n) := by
  induction n with
  | zero => simp [o_one]
  | succ n ih =>
    rw [pow_succ, Subgroup.coe_mul, ih]
    change _ * o false 2 = _
    rw [o_mul]
    simp only [sg, Bool.xor_false, Bool.false_eq_true, ite_false]
    congr 1; push_cast; ring

/-- `ρ` and `σ` generate the group. -/
lemma words (g : D) : ∃ n : Fin 4, g = ρ ^ (n : ℕ) ∨ g = ρ ^ (n : ℕ) * σ := by
  obtain ⟨_, e, b, rfl⟩ := g
  obtain ⟨n, hn⟩ : ∃ n : Fin 4, 2 * b = 2 * ((n : ℕ) : ZMod 8) := by revert b; decide
  refine ⟨n, ?_⟩
  cases e
  · left
    apply Subtype.ext
    rw [ρ_pow, ← hn]
  · right
    apply Subtype.ext
    rw [Subgroup.coe_mul, ρ_pow, ← hn]
    change _ = _ * o true 0
    rw [o_mul]; simp [sg]

/-- Two automorphisms that agree on `ρ` and `σ` are equal. -/
lemma aut_ext {φ ψ : MulAut D} (h1 : φ ρ = ψ ρ) (h2 : φ σ = ψ σ) : φ = ψ := by
  ext1 g
  obtain ⟨n, rfl | rfl⟩ := words g
  · rw [map_pow, map_pow, h1]
  · rw [map_mul, map_mul, map_pow, map_pow, h1, h2]

/-- Conjugation by the maps `x ↦ ± x + b`, with `b` even or odd. -/
lemma conj_o (e f : Bool) (b c : ZMod 8) :
    o e b * o f (2 * c) * (o e b)⁻¹ = o f (2 * (sg e * c + if f then b else 0)) := by
  rw [o_inv, o_mul, o_mul, o_inj]
  refine ⟨by revert e f; decide, ?_⟩
  cases e <;> cases f <;> simp [sg] <;> ring

/-- All sixteen maps `x ↦ ± x + b` are relabellings. -/
theorem o_relabelling (e : Bool) (b : ZMod 8) : IsRelabelling D (o e b) := by
  have mem : ∀ e b, ∀ g ∈ D, o e b * g * (o e b)⁻¹ ∈ D := by
    rintro e b _ ⟨f, c, rfl⟩
    exact ⟨f, _, conj_o e f b c⟩
  ext k
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact mem e b g hg
  · intro hk
    refine ⟨(o e b)⁻¹ * k * o e b, ?_, ?_⟩
    · have := mem e (- (sg e * b)) k hk
      rwa [← o_inv, inv_inv] at this
    · change o e b * ((o e b)⁻¹ * k * o e b) * (o e b)⁻¹ = k
      group

/-- The automorphism that `x ↦ ± x + b` gives. -/
noncomputable def γ (e : Bool) (b : ZMod 8) : MulAut D := autOf (o e b) (o_relabelling e b)

lemma γ_gives (e : Bool) (b : ZMod 8) : Gives (o e b) (γ e b) := ⟨_, rfl⟩

lemma γ_ρ (e : Bool) (b : ZMod 8) : ((γ e b ρ : D) : Perm (ZMod 8)) = o false (2 * sg e) := by
  change o e b * o false 2 * (o e b)⁻¹ = _
  have := conj_o e false b 1
  rw [mul_one] at this
  rw [this]; simp

lemma γ_σ (e : Bool) (b : ZMod 8) : ((γ e b σ : D) : Perm (ZMod 8)) = o true (2 * b) := by
  change o e b * o true 0 * (o e b)⁻¹ = _
  have := conj_o e true b 0
  rw [mul_zero] at this
  rw [this]; simp

/-- Conjugation by `x ↦ x + 1`: it exchanges corners and midpoints. -/
noncomputable def α : MulAut D := γ false 1

/-- Conjugation by `σ`. -/
noncomputable def β : MulAut D := γ true 0

lemma α_ρ : α ρ = ρ := Subtype.ext (by rw [α, γ_ρ]; simp [sg, ρ])

lemma ρσ : ((ρ * σ : D) : Perm (ZMod 8)) = o true 2 := by
  change o false 2 * o true 0 = _
  rw [o_mul]; simp [sg]

/-- `x ↦ 2 - x` is `ρσ`. -/
lemma α_σ : α σ = ρ * σ := Subtype.ext (by rw [α, γ_σ, ρσ]; simp)

lemma β_ρ : β ρ = ρ⁻¹ := Subtype.ext (by
  rw [β, γ_ρ, Subgroup.coe_inv]
  change _ = (o false 2)⁻¹
  rw [o_inv]; simp [sg])

lemma β_σ : β σ = σ := Subtype.ext (by rw [β, γ_σ]; simp [σ])

lemma α_pow_ρ (n : ℕ) : (α ^ n) ρ = ρ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, MulAut.mul_apply, α_ρ, ih]

lemma α_pow_σ (n : ℕ) : (α ^ n) σ = ρ ^ n * σ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, MulAut.mul_apply, α_σ, map_mul, α_pow_ρ, ih, pow_succ', mul_assoc]

/-- What an automorphism can do to `ρ` and `σ`. -/
lemma images (φ : MulAut D) :
    (φ ρ = ρ ∨ φ ρ = ρ⁻¹) ∧ ∃ n : Fin 4, φ σ = ρ ^ (n : ℕ) * σ := by
  have sq : ∀ b : ZMod 8, (⟨o true (2 * b), true, b, rfl⟩ : D) ^ 2 = 1 := fun b =>
    Subtype.ext (by
      rw [pow_two]
      change o true _ * o true _ = 1
      rw [o_mul, ← o_one, o_inj]; simp [sg])
  have hρ2 : ρ ^ 2 ≠ 1 := fun h => by
    have := congrArg Subtype.val h
    rw [ρ_pow] at this
    exact absurd ((o_inj.1 (this.trans o_one.symm)).2) (by decide)
  have hφ : (φ ρ) ^ 2 ≠ 1 := fun h => hρ2 (φ.injective (by rw [map_pow, h, map_one]))
  -- `φ(ρ)` has order four
  have h1 : φ ρ = ρ ∨ φ ρ = ρ⁻¹ := by
    obtain ⟨n, hn | hn⟩ := words (φ ρ)
    · have h4 : ρ ^ 4 = 1 := Subtype.ext (by
        rw [ρ_pow]; change _ = (1 : Perm (ZMod 8)); rw [← o_one, o_inj]; decide)
      fin_cases n
      · exact absurd (by rw [hn]; simp) hφ
      · left; rw [hn]; simp
      · exact absurd (by rw [hn, ← pow_mul]; exact h4) hφ
      · right; rw [hn]; exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h4)
    · obtain ⟨_, e, b, h⟩ := φ ρ
      exfalso
      have e1 : ((ρ ^ (n : ℕ) * σ : D) : Perm (ZMod 8)) = o true (2 * (n : ℕ)) := by
        rw [Subgroup.coe_mul, ρ_pow]
        change _ * o true 0 = _
        rw [o_mul]; simp [sg]
      apply hφ
      rw [hn, show ρ ^ (n : ℕ) * σ = ⟨o true (2 * ((n : ℕ) : ZMod 8)), true, _, rfl⟩ from
        Subtype.ext e1]
      exact sq _
  refine ⟨h1, ?_⟩
  -- `φ(σ)` is no turn, because the turns commute with `φ(ρ)`
  obtain ⟨n, hn | hn⟩ := words (φ σ)
  · exfalso
    have comm : Commute (φ σ) (φ ρ) := by
      rw [hn]
      rcases h1 with h | h <;> rw [h]
      · exact (Commute.refl ρ).pow_left _
      · exact ((Commute.refl ρ).pow_left _).inv_right
    have comm' : σ * ρ = ρ * σ := φ.injective (by rw [map_mul, map_mul]; exact comm)
    have h' := congrArg Subtype.val comm'
    rw [ρσ] at h'
    change o true 0 * o false 2 = _ at h'
    rw [o_mul, o_inj] at h'
    exact absurd h'.2 (by decide)
  · exact ⟨n, hn⟩

/-- `α` and `β` generate `Aut(D₄)`. This is the cited theorem `grp.zoo.d4-automorphisms`. -/
theorem generate : Subgroup.closure {α, β} = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  have ha : α ∈ Subgroup.closure {α, β} := Subgroup.subset_closure (by simp)
  have hb : β ∈ Subgroup.closure {α, β} := Subgroup.subset_closure (by simp)
  obtain ⟨h1, n, hn⟩ := images φ
  rcases h1 with h1 | h1
  · rw [show φ = α ^ (n : ℕ) from aut_ext (by rw [h1, α_pow_ρ]) (by rw [hn, α_pow_σ])]
    exact pow_mem ha _
  · rw [show φ = α ^ (n : ℕ) * β from aut_ext
      (by rw [h1, MulAut.mul_apply, β_ρ, map_inv, α_pow_ρ])
      (by rw [hn, MulAut.mul_apply, β_σ, α_pow_σ])]
    exact mul_mem (pow_mem ha _) hb

/-- Part (b): the action is not transitive, and all automorphisms are visible all the same. -/
theorem partB : ¬ IsPretransitive D (ZMod 8) ∧ ∀ φ : MulAut D, Visible φ := by
  constructor
  · intro h
    obtain ⟨⟨_, e, b, rfl⟩, hg⟩ := h.exists_smul_eq (0 : ZMod 8) 1
    change o e (2 * b) 0 = 1 at hg
    rw [o_apply] at hg
    revert e b; decide
  · intro φ
    -- products of relabellings are relabellings
    have h : Subgroup.closure {α, β} ≤ visibleSubgroup D := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact ⟨_, γ_gives _ _⟩
      · exact ⟨_, γ_gives _ _⟩
    exact h (generate ▸ Subgroup.mem_top φ)

/-! ### Part (c): the octagon -/

/-- The sixteen maps give each automorphism. -/
lemma γ_surj (φ : MulAut D) : ∃ e b, γ e b = φ := by
  obtain ⟨h1, n, hn⟩ := images φ
  have key : ∀ e, φ ρ = γ e 0 ρ → γ e ((n : ℕ) : ZMod 8) = φ := fun e he => aut_ext
    (he.trans (Subtype.ext (by rw [γ_ρ, γ_ρ]))).symm (by
      rw [hn]
      apply Subtype.ext
      rw [γ_σ, Subgroup.coe_mul, ρ_pow]
      change _ = _ * o true 0
      rw [o_mul]; simp [sg])
  rcases h1 with h1 | h1
  · exact ⟨false, _, key false (h1.trans (Subtype.ext (by rw [γ_ρ]; simp [ρ, sg])))⟩
  · exact ⟨true, _, key true (h1.trans β_ρ.symm)⟩

/-- Two of them give the same automorphism exactly if they are equal or differ by the half turn
`x ↦ x + 4`. -/
lemma γ_eq_iff (e f : Bool) (b c : ZMod 8) :
    γ e b = γ f c ↔ e = f ∧ (c = b ∨ c = b + 4) := by
  have h : γ e b = γ f c ↔ 2 * sg e = 2 * sg f ∧ 2 * b = 2 * c := by
    constructor
    · intro h
      have h1 := γ_ρ e b
      have h2 := γ_σ e b
      rw [h, γ_ρ, o_inj] at h1
      rw [h, γ_σ, o_inj] at h2
      exact ⟨h1.2.symm, h2.2.symm⟩
    · rintro ⟨h1, h2⟩
      exact aut_ext (Subtype.ext (by rw [γ_ρ, γ_ρ, h1])) (Subtype.ext (by rw [γ_σ, γ_σ, h2]))
  rw [h]
  clear h
  revert e f b c; decide

/-- The half turn commutes with every symmetry of the octagon. -/
theorem half_turn_central (e : Bool) (b : ZMod 8) : o false 4 * o e b = o e b * o false 4 := by
  rw [o_mul, o_mul, o_inj]
  revert e b; decide

/-- The symmetries of the octagon that give `φ` are two. -/
theorem each_twice (φ : MulAut D) : Nat.card {p : Bool × ZMod 8 // γ p.1 p.2 = φ} = 2 := by
  obtain ⟨e, b, rfl⟩ := γ_surj φ
  have h : ∀ p : Bool × ZMod 8, γ p.1 p.2 = γ e b ↔
      p ∈ ({(e, b), (e, b + 4)} : Finset (Bool × ZMod 8)) := by
    rintro ⟨f, c⟩
    rw [eq_comm, γ_eq_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    tauto
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Finset.card_pair (by
    intro q
    exact (by decide : ∀ b : ZMod 8, b ≠ b + 4) b (congrArg Prod.snd q))

/-- There are eight automorphisms. -/
theorem card_aut : Nat.card (MulAut D) = 8 := by
  classical
  have surj : Function.Surjective fun p : Bool × ZMod 8 => γ p.1 p.2 := fun φ =>
    let ⟨e, b, h⟩ := γ_surj φ; ⟨(e, b), h⟩
  have : Finite (MulAut D) := Finite.of_surjective _ surj
  have := Fintype.ofFinite (MulAut D)
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv fun p : Bool × ZMod 8 => γ p.1 p.2)
  rw [Nat.card_sigma] at h
  simp only [each_twice, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [← Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := Bool × ZMod 8),
    show Fintype.card (Bool × ZMod 8) = 16 by decide] at h
  omega

/-- The corner of the octagon with the number `k`, a point of the unit circle. -/
noncomputable def ζ (k : ZMod 8) : ℂ := (ZMod.toCircle k : ℂ)

lemma ζ_add (j k : ZMod 8) : ζ (j + k) = ζ j * ζ k := by
  simp [ζ, AddChar.map_add_eq_mul]

lemma ζ_zero : ζ 0 = 1 := by simp [ζ]

lemma ζ_neg (k : ZMod 8) : ζ (-k) = (starRingEnd ℂ) (ζ k) := by
  rw [ζ, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, ζ]

lemma ζ_inj : Function.Injective ζ := fun _ _ h =>
  ZMod.injective_toCircle (Circle.ext h)

/-- The map `x ↦ ± x + b` of the numbers as a map of the plane: a turn, or a reflection. -/
noncomputable def motion (e : Bool) (b : ZMod 8) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  if e then Complex.conjLIE.trans (rotation (ZMod.toCircle b)) else rotation (ZMod.toCircle b)

lemma motion_ζ (e : Bool) (b k : ZMod 8) : motion e b (ζ k) = ζ (o e b k) := by
  cases e
  · simp only [motion, Bool.false_eq_true, ite_false, rotation_apply]
    rw [o_false, add_comm, ζ_add]; rfl
  · simp only [motion, ite_true, LinearIsometryEquiv.trans_apply, rotation_apply,
      Complex.conjLIE_apply]
    rw [o_true, sub_eq_add_neg, ζ_add, ζ_neg]; rfl

/-- A linear isometry that carries the corner `1` to the corner `ζ b` is one of the two motions with
this `b`. -/
lemma isometry_eq (f : ℂ ≃ₗᵢ[ℝ] ℂ) (b : ZMod 8) (h : f 1 = ζ b) : ∃ e, f = motion e b := by
  obtain ⟨a, rfl | rfl⟩ := linear_isometry_complex f
  · have : a = ZMod.toCircle b := Circle.ext (by simpa [ζ] using h)
    exact ⟨false, by simp [motion, this]⟩
  · have : a = ZMod.toCircle b := Circle.ext (by simpa [ζ] using h)
    exact ⟨true, by simp [motion, this]⟩

/-- The symmetries of the octagon are the sixteen maps `x ↦ ± x + b`. -/
theorem octagon (f : ℂ ≃ₗᵢ[ℝ] ℂ) :
    f '' Set.range ζ = Set.range ζ ↔ ∃ e b, f = motion e b := by
  constructor
  · intro h
    have : f 1 ∈ Set.range ζ := h ▸ ⟨1, ⟨0, ζ_zero⟩, rfl⟩
    obtain ⟨b, hb⟩ := this
    obtain ⟨e, he⟩ := isometry_eq f b hb.symm
    exact ⟨e, b, he⟩
  · rintro ⟨e, b, rfl⟩
    rw [← Set.range_comp]
    have : (motion e b : ℂ → ℂ) ∘ ζ = ζ ∘ o e b := funext fun k => motion_ζ e b k
    rw [this, (o e b).surjective.range_comp]

/-- The corners of the square are the corners of the octagon with even numbers. -/
noncomputable def squareCorners : Set ℂ := Set.range fun b : ZMod 8 => ζ (2 * b)

/-- The symmetries of the square are the maps `x ↦ ± x + b` with `b` even, that is, the elements
of `D`. -/
theorem square (f : ℂ ≃ₗᵢ[ℝ] ℂ) :
    f '' squareCorners = squareCorners ↔ ∃ e b, f = motion e (2 * b) := by
  constructor
  · intro h
    have : f 1 ∈ squareCorners := h ▸ ⟨1, ⟨0, by simp [ζ_zero]⟩, rfl⟩
    obtain ⟨b, hb⟩ := this
    obtain ⟨e, he⟩ := isometry_eq f (2 * b) hb.symm
    exact ⟨e, b, he⟩
  · rintro ⟨e, b, rfl⟩
    have key : ∀ c, motion e (2 * b) (ζ (2 * c)) = ζ (2 * o e b c) := fun c => by
      rw [motion_ζ, o_apply, o_apply]; congr 1; ring
    ext z
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨_, (key c).symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨_, ⟨(o e b)⁻¹ c, rfl⟩, (key _).trans ?_⟩
      change ζ (2 * o e b ((o e b).symm c)) = _
      rw [Equiv.apply_symm_apply]

/-- The eight points on the square: for even `k` a corner, for odd `k` the midpoint of the side
between the corners `k - 1` and `k + 1`. -/
noncomputable def point (k : ZMod 8) : ℂ :=
  if ∃ b, k = 2 * b then ζ k else (ζ (k - 1) + ζ (k + 1)) / 2

/-- The motions of the square move the eight points as `D` moves their numbers. -/
theorem motion_point (e : Bool) (b k : ZMod 8) :
    motion e (2 * b) (point k) = point (o e (2 * b) k) := by
  have par : (∃ c, o e (2 * b) k = 2 * c) ↔ ∃ c, k = 2 * c := by revert e b k; decide
  by_cases h : ∃ c, k = 2 * c
  · rw [point, point, ite_eq_left h, ite_eq_left (par.2 h), motion_ζ]
  · rw [point, point, ite_eq_right h, ite_eq_right (fun q => h (par.1 q))]
    have half : ∀ z : ℂ, z / 2 = (1 / 2 : ℝ) • z := fun z => by
      rw [Complex.real_smul]; push_cast; ring
    rw [half, half, map_smul, map_add, motion_ζ, motion_ζ]
    congr 1
    cases e
    · simp only [o_false]
      congr 2 <;> ring
    · simp only [o_true]
      rw [add_comm]
      congr 2 <;> ring

/-- The line from the centre through the midpoint with the odd number `k` meets the circle in the
corner `k` of the octagon. -/
theorem midpoint_on_ray (k : ZMod 8) (h : ¬ ∃ b, k = 2 * b) :
    ∃ r : ℝ, 0 < r ∧ point k = r * ζ k := by
  refine ⟨(ζ 1).re, ?_, ?_⟩
  · have : ζ 1 = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [ζ, show (1 : ZMod 8) = ((1 : ℤ) : ZMod 8) by simp, ZMod.toCircle_intCast]
      congr 1; push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
    positivity
  · rw [point, ite_eq_right h, sub_eq_add_neg, ζ_add, ζ_add, ζ_neg, Complex.re_eq_add_conj]
    ring

/-- Part (c): the regular octagon. Its symmetries are the sixteen maps `x ↦ ± x + b`; each
of them carries the group of the square to itself, and each of the eight automorphisms is given by
exactly two of them. -/
theorem partC :
    (∀ f : ℂ ≃ₗᵢ[ℝ] ℂ, f '' Set.range ζ = Set.range ζ ↔ ∃ e b, f = motion e b) ∧
    (∀ e b k, motion e b (ζ k) = ζ (o e b k)) ∧
    Function.Injective (fun p : Bool × ZMod 8 => o p.1 p.2) ∧
    Nat.card (Bool × ZMod 8) = 16 ∧
    (∀ e b, IsRelabelling D (o e b)) ∧
    Nat.card (MulAut D) = 8 ∧
    ∀ φ : MulAut D, Nat.card {p : Bool × ZMod 8 // Gives (o p.1 p.2) φ} = 2 := by
  refine ⟨octagon, motion_ζ, ?_, ?_, o_relabelling, card_aut, fun φ => ?_⟩
  · rintro ⟨e, b⟩ ⟨f, c⟩ h
    obtain ⟨rfl, rfl⟩ := o_inj.1 h
    rfl
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [← each_twice φ]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨o_relabelling _ _, h⟩⟩

/-- **`x.grp.portrait.enough-points.solution`.** -/
theorem solution :
    -- (a)
    (∀ (G : Type u) [Group G], (∀ α : MulAut (L G), Visible α) ∧
      (∀ (α : MulAut G) (π : Perm G), Gives π (carry α) ↔ ∃ c, ∀ x, π x = α x * c) ∧
      ∀ π : Perm G, IsRelabelling (L G) π ↔ ∃ (α : MulAut G) (c : G), ∀ x, π x = α x * c) ∧
    -- (b): `D` is the group of the square on its corners and midpoints
    ((∀ f : ℂ ≃ₗᵢ[ℝ] ℂ, f '' squareCorners = squareCorners ↔ ∃ e b, f = motion e (2 * b)) ∧
      (∀ e b k, motion e (2 * b) (point k) = point (o e (2 * b) k)) ∧
      (∀ g, g ∈ D ↔ ∃ e b, g = o e (2 * b)) ∧
      ¬ IsPretransitive D (ZMod 8) ∧ (α ρ = ρ ∧ α σ = ρ * σ ∧ β ρ = ρ⁻¹ ∧ β σ = σ) ∧
      ∀ φ : MulAut D, Visible φ) ∧
    -- (c)
    ((∀ f : ℂ ≃ₗᵢ[ℝ] ℂ, f '' Set.range ζ = Set.range ζ ↔ ∃ e b, f = motion e b) ∧
      (∀ e b k, motion e b (ζ k) = ζ (o e b k)) ∧
      (∀ k, (¬ ∃ b, k = 2 * b) → ∃ r : ℝ, 0 < r ∧ point k = r * ζ k) ∧
      (∀ e b, IsRelabelling D (o e b)) ∧ Nat.card (MulAut D) = 8 ∧
      (∀ φ : MulAut D, Nat.card {p : Bool × ZMod 8 // Gives (o p.1 p.2) φ} = 2) ∧
      ∀ e b, o false 4 * o e b = o e b * o false 4) :=
  ⟨fun _ _ => partA, ⟨square, motion_point, fun _ => Iff.rfl, partB.1,
    ⟨α_ρ, α_σ, β_ρ, β_σ⟩, partB.2⟩,
    octagon, motion_ζ, midpoint_on_ray, o_relabelling, card_aut, partC.2.2.2.2.2.2,
    half_turn_central⟩

end Arche.Lessons.Next.N11Portraits.EnoughPoints
