import Arche.Lessons.Next.N6Glue.Reflexive
import Mathlib.Tactic

/-!
The pairs `(2a + c, 5a + c)`, for natural numbers and for integers, and the pairs of any congruence.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Glue.Congruence

universe u

/-! ### Step 1 -/

/-- `(a, c) ↦ m a + c`, a homomorphism. -/
def entry (A : Type) [CommSemiring A] (m : A) : A × A →+ A :=
  (AddMonoidHom.mulLeft m).comp (AddMonoidHom.fst A A) + AddMonoidHom.snd A A

theorem entry_apply (A : Type) [CommSemiring A] (m a c : A) : entry A m (a, c) = m * a + c := rfl

/-- The image of `ℕ × ℕ` under `(a, c) ↦ (2a + c, 5a + c)`. -/
def R : AddSubmonoid (ℕ × ℕ) := AddMonoidHom.mrange ((entry ℕ 2).prod (entry ℕ 5))

theorem mem_R (m n : ℕ) : (m, n) ∈ R ↔ ∃ a c, m = 2 * a + c ∧ n = 5 * a + c := by
  constructor
  · rintro ⟨⟨a, c⟩, h⟩
    exact ⟨a, c, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  · rintro ⟨a, c, rfl, rfl⟩
    exact ⟨(a, c), rfl⟩

/-- `n ↦ (0, n)` is a common section. -/
theorem section_entry (A : Type) [CommSemiring A] (m : A) :
    (entry A m).comp (AddMonoidHom.inr A A) = .id A := by
  refine AddMonoidHom.ext fun n => ?_
  change m * 0 + n = n
  rw [mul_zero, zero_add]

theorem diagonal (n : ℕ) : (n, n) ∈ R := (mem_R n n).mpr ⟨0, n, by omega, by omega⟩

/-! ### Step 2 -/

theorem second_larger {m n : ℕ} (h : (m, n) ∈ R) : m ≤ n := by
  obtain ⟨a, c, rfl, rfl⟩ := (mem_R m n).mp h
  omega

theorem threePairs : (2, 5) ∈ R ∧ (5, 2) ∉ R ∧ (2, 8) ∉ R ∧ (5, 8) ∈ R := by
  refine ⟨(mem_R 2 5).mpr ⟨1, 0, rfl, rfl⟩, fun h => ?_, fun h => ?_, (mem_R 5 8).mpr ⟨1, 3, rfl, rfl⟩⟩
  · exact absurd (second_larger h) (by omega)
  · obtain ⟨a, c, h₁, h₂⟩ := (mem_R 2 8).mp h
    -- The difference gives `a = 2`, and then `c` would be `-2`.
    have : a = 2 := by omega
    omega

/-! ### Step 3 -/

/-- The same pairs with integers. -/
def S : Set (ℤ × ℤ) := {p | ∃ a c : ℤ, p = (2 * a + c, 5 * a + c)}

theorem mem_S (m n : ℤ) : (m, n) ∈ S ↔ 3 ∣ n - m := by
  constructor
  · rintro ⟨a, c, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨a, by ring⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, m - 2 * a, Prod.ext (by ring) (by change n = 5 * a + (m - 2 * a); linarith)⟩

/-- By `cat.glue.reflexive` (a) this had to be a congruence: the pairs come from two homomorphisms of
groups with a common section. -/
theorem S_congruence : ∃ c : AddCon ℤ, ∀ m n, c m n ↔ (m, n) ∈ S := by
  have refl := Reflexive.R_refl (f := AddMonoidHom.toMultiplicative (entry ℤ 2))
    (g := AddMonoidHom.toMultiplicative (entry ℤ 5))
    (s := AddMonoidHom.toMultiplicative (AddMonoidHom.inr ℤ ℤ))
    (MonoidHom.ext fun n => DFunLike.congr_fun (section_entry ℤ 2) n.toAdd)
    (MonoidHom.ext fun n => DFunLike.congr_fun (section_entry ℤ 5) n.toAdd)
  let c := Reflexive.groupR refl
  refine ⟨⟨⟨fun m n => c (.ofAdd m) (.ofAdd n), fun _ => c.refl _, c.symm, c.trans⟩, c.mul⟩,
    fun m n => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨a, d⟩, h₁, h₂⟩
    exact ⟨a, d, Prod.ext h₁.symm h₂.symm⟩
  · rintro ⟨a, d, h⟩
    exact ⟨.ofAdd (a, d), (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

/-! ### Step 4 -/

section Any
variable {M : Type u} [Monoid M] (c : Con M)

/-- The pairs of related elements are a submonoid of `M × M`. -/
def T : Submonoid (M × M) where
  carrier := {p | c p.1 p.2}
  one_mem' := c.refl 1
  mul_mem' h h' := c.mul h h'

/-- `m ↦ (m, m)`. -/
def double : M →* T c := ((MonoidHom.id M).prod (MonoidHom.id M)).codRestrict (T c) fun m => c.refl m

end Any

/-- Certifies `x.cat.glue.congruence.solution`: parts (a) to (d). -/
theorem congruence :
    -- (a)
    ((∀ m n, (m, n) ∈ R ↔ ∃ a c, m = 2 * a + c ∧ n = 5 * a + c) ∧ (∀ n, (n, n) ∈ R) ∧
      ∃ (f g : ℕ × ℕ →+ ℕ) (s : ℕ →+ ℕ × ℕ), f.comp s = .id ℕ ∧ g.comp s = .id ℕ ∧
        ∀ p, p ∈ R ↔ ∃ x, (f x, g x) = p) ∧
    -- (b) The chain is `2, 5, 8`.
    ((2, 5) ∈ R ∧ (5, 2) ∉ R ∧ (2, 8) ∉ R ∧ (5, 8) ∈ R) ∧
    -- (c)
    ((∀ m n, (m, n) ∈ S ↔ 3 ∣ n - m) ∧ ∃ c : AddCon ℤ, ∀ m n, c m n ↔ (m, n) ∈ S) ∧
    -- (d)
    ∀ {M : Type u} [Monoid M] (c : Con M),
      ∃ (N : Submonoid (M × M)) (f g : N →* M) (s : M →* N), f.comp s = .id M ∧ g.comp s = .id M ∧
        ∀ m n, c m n ↔ ∃ x, f x = m ∧ g x = n := by
  refine ⟨⟨mem_R, diagonal, entry ℕ 2, entry ℕ 5, AddMonoidHom.inr ℕ ℕ, section_entry ℕ 2,
    section_entry ℕ 5, fun _ => Iff.rfl⟩, threePairs, ⟨mem_S, S_congruence⟩, fun c => ?_⟩
  refine ⟨T c, (MonoidHom.fst _ _).comp (T c).subtype, (MonoidHom.snd _ _).comp (T c).subtype, double c,
    MonoidHom.ext fun _ => rfl, MonoidHom.ext fun _ => rfl, fun m n => ⟨fun h => ⟨⟨(m, n), h⟩, rfl, rfl⟩, ?_⟩⟩
  rintro ⟨⟨⟨m, n⟩, h⟩, rfl, rfl⟩
  exact h

end Arche.Lessons.Next.N6Glue.Congruence
