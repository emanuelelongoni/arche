import Mathlib.LinearAlgebra.Basis.Defs
import Arche.Lessons.First.W2Sequences.Coprime

/-! # How many ways to split?

All sections of a short exact sequence, and four examples. -/

namespace Arche.Lessons.First.W2Sequences.Sections

open Function
open Arche.Lessons.First.W2Sequences.Coprime (multiples multiples_coe)

section General

variable {R : Type*} [Ring R] {A B C : Type*}
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- `0 → A → B → C → 0` is exact. -/
def ShortExact (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop :=
  Injective f ∧ Exact f g ∧ Surjective g

/-- A section is a linear map `s : C → B` with `gs = id`. -/
def IsSection (g : B →ₗ[R] C) (s : C →ₗ[R] B) : Prop := g ∘ₗ s = LinearMap.id

variable {f : A →ₗ[R] B} {g : B →ₗ[R] C}

/-- A map to the middle that dies on the right comes from exactly one map to the left
(`mod.sequences.ends`, part (c)). -/
theorem lift_left (hf : Injective f) (ex : Exact f g) {M : Type*} [AddCommGroup M] [Module R M]
    (h : M →ₗ[R] B) (hh : g ∘ₗ h = 0) : ∃! k : M →ₗ[R] A, f ∘ₗ k = h := by
  have pre (x : M) : ∃ a, f a = h x := (ex _).mp (LinearMap.congr_fun hh x)
  choose k hk using pre
  refine ⟨{ toFun := k
            map_add' := fun x y => hf (by simp only [map_add, hk])
            map_smul' := fun r x => hf (by simp only [map_smul, hk, RingHom.id_apply]) },
    LinearMap.ext hk, fun k' hk' => LinearMap.ext fun x => hf ?_⟩
  exact (LinearMap.congr_fun hk' x).trans (hk x).symm

/-- Step 1, first half: `s + fh` is a section. -/
theorem add_section (ex : Exact f g) {s : C →ₗ[R] B} (hs : IsSection g s) (h : C →ₗ[R] A) :
    IsSection g (s + f ∘ₗ h) := by
  have hgf : g ∘ₗ f = 0 := LinearMap.ext ex.apply_apply_eq_zero
  unfold IsSection at *
  rw [LinearMap.comp_add, ← LinearMap.comp_assoc, hgf, LinearMap.zero_comp, add_zero, hs]

/-- Step 1, second half: each section is `s + fh` for exactly one `h`. -/
theorem section_eq (hf : Injective f) (ex : Exact f g) {s s' : C →ₗ[R] B} (hs : IsSection g s)
    (hs' : IsSection g s') : ∃! h : C →ₗ[R] A, s + f ∘ₗ h = s' := by
  have h0 : g ∘ₗ (s' - s) = 0 := by
    unfold IsSection at *
    rw [LinearMap.comp_sub, hs, hs', sub_self]
  obtain ⟨h, hh, uniq⟩ := lift_left hf ex (s' - s) h0
  exact ⟨h, by simp only [hh, add_sub_cancel], fun k hk => uniq k (eq_sub_of_add_eq' hk)⟩

/-- Step 2: each `b` is `f(a) + s(c)` for exactly one pair. -/
theorem complement (hf : Injective f) (ex : Exact f g) {s : C →ₗ[R] B} (hs : IsSection g s)
    (b : B) : ∃! p : A × C, f p.1 + s p.2 = b := by
  have hs' (c : C) : g (s c) = c := LinearMap.congr_fun hs c
  have hk : g (b - s (g b)) = 0 := by rw [map_sub, hs', sub_self]
  obtain ⟨a, ha⟩ := (ex _).mp hk
  refine ⟨(a, g b), by simp only [ha, sub_add_cancel], ?_⟩
  rintro ⟨a', c⟩ (h : f a' + s c = b)
  -- Applying `g` gives `c = g(b)`.
  have hc : c = g b := by rw [← h, map_add, ex.apply_apply_eq_zero, zero_add, hs']
  subst hc
  have ha' : a' = a := hf (ha.trans (sub_eq_of_eq_add h.symm)).symm
  rw [ha']

/-- Step 3: over a quotient with a basis there is a section. -/
theorem free_section (hg : Surjective g) {I : Type*} (c : Module.Basis I R C) :
    ∃ s, IsSection g s := by
  choose b hb using fun i => hg (c i)
  refine ⟨c.constr ℕ b, c.ext fun i => ?_⟩
  rw [LinearMap.comp_apply, c.constr_basis, hb, LinearMap.id_apply]

/-- `mod.sequences.sections.proof`. Parts (a), (b), (c). In (b) the submodules `f(A)` and `s(C)`
are also stated to be complementary. -/
theorem sections (e : ShortExact f g) :
    (∀ s, IsSection g s →
      Set.BijOn (fun h : C →ₗ[R] A => s + f ∘ₗ h) Set.univ {t | IsSection g t}) ∧
    (∀ s, IsSection g s → (∀ b, ∃! p : A × C, f p.1 + s p.2 = b) ∧
      IsCompl (LinearMap.range f) (LinearMap.range s)) ∧
    (∀ {I : Type*}, Module.Basis I R C → ∃ s, IsSection g s) := by
  obtain ⟨hf, ex, hg⟩ := e
  refine ⟨fun s hs => ⟨fun h _ => add_section ex hs h, ?_, ?_⟩, fun s hs => ?_,
    fun c => free_section hg c⟩
  · intro h _ k _ hk
    exact (section_eq hf ex hs (add_section ex hs k)).unique hk rfl
  · intro t ht
    obtain ⟨h, hh, -⟩ := section_eq hf ex hs ht
    exact ⟨h, trivial, hh⟩
  · have un := complement hf ex hs
    refine ⟨un, disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
    · rintro x ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
      have h := (un x).unique (y₁ := (a, 0)) (y₂ := (0, c)) (by simp [ha]) (by simp [hc])
      have h0 : a = 0 := congrArg Prod.fst h
      rw [Submodule.mem_bot, ← ha, h0, map_zero]
    · intro b _
      obtain ⟨p, hp, -⟩ := un b
      rw [← hp]
      exact Submodule.add_mem_sup ⟨p.1, rfl⟩ ⟨p.2, rfl⟩

end General

/-! ## The four sequences of `x.mod.sequences.split` -/

/-- (a) The inclusion of `2ℤ`. -/
abbrev fa : Submodule.span ℤ {(2 : ℤ)} →ₗ[ℤ] ℤ := Submodule.subtype _

/-- (a) The projection to `ℤ/2`. -/
def ga : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- (b) The map `1 ↦ 3`. -/
def fb : ZMod 4 →ₗ[ℤ] ZMod 12 := multiples 4 3 (by decide)

/-- (b) The remainder modulo `3`. -/
def gb : ZMod 12 →ₗ[ℤ] ZMod 3 := multiples 12 1 (by decide)

/-- (c) `f(a) = (2a, 3a)`. -/
def fc : ℤ →ₗ[ℤ] ℤ × ℤ := LinearMap.toSpanSingleton ℤ (ℤ × ℤ) (2, 3)

/-- (c) `g(x, y) = 3x - 2y`. -/
def gc : ℤ × ℤ →ₗ[ℤ] ℤ := (3 : ℤ) • LinearMap.fst ℤ ℤ ℤ - (2 : ℤ) • LinearMap.snd ℤ ℤ ℤ

/-- (d) `a ↦ (a, 0)`. -/
abbrev fd : ZMod 2 →ₗ[ℤ] ZMod 2 × ZMod 2 := LinearMap.inl ℤ _ _

/-- (d) `(x, y) ↦ y`. -/
abbrev gd : ZMod 2 × ZMod 2 →ₗ[ℤ] ZMod 2 := LinearMap.snd ℤ _ _

theorem fc_apply (a : ℤ) : fc a = (2 * a, 3 * a) := by
  simp [fc, LinearMap.toSpanSingleton_apply, mul_comm]

theorem gc_apply (x y : ℤ) : gc (x, y) = 3 * x - 2 * y := by simp [gc]

theorem gb_coe (b : ℤ) : gb (b : ZMod 12) = (b : ZMod 3) := by
  exact (multiples_coe 12 (1 : ZMod 3) (by decide) b).trans (by rw [zsmul_eq_mul, mul_one])

/-- The maps are those of the problem. -/
theorem maps : (∀ x, fa x = x) ∧ (∀ b : ℤ, ga b = (b : ZMod 2)) ∧ fb 1 = 3 ∧
    (∀ b : ℤ, gb (b : ZMod 12) = (b : ZMod 3)) ∧ (∀ a, fc a = (2 * a, 3 * a)) ∧
    (∀ x y, gc (x, y) = 3 * x - 2 * y) ∧ (∀ a, fd a = (a, 0)) ∧ ∀ x y, gd (x, y) = y :=
  ⟨fun _ => rfl, fun _ => rfl, by decide, gb_coe, fc_apply, gc_apply, fun _ => rfl, fun _ _ => rfl⟩

/-- The four sequences are short exact. -/
theorem all_exact : ShortExact fa ga ∧ ShortExact fb gb ∧ ShortExact fc gc ∧ ShortExact fd gd := by
  refine ⟨⟨Submodule.injective_subtype _, fun x => ?_, ZMod.intCast_surjective⟩,
    ⟨by unfold Injective; decide, by unfold Exact; decide, by unfold Surjective; decide⟩,
    ⟨fun a b h => ?_, ?_, fun c => ⟨(c, c), by rw [gc_apply]; ring⟩⟩,
    ⟨by unfold Injective; decide, by unfold Exact; decide, by unfold Surjective; decide⟩⟩
  · change ((x : ℤ) : ZMod 2) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Submodule.coe_subtype, Subtype.range_coe]
    exact (Ideal.mem_span_singleton).symm
  · rw [fc_apply, fc_apply, Prod.mk.injEq] at h
    omega
  · rintro ⟨x, y⟩
    rw [gc_apply]
    constructor
    · intro h
      exact ⟨y - x, by rw [fc_apply, Prod.mk.injEq]; omega⟩
    · rintro ⟨a, ha⟩
      rw [fc_apply, Prod.mk.injEq] at ha
      omega

/-- Step 1: in (a) there is no section. -/
theorem no_section : ¬ ∃ s, IsSection ga s := by
  rintro ⟨s, hs⟩
  have h2 : 2 * s 1 = 0 := by
    have h : (2 : ℤ) • s 1 = s 0 := by rw [← map_smul]; rfl
    rwa [map_zero, smul_eq_mul] at h
  have h1 : s 1 = 0 := by omega
  have h : ga (s 1) = 1 := LinearMap.congr_fun hs 1
  rw [h1, map_zero] at h
  exact absurd h (by decide)

/-- (b) The section `c ↦ 4c`. It is well defined, as `3 · 4 = 0` in `ℤ/12`. -/
def sb : ZMod 3 →ₗ[ℤ] ZMod 12 := multiples 3 4 (by decide)

theorem sb_coe (c : ℤ) : sb (c : ZMod 3) = ((4 * c : ℤ) : ZMod 12) := by
  refine (multiples_coe 3 (4 : ZMod 12) (by decide) c).trans ?_
  rw [zsmul_eq_mul, mul_comm, Int.cast_mul]
  rfl

theorem sb_section : IsSection gb sb := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨c, rfl⟩ := ZMod.intCast_surjective z
  rw [LinearMap.comp_apply, sb_coe, gb_coe, LinearMap.id_apply]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mpr ⟨-c, by push_cast; ring⟩

/-- The only linear map `ℤ/3 → ℤ/4` is zero. -/
theorem three_four (h : ZMod 3 →ₗ[ℤ] ZMod 4) : h = 0 := by
  have h3 : (3 : ℤ) • h 1 = 0 := by
    rw [← map_smul, show (3 : ℤ) • (1 : ZMod 3) = 0 by decide, map_zero]
  have h9 : h 1 = (9 : ℤ) • h 1 := by
    have h8 : ∀ x : ZMod 4, x = (9 : ℤ) • x := by decide
    exact h8 _
  have h1 : h 1 = 0 := by
    rw [h9, show (9 : ℤ) = 3 * 3 by norm_num, mul_smul, h3, smul_zero]
  refine LinearMap.ext fun z => ?_
  obtain ⟨c, rfl⟩ := ZMod.intCast_surjective z
  rw [show (c : ZMod 3) = c • (1 : ZMod 3) by rw [zsmul_eq_mul, mul_one], map_smul, h1, smul_zero,
    LinearMap.zero_apply]

/-- Step 2: in (b) the only section is `c ↦ 4c`. -/
theorem one_section (s : ZMod 3 →ₗ[ℤ] ZMod 12) : IsSection gb s ↔ s = sb := by
  refine ⟨fun hs => ?_, fun h => h ▸ sb_section⟩
  obtain ⟨h, hh, -⟩ := section_eq all_exact.2.1.1 all_exact.2.1.2.1 sb_section hs
  rw [← hh, three_four h, LinearMap.comp_zero, add_zero]

/-- (c) The section `c ↦ (c, c)`. -/
def sc : ℤ →ₗ[ℤ] ℤ × ℤ := LinearMap.id.prod LinearMap.id

theorem sc_section : IsSection gc sc :=
  LinearMap.ext fun c => by
    change gc (c, c) = c
    rw [gc_apply]; ring

theorem sc_add (k c : ℤ) :
    (sc + fc ∘ₗ LinearMap.toSpanSingleton ℤ ℤ k) c = (c + 2 * k * c, c + 3 * k * c) := by
  change (c, c) + fc (c • k) = _
  rw [fc_apply, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

/-- Step 3: in (c) the sections are `c ↦ (c + 2kc, c + 3kc)`, one for each integer `k`. -/
theorem integer_sections :
    (∀ k : ℤ, ∃ s, IsSection gc s ∧ ∀ c, s c = (c + 2 * k * c, c + 3 * k * c)) ∧
    ∀ s, IsSection gc s → ∃! k : ℤ, ∀ c, s c = (c + 2 * k * c, c + 3 * k * c) := by
  refine ⟨fun k => ⟨_, add_section all_exact.2.2.1.2.1 sc_section _, sc_add k⟩, fun s hs => ?_⟩
  obtain ⟨h, hh, -⟩ := section_eq all_exact.2.2.1.1 all_exact.2.2.1.2.1 sc_section hs
  -- A linear map `ℤ → ℤ` is `c ↦ kc` with `k = h(1)`.
  have hk : h = LinearMap.toSpanSingleton ℤ ℤ (h 1) := LinearMap.ext_ring (by simp)
  refine ⟨h 1, fun c => ?_, fun k hk' => ?_⟩
  · rw [← hh, hk, sc_add]; simp
  · have h1 := hk' 1
    rw [← hh, hk, sc_add, Prod.mk.injEq] at h1
    simp at h1
    omega

/-- There are two linear maps `ℤ/2 → ℤ/2`, zero and the identity. -/
theorem two_two (h : ZMod 2 →ₗ[ℤ] ZMod 2) : h = 0 ∨ h = LinearMap.id := by
  have v : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  refine (v (h 1)).imp (fun h1 => ?_) (fun h1 => ?_) <;>
  · refine LinearMap.ext fun z => ?_
    rcases v z with rfl | rfl
    · simp
    · simpa using h1

/-- (d) The section `c ↦ (0, c)`. -/
abbrev sd : ZMod 2 →ₗ[ℤ] ZMod 2 × ZMod 2 := LinearMap.inr ℤ _ _

/-- (d) The section `c ↦ (c, c)`. -/
abbrev sd' : ZMod 2 →ₗ[ℤ] ZMod 2 × ZMod 2 := LinearMap.id.prod LinearMap.id

/-- Step 4: in (d) the sections are `c ↦ (0, c)` and `c ↦ (c, c)`. -/
theorem two_sections (s : ZMod 2 →ₗ[ℤ] ZMod 2 × ZMod 2) : IsSection gd s ↔ s = sd ∨ s = sd' := by
  have h0 : IsSection gd sd := LinearMap.ext fun _ => rfl
  have h1 : sd + fd ∘ₗ LinearMap.id = sd' := LinearMap.ext fun c => by simp
  constructor
  · intro hs
    obtain ⟨h, hh, -⟩ := section_eq all_exact.2.2.2.1 all_exact.2.2.2.2.1 h0 hs
    rcases two_two h with rfl | rfl
    · left; rw [← hh, LinearMap.comp_zero, add_zero]
    · right; rw [← hh, h1]
  · rintro (rfl | rfl)
    · exact h0
    · rw [← h1]; exact add_section all_exact.2.2.2.2.1 h0 _

/-- `x.mod.sequences.split.solution`. All four sequences are short exact; (a) has no section, (b)
has only `c ↦ 4c`, (c) has `c ↦ (c + 2kc, c + 3kc)` for exactly the integers `k`, and (d) has the two
different sections `c ↦ (0, c)` and `c ↦ (c, c)`. -/
theorem split :
    (ShortExact fa ga ∧ ShortExact fb gb ∧ ShortExact fc gc ∧ ShortExact fd gd) ∧
    (¬ ∃ s, IsSection ga s) ∧
    ((∀ c : ℤ, sb (c : ZMod 3) = ((4 * c : ℤ) : ZMod 12)) ∧ ∀ s, IsSection gb s ↔ s = sb) ∧
    ((∀ k : ℤ, ∃ s, IsSection gc s ∧ ∀ c, s c = (c + 2 * k * c, c + 3 * k * c)) ∧
      ∀ s, IsSection gc s → ∃! k : ℤ, ∀ c, s c = (c + 2 * k * c, c + 3 * k * c)) ∧
    ((∀ c, sd c = (0, c)) ∧ (∀ c, sd' c = (c, c)) ∧ sd ≠ sd' ∧
      ∀ s, IsSection gd s ↔ s = sd ∨ s = sd') :=
  ⟨all_exact, no_section, ⟨sb_coe, one_section⟩, integer_sections, fun _ => rfl, fun _ => rfl,
    fun h => absurd (LinearMap.congr_fun h 1) (by decide), two_sections⟩

end Arche.Lessons.First.W2Sequences.Sections
