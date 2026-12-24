import Arche.Lessons.GeoCoordinates.Scalars
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-! The affine plane with four points. The points `1, 2, 3, 4` are `0, 1, 2, 3` here. -/

namespace Arche.Lessons.GeoCoordinates.Plane.AffinePlane

lemma others : ∀ a b : Fin 4, a ≠ b → ∃ c d, c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d := by decide

/-- Step 1: four points, and as lines all sets of two points. -/
def four : AffinePlane (Fin 4) where
  lines := {l | ∃ a b, a ≠ b ∧ l = {a, b}}
  join p q h := ⟨{p, q}, ⟨⟨p, q, h, rfl⟩, by simp, by simp⟩, by
    rintro _ ⟨⟨a, b, -, rfl⟩, h1, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    exacts [(h rfl).elim, rfl, Set.pair_comm _ _, (h rfl).elim]⟩
  playfair := by
    -- the complement of the line is the only line without a common point
    rintro _ ⟨a, b, ab, rfl⟩ p hp
    obtain ⟨c, d, cd, ac, ad, bc, bd, all⟩ := others a b ab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp
    refine ⟨{c, d}, ⟨⟨c, d, cd, rfl⟩, ?_, ?_⟩, ?_⟩
    · have := all p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rintro x (rfl | rfl) (h | h)
      exacts [ac h.symm, bc h.symm, ad h.symm, bd h.symm]
    · rintro _ ⟨⟨x, y, xy, rfl⟩, -, k⟩
      have kx := k x (by simp)
      have ky := k y (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at kx ky
      have ax := all x
      have ay := all y
      have : (x = c ∧ y = d) ∨ (x = d ∧ y = c) := by grind
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Set.pair_comm _ _]
  triangle := by
    refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
    rintro _ ⟨a, b, -, rfl⟩ ⟨h0, h1, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h2
    have : ∀ a b : Fin 4, (0 = a ∨ 0 = b) → (1 = a ∨ 1 = b) → ¬ (2 = a ∨ 2 = b) := by decide
    exact this a b h0 h1 h2

lemma four_ln {a b : Fin 4} (h : a ≠ b) : four.ln a b = {a, b} :=
  ln_eq ⟨a, b, h, rfl⟩ h (by simp) (by simp)

/-- The class of a line consists of the line and its complement. -/
lemma four_par {l m : Set (Fin 4)} (hl : l ∈ four.lines) (hm : m ∈ four.lines) :
    Par l m ↔ m = l ∨ m = lᶜ := by
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · obtain ⟨a, b, ab, rfl⟩ := hl
      obtain ⟨c, d, cd, rfl⟩ := hm
      right
      have h1 := h a (by simp)
      have h2 := h b (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h1 h2
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff, not_or]
      have : ∀ a b c d x : Fin 4, a ≠ b → c ≠ d → a ≠ c ∧ a ≠ d → b ≠ c ∧ b ≠ d →
          (x = c ∨ x = d ↔ x ≠ a ∧ x ≠ b) := by decide
      exact this a b c d x ab cd h1 h2
  · rintro (rfl | rfl)
    · exact Par.refl _
    · exact Or.inr fun x a b => b a

/-- The three classes, each with two disjoint lines. -/
lemma four_classes : four.lines = {{0, 1}, {2, 3}, {0, 2}, {1, 3}, {0, 3}, {1, 2}} ∧
    ({0, 1} : Set (Fin 4))ᶜ = {2, 3} ∧ ({0, 2} : Set (Fin 4))ᶜ = {1, 3} ∧
    ({0, 3} : Set (Fin 4))ᶜ = {1, 2} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext l
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, b, ab, rfl⟩
      fin_cases a <;> fin_cases b <;>
        first | exact (ab rfl).elim | (simp; done) | (rw [Set.pair_comm]; simp)
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, _, by decide, rfl⟩
  all_goals ext x; fin_cases x <;> simp

/-- The three permutations that exchange two disjoint pairs, in cycle notation. -/
def e₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
def e₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
def e₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

/-- Step 2: a permutation that sends each pair to itself or to its complement. -/
lemma dil_of {σ : Equiv.Perm (Fin 4)} (h : ∀ p q, p ≠ q →
    (σ p = q ∧ σ q = p) ∨ (σ p ≠ p ∧ σ p ≠ q ∧ σ q ≠ p ∧ σ q ≠ q)) : four.IsDil σ := by
  intro p q pq
  rw [four_ln pq, four_ln (ne_map pq)]
  rcases h p q pq with ⟨a, b⟩ | ⟨a, b, c, d⟩
  · rw [a, b]; exact Or.inl (Set.pair_comm _ _)
  · refine Or.inr ?_
    rintro x (rfl | rfl) (k | k)
    exacts [a k, b k, c k, d k]

lemma fix_zero {σ : Equiv.Perm (Fin 4)} (h : four.IsDil σ) (z : σ 0 = 0) : σ = 1 := by
  ext1 p
  by_cases p0 : p = 0
  · rw [p0]; exact z
  -- the pair `0p` goes to a pair that contains `0`, so to itself
  have k := h 0 p (Ne.symm p0)
  rw [four_ln (Ne.symm p0), four_ln (ne_map (Ne.symm p0)), z] at k
  have e := k.eq (x := 0) (by simp) (by simp)
  have m : σ p ∈ ({0, p} : Set (Fin 4)) := e ▸ (by simp)
  exact m.resolve_left fun c => p0 (σ.injective (c.trans z.symm))

lemma e_dil : four.IsDil e₁ ∧ four.IsDil e₂ ∧ four.IsDil e₃ :=
  ⟨dil_of (by decide), dil_of (by decide), dil_of (by decide)⟩

lemma four_dil (σ : Equiv.Perm (Fin 4)) :
    four.IsDil σ ↔ σ = 1 ∨ σ = e₁ ∨ σ = e₂ ∨ σ = e₃ := by
  constructor
  · intro h
    have go : ∀ e : Equiv.Perm (Fin 4), four.IsDil e → e * e = 1 → e (σ 0) = 0 → σ = e :=
      fun e d s z => by
        have := fix_zero (dil_mul d h) z
        rw [← s] at this; exact mul_left_cancel this
    have : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases this (σ 0) with k | k | k | k
    · exact Or.inl (fix_zero h k)
    · exact Or.inr (Or.inl (go _ e_dil.1 (by decide) (by rw [k]; decide)))
    · exact Or.inr (Or.inr (Or.inl (go _ e_dil.2.1 (by decide) (by rw [k]; decide))))
    · exact Or.inr (Or.inr (Or.inr (go _ e_dil.2.2 (by decide) (by rw [k]; decide))))
  · rintro (rfl | rfl | rfl | rfl)
    exacts [dil_one, e_dil.1, e_dil.2.1, e_dil.2.2]

lemma four_trans {σ : Equiv.Perm (Fin 4)} (h : four.IsDil σ) : four.IsTrans σ := by
  refine ⟨h, ?_⟩
  rcases (four_dil σ).mp h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  all_goals exact Or.inr (by decide)

/-- (D1) holds, since a class has only two lines. It makes `T` commutative, so that the ring
can be formed. -/
instance : D1 four where
  out := by
    intro a ha b hb c hc ab ac bc pab pac
    have x := ((four_par ha hb).mp pab).resolve_left ab.symm
    have y := ((four_par ha hc).mp pac).resolve_left ac.symm
    exact (bc (x.trans y.symm)).elim

/-- Step 3: a number sends each translation to itself or to `0`, since each `T_π` consists of
`0` and one more translation. -/
lemma four_values (α : four.K) (τ : four.V) : α.1 τ = 0 ∨ α.1 τ = τ := by
  by_cases t : τ = 0
  · left; rw [t]; exact map_zero (α.1 : four.V →+ four.V)
  refine or_iff_not_imp_left.mpr fun a => ?_
  have f := (mv_ne t 0).symm
  have d := α.2 _ (ln_line f) τ (dir_self (mv_trans τ) f.symm)
  have m := dir_on (ln_line f) d (ln_left f)
  rw [four_ln f] at m
  exact mv_ext (m.resolve_left (mv_ne a 0))

lemma four_ring (α : four.K) : α = 0 ∨ α = 1 := by
  by_cases h : ∃ τ : four.V, τ ≠ 0 ∧ α.1 τ = τ
  · obtain ⟨τ, t, a⟩ := h
    refine Or.inr (Subtype.ext (AddMonoidHom.ext fun ρ => ?_))
    change α.1 ρ = ρ
    refine (four_values α ρ).elim (fun b => ?_) id
    -- otherwise `τ + ρ` goes to `τ`, which is neither `τ + ρ` nor `0`
    have s : α.1 (τ + ρ) = τ := by
      rw [show α.1 (τ + ρ) = α.1 τ + α.1 ρ from map_add (α.1 : four.V →+ four.V) τ ρ, a, b,
        add_zero]
    rcases four_values α (τ + ρ) with c | c
    · exact (t (s.symm.trans c)).elim
    · have r : ρ = 0 := by simpa using s.symm.trans c
      rw [b, r]
  · push Not at h
    refine Or.inl (Subtype.ext (AddMonoidHom.ext fun ρ => ?_))
    change α.1 ρ = 0
    by_cases r : ρ = 0
    · rw [r]; exact map_zero (α.1 : four.V →+ four.V)
    · exact (four_values α ρ).resolve_right (h ρ r)

end Arche.Lessons.GeoCoordinates.Plane.AffinePlane

namespace Arche.Lessons.GeoCoordinates.FourPoints
open Plane Plane.AffinePlane

/-- x.geo.coordinates.four-points.solution. Parts (a), (b), (c), in this order. -/
theorem four_points :
    ((∀ l, l ∈ four.lines ↔ l.ncard = 2) ∧
      four.lines = {{0, 1}, {2, 3}, {0, 2}, {1, 3}, {0, 3}, {1, 2}} ∧
      ({0, 1} : Set (Fin 4))ᶜ = {2, 3} ∧ ({0, 2} : Set (Fin 4))ᶜ = {1, 3} ∧
      ({0, 3} : Set (Fin 4))ᶜ = {1, 2} ∧
      ∀ l ∈ four.lines, ∀ m ∈ four.lines, Par l m ↔ m = l ∨ m = lᶜ) ∧
    ((∀ σ, four.IsDil σ ↔ σ = 1 ∨ σ = e₁ ∨ σ = e₂ ∨ σ = e₃) ∧
      ∀ σ, four.IsDil σ → four.IsTrans σ) ∧
    ((0 : four.K) ≠ 1 ∧ (∀ α : four.K, α = 0 ∨ α = 1) ∧
      Nat.card (Equiv.Perm (Fin 4)) = 24 ∧
      (∀ σ : Equiv.Perm (Fin 4), ∀ l, l ∈ four.lines ↔ σ '' l ∈ four.lines) ∧
      {σ | four.IsDil σ}.ncard = 4) := by
  have two : ∀ l, l ∈ four.lines ↔ l.ncard = 2 := fun l => Set.ncard_eq_two.symm
  refine ⟨⟨two, four_classes.1, four_classes.2.1, four_classes.2.2.1, four_classes.2.2.2,
    fun l hl m hm => four_par hl hm⟩, ⟨four_dil, fun _ => four_trans⟩, ?_, four_ring, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨τ, t⟩ := exists_ne (0 : four.V)
    exact t (DFunLike.congr_fun (congrArg Subtype.val h) τ).symm
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  · intro σ l
    rw [two, two, Set.ncard_image_of_injective _ σ.injective]
  · have : {σ | four.IsDil σ} = (({1, e₁, e₂, e₃} : Finset (Equiv.Perm (Fin 4))) :
        Set (Equiv.Perm (Fin 4))) := by
      ext σ; simp [four_dil]
    rw [this, Set.ncard_coe_finset]; decide

end Arche.Lessons.GeoCoordinates.FourPoints
