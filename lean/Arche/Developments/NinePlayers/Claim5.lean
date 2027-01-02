import Arche.Developments.NinePlayers.Claim6
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.geo.affine.coordinates.nine-players`, stated in the section
"What is a number?".

For a plane `A` with the theorem of Desargues for parallel lines, `A.V` is the lessons' commutative
group of shifts, written with `+`, and `mv τ` is the map of the points that belongs to the shift `τ`.
`A.K` is the lessons' ring of numbers. The plane `nine` of the timetable is that of the claim `m1`.
-/

namespace Arche.Developments.NinePlayers.Claim5
open Arche.Lessons.GeoCoordinates Arche.Lessons.GeoCoordinates.Plane
open Arche.Lessons.GeoCoordinates.Plane.AffinePlane
open Claim1 Claim6

section
variable {P Q : Type*} {A : AffinePlane P} {B : AffinePlane Q}

/-- The theorem of Desargues speaks of points and lines only, so it passes along a bijection that
respects lines. -/
lemma d1_transfer {φ : P ≃ Q} (h : Coll A B φ) [D1 B] : D1 A where
  out := by
    intro a ha b hb c hc ab ac bc pab pac pbc X hX X' hX' Y hY Y' hY' Z hZ Z' hZ' h1 h2
    have ne : ∀ {l m : Set P}, l ≠ m → Par l m → ∀ {x y}, x ∈ l → y ∈ m → x ≠ y :=
      fun {l m} n k {x y} hx hy e => n (k.eq hx (e ▸ hy))
    have up : ∀ {p q r s}, p ≠ q → r ≠ s → Par (A.ln p q) (A.ln r s) →
        Par (B.ln (φ p) (φ q)) (B.ln (φ r) (φ s)) := fun {p q r s} n k e => by
      rw [← h.ln n, ← h.ln k]; exact par_image e
    have inj := φ.injective.image_injective
    have := D1.out (A := B) _ ((h a).mp ha) _ ((h b).mp hb) _ ((h c).mp hc) (inj.ne ab) (inj.ne ac)
      (inj.ne bc) (par_image pab) (par_image pac) (par_image pbc) _ ⟨X, hX, rfl⟩ _ ⟨X', hX', rfl⟩
      _ ⟨Y, hY, rfl⟩ _ ⟨Y', hY', rfl⟩ _ ⟨Z, hZ, rfl⟩ _ ⟨Z', hZ', rfl⟩
      (up (ne ab pab hX hY) (ne ab pab hX' hY') h1) (up (ne ac pac hX hZ) (ne ac pac hX' hZ') h2)
    rw [← h.ln (ne bc pbc hY hZ), ← h.ln (ne bc pbc hY' hZ')] at this
    have := par_image (φ := φ.symm) this
    rwa [φ.symm_image_image, φ.symm_image_image] at this

/-- The map `f` of the group of shifts respects sums. -/
def RespectsSums (A : AffinePlane P) [D1 A] (f : A.V → A.V) : Prop :=
  ∀ τ ρ, f (τ + ρ) = f τ + f ρ

/-- The map `f` sends every shift to `0` or to one with the same direction: for every point `p` the
line from `p` to its image under `f τ` is parallel to the line from `p` to its image under `τ`. -/
def KeepsDirections (A : AffinePlane P) [D1 A] (f : A.V → A.V) : Prop :=
  ∀ τ, f τ = 0 ∨ (τ ≠ 0 ∧ ∀ p, Par (A.ln p (mv (f τ) p)) (A.ln p (mv τ p)))

/-- The maps with these two properties are the elements of the lessons' ring `A.K`. -/
lemma number_iff [D1 A] (f : A.V → A.V) :
    RespectsSums A f ∧ KeepsDirections A f ↔ ∃ α : A.K, ∀ τ, f τ = α.1 τ := by
  constructor
  · rintro ⟨add, dir⟩
    refine ⟨⟨AddMonoidHom.mk' f add, fun l hl τ h => ?_⟩, fun _ => rfl⟩
    change A.IsDir l (mv (f τ))
    rcases dir τ with z | ⟨t, k⟩
    · rw [z]; exact dir_zero hl
    · refine ⟨mv_trans _, fun p g => ?_⟩
      have n := mv_ne t p
      exact par_trans (ln_line (Ne.symm g)) (ln_line (Ne.symm n)) hl (k p) (h.2 p n)
  · rintro ⟨α, h⟩
    refine ⟨fun τ ρ => by simp only [h]; exact map_add (α.1 : A.V →+ A.V) τ ρ, fun τ => ?_⟩
    rw [h]
    refine or_iff_not_imp_left.mpr fun z => ?_
    have t : τ ≠ 0 := by rintro rfl; exact z (map_zero (α.1 : A.V →+ A.V))
    refine ⟨t, fun p => ?_⟩
    exact (α.2 _ (ln_line (mv_ne t p).symm) τ (dir_self (mv_trans τ) (mv_ne t p))).2 p (mv_ne z p)

/-- The map of the points that belongs to `n τ` is that of `τ`, done `n` times. -/
lemma mv_nsmul [D1 A] (τ : A.V) (n : ℕ) (p : P) : mv (n • τ) p = (mv τ)^[n] p := by
  induction n with
  | zero => rw [zero_smul]; rfl
  | succ n ih => rw [succ_nsmul', Function.iterate_succ_apply', ← ih]; rfl

/-- A shift `τ ≠ 0`, taken `n` times, is `0` if and only if the sum of `n` ones is `0`, since a number
is known from its value at `τ`. -/
lemma nsmul_zero_iff [D1 A] {τ : A.V} (t : τ ≠ 0) (n : ℕ) :
    n • τ = 0 ↔ n • (1 : A.K) = 0 := by
  have e : (n • (1 : A.K)).1 τ = n • τ := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
  constructor
  · intro h
    exact Subtype.ext (kill (n • (1 : A.K)).2 t (e.trans h))
  · intro h
    rw [← e, h]; rfl

end

/-- The theorem of Desargues for parallel lines holds in the timetable. -/
instance : D1 nine := d1_transfer names_coll

/-- The numbers of the timetable are the remainders modulo 3. -/
lemma residues : Nonempty (nine.K ≃+* ZMod 3) :=
  Theorem.coordinate_theorem.{0, 0, 0, 0, 0, 0}.2.2.2 Player nine (ZMod 3) names names_coll

/-- The quarter turn of the real plane. -/
def turn (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)
/-- The map `(x, y) ↦ (2x, y)`. -/
def stretchFirst (v : ℝ × ℝ) : ℝ × ℝ := (2 * v.1, v.2)

/-- The map of the group of shifts of `ℝ²` that sends the shift by `v` to the shift by `f v`. -/
noncomputable def onShifts (f : ℝ × ℝ → ℝ × ℝ) (τ : (coord ℝ).V) : (coord ℝ).V := sh (f (sh.symm τ))

lemma onShifts_sums {f : ℝ × ℝ → ℝ × ℝ} (h : ∀ v w, f (v + w) = f v + f w) :
    RespectsSums (coord ℝ) (onShifts f) := fun τ ρ => by
  simp only [onShifts, map_add, h]

/-- If `f v` is no multiple of `v ≠ 0`, the map does not keep the direction of the shift by `v`. -/
lemma onShifts_dir {f : ℝ × ℝ → ℝ × ℝ} (v : ℝ × ℝ) (v0 : v ≠ 0) (h : ∀ t : ℝ, f v ≠ t • v) :
    ¬ KeepsDirections (coord ℝ) (onShifts f) := fun k => by
  have e : onShifts f (sh v) = sh (f v) := by simp [onShifts]
  have key : (coord ℝ).IsDir (L 0 v) (mv (sh (f v))) := by
    rcases k (sh v) with z | ⟨t, k⟩
    · rw [← e, z]; exact dir_zero (L_line v0)
    · refine ⟨mv_trans _, fun p g => ?_⟩
      have n := mv_ne t p
      have d := (sh_dir v v 0 v0).mpr ⟨1, (one_smul _ _).symm⟩
      exact par_trans (ln_line (Ne.symm g)) (ln_line (Ne.symm n)) (L_line v0) (e ▸ k p) (d.2 p n)
  obtain ⟨t, ht⟩ := (sh_dir (f v) v 0 v0).mp key
  exact h t ht

/-- The claim `m5`. -/
theorem certificate :
    -- the sum of two shifts is doing one after the other
    (∀ (τ ρ : nine.V) (p : Player), mv (τ + ρ) p = mv τ (mv ρ p)) ∧
    -- the maps of the group of shifts of the timetable that respect sums and send every shift to one
    -- with the same direction or to `0` are exactly the three maps `0`, `1` and `1 + 1`
    (∀ f : nine.V → nine.V, RespectsSums nine f ∧ KeepsDirections nine f ↔
      f = (fun _ => 0) ∨ f = (fun τ => τ) ∨ f = fun τ => τ + τ) ∧
    ((fun _ => 0 : nine.V → nine.V) ≠ (fun τ => τ) ∧
      (fun _ => 0 : nine.V → nine.V) ≠ (fun τ => τ + τ) ∧
      (fun τ => τ : nine.V → nine.V) ≠ fun τ => τ + τ) ∧
    -- these maps are the elements of the ring `nine.K`, with the sum and product of the page
    ((∀ f : nine.V → nine.V, RespectsSums nine f ∧ KeepsDirections nine f ↔
        ∃ α : nine.K, ∀ τ, f τ = α.1 τ) ∧
      (∀ (α β : nine.K) (τ : nine.V), (α + β).1 τ = α.1 τ + β.1 τ) ∧
      ∀ (α β : nine.K) (τ : nine.V), (α * β).1 τ = α.1 (β.1 τ)) ∧
    -- they are `0`, `1`, `1 + 1`, they add and multiply like the remainders modulo 3, and
    -- `1 + 1 + 1 = 0`
    (Nat.card nine.K = 3 ∧ (∀ α : nine.K, α = 0 ∨ α = 1 ∨ α = 1 + 1) ∧
      (∃ e : nine.K ≃ ZMod 3, e 0 = 0 ∧ e 1 = 1 ∧ e (1 + 1) = 2 ∧
        (∀ α β, e (α + β) = e α + e β) ∧ ∀ α β, e (α * β) = e α * e β) ∧
      (1 : nine.K) + 1 + 1 = 0 ∧ ∀ τ : nine.V, τ + τ + τ = 0) ∧
    -- in the real plane, where `sh v` is the shift by `v`, the quarter turn and `(x, y) ↦ (2x, y)`
    -- respect sums and do not keep all directions
    ((∀ v p : ℝ × ℝ, mv (sh v) p = p + v) ∧ (∀ x y : ℝ, turn (x, y) = (-y, x)) ∧
      (∀ x y : ℝ, stretchFirst (x, y) = (2 * x, y)) ∧
      (RespectsSums (coord ℝ) (onShifts turn) ∧ ¬ KeepsDirections (coord ℝ) (onShifts turn)) ∧
      RespectsSums (coord ℝ) (onShifts stretchFirst) ∧
        ¬ KeepsDirections (coord ℝ) (onShifts stretchFirst)) ∧
    -- the dictionary, for every affine plane `A` with the theorem of Desargues for parallel lines: a
    -- shift different from `0`, done `n` times, is `0` if and only if `1 + 1 + ... + 1`, with `n`
    -- ones, is `0` in the numbers of the plane
    (∀ (P : Type*) (A : AffinePlane P) [D1 A] (τ : A.V), τ ≠ 0 → ∀ n : ℕ,
      ((∀ p, (mv τ)^[n] p = p) ↔ n • τ = 0) ∧ (n • τ = 0 ↔ n • (1 : A.K) = 0)) := by
  obtain ⟨e⟩ := residues
  have e2 : e (1 + 1) = 2 := by rw [map_add, map_one]; decide
  have all : ∀ α : nine.K, α = 0 ∨ α = 1 ∨ α = 1 + 1 := fun α => by
    have : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases this (e α) with h | h | h
    · exact Or.inl (e.injective (h.trans (map_zero e).symm))
    · exact Or.inr (Or.inl (e.injective (h.trans (map_one e).symm)))
    · exact Or.inr (Or.inr (e.injective (h.trans e2.symm)))
  have three : (1 : nine.K) + 1 + 1 = 0 := e.injective (by
    rw [map_add, e2, map_one, map_zero]; decide)
  have triple : ∀ τ : nine.V, τ + τ + τ = 0 := fun τ =>
    DFunLike.congr_fun (congrArg Subtype.val three) τ
  obtain ⟨σ, s⟩ := exists_ne (0 : nine.V)
  refine ⟨fun _ _ _ => rfl, fun f => ?_, ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩,
    ⟨number_iff, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨by rw [Nat.card_congr e.toEquiv, Nat.card_zmod], all,
      ⟨e.toEquiv, map_zero e, map_one e, e2, map_add e, map_mul e⟩, three, triple⟩,
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ⟨?_, ?_⟩, ?_, ?_⟩,
    fun P A _ τ t n => ⟨⟨fun h => ?_, fun h p => ?_⟩, nsmul_zero_iff t n⟩⟩
  · rw [number_iff]
    constructor
    · rintro ⟨α, h⟩
      rcases all α with rfl | rfl | rfl
      · exact Or.inl (funext h)
      · exact Or.inr (Or.inl (funext h))
      · exact Or.inr (Or.inr (funext h))
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, fun _ => rfl⟩, ⟨1, fun _ => rfl⟩, ⟨1 + 1, fun _ => rfl⟩]
  · exact s (congrFun h σ).symm
  · have a : 0 = σ + σ := congrFun h σ
    have := triple σ
    rw [← a, zero_add] at this
    exact s this
  · have a : σ = σ + σ := congrFun h σ
    exact s (left_eq_add.mp a)
  · exact onShifts_sums fun v w => Prod.ext (by simp [turn]; ring) (by simp [turn])
  · refine onShifts_dir (1, 0) (by simp) fun t h => ?_
    have := congrArg Prod.snd h
    simp [turn] at this
  · exact onShifts_sums fun v w => Prod.ext (by simp [stretchFirst]; ring) (by simp [stretchFirst])
  · refine onShifts_dir (1, 1) (by simp) fun t h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [stretchFirst, Prod.smul_mk, smul_eq_mul, mul_one] at h1 h2
    linarith
  · exact Additive.toMul.injective (Subtype.ext (Equiv.ext fun p => (mv_nsmul τ n p).trans (h p)))
  · rw [← mv_nsmul, h]; rfl

end Arche.Developments.NinePlayers.Claim5
