import Arche.Developments.NinePlayers.Claim11
import Arche.Developments.NinePlayers.Claim5
import Arche.Developments.NinePlayers.Claim8
import Arche.Developments.OnePicture.Claim4

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.geo.projective.order.one-picture-in-common`, stated in the
section "Which decks have numbers?" with its pause and its table.

Affine planes, the plane `coord K` on `K × K` and the two conditions `D1` (three parallel lines) and
`D2` (three lines through a point), which together are the theorem of Desargues, are those of the
lessons on `geo.coordinates.theorem`.
-/

namespace Arche.Developments.OnePicture.Claim5
open Arche.Lessons.ProjectivePlanes Arche.Lessons.GeoCoordinates
open Arche.Lessons.GeoCoordinates.Plane Arche.Lessons.GeoCoordinates.Plane.AffinePlane
open Arche.Developments.NinePlayers Arche.Developments.OnePicture.Claim4
open scoped LinearAlgebra.Projectivization

section Coordinates
variable {P Q : Type*} {A : AffinePlane P} {B : AffinePlane Q}

/-- The second condition of Desargues speaks of points and lines only, so it passes along a bijection
that respects lines. -/
theorem d2_transfer {φ : P ≃ Q} (h : Coll A B φ) [D2 B] : D2 A where
  out := by
    intro O a ha b hb c hc ab ac bc Oa Ob Oc X hX X' hX' Y hY Y' hY' Z hZ Z' hZ' nX nX' nY nY'
      nZ nZ' h1 h2
    have ne : ∀ {l m : Set P}, l ∈ A.lines → m ∈ A.lines → l ≠ m → O ∈ l → O ∈ m →
        ∀ {x y}, x ∈ l → x ≠ O → y ∈ m → x ≠ y :=
      fun {l m} hl hm n ol om {x y} hx nx hy e => nx (one hl hm n hx (e ▸ hy) ol om)
    have up : ∀ {p q r s}, p ≠ q → r ≠ s → Par (A.ln p q) (A.ln r s) →
        Par (B.ln (φ p) (φ q)) (B.ln (φ r) (φ s)) := fun {p q r s} n k e => by
      rw [← h.ln n, ← h.ln k]; exact par_image e
    have inj := φ.injective.image_injective
    have N := fun {x} (n : x ≠ O) => φ.injective.ne n
    have := D2.out (A := B) (φ O) _ ((h a).mp ha) _ ((h b).mp hb) _ ((h c).mp hc) (inj.ne ab)
      (inj.ne ac) (inj.ne bc) ⟨O, Oa, rfl⟩ ⟨O, Ob, rfl⟩ ⟨O, Oc, rfl⟩ _ ⟨X, hX, rfl⟩ _ ⟨X', hX', rfl⟩
      _ ⟨Y, hY, rfl⟩ _ ⟨Y', hY', rfl⟩ _ ⟨Z, hZ, rfl⟩ _ ⟨Z', hZ', rfl⟩ (N nX) (N nX') (N nY) (N nY')
      (N nZ) (N nZ') (up (ne ha hb ab Oa Ob hX nX hY) (ne ha hb ab Oa Ob hX' nX' hY') h1)
      (up (ne ha hc ac Oa Oc hX nX hZ) (ne ha hc ac Oa Oc hX' nX' hZ') h2)
    rw [← h.ln (ne hb hc bc Ob Oc hY nY hZ), ← h.ln (ne hb hc bc Ob Oc hY' nY' hZ')] at this
    have := par_image (φ := φ.symm) this
    rwa [φ.symm_image_image, φ.symm_image_image] at this

/-- The points of `A` are named by the pairs of elements of `K`, so that the lines are the sets
`p + Kv` with `v ≠ 0`. -/
def Names (A : AffinePlane P) (K : Type*) [DivisionRing K] (φ : P ≃ K × K) : Prop :=
  ∀ l : Set P, l ∈ A.lines ↔ ∃ p v : K × K, v ≠ 0 ∧ φ '' l = {x | ∃ t : K, x = p + t • v}

variable {K : Type*} [DivisionRing K]

/-- A line has as many points as there are numbers. -/
theorem card_numbers {φ : P ≃ K × K} (h : Names A K φ) {l : Set P} (hl : l ∈ A.lines) :
    Nat.card K = Nat.card l := by
  obtain ⟨p, v, hv, e⟩ := (h l).1 hl
  have inj : Function.Injective fun t : K => p + t • v := fun s t k =>
    smul_left_injective K hv (add_left_cancel k)
  rw [← Nat.card_range_of_injective inj, Nat.card_congr (φ.image l), e]
  refine congrArg (fun s : Set (K × K) => Nat.card s) (Set.ext fun x => ?_)
  exact exists_congr fun t => eq_comm

theorem desargues_of_names {φ : P ≃ K × K} (h : Names A K φ) : D1 A ∧ D2 A :=
  ⟨Claim5.d1_transfer (B := coord K) h, d2_transfer (B := coord K) h⟩

end Coordinates

/-- A plane in which the theorem of Desargues holds has coordinates, from the lesson. -/
theorem names_of_desargues {P : Type*} (A : AffinePlane P) (h1 : D1 A) (h2 : D2 A) :
    ∃ φ : P ≃ A.K × A.K, Names A A.K φ := by
  obtain ⟨o, a, b, oa, ob, -, t⟩ := A.triangle
  obtain ⟨φ, h, -⟩ := coordinates oa ob fun k => t _ (ln_line oa) ⟨ln_left oa, ln_right oa, k⟩
  exact ⟨φ, h⟩

section Fields
variable (K : Type*) [Field K]

/-- The projective plane over `K`: the point `p` is on the line `l` if `p` and `l`, written with three
coordinates, are orthogonal. -/
def Over (p l : ℙ K (Fin 3 → K)) : Prop := p.orthogonal l

theorem over_card [Finite K] : Nat.card (ℙ K (Fin 3 → K)) = Nat.card K ^ 2 + Nat.card K + 1 := by
  rw [Projectivization.card_of_finrank K _ (n := 3) (by simp)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  ring

theorem over_order [Finite K] : HasOrder (Over K) (Nat.card K) := by
  obtain ⟨-, j, m, a, b, c, d, t1, t2, t3, t4⟩ := OverField.certificate K
  have two : 1 < Nat.card (ℙ K (Fin 3 → K)) := by
    rw [over_card]; have := Nat.card_pos (α := K); omega
  have fin : Finite (ℙ K (Fin 3 → K)) := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial (ℙ K (Fin 3 → K)) := Finite.one_lt_card_iff_nontrivial.1 two
  -- any two points, equal or not, are on a line
  have line : ∀ p q : ℙ K (Fin 3 → K), ∃ l, p.orthogonal l ∧ q.orthogonal l := fun p q => by
    by_cases e : p = q
    · obtain ⟨r, hr⟩ := exists_ne p
      obtain ⟨l, h1, -⟩ := (j p r hr.symm).exists
      exact ⟨l, h1, e ▸ h1⟩
    · exact (j p q e).exists
  have ne : ∀ {x y z}, OverField.triangle (K := K) x y z → x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    intro x y z t
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · obtain ⟨l, h1, h2⟩ := line x z; exact t l h1 h1 h2
    · obtain ⟨l, h1, h2⟩ := line x y; exact t l h1 h2 h1
    · obtain ⟨l, h1, h2⟩ := line x y; exact t l h1 h2 h2
  exact order_of_card ⟨j, m, a, b, c, d, (ne t1).1, (ne t1).2.1, (ne t2).2.1, (ne t1).2.2,
    (ne t2).2.2, (ne t3).2.2, fun l => ⟨fun h => t1 l h.1 h.2.1 h.2.2,
      fun h => t2 l h.1 h.2.1 h.2.2, fun h => t3 l h.1 h.2.1 h.2.2,
      fun h => t4 l h.1 h.2.1 h.2.2⟩⟩ (over_card K)

end Fields

/-- For a power of a prime there is a field, and its plane. -/
theorem deck (p k c : ℕ) (hp : p.Prime) (hk : k ≠ 0) (hc : c = (p ^ k) ^ 2 + p ^ k + 1) :
    ∃ (K : Type) (_ : Field K), Nat.card K = p ^ k ∧ HasOrder (Over K) (p ^ k) ∧
      Nat.card (ℙ K (Fin 3 → K)) = c := by
  obtain ⟨K, _, h⟩ := Arche.Drills.Items.HalfOfGlass.exists_field p k hp hk
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ hp.ne_zero)
  exact ⟨K, _, h, h ▸ over_order K, by rw [over_card, h, hc]⟩

universe u

/-- The claim `m5`. -/
theorem certificate :
    -- the affine plane `A` with coordinates in the division ring `K`: `K` has as many elements as a
    -- line has points; if this is a number `n`, then `K` is a field and `n` is a power of a prime
    (∀ (P : Type*) (A : AffinePlane P) (K : Type*) [DivisionRing K] (φ : P ≃ K × K), Names A K φ →
      (∀ l ∈ A.lines, Nat.card K = Nat.card l) ∧
      ∀ n : ℕ, n ≠ 0 → (∀ l ∈ A.lines, Nat.card l = n) →
        Nat.card K = n ∧ (∀ x y : K, x * y = y * x) ∧ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k) ∧
    -- the theorem of Desargues holds in `K × K` for every division ring, with the lines `p + Kv`
    (∀ (K : Type*) [DivisionRing K],
      (coord K).lines = {l | ∃ p v : K × K, v ≠ 0 ∧ l = {x | ∃ t : K, x = p + t • v}} ∧
      D1 (coord K) ∧ D2 (coord K)) ∧
    -- an affine plane has coordinates in a division ring iff the theorem of Desargues holds in it
    (∀ (P : Type*) (A : AffinePlane P) (K : Type*) [DivisionRing K] (φ : P ≃ K × K), Names A K φ →
      D1 A ∧ D2 A) ∧
    (∀ (P : Type u) (A : AffinePlane P),
      (∃ (K : Type u) (_ : DivisionRing K) (φ : P ≃ K × K), Names A K φ) ↔ D1 A ∧ D2 A) ∧
    -- an affine plane with `81` points, `9` on each line, in which the theorem of Desargues fails, and
    -- which has no coordinates
    (∃ (P : Type) (A : AffinePlane P), Nat.card P = 81 ∧ (∀ l ∈ A.lines, Nat.card l = 9) ∧
      ¬ (D1 A ∧ D2 A) ∧
      ∀ (K : Type*) [DivisionRing K] (φ : P ≃ K × K), ¬ Names A K φ) ∧
    -- a deck with `10` pictures on each of `91` cards in which a figure of Desargues does not close
    (∃ (X Y : Type) (I : X → Y → Prop), HasOrder I 9 ∧ Nat.card X = 91 ∧ Nat.card Y = 91 ∧
      ∃ F : Arche.Drills.Items.HalfOfGlass.Figure I, F.points.Nodup ∧ ¬ F.Closes) ∧
    -- the rows of the table with "from a field": the order and the number of points and of lines
    ∀ r ∈ [(2, 7), (3, 13), (4, 21), (5, 31), (7, 57), (8, 73), (9, 91), (11, 133)],
      ∃ (K : Type) (_ : Field K), Nat.card K = r.1 ∧ HasOrder (Over K) r.1 ∧
        Nat.card (ℙ K (Fin 3 → K)) = r.2 := by
  refine ⟨fun P A K _ φ h => ⟨fun l => card_numbers h, fun n n0 hn => ?_⟩,
    fun K _ => ⟨rfl, inferInstance, inferInstance⟩, fun P A K _ φ => desargues_of_names,
    fun P A => ⟨fun ⟨K, _, φ, h⟩ => desargues_of_names h, fun h => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨a, b, -, ab, -⟩ := A.triangle
    have c := (card_numbers h (ln_line ab)).trans (hn _ (ln_line ab))
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨comm, pow, -⟩ := Claim8.finite_ring K
    obtain ⟨p, k, hp, hk, e⟩ := (isPrimePow_nat_iff _).1 pow
    exact ⟨c, comm, p, k, hp, hk, by rw [e, c]⟩
  · obtain ⟨φ, hφ⟩ := @names_of_desargues P A h.1 h.2
    have := h.1
    exact ⟨A.K, inferInstance, φ, hφ⟩
  · have no : ¬ (D1 Claim11.plane ∧ D2 Claim11.plane) := Claim11.certificate.2.2.2.2.2.2.2
    exact ⟨_, Claim11.plane, by simp, fun l hl => (Nat.card_coe_set_eq l).trans
      (Claim11.nine_points hl), no, fun K _ φ h => no (desargues_of_names h)⟩
  · obtain ⟨X, Y, I, h, -, c1, c2, F⟩ :=
      Arche.Drills.Items.HalfOfGlass.what_follows.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.1
    exact ⟨X, Y, I, order_of_card h c1, c1, c2, F⟩
  · simp only [List.forall_mem_cons]
    exact ⟨deck 2 1 7 (by norm_num) (by norm_num) rfl, deck 3 1 13 (by norm_num) (by norm_num) rfl,
      deck 2 2 21 (by norm_num) (by norm_num) rfl, deck 5 1 31 (by norm_num) (by norm_num) rfl,
      deck 7 1 57 (by norm_num) (by norm_num) rfl, deck 2 3 73 (by norm_num) (by norm_num) rfl,
      deck 3 2 91 (by norm_num) (by norm_num) rfl, deck 11 1 133 (by norm_num) (by norm_num) rfl,
      by simp⟩

end Arche.Developments.OnePicture.Claim5
