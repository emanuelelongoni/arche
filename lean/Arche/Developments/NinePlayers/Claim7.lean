import Arche.Lessons.GeoCoordinates.Finite

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.geo.affine.coordinates.nine-players`, stated in the section
"What a picture says about calculation".

`AffinePlane`, `Par` (equal or without a common point), `ln` (the line through two points) and
`IsDil` (dilatation) are those of the lessons on coordinates. The points `A'`, `B'`, `C'` of the
page are `a'`, `b'`, `c'` here. The product `k * h` is `h` followed by `k`.
-/

namespace Arche.Developments.NinePlayers.Claim7
open Arche.Lessons.GeoCoordinates.Plane Arche.Lessons.GeoCoordinates.Plane.AffinePlane

section
variable {P : Type*} {A : AffinePlane P} {l m : Set P} {o : P}

/-- A point of `l` and a point of `m` are different if the first one is not `o`. -/
lemma ne_across (hl : l ∈ A.lines) (hm : m ∈ A.lines) (lm : l ≠ m) (ol : o ∈ l) (om : o ∈ m)
    {x y : P} (hx : x ∈ l) (n : x ≠ o) (hy : y ∈ m) : x ≠ y := fun e =>
  n (one hl hm lm hx (e ▸ hy) ol om)

/-- A dilatation that fixes `o` sends every line through `o` to itself. -/
lemma keeps {σ : Equiv.Perm P} (h : A.IsDil σ) (ho : σ o = o) (hm : m ∈ A.lines) (om : o ∈ m)
    {x : P} (hx : x ∈ m) : σ x ∈ m :=
  (dil_image h hm).2.eq ⟨o, om, ho⟩ om ▸ ⟨x, hx, rfl⟩

/-- If a dilatation `σ` fixes `o` and sends `x` on `l` to `y`, then for `u`, `v` on `m` the lines
`xu` and `yv` are parallel exactly if `σ` sends `u` to `v`. -/
lemma par_iff (hl : l ∈ A.lines) (hm : m ∈ A.lines) (lm : l ≠ m) (ol : o ∈ l) (om : o ∈ m)
    {σ : Equiv.Perm P} (h : A.IsDil σ) (ho : σ o = o) {x y u v : P} (hx : x ∈ l) (nx : x ≠ o)
    (hy : y ∈ l) (ny : y ≠ o) (hu : u ∈ m) (hv : v ∈ m) (e : σ x = y) :
    Par (A.ln x u) (A.ln y v) ↔ σ u = v := by
  have xu := ne_across hl hm lm ol om hx nx hu
  have yv := ne_across hl hm lm ol om hy ny hv
  have su := keeps h ho hm om hu
  have ysu := ne_across hl hm lm ol om hy ny su
  have d := h x u xu
  rw [e] at d
  constructor
  · intro p
    have q := (par_trans (ln_line ysu) (ln_line xu) (ln_line yv) d p).eq (ln_left ysu) (ln_left yv)
    by_contra n
    have a : A.ln y (σ u) = m := ln_eq (ln_line ysu) n (ln_right ysu) (q ▸ ln_right yv) ▸
      ln_eq hm n su hv
    exact ne_across hl hm lm ol om hy ny (a ▸ ln_left ysu) rfl
  · rintro rfl
    exact d.symm

/-- The theorem of Pappus for three different points on each line. -/
def PappianDistinct (A : AffinePlane P) : Prop :=
  ∀ o, ∀ l ∈ A.lines, ∀ m ∈ A.lines, l ≠ m → o ∈ l → o ∈ m →
    ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ a' ∈ m, ∀ b' ∈ m, ∀ c' ∈ m,
    a ≠ o → b ≠ o → c ≠ o → a' ≠ o → b' ≠ o → c' ≠ o →
    a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' →
    Par (A.ln a b') (A.ln b a') → Par (A.ln b c') (A.ln c b') → Par (A.ln a c') (A.ln c a')

/-- Two lines through `x` that are parallel meet `m` in the same point. -/
lemma same (hm : m ∈ A.lines) {x u v : P} (hx : x ∉ m) (hu : u ∈ m) (hv : v ∈ m)
    (h : Par (A.ln x u) (A.ln x v)) : u = v := by
  have xu : x ≠ u := by rintro rfl; exact hx hu
  have xv : x ≠ v := by rintro rfl; exact hx hv
  have e := h.eq (ln_left xu) (ln_left xv)
  by_contra n
  exact hx (ln_eq hm n hu hv ▸ ln_eq (ln_line xu) n (ln_right xu) (e ▸ ln_right xv) ▸ ln_left xu)

/-- If two of the points are equal, the figure closes by itself. -/
lemma pappian_iff (A : AffinePlane P) : Pappian A ↔ PappianDistinct A := by
  constructor
  · intro h o l hl m hm lm ol om a ha b hb c hc a' ha' b' hb' c' hc' na nb nc na' nb' nc'
      _ _ _ _ _ _
    exact h o l hl m hm lm ol om a ha b hb c hc a' ha' b' hb' c' hc' na nb nc na' nb' nc'
  intro h o l hl m hm lm ol om a ha b hb c hc a' ha' b' hb' c' hc' na nb nc na' nb' nc' h1 h2
  have L : ∀ {x}, x ∈ l → x ≠ o → x ∉ m := fun {x} hx n k =>
    ne_across hl hm lm ol om hx n k rfl
  have M : ∀ {x}, x ∈ m → x ≠ o → x ∉ l := fun {x} hx n k => n (one hl hm lm k hx ol om)
  have T := fun {p q r s t u : P} (pq : p ≠ q) (rs : r ≠ s) (tu : t ≠ u)
    (x : Par (A.ln p q) (A.ln r s)) (y : Par (A.ln r s) (A.ln t u)) =>
      par_trans (ln_line pq) (ln_line rs) (ln_line tu) x y
  have N : ∀ {x y}, x ∈ l → x ≠ o → y ∈ m → x ≠ y := ne_across hl hm lm ol om
  by_cases ab : a = b
  · subst ab
    rw [← same hm (L ha na) hb' ha' h1]; exact h2
  by_cases bc : b = c
  · subst bc
    rw [same hm (L hb nb) hc' hb' h2]; exact h1
  by_cases ac : a = c
  · subst ac
    have := T (N hb nb hc') (N ha na hb') (N hb nb ha') h2 h1
    rw [same hm (L hb nb) hc' ha' this]; exact Par.refl _
  by_cases ab' : a' = b'
  · subst ab'
    rw [ln_comm a, ln_comm b] at h1
    exact (ab (same hl (M ha' na') ha hb h1)).elim
  by_cases bc' : b' = c'
  · subst bc'
    rw [ln_comm b, ln_comm c] at h2
    exact (bc (same hl (M hb' nb') hb hc h2)).elim
  by_cases ac' : a' = c'
  · subst ac'
    have := T (N ha na hb') (N hb nb ha') (N hc nc hb') h1 h2
    rw [ln_comm a, ln_comm c] at this
    exact (ac (same hl (M hb' nb') ha hc this)).elim
  exact h o l hl m hm lm ol om a ha b hb c hc a' ha' b' hb' c' hc' na nb nc na' nb' nc'
    ab ac bc ab' ac' bc' h1 h2

end

/-- The claim `m7`. -/
theorem certificate :
    -- in any affine plane let `l`, `m` be different lines through `o`
    (∀ (P : Type*) (A : AffinePlane P), ∀ l ∈ A.lines, ∀ m ∈ A.lines, l ≠ m →
      ∀ o ∈ l, o ∈ m →
      -- with `a`, `b`, `c` on `l` and `a'`, `b'`, `c'` on `m`, none equal to `o`
      ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ a' ∈ m, ∀ b' ∈ m, ∀ c' ∈ m,
      a ≠ o → b ≠ o → c ≠ o → a' ≠ o → b' ≠ o → c' ≠ o →
      Par (A.ln a b') (A.ln b a') → Par (A.ln b c') (A.ln c b') →
      -- let `h`, `k` be dilatations that fix `o`, with `h a = b` and `k b = c`
      ∀ h k : Equiv.Perm P, A.IsDil h → A.IsDil k → h o = o → k o = o → h a = b → k b = c →
        h b' = a' ∧ k c' = b' ∧
        (Par (A.ln a c') (A.ln c a') ↔ (k * h) c' = (h * k) c') ∧
        ((k * h) c' = (h * k) c' ↔ k * h = h * k)) ∧
    -- for a division ring `K` the figure of Pappus closes for all choices in `K × K` exactly if
    -- `K` is commutative, and it is enough to ask this for three different points on each line
    ∀ (K : Type*) [DivisionRing K],
      ((∀ o, ∀ l ∈ (coord K).lines, ∀ m ∈ (coord K).lines, l ≠ m → o ∈ l → o ∈ m →
        ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ a' ∈ m, ∀ b' ∈ m, ∀ c' ∈ m,
        a ≠ o → b ≠ o → c ≠ o → a' ≠ o → b' ≠ o → c' ≠ o →
        Par ((coord K).ln a b') ((coord K).ln b a') → Par ((coord K).ln b c') ((coord K).ln c b') →
        Par ((coord K).ln a c') ((coord K).ln c a')) ↔ ∀ x y : K, x * y = y * x) ∧
      (PappianDistinct (coord K) ↔ ∀ x y : K, x * y = y * x) := by
  refine ⟨?_, fun K _ => ⟨pappian_coord, (pappian_iff _).symm.trans pappian_coord⟩⟩
  intro P A l hl m hm lm o ol om a ha b hb c hc a' ha' b' hb' c' hc' na nb nc na' _ nc' h1 h2
    h k dh dk ho ko ab bc
  have e1 : h b' = a' := (par_iff hl hm lm ol om dh ho ha na hb nb hb' ha' ab).mp h1
  have e2 : k c' = b' := (par_iff hl hm lm ol om dk ko hb nb hc nc hc' hb' bc).mp h2
  have e3 : (h * k) c' = a' := by rw [Equiv.Perm.mul_apply, e2, e1]
  refine ⟨e1, e2, ?_, fun e => ?_, fun e => by rw [e]⟩
  · rw [e3]
    exact par_iff hl hm lm ol om (dil_mul dk dh) (by rw [Equiv.Perm.mul_apply, ho, ko]) ha na hc nc
      hc' ha' (by rw [Equiv.Perm.mul_apply, ab, bc])
  · exact dil_ext (dil_mul dk dh) (dil_mul dh dk) nc'.symm
      (by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ho, ko, ho]) e

end Arche.Developments.NinePlayers.Claim7
