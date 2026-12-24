import Arche.Lessons.GeoCoordinates.Theorem
import Arche.Lessons.PlaneGeometry.Pappus
import Arche.Lessons.NoncommutativeRings.WedderburnLittle

/-! Pappus in a plane with coordinates, and finite planes. -/

namespace Arche.Lessons.GeoCoordinates.Plane.AffinePlane
open PlaneGeometry.Pappus (spanOf allFrames pappus)

/-- The theorem of Pappus holds in the plane, in the form of geo.coordinates.finite. -/
def Pappian {P : Type*} (A : AffinePlane P) : Prop :=
  ∀ o, ∀ l ∈ A.lines, ∀ m ∈ A.lines, l ≠ m → o ∈ l → o ∈ m →
    ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ a' ∈ m, ∀ b' ∈ m, ∀ c' ∈ m,
    a ≠ o → b ≠ o → c ≠ o → a' ≠ o → b' ≠ o → c' ≠ o →
    Par (A.ln a b') (A.ln b a') → Par (A.ln b c') (A.ln c b') → Par (A.ln a c') (A.ln c a')

/-- The statement speaks of points and lines only, so it passes along a bijection that
respects lines. -/
lemma Pappian.transfer {P Q : Type*} {A : AffinePlane P} {B : AffinePlane Q} {φ : P ≃ Q}
    (h : Coll A B φ) (pap : Pappian B) : Pappian A := by
  intro o l hl m hm lm ol om a ha b hb c hc a' ha' b' hb' c' hc' na nb nc na' nb' nc' h1 h2
  have ne : ∀ {x y}, x ∈ l → x ≠ o → y ∈ m → x ≠ y := fun {x y} hx n hy e =>
    n (one hl hm lm hx (e ▸ hy) ol om)
  have N := fun {x} (n : x ≠ o) => φ.injective.ne n
  have up : ∀ {p q r s}, p ≠ q → r ≠ s → Par (A.ln p q) (A.ln r s) →
      Par (B.ln (φ p) (φ q)) (B.ln (φ r) (φ s)) := fun {p q r s} n k e => by
    rw [← h.ln n, ← h.ln k]; exact par_image e
  have := pap (φ o) _ ((h l).mp hl) _ ((h m).mp hm) (φ.injective.image_injective.ne lm)
    ⟨o, ol, rfl⟩ ⟨o, om, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨a', ha', rfl⟩
    _ ⟨b', hb', rfl⟩ _ ⟨c', hc', rfl⟩ (N na) (N nb) (N nc) (N na') (N nb') (N nc')
    (up (ne ha na hb') (ne hb nb ha') h1) (up (ne hb nb hc') (ne hc nc hb') h2)
  rw [← h.ln (ne ha na hc'), ← h.ln (ne hc nc ha')] at this
  have := par_image (φ := φ.symm) this
  rwa [φ.symm_image_image, φ.symm_image_image] at this

section Numbers
variable {K : Type*} [DivisionRing K]

lemma par_span {p q r s : K × K} (h : p ≠ q) (k : r ≠ s) :
    Par ((coord K).ln p q) ((coord K).ln r s) ↔ spanOf p q = spanOf r s := by
  have e : ∀ p q : K × K, spanOf p q = L 0 (p - q) := fun p q => by
    ext x; constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, (zero_add _).symm⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, (zero_add _).symm⟩
  rw [ln_comm p, ln_comm r, ln_L h.symm, ln_L k.symm, e, e,
    L_par (sub_ne_zero.mpr h) (sub_ne_zero.mpr k),
    ← L_par (p := 0) (q := 0) (sub_ne_zero.mpr h) (sub_ne_zero.mpr k)]
  exact ⟨fun h => h.eq L_base L_base, Or.inl⟩

/-- For the plane `K²` the claim is geo.plane.pappus, after a translation of `o` to `0`. -/
lemma pappian_coord : Pappian (coord K) ↔ ∀ x y : K, x * y = y * x := by
  rw [← pappus]
  constructor
  · intro pap T a b c u v w na nb nc nu nv nw h1 h2
    have T1 : ∀ x : K, T (x, 0) = x • T (1, 0) := fun x => by rw [← map_smul]; simp
    have T2 : ∀ x : K, T (0, x) = x • T (0, 1) := fun x => by rw [← map_smul]; simp
    have ne : ∀ {x y : K}, x ≠ 0 → T (x, 0) ≠ T (0, y) := fun n e => n (by
      simpa using congrArg Prod.fst (T.injective e))
    have n1 : ∀ {x : K}, x ≠ 0 → T (x, 0) ≠ 0 := fun n e => n (by
      simpa using congrArg Prod.fst (T.map_eq_zero_iff.mp e))
    have n2 : ∀ {x : K}, x ≠ 0 → T (0, x) ≠ 0 := fun n e => n (by
      simpa using congrArg Prod.snd (T.map_eq_zero_iff.mp e))
    have m1 : ∀ x : K, T (x, 0) ∈ L 0 (T (1, 0)) := fun x => ⟨x, by rw [T1 x, zero_add]⟩
    have m2 : ∀ x : K, T (0, x) ∈ L 0 (T (0, 1)) := fun x => ⟨x, by rw [T2 x, zero_add]⟩
    have lm : L 0 (T (1, 0)) ≠ L 0 (T (0, 1)) := fun e => by
      obtain ⟨t, ht⟩ : T (1, 0) ∈ L 0 (T (0, 1)) := e ▸ m1 1
      rw [zero_add, ← T2] at ht
      exact ne one_ne_zero ht
    exact (par_span (ne na) (ne nc)).mp (pap 0 _ (L_line (n1 one_ne_zero)) _
      (L_line (n2 one_ne_zero)) lm L_base L_base _ (m1 a) _ (m1 b) _ (m1 c) _ (m2 u) _ (m2 v)
      _ (m2 w) (n1 na) (n1 nb) (n1 nc) (n2 nu) (n2 nv) (n2 nw)
      ((par_span (ne na) (ne nb)).mpr h1) ((par_span (ne nb) (ne nc)).mpr h2))
  · intro fr o l hl m hm lm ol om a ha b hb c hc a' ha' b' hb' c' hc' na nb nc na' nb' nc' h1 h2
    obtain ⟨p, v, hv, rfl⟩ := hl
    obtain ⟨q, w, hw, rfl⟩ := hm
    have ne : ∀ {x y}, x ∈ L p v → x ≠ o → y ∈ L q w → x ≠ y := fun {x y} hx n hy e =>
      n (one (L_line hv) (L_line hw) lm hx (e ▸ hy) ol om)
    have ind : ∀ c : K, c • v ≠ w := by
      rintro c rfl
      have c0 : c ≠ 0 := by rintro rfl; simp at hw
      exact lm (by rw [← L_move ol, ← L_move om, L_scale c0])
    have B := basis hv ind
    -- the frame that sends the two axes to the two lines moved to `0`
    let f : (K × K) →ₗ[K] (K × K) :=
      { toFun := fun x => x.1 • v + x.2 • w
        map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
        map_smul' := fun k x => by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add,
            RingHom.id_apply] }
    let T := LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).mpr fun x h =>
      Prod.ext (B.2 _ _ h).1 (B.2 _ _ h).2, fun x => by
        obtain ⟨a, b, e⟩ := B.1 x; exact ⟨(a, b), e.symm⟩⟩
    have T1 : ∀ x : K, T (x, 0) = x • v := fun x => by change x • v + (0 : K) • w = _; simp
    have T2 : ∀ x : K, T (0, x) = x • w := fun x => by change (0 : K) • v + x • w = _; simp
    have sp : ∀ x y : K, spanOf (o + x • v) (o + y • w) = spanOf (T (x, 0)) (T (0, y)) :=
      fun x y => by rw [T1, T2]; unfold spanOf; rw [add_sub_add_left_eq_sub]
    have r1 := (par_span (ne ha na hb') (ne hb nb ha')).mp h1
    have r2 := (par_span (ne hb nb hc') (ne hc nc hb')).mp h2
    refine (par_span (ne ha na hc') (ne hc nc ha')).mpr ?_
    rw [← L_move ol] at ha hb hc
    rw [← L_move om] at ha' hb' hc'
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    obtain ⟨c, rfl⟩ := hc
    obtain ⟨u, rfl⟩ := ha'
    obtain ⟨v', rfl⟩ := hb'
    obtain ⟨w', rfl⟩ := hc'
    have z : ∀ {t : K} {x : K × K}, o + t • x ≠ o → t ≠ 0 := by rintro t x h rfl; simp at h
    rw [sp, sp] at r1 r2 ⊢
    exact fr T a b c u v' w' (z na) (z nb) (z nc) (z na') (z nb') (z nc') r1 r2

end Numbers

end Arche.Lessons.GeoCoordinates.Plane.AffinePlane

namespace Arche.Lessons.GeoCoordinates.Finite
open Plane Plane.AffinePlane

/-- geo.coordinates.finite.proof. Part (a), and part (b) with the number of points. -/
theorem finite_planes {P : Type*} (A : AffinePlane P) [D1 A] [D2 A] :
    (Pappian A ↔ ∀ x y : A.K, x * y = y * x) ∧
    (Finite P → Pappian A ∧ ∃ q : ℕ, IsPrimePow q ∧ Nat.card P = q ^ 2) := by
  obtain ⟨o, e₁, e₂, n1, n2, -, h⟩ := A.triangle
  -- part (b) of geo.coordinates.theorem
  obtain ⟨φ, col, -⟩ := coordinates n1 n2 fun k =>
    h _ (ln_line n1) ⟨ln_left n1, ln_right n1, k⟩
  have col : Coll A (coord A.K) φ := col
  have a : Pappian A ↔ ∀ x y : A.K, x * y = y * x := by
    rw [← pappian_coord]
    exact ⟨Pappian.transfer col.symm, Pappian.transfer col⟩
  refine ⟨a, fun fin => ?_⟩
  have : Finite A.K := Finite.of_injective (fun k : A.K => φ.symm (k, k)) fun x y e =>
    congrArg Prod.fst (φ.symm.injective e)
  have comm := NoncommutativeRings.WedderburnLittle.commutative A.K
  refine ⟨a.mpr comm, Nat.card A.K, ?_, ?_⟩
  · let : Field A.K := { (inferInstance : DivisionRing A.K) with mul_comm := comm }
    let : Fintype A.K := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.isPrimePow_card A.K
  · rw [Nat.card_congr φ, Nat.card_prod, sq]

end Arche.Lessons.GeoCoordinates.Finite
