import Arche.Lessons.GeoCoordinates.Translations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The affine plane `K²` over a division ring, and Desargues's theorem in it. -/

namespace Arche.Lessons.GeoCoordinates.Plane.AffinePlane
variable {K : Type*} [DivisionRing K] {p q x y v w : K × K}

/-- The line `p + Kv`; numbers multiply from the left. -/
def L (p v : K × K) : Set (K × K) := {x | ∃ t : K, x = p + t • v}

lemma L_base : p ∈ L p v := ⟨0, by simp⟩
lemma L_tip : p + v ∈ L p v := ⟨1, by simp⟩
lemma L_move (h : q ∈ L p v) : L q v = L p v := by
  obtain ⟨t, rfl⟩ := h
  ext x
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨t + s, by rw [add_smul]; abel⟩
  · rintro ⟨s, rfl⟩; exact ⟨s - t, by rw [sub_smul]; abel⟩
lemma L_scale {c : K} (h : c ≠ 0) : L p (c • v) = L p v := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s * c, by rw [mul_smul]⟩
  · rintro ⟨s, rfl⟩; exact ⟨s * c⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ h]⟩

/-- Two vectors that are not on one line through `0` are a basis of `K²`. -/
lemma basis (hv : v ≠ 0) (h : ∀ c : K, c • v ≠ w) :
    (∀ x : K × K, ∃ a b : K, x = a • v + b • w) ∧
      ∀ a b : K, a • v + b • w = 0 → a = 0 ∧ b = 0 := by
  have ind := (LinearIndependent.pair_iff' (K := K) hv).mpr h
  refine ⟨fun x => ?_, LinearIndependent.pair_iff.mp ind⟩
  have top := ind.span_eq_top_of_card_eq_finrank' (by simp)
  have hx : x ∈ Submodule.span K (Set.range ![v, w]) := top ▸ Submodule.mem_top
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hx
  obtain ⟨a, b, e⟩ := hx
  exact ⟨a, b, e.symm⟩

/-- Lines with different directions have a common point. -/
lemma L_meet (hv : v ≠ 0) (h : ∀ c : K, c • v ≠ w) (p q : K × K) :
    ∃ x, x ∈ L p v ∧ x ∈ L q w := by
  obtain ⟨a, b, e⟩ := (basis hv h).1 (q - p)
  refine ⟨p + a • v, ⟨a, rfl⟩, -b, ?_⟩
  rw [neg_smul, eq_add_of_sub_eq e]; abel

/-- Two lines are parallel exactly if the vectors span the same line `Kv = Kw`. -/
lemma L_par (hv : v ≠ 0) (hw : w ≠ 0) :
    Par (L p v) (L q w) ↔ ∃ c : K, c ≠ 0 ∧ c • v = w := by
  constructor
  · intro h
    by_contra k; push Not at k
    have k' : ∀ c : K, c • v ≠ w := fun c e => by
      by_cases c0 : c = 0
      · rw [c0, zero_smul] at e; exact hw e.symm
      · exact k c c0 e
    obtain ⟨x, a, b⟩ := L_meet hv k' p q
    have e := h.eq a b
    have q1 : q ∈ L p v := e ▸ L_base
    rw [← L_move q1] at e
    obtain ⟨t, ht⟩ : q + w ∈ L q v := e ▸ L_tip
    exact k' t (add_left_cancel ht).symm
  · rintro ⟨c, c0, rfl⟩
    rw [L_scale c0]
    by_cases h : ∃ x, x ∈ L p v ∧ x ∈ L q v
    · obtain ⟨x, a, b⟩ := h
      exact Or.inl ((L_move a).symm.trans (L_move b))
    · push Not at h; exact Or.inr h

lemma L_join (h : p ≠ q) (a : p ∈ L x v) (b : q ∈ L x v) : L x v = L p (q - p) := by
  rw [← L_move a] at b ⊢
  obtain ⟨t, rfl⟩ := b
  have t0 : t ≠ 0 := by rintro rfl; simp at h
  rw [add_sub_cancel_left, L_scale t0]

variable (K) in
/-- The affine plane `K²`, checked as for a field. -/
def coord : AffinePlane (K × K) where
  lines := {l | ∃ p v : K × K, v ≠ 0 ∧ l = L p v}
  join p q h := by
    refine ⟨L p (q - p), ⟨⟨p, _, sub_ne_zero.mpr (Ne.symm h), rfl⟩, L_base, 1, by simp⟩, ?_⟩
    rintro _ ⟨⟨x, v, -, rfl⟩, a, b⟩
    exact L_join h a b
  playfair := by
    rintro _ ⟨q, v, hv, rfl⟩ p hp
    refine ⟨L p v, ⟨⟨p, v, hv, rfl⟩, L_base, ?_⟩, ?_⟩
    · exact fun x a b => hp ((L_move a).symm.trans (L_move b) ▸ L_base)
    · rintro _ ⟨⟨x, w, hw, rfl⟩, a, b⟩
      obtain ⟨c, c0, rfl⟩ := (L_par hv hw).mp (Par.symm (Or.inr b))
      rw [← L_move a, L_scale c0]
  triangle := by
    refine ⟨(0, 0), (1, 0), (0, 1), by simp, by simp, by simp, ?_⟩
    rintro _ ⟨x, v, -, rfl⟩ ⟨a, b, c⟩
    rw [L_join (by simp) a b] at c
    obtain ⟨t, ht⟩ := c
    simp at ht

lemma L_line (hv : v ≠ 0) : L p v ∈ (coord K).lines := ⟨p, v, hv, rfl⟩
lemma ln_L (h : p ≠ q) : (coord K).ln p q = L p (q - p) :=
  ln_eq (L_line (sub_ne_zero.mpr (Ne.symm h))) h L_base ⟨1, by simp⟩

lemma ln_par {a b c d : K × K} (h : a ≠ b) (k : c ≠ d) :
    Par ((coord K).ln a b) ((coord K).ln c d) ↔ ∃ t : K, t ≠ 0 ∧ t • (b - a) = d - c := by
  rw [ln_L h, ln_L k]
  exact L_par (sub_ne_zero.mpr (Ne.symm h)) (sub_ne_zero.mpr (Ne.symm k))

/-- A line through `y` parallel to `p + Kv` is `y + Kv`. -/
lemma par_L (hv : v ≠ 0) {m : Set (K × K)} (hm : m ∈ (coord K).lines) (h : Par (L p v) m)
    (hy : y ∈ m) : m = L y v := by
  obtain ⟨q, w, hw, rfl⟩ := hm
  obtain ⟨c, c0, rfl⟩ := (L_par hv hw).mp h
  rw [← L_move hy, L_scale c0]

/-- Step 1, (D1): both other points move by the vector by which the first one moves. -/
lemma d1_step {A B : K × K} {α β : K} (hv : v ≠ 0) (ind : ∀ c : K, c • v ≠ B - A)
    (n : A ≠ B) (n' : A + α • v ≠ B + β • v)
    (h : Par ((coord K).ln A B) ((coord K).ln (A + α • v) (B + β • v))) : β = α := by
  obtain ⟨κ, -, e⟩ := (ln_par n n').mp h
  have := (basis hv ind).2 (α - β) (κ - 1) (by
    rw [sub_smul, sub_smul, one_smul, e]; abel)
  exact (sub_eq_zero.mp this.1).symm

instance : D1 (coord K) where
  out := by
    intro a ha b hb c hc ab ac bc pab pac pbc A hA A' hA' B hB B' hB' C hC C' hC' h1 h2
    obtain ⟨p, v, hv, rfl⟩ := ha
    obtain rfl := par_L hv hb pab hB
    obtain rfl := par_L hv hc pac hC
    rw [← L_move hA] at hA' ab ac
    obtain ⟨α, rfl⟩ := hA'
    obtain ⟨β, rfl⟩ := hB'
    obtain ⟨γ, rfl⟩ := hC'
    have diff : ∀ {X Y : K × K}, L X v ≠ L Y v → ∀ c : K, c • v ≠ Y - X := fun {X Y} h c e =>
      h (L_move ⟨c, by rw [e]; abel⟩).symm
    have ne : ∀ {X Y : K × K} (s t : K), L X v ≠ L Y v → X + s • v ≠ Y + t • v :=
      fun {X Y} s t h e => h ((L_move ⟨s, rfl⟩).symm.trans (e ▸ L_move ⟨t, rfl⟩))
    have ne0 : ∀ {X Y : K × K}, L X v ≠ L Y v → X ≠ Y := fun h e => h (by rw [e])
    have e1 := d1_step hv (diff ab) (ne0 ab) (ne _ _ ab) h1
    have e2 := d1_step hv (diff ac) (ne0 ac) (ne _ _ ac) h2
    refine (ln_par (ne0 bc) (ne _ _ bc)).mpr ⟨1, one_ne_zero, ?_⟩
    rw [e1, e2, one_smul]; abel

/-- Step 1, (D2): the numbers by which two points are stretched are equal. -/
lemma d2_step {O A B : K × K} {μ ν : K} (hA : A - O ≠ 0) (ind : ∀ c : K, c • (A - O) ≠ B - O)
    (n : A ≠ B) (n' : O + μ • (A - O) ≠ O + ν • (B - O))
    (h : Par ((coord K).ln A B) ((coord K).ln (O + μ • (A - O)) (O + ν • (B - O)))) : ν = μ := by
  obtain ⟨κ, -, e⟩ := (ln_par n n').mp h
  have := (basis hA ind).2 (μ - κ) (κ - ν) (by
    have e' : κ • (B - O) - κ • (A - O) = ν • (B - O) - μ • (A - O) := by
      rw [← smul_sub, sub_sub_sub_cancel_right, e, add_sub_add_left_eq_sub]
    rw [sub_smul, sub_smul]
    calc _ = (κ • (B - O) - κ • (A - O)) - (ν • (B - O) - μ • (A - O)) := by abel
      _ = 0 := by rw [e', sub_self])
  exact (sub_eq_zero.mp this.2).symm.trans (sub_eq_zero.mp this.1).symm

instance : D2 (coord K) where
  out := by
    intro O a ha b hb c hc ab ac bc oa ob oc A hA A' hA' B hB B' hB' C hC C' hC'
      nA nA' nB nB' nC nC' h1 h2
    have line : ∀ {l : Set (K × K)}, l ∈ (coord K).lines → O ∈ l → ∀ {X}, X ∈ l → X ≠ O →
        l = L O (X - O) := by
      rintro _ ⟨p, v, -, rfl⟩ o X h n
      exact L_join n.symm o h
    obtain rfl := line ha oa hA nA
    obtain rfl := line hb ob hB nB
    obtain rfl := line hc oc hC nC
    obtain ⟨μ, rfl⟩ := hA'
    obtain ⟨ν, rfl⟩ := hB'
    obtain ⟨ξ, rfl⟩ := hC'
    have z : ∀ {X : K × K} {t : K}, O + t • (X - O) ≠ O → t ≠ 0 := by
      rintro X t h rfl; simp at h
    have diff : ∀ {X Y : K × K}, Y ≠ O → L O (X - O) ≠ L O (Y - O) →
        ∀ c : K, c • (X - O) ≠ Y - O := fun {X Y} n h c e => h (by
      have c0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at e; exact n (sub_eq_zero.mp e.symm)
      rw [← e, L_scale c0])
    have ne0 : ∀ {X Y : K × K}, L O (X - O) ≠ L O (Y - O) → X ≠ Y := fun h e => h (by rw [e])
    have ne : ∀ {X Y : K × K} {s t : K}, s ≠ 0 → t ≠ 0 → L O (X - O) ≠ L O (Y - O) →
        O + s • (X - O) ≠ O + t • (Y - O) := fun s0 t0 h e => h (by
      rw [← L_scale s0, add_left_cancel e, L_scale t0])
    have e1 := d2_step (sub_ne_zero.mpr nA) (diff nB ab) (ne0 ab) (ne (z nA') (z nB') ab) h1
    have e2 := d2_step (sub_ne_zero.mpr nA) (diff nC ac) (ne0 ac) (ne (z nA') (z nC') ac) h2
    refine (ln_par (ne0 bc) (ne (z nB') (z nC') bc)).mpr ⟨μ, z nA', ?_⟩
    rw [e1, e2, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]

end Arche.Lessons.GeoCoordinates.Plane.AffinePlane
