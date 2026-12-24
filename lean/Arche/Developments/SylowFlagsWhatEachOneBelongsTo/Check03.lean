import Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim04

namespace Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Check03

open Subgroup Matrix Claim04

variable {p : ℕ} [Fact p.Prime]

/-- The invertible matrices with `0` below the diagonal. -/
def IsUpper (g : GL (Fin 3) (ZMod p)) : Prop := g.1 1 0 = 0 ∧ g.1 2 0 = 0 ∧ g.1 2 1 = 0

/-- The matrix with diagonal `d` and entries `a`, `b`, `c` above it. -/
def upper (d : Fin 3 → (ZMod p)ˣ) (a b c : ZMod p) : GL (Fin 3) (ZMod p) :=
  GeneralLinearGroup.mkOfDetNeZero !![(d 0 : ZMod p), a, b; 0, d 1, c; 0, 0, d 2]
    (by simp [det_fin_three])

/-- There are `p - 1` choices for each entry on the diagonal and `p` for each entry above it. -/
lemma card_upper : Nat.card {g : GL (Fin 3) (ZMod p) // IsUpper g} = (p - 1) ^ 3 * p ^ 3 := by
  have hb : Function.Bijective
      (fun x : (Fin 3 → (ZMod p)ˣ) × (Fin 3 → ZMod p) =>
        (⟨upper x.1 (x.2 0) (x.2 1) (x.2 2), rfl, rfl, rfl⟩ :
          {g : GL (Fin 3) (ZMod p) // IsUpper g})) := by
    constructor
    · rintro ⟨d, a⟩ ⟨d', a'⟩ h
      have h1 (i j : Fin 3) : (upper d (a 0) (a 1) (a 2)).1 i j =
          (upper d' (a' 0) (a' 1) (a' 2)).1 i j := by
        rw [show upper d (a 0) (a 1) (a 2) = upper d' (a' 0) (a' 1) (a' 2) from
          congrArg Subtype.val h]
      refine Prod.ext (funext fun i => Units.ext ?_) (funext fun i => ?_)
      · fin_cases i
        · exact h1 0 0
        · exact h1 1 1
        · exact h1 2 2
      · fin_cases i
        · exact h1 0 1
        · exact h1 0 2
        · exact h1 1 2
    · rintro ⟨g, h1, h2, h3⟩
      have hd : g.1.det ≠ 0 := g.det.ne_zero
      rw [det_fin_three, h1, h2, h3] at hd
      have h0 : g.1 0 0 * g.1 1 1 * g.1 2 2 ≠ 0 := by
        intro h; apply hd; linear_combination h
      have h4 : ∀ i, g.1 i i ≠ 0 := by
        intro i h
        apply h0
        fin_cases i <;> simp_all
      refine ⟨⟨fun i => Units.mk0 _ (h4 i), ![g.1 0 1, g.1 0 2, g.1 1 2]⟩,
        Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))⟩
      fin_cases i <;> fin_cases j <;> first | rfl | exact h1.symm | exact h2.symm | exact h3.symm
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin, Nat.card_units, Nat.card_zmod]

/-- The matrix with `1` on the diagonal and `a`, `b`, `c` above it, as an element of `U`. -/
lemma upper_mem (a b c : ZMod p) : upper 1 a b c ∈ U 3 p := by
  constructor
  · intro i; fin_cases i <;> rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- The matrices that normalise `U` are those that keep the flag of `e₁` and `e₂`, that is, the
matrices with `0` below the diagonal. -/
lemma mem_normalizer_U (g : GL (Fin 3) (ZMod p)) :
    g ∈ normalizer (U 3 p : Set (GL (Fin 3) (ZMod p))) ↔ IsUpper g := by
  constructor
  · intro hg
    -- for `u` in `U` there is `w` in `U` with `u g = g w`; compare entries
    have key (u : GL (Fin 3) (ZMod p)) (hu : u ∈ U 3 p) : ∃ w ∈ U 3 p, u.1 * g.1 = g.1 * w.1 := by
      refine ⟨g⁻¹ * u * g, ?_, ?_⟩
      · have := (mem_normalizer_iff.mp (inv_mem hg) u).mp hu
        rwa [inv_inv] at this
      · rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
    -- the vectors fixed by `U` are the multiples of `e₁`, so the first column is one
    obtain ⟨w, ⟨w1, w2⟩, hw⟩ := key _ (upper_mem 1 0 0)
    have h10 : g.1 1 0 = 0 := by
      have := congrFun (congrFun hw 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_three, upper, w1, w2 1 0 (by decide),
        w2 2 0 (by decide)] using this
    obtain ⟨w, ⟨w1, w2⟩, hw⟩ := key _ (upper_mem 0 0 1)
    have h20 : g.1 2 0 = 0 := by
      have := congrFun (congrFun hw 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_three, upper, w1, w2 1 0 (by decide),
        w2 2 0 (by decide)] using this
    -- `U` moves the second column only by multiples of the first
    have h21 : g.1 2 1 = 0 := by
      have := congrFun (congrFun hw 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_three, upper, w1, w2 2 1 (by decide), h10] using this
    exact ⟨h10, h20, h21⟩
  · -- a matrix with `0` below the diagonal conjugates `U` into itself
    rintro ⟨h1, h2, h3⟩
    have hd : g.1.det ≠ 0 := g.det.ne_zero
    rw [det_fin_three, h1, h2, h3] at hd
    have h0 : g.1 0 0 * g.1 1 1 * g.1 2 2 ≠ 0 := by
      intro h; apply hd; linear_combination h
    have g0 : g.1 0 0 ≠ 0 := fun h => h0 (by rw [h]; ring)
    have g1 : g.1 1 1 ≠ 0 := fun h => h0 (by rw [h]; ring)
    have g2 : g.1 2 2 ≠ 0 := fun h => h0 (by rw [h]; ring)
    have hle : ∀ u ∈ U 3 p, g * u * g⁻¹ ∈ U 3 p := by
      rintro u ⟨u1, u2⟩
      obtain ⟨x, hx⟩ : ∃ x, x = g * u * g⁻¹ := ⟨_, rfl⟩
      have hxg : x.1 * g.1 = g.1 * u.1 := by
        rw [← Units.val_mul, ← Units.val_mul, hx]; congr 1; group
      have e (i j : Fin 3) := congrFun (congrFun hxg i) j
      simp only [Matrix.mul_apply, Fin.sum_univ_three] at e
      have u10 := u2 1 0 (by decide)
      have u20 := u2 2 0 (by decide)
      have u21 := u2 2 1 (by decide)
      have x10 : x.1 1 0 = 0 := mul_right_cancel₀ g0 (by
        have := e 1 0; simp only [h1, h2, u10, u20] at this; linear_combination this)
      have x20 : x.1 2 0 = 0 := mul_right_cancel₀ g0 (by
        have := e 2 0; simp only [h1, h2, h3, u10, u20] at this; linear_combination this)
      have x21 : x.1 2 1 = 0 := mul_right_cancel₀ g1 (by
        have := e 2 1; simp only [h2, h3, u21, x20] at this; linear_combination this)
      have x00 : x.1 0 0 = 1 := mul_right_cancel₀ g0 (by
        have := e 0 0; simp only [h1, h2, u10, u20, u1] at this; linear_combination this)
      have x11 : x.1 1 1 = 1 := mul_right_cancel₀ g1 (by
        have := e 1 1; simp only [h1, h3, u21, u1, x10] at this; linear_combination this)
      have x22 : x.1 2 2 = 1 := mul_right_cancel₀ g2 (by
        have := e 2 2; simp only [h2, h3, u1, x20, x21] at this; linear_combination this)
      rw [← hx]
      constructor
      · intro i; fin_cases i <;> assumption
      · intro i j h
        fin_cases i <;> fin_cases j <;> first | assumption | exact absurd h (by decide)
    -- `U` is finite, so `g U g⁻¹ ⊆ U` is enough
    exact mem_normalizer_iff.mpr fun u => ⟨hle u, fun hu => by
      have hf : Function.Bijective (fun u : U 3 p => (⟨g * u.1 * g⁻¹, hle _ u.2⟩ : U 3 p)) :=
        Finite.injective_iff_bijective.mp fun a b h => Subtype.ext (by
          simpa using congrArg Subtype.val h)
      obtain ⟨v, hv⟩ := hf.2 ⟨_, hu⟩
      have : v.1 = u := by simpa using congrArg Subtype.val hv
      exact this ▸ v.2⟩

/-- For every prime `p`: the normaliser of a Sylow `p`-subgroup of `GL₃(𝔽_p)` has
`(p - 1)³ p³` elements. -/
theorem normalizer_sylow (S : Sylow p (GL (Fin 3) (ZMod p))) :
    Nat.card (normalizer (S : Set (GL (Fin 3) (ZMod p)))) = (p - 1) ^ 3 * p ^ 3 := by
  let T : Sylow p (GL (Fin 3) (ZMod p)) :=
    (IsPGroup.of_card (card_U (p := p) 3)).toSylow (index_U 3)
  have hT : Nat.card (normalizer (T : Set (GL (Fin 3) (ZMod p)))) = (p - 1) ^ 3 * p ^ 3 := by
    rw [← card_upper]
    exact Nat.card_congr (Equiv.subtypeEquivRight mem_normalizer_U)
  -- all Sylow subgroups have normalisers of the same index
  have h := (normalizer (S : Set (GL (Fin 3) (ZMod p)))).card_mul_index
  rw [← (normalizer (T : Set (GL (Fin 3) (ZMod p)))).card_mul_index,
    ← S.card_eq_index_normalizer, ← T.card_eq_index_normalizer] at h
  rw [Nat.eq_of_mul_eq_mul_right Nat.card_pos h, hT]

lemma card_sylow (n : ℕ)
    (h : Nat.card (GL (Fin 3) (ZMod p)) = (p - 1) ^ 3 * p ^ 3 * n) (h0 : 0 < (p - 1) ^ 3 * p ^ 3) :
    Nat.card (Sylow p (GL (Fin 3) (ZMod p))) = n := by
  obtain ⟨S⟩ : Nonempty (Sylow p (GL (Fin 3) (ZMod p))) := inferInstance
  have h1 := (normalizer (S : Set (GL (Fin 3) (ZMod p)))).card_mul_index
  rw [← S.card_eq_index_normalizer, normalizer_sylow, h] at h1
  exact Nat.eq_of_mul_eq_mul_left h0 h1

lemma card_GL_three : Nat.card (GL (Fin 3) (ZMod p)) =
    (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) := by
  have := Matrix.card_GL_field (𝔽 := ZMod p) 3
  simpa [Fin.prod_univ_three, ZMod.card] using this

instance fact_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- `GL₃(𝔽₂)` has order `168`, `21` Sylow `2`-subgroups, and the normaliser of each has order `8`.
`GL₃(𝔽₃)` has order `11232`, `52` Sylow `3`-subgroups, and the normaliser of each has order
`216`. -/
theorem certificate :
    (Nat.card (GL (Fin 3) (ZMod 2)) = 168 ∧
      Nat.card (Sylow 2 (GL (Fin 3) (ZMod 2))) = 21 ∧
      ∀ S : Sylow 2 (GL (Fin 3) (ZMod 2)),
        Nat.card (normalizer (S : Set (GL (Fin 3) (ZMod 2)))) = 8) ∧
    (Nat.card (GL (Fin 3) (ZMod 3)) = 11232 ∧
      Nat.card (Sylow 3 (GL (Fin 3) (ZMod 3))) = 52 ∧
      ∀ S : Sylow 3 (GL (Fin 3) (ZMod 3)),
        Nat.card (normalizer (S : Set (GL (Fin 3) (ZMod 3)))) = 216) :=
  ⟨⟨card_GL_three, card_sylow 21 card_GL_three (by norm_num), normalizer_sylow⟩,
    card_GL_three, card_sylow 52 card_GL_three (by norm_num), normalizer_sylow⟩

end Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Check03
