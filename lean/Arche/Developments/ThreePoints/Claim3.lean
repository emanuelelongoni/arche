import Arche.Developments.ThreePoints.Shared

set_option autoImplicit false

namespace Arche.Developments.ThreePoints.Claim3

/-!
Certificate for the claim `m3` of `dev.geo.affine.determined.three-points`, section "Which maps are
there?".

`IsTriple A B C P a b c` says that `a + b + c = 1` and `P = aA + bB + cC`. The average
`average l P O` of points with weights of the sum 1 does not depend on the origin `O`.
-/

open PointsWithoutOrigin.Claim2 (average average_indep)
open PointsWithoutOrigin.Claim4 (OnOneLine line IsTriple triple_iff coords_unique exists_triple)
open Lessons.First.G1Affine.Frames Lessons.First.G1Affine.Determined Shared

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The triple of an average is the average of the triples: collect what belongs to each corner. -/
theorem average_triple {A B C : X} {n : ℕ} {l : Fin n → K} (hl : ∑ i, l i = 1) {P : Fin n → X}
    {a b c : Fin n → K} (hP : ∀ i, IsTriple A B C (P i) (a i) (b i) (c i)) (O : X) :
    IsTriple A B C (average l P O) (∑ i, l i * a i) (∑ i, l i * b i) (∑ i, l i * c i) := by
  refine triple_iff.2 ⟨?_, ?_⟩
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← hl]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_add, ← mul_add, (hP i).1, mul_one]
  · rw [average_indep hl P O A, average, vadd_vsub, Finset.sum_smul, Finset.sum_smul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(triple_iff.1 (hP i)).2, smul_add, smul_smul, smul_smul]

theorem triple_unique {A B C P : X} (h : ¬ OnOneLine K A B C) {a b c a' b' c' : K}
    (h1 : IsTriple A B C P a b c) (h2 : IsTriple A B C P a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨s1, e1⟩ := triple_iff.1 h1
  obtain ⟨s2, e2⟩ := triple_iff.1 h2
  obtain ⟨hb, hc⟩ := coords_unique h (e1.symm.trans e2)
  exact ⟨by linear_combination s1 - s2 - hb - hc, hb, hc⟩

end

/-- The claim `m3`. -/
theorem certificate (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    -- let `A`, `B`, `C` be points of a plane that are not on one line
    (hV : Module.finrank K V = 2) (A B C : X) (hABC : ¬ OnOneLine K A B C) :
    -- each point has exactly one triple
    (∀ P : X, ∃! t : K × K × K, IsTriple A B C P t.1 t.2.1 t.2.2) ∧
    -- the triple of `(1 - t)P + tQ` is `1 - t` times the triple of `P` plus `t` times that of `Q`
    (∀ (P Q : X) (a b c a₁ b₁ c₁ : K), IsTriple A B C P a b c → IsTriple A B C Q a₁ b₁ c₁ →
      ∀ (t : K) (O : X), IsTriple A B C (average ![1 - t, t] ![P, Q] O)
        ((1 - t) * a + t * a₁) ((1 - t) * b + t * b₁) ((1 - t) * c + t * c₁)) ∧
    -- the same for any average of finitely many points
    (∀ (n : ℕ) (l : Fin n → K) (P : Fin n → X) (a b c : Fin n → K), ∑ i, l i = 1 →
      (∀ i, IsTriple A B C (P i) (a i) (b i) (c i)) → ∀ O : X,
        IsTriple A B C (average l P O) (∑ i, l i * a i) (∑ i, l i * b i) (∑ i, l i * c i)) ∧
    -- let `A'`, `B'`, `C'` be points of any affine space
    ∀ (W Y : Type*) [AddCommGroup W] [Module K W] [AddTorsor W Y] (A' B' C' : Y),
      -- there is exactly one map `f` that sends every `aA + bB + cC` to `aA' + bB' + cC'`
      (∃! f : X → Y, ∀ (P : X) (a b c : K), IsTriple A B C P a b c →
        IsTriple A' B' C' (f P) a b c) ∧
      ∀ f : X → Y, (∀ (P : X) (a b c : K), IsTriple A B C P a b c →
        IsTriple A' B' C' (f P) a b c) →
        -- it sends `A`, `B`, `C` to `A'`, `B'`, `C'`
        (f A = A' ∧ f B = B' ∧ f C = C') ∧
        -- it respects averages, and so it has a linear part
        (∀ (n : ℕ) (l : Fin n → K) (P : Fin n → X), ∑ i, l i = 1 → ∀ (O : X) (O' : Y),
          f (average l P O) = average l (fun i => f (P i)) O') ∧ IsAffine K f ∧
        -- if the target is a plane, it is bijective iff `A'`, `B'`, `C'` are not on one line
        (Module.finrank K W = 2 → (Function.Bijective f ↔ ¬ OnOneLine K A' B' C')) ∧
        -- if `A'`, `B'`, `C'` are on a line, the points `Q + t v`, all values are on it
        ∀ (Q : Y) (v : W), A' ∈ {R | ∃ t : K, R = (t • v) +ᵥ Q} →
          B' ∈ {R | ∃ t : K, R = (t • v) +ᵥ Q} → C' ∈ {R | ∃ t : K, R = (t • v) +ᵥ Q} →
          ∀ P : X, f P ∈ {R | ∃ t : K, R = (t • v) +ᵥ Q} := by
  refine ⟨fun P => ?_, fun P Q a b c a₁ b₁ c₁ hP hQ t O => ?_,
    fun n l P a b c hl hP O => average_triple hl hP O, ?_⟩
  · obtain ⟨a, b, c, h⟩ := exists_triple hV hABC P
    refine ⟨(a, b, c), h, ?_⟩
    rintro ⟨a', b', c'⟩ h'
    obtain ⟨rfl, rfl, rfl⟩ := triple_unique hABC h' h
    rfl
  · have h := average_triple (l := ![1 - t, t]) (by simp [Fin.sum_univ_two]) (P := ![P, Q])
      (a := ![a, a₁]) (b := ![b, b₁]) (c := ![c, c₁]) (A := A) (B := B) (C := C)
      (by simp [Fin.forall_fin_two, hP, hQ]) O
    simpa [Fin.sum_univ_two] using h
  intro W Y _ _ _ A' B' C'
  -- the map exists, and it is determined by the triples
  obtain ⟨g, ⟨hg, rfl, rfl, rfl⟩, -⟩ := three_images hV hABC A' B' C'
  have uniq : ∀ f : X → Y, (∀ (P : X) (a b c : K), IsTriple A B C P a b c →
      IsTriple (g A) (g B) (g C) (f P) a b c) → f = g := by
    intro f hf
    funext P
    obtain ⟨a, b, c, h⟩ := exists_triple hV hABC P
    rw [(hf P a b c h).2 (g P), ← (map_triple hg h).2 (g P)]
  refine ⟨⟨g, fun P a b c h => map_triple hg h, uniq⟩, fun f hf => ?_⟩
  obtain rfl := uniq f hf
  refine ⟨⟨rfl, rfl, rfl⟩, fun n l P hl O O' => map_average hg P hl O O', hg,
    fun hW => bijective_iff hV hW hABC hg, ?_⟩
  rintro Q v ⟨r, hr⟩ ⟨s, hs⟩ ⟨t, ht⟩ P
  obtain ⟨a, b, c, h⟩ := exists_triple hV hABC P
  have h1 := triple_iff.1 (map_triple hg h)
  refine ⟨r + b * (s - r) + c * (t - r), ?_⟩
  rw [← vsub_vadd (f P) (f A), h1.2, hr, hs, ht]
  simp only [vadd_vsub_vadd_cancel_right, vadd_vadd]
  congr 1
  module

end Arche.Developments.ThreePoints.Claim3
