import Arche.Lessons.First.G1Affine.Lines

set_option autoImplicit false

namespace Arche.Developments.WhereDidItGo.Claim2

open Arche.Lessons.First.G1Affine.Lines

/-!
Certificate for the claim `m2` of `dev.geo.affine.lines.where-did-it-go`, stated in the section
"Parallels, although nobody promised them" and in the captions of the figures "going" and "same".

As in the lessons, `v +ᵥ P` is the point `P + v`, `Q -ᵥ P` is the shift `Q - P`, `line K P v` is the
set `P + K v`, and `line K P (Q -ᵥ P)` is the line through two different points `P` and `Q`. An
affine plane is an affine space whose direction has the dimension 2.
-/

section OneSpace
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- In dimension 2 two independent vectors span everything. -/
theorem exists_coords (hV : Module.finrank K V = 2) {v w : V} (h : LinearIndependent K ![v, w])
    (u : V) : ∃ x y : K, u = x • v + y • w := by
  have h1 : Submodule.span K (Set.range ![v, w]) = ⊤ :=
    h.span_eq_top_of_card_eq_finrank (by simp [hV])
  have h2 : u ∈ Submodule.span K (Set.range ![v, w]) := h1 ▸ Submodule.mem_top
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at h2
  obtain ⟨x, y, h3⟩ := h2
  exact ⟨x, y, h3.symm⟩

/-- Two lines of a plane without a common point are parallel. -/
theorem parallel_of_no_common_point (hV : Module.finrank K V = 2) {l m : Set X} (hl : IsLine K l)
    (hm : IsLine K m) (hdis : ∀ R, R ∈ l → R ∉ m) : Parallel K l m := by
  obtain ⟨P, d, hd, rfl⟩ := hl
  obtain ⟨Q, e, he, rfl⟩ := hm
  refine parallel_of_disjoint he (fun R _ => ?_) hdis
  have hi : LinearIndependent K ![d, Q -ᵥ P] := (LinearIndependent.pair_iff' hd).2 fun a ha =>
    hdis Q ⟨a, by rw [ha, vsub_vadd]⟩ (self_mem_line Q e)
  obtain ⟨x, y, h⟩ := exists_coords hV hi (R -ᵥ P)
  exact ⟨x, y, by rw [← h, vsub_vadd]⟩

/-- Parallel lines with a common point are equal. -/
theorem eq_of_common_point {l m : Set X} (h : Parallel K l m) {R : X} (h1 : R ∈ l) (h2 : R ∈ m) :
    l = m := by
  obtain ⟨P, Q, v, -, rfl, rfl⟩ := h
  rw [line_rebase h1, line_rebase h2]

/-- Thales: the line through `A + x v` and `A + x w` is parallel to that through `A + v` and
`A + w`. -/
theorem thales {v w : V} (h : LinearIndependent K ![v, w]) (A : X) {x : K} (hx : x ≠ 0) :
    Parallel K (line K (v +ᵥ A) ((w +ᵥ A) -ᵥ (v +ᵥ A)))
      (line K (x • v +ᵥ A) ((x • w +ᵥ A) -ᵥ (x • v +ᵥ A))) := by
  refine ⟨v +ᵥ A, x • v +ᵥ A, w - v, fun h0 => ?_, ?_, ?_⟩
  · exact (LinearIndependent.pair_iff' (h.ne_zero 0)).1 h 1
      (by rw [one_smul]; exact (sub_eq_zero.1 h0).symm)
  · rw [vadd_vsub_vadd_cancel_right]
  · rw [vadd_vsub_vadd_cancel_right, ← smul_sub, line_smul _ _ hx]

/-- Thales, read backwards: if `A + x v` and `A + y w` lie on a parallel to the line through `A + v`
and `A + w`, then `x = y`. -/
theorem thales_converse {v w : V} (h : LinearIndependent K ![v, w]) (A : X) {x y : K} {s : Set X}
    (hs : Parallel K (line K (v +ᵥ A) ((w +ᵥ A) -ᵥ (v +ᵥ A))) s) (h1 : x • v +ᵥ A ∈ s)
    (h2 : y • w +ᵥ A ∈ s) : x = y := by
  obtain ⟨P, Q, d, -, h3, rfl⟩ := hs
  have hv : v +ᵥ A ∈ line K P d := h3 ▸ self_mem_line _ _
  have hw : w +ᵥ A ∈ line K P d := h3 ▸ mem_through_right _ _
  rw [line_rebase hv] at hw
  rw [line_rebase h1] at h2
  obtain ⟨a, ha⟩ := hw
  obtain ⟨b, hb⟩ := h2
  rw [vadd_vadd] at ha hb
  have ha' := vadd_right_cancel _ ha
  have hb' := vadd_right_cancel _ hb
  -- `w - v = a d` and `y w - x v = b d`, so `a (y w - x v) = b (w - v)`
  have h4 : (b - a * x) • v + (a * y - b) • w = 0 := by
    have h5 : a • (y • w) = a • (b • d + x • v) := by rw [hb']
    have h6 : b • w = b • (a • d + v) := by rw [← ha']
    calc (b - a * x) • v + (a * y - b) • w = a • (y • w) - b • w + b • v - (a * x) • v := by module
      _ = 0 := by rw [h5, h6]; module
  obtain ⟨h7, h8⟩ := LinearIndependent.pair_iff.1 h _ _ h4
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at ha'
    exact (LinearIndependent.pair_iff' (h.ne_zero 0)).1 h 1 (by rw [one_smul]; exact ha'.symm)
  exact mul_left_cancel₀ ha0 (by rw [← sub_eq_zero.1 h7, sub_eq_zero.1 h8])

end OneSpace

/-- In planes, parallel lines go to parallel lines, over every field: two different parallel lines
have no common point, and because `f` is injective their images have none. -/
theorem keeps_parallels {K K' V V' X Y : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddTorsor V X] [Field K'] [AddCommGroup V'] [Module K' V'] [AddTorsor V' Y]
    (hV' : Module.finrank K' V' = 2) {f : X → Y} (hf : Function.Injective f)
    (hl : KeepsLines K K' f) {l m : Set X} (h : Parallel K l m) :
    Parallel K' (f '' l) (f '' m) := by
  have h0 := h
  obtain ⟨P, Q, v, hv, h1, h2⟩ := h
  have hl' := hl l ⟨P, v, hv, h1⟩
  by_cases hlm : l = m
  · subst hlm
    obtain ⟨P', d, hd, h3⟩ := hl'
    exact ⟨P', P', d, hd, h3, h3⟩
  · refine parallel_of_no_common_point hV' hl' (hl m ⟨Q, v, hv, h2⟩) ?_
    rintro _ ⟨R, hR, rfl⟩ ⟨S, hS, hSR⟩
    rw [hf hSR] at hS
    exact hlm (eq_of_common_point h0 hR hS)

section Figure
variable (K : Type*) [Field K]

theorem going_two : line K ((1, 1) : K × K) ((0, 1) - (1, 0)) ∩ line K (0, 0) ((1, 0) - (0, 0))
    = {(2, 0)} := by
  ext ⟨x, y⟩
  simp only [line, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, vadd_eq_add,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  constructor
  · rintro ⟨⟨t, h1, h2⟩, s, h3, h4⟩
    exact ⟨by linear_combination h1 + h2 - h4, by linear_combination h4⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨-1, by ring, by ring⟩, 2, by ring, by ring⟩

theorem going_diagonals (h2 : (2 : K) ≠ 0) :
    line K ((0, 0) : K × K) ((1, 1) - (0, 0)) ∩ line K (1, 0) ((0, 1) - (1, 0))
      = {(1 / 2, 1 / 2)} := by
  ext ⟨x, y⟩
  simp only [line, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, vadd_eq_add,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  constructor
  · rintro ⟨⟨t, h3, h4⟩, s, h5, h6⟩
    constructor <;> rw [eq_div_iff h2]
    · linear_combination h3 - h4 + h5 + h6
    · linear_combination h4 - h3 + h5 + h6
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨1 / 2, by ring, by ring⟩, 1 / 2, ?_, by ring⟩
    field_simp
    ring

theorem going_half :
    line K ((1 / 2, 1 / 2) : K × K) ((0, 1) - (0, 0)) ∩ line K (0, 0) ((1, 0) - (0, 0))
      = {(1 / 2, 0)} := by
  ext ⟨x, y⟩
  simp only [line, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, vadd_eq_add,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  constructor
  · rintro ⟨⟨t, h3, h4⟩, s, h5, h6⟩
    exact ⟨by linear_combination h3, by linear_combination h6⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨-(1 / 2), by ring, by ring⟩, 1 / 2, by ring, by ring⟩

theorem sub_ne {P Q : K × K} (h : P ≠ Q) : Q - P ≠ 0 := fun e => h (sub_eq_zero.1 e).symm

end Figure

/-- The claim `m2`. -/
theorem certificate {K K' V V' X Y : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddTorsor V X] [Field K'] [AddCommGroup V'] [Module K' V'] [AddTorsor V' Y] :
    -- in a plane two lines are parallel iff they are equal or have no common point
    (Module.finrank K V = 2 → ∀ l m : Set X, IsLine K l → IsLine K m →
      (Parallel K l m ↔ l = m ∨ ∀ R, R ∈ l → R ∉ m)) ∧
    -- a bijection between planes that sends lines onto lines sends parallel lines to parallel lines
    (Module.finrank K V = 2 → Module.finrank K' V' = 2 → ∀ f : X → Y, Function.Bijective f →
      KeepsLines K K' f → ∀ l m : Set X, Parallel K l m → Parallel K' (f '' l) (f '' m)) ∧
    -- the figure "going", with `A = (0, 0)`, `B = (1, 0)`, `C = (0, 1)`, `D = (1, 1)`:
    -- the parallel to `BC` through `D` meets the line `AB` exactly in `(2, 0)`
    (Parallel K (line K ((1, 0) : K × K) ((0, 1) - (1, 0))) (line K (1, 1) ((0, 1) - (1, 0))) ∧
      line K ((1, 1) : K × K) ((0, 1) - (1, 0)) ∩ line K (0, 0) ((1, 0) - (0, 0)) = {(2, 0)}) ∧
    -- if `2 ≠ 0`, the diagonals `AD` and `BC` meet exactly in `M = (1/2, 1/2)`, and the parallel to
    -- `AC` through `M` meets the line `AB` exactly in `(1/2, 0)`
    ((2 : K) ≠ 0 →
      line K ((0, 0) : K × K) ((1, 1) - (0, 0)) ∩ line K (1, 0) ((0, 1) - (1, 0))
        = {(1 / 2, 1 / 2)} ∧
      Parallel K (line K ((0, 0) : K × K) ((0, 1) - (0, 0)))
        (line K (1 / 2, 1 / 2) ((0, 1) - (0, 0))) ∧
      line K ((1 / 2, 1 / 2) : K × K) ((0, 1) - (0, 0)) ∩ line K (0, 0) ((1, 0) - (0, 0))
        = {(1 / 2, 0)}) ∧
    -- the figure "same": let `v`, `w` be independent
    (∀ (A : X) (v w : V), LinearIndependent K ![v, w] →
      -- for `x ≠ 0` the line through `A + x v`, `A + x w` is parallel to that through `A + v`,
      -- `A + w`
      (∀ x : K, x ≠ 0 → Parallel K (line K (v +ᵥ A) ((w +ᵥ A) -ᵥ (v +ᵥ A)))
        (line K (x • v +ᵥ A) ((x • w +ᵥ A) -ᵥ (x • v +ᵥ A)))) ∧
      -- conversely, if `A + x v` and `A + y w` lie on a parallel to it, then `x = y`
      (∀ (x y : K) (s : Set X), Parallel K (line K (v +ᵥ A) ((w +ᵥ A) -ᵥ (v +ᵥ A))) s →
        x • v +ᵥ A ∈ s → y • w +ᵥ A ∈ s → x = y)) := by
  refine ⟨fun hV l m hl hm => ⟨fun h => ?_, ?_⟩, fun _ hV' f hf hl l m h =>
    keeps_parallels hV' hf.1 hl h, ⟨⟨_, _, _, sub_ne K (by simp), rfl, rfl⟩, going_two K⟩,
    fun h2 => ⟨going_diagonals K h2, ⟨_, _, _, sub_ne K (by simp), rfl, rfl⟩, going_half K⟩,
    fun A v w h => ⟨fun x hx => thales h A hx, fun x y s => thales_converse h A⟩⟩
  · by_cases hlm : ∃ R, R ∈ l ∧ R ∈ m
    · obtain ⟨R, h1, h2⟩ := hlm
      exact Or.inl (eq_of_common_point h h1 h2)
    · exact Or.inr fun R h1 h2 => hlm ⟨R, h1, h2⟩
  · rintro (rfl | h)
    · obtain ⟨P, v, hv, h1⟩ := hl
      exact ⟨P, P, v, hv, h1, h1⟩
    · exact parallel_of_no_common_point hV hl hm h

end Arche.Developments.WhereDidItGo.Claim2
