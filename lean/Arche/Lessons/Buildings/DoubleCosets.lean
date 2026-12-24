import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-! BN-pairs, and steps 1 and 2 of grp.buildings.bn-pairs.proof. -/
namespace Arche.Lessons.Buildings.DoubleCosets

variable {G W I : Type*} [Group G] [Group W]

/-- The double coset `BwB`, where `w` is the class of `n` in `W`. -/
def Cell (B N : Subgroup G) (q : N →* W) (w : W) : Set G :=
  {g | ∃ b ∈ B, ∃ n : N, q n = w ∧ ∃ b' ∈ B, g = b * n * b'}

/-- A BN-pair (grp.buildings.bn-pair). The Weyl group `N/T` with `T = B ∩ N` is given as a group `W`
with a surjective homomorphism `q : N → W` whose kernel is `T`; so `T` is normal in `N`. The set `S`
is given as a finite family of different elements `s i` of `W`. -/
structure IsBNPair (B N : Subgroup G) (q : N →* W) (s : I → W) : Prop where
  gen : B ⊔ N = ⊤
  surj : Function.Surjective q
  ker : ∀ n : N, q n = 1 ↔ (n : G) ∈ B
  finite : Finite I
  inj : Function.Injective s
  gen_s : Subgroup.closure (Set.range s) = ⊤
  order : ∀ i, orderOf (s i) = 2
  /-- `sBw ⊆ BwB ∪ BswB` -/
  ax3 : ∀ i (w : W) (n m : N) (b : G), q n = s i → q m = w → b ∈ B →
    (n * b * m : G) ∈ Cell B N q w ∪ Cell B N q (s i * w)
  /-- `sBs ≠ B` -/
  ax4 : ∀ i (n : N), q n = s i → {g : G | ∃ b ∈ B, g = n * b * (n : G)⁻¹} ≠ B

/-! ### The length -/
/-- The length with respect to the family `s`. -/
noncomputable def len (s : I → W) (w : W) : ℕ :=
  sInf {k | ∃ l : List I, (l.map s).prod = w ∧ l.length = k}

namespace IsBNPair
variable {B N : Subgroup G} {q : N →* W} {s : I → W} (P : IsBNPair B N q s)
include P

lemma sq (i : I) : s i * s i = 1 := by
  have := pow_orderOf_eq_one (s i); rwa [P.order, pow_two] at this
lemma ne_one (i : I) : s i ≠ 1 := fun h => by
  have := P.order i; rw [h, orderOf_one] at this; omega
lemma s_inv (i : I) : (s i)⁻¹ = s i := inv_eq_of_mul_eq_one_left (P.sq i)
lemma ss (i : I) (w : W) : s i * (s i * w) = w := by rw [← mul_assoc, P.sq, one_mul]
lemma ss' (i : I) (w : W) : w * s i * s i = w := by rw [mul_assoc, P.sq, mul_one]

lemma word (w : W) : ∃ l : List I, (l.map s).prod = w := by
  have hw : w ∈ Subgroup.closure (Set.range s) := by rw [P.gen_s]; trivial
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨[i], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx; obtain ⟨l', rfl⟩ := hy; exact ⟨l ++ l', by simp⟩
  | inv x _ hx =>
    obtain ⟨l, rfl⟩ := hx
    refine ⟨l.reverse, ?_⟩
    rw [List.prod_inv_reverse, List.map_map, List.map_reverse]
    congr 2
    exact List.map_congr_left fun i _ => (P.s_inv i).symm

omit P in
lemma len_le (l : List I) : len s (l.map s).prod ≤ l.length := Nat.sInf_le ⟨l, rfl, rfl⟩
lemma reduced (w : W) : ∃ l : List I, (l.map s).prod = w ∧ l.length = len s w := by
  obtain ⟨l, hl⟩ := P.word w
  exact Nat.sInf_mem (s := {k | ∃ l : List I, (l.map s).prod = w ∧ l.length = k}) ⟨_, l, hl, rfl⟩
omit P in
lemma len_one : len s (1 : W) = 0 := Nat.le_zero.mp (len_le (s := s) [])
lemma len_left (i : I) (w : W) : len s (s i * w) ≤ len s w + 1 := by
  obtain ⟨l, rfl, h⟩ := P.reduced w
  rw [← h]; exact len_le (s := s) (i :: l)
lemma len_right (i : I) (w : W) : len s (w * s i) ≤ len s w + 1 := by
  obtain ⟨l, rfl, h⟩ := P.reduced w
  rw [← h]; simpa using len_le (s := s) (l ++ [i])
lemma len_inv (w : W) : len s w⁻¹ = len s w := by
  have key (w : W) : len s w⁻¹ ≤ len s w := by
    obtain ⟨l, rfl, h⟩ := P.reduced w
    rw [← h, List.prod_inv_reverse, List.map_map]
    have : l.map ((·⁻¹) ∘ s) = l.map s := List.map_congr_left fun i _ => P.s_inv i
    rw [this, ← List.map_reverse]
    simpa using len_le (s := s) l.reverse
  exact le_antisymm (key w) (by simpa using key w⁻¹)
lemma first (w : W) (h : w ≠ 1) : ∃ i w', w = s i * w' ∧ len s w = len s w' + 1 := by
  obtain ⟨l, rfl, hl⟩ := P.reduced w
  rcases l with _ | ⟨i, l⟩
  · exact absurd rfl h
  · refine ⟨i, (l.map s).prod, by simp, ?_⟩
    have h1 := len_le (s := s) l
    have h2 := P.len_left i (l.map s).prod
    simp only [List.map_cons, List.prod_cons, List.length_cons] at hl ⊢
    omega
lemma last (w : W) (h : w ≠ 1) : ∃ i w', w = w' * s i ∧ len s w = len s w' + 1 := by
  obtain ⟨i, w', h1, h2⟩ := P.first w⁻¹ (by simpa using h)
  exact ⟨i, w'⁻¹, by rw [← inv_inv w, h1, mul_inv_rev, P.s_inv], by
    rw [← P.len_inv w, h2, P.len_inv]⟩

/-! ### Double cosets -/
local notation "C" => Cell B N q

omit P in
lemma mem_cell (n : N) : (n : G) ∈ C (q n) := ⟨1, one_mem _, n, rfl, 1, one_mem _, by group⟩
omit P in
lemma cell_left {g b : G} {w : W} (hb : b ∈ B) (h : g ∈ C w) : b * g ∈ C w := by
  obtain ⟨c, hc, n, hn, c', hc', rfl⟩ := h
  exact ⟨b * c, mul_mem hb hc, n, hn, c', hc', by group⟩
omit P in
lemma cell_right {g b : G} {w : W} (hb : b ∈ B) (h : g ∈ C w) : g * b ∈ C w := by
  obtain ⟨c, hc, n, hn, c', hc', rfl⟩ := h
  exact ⟨c, hc, n, hn, c' * b, mul_mem hc' hb, by group⟩
omit P in
lemma cell_inv {g : G} {w : W} (h : g ∈ C w) : g⁻¹ ∈ C w⁻¹ := by
  obtain ⟨c, hc, n, hn, c', hc', rfl⟩ := h
  exact ⟨c'⁻¹, inv_mem hc', n⁻¹, by rw [map_inv, hn], c⁻¹, inv_mem hc, by push_cast; group⟩
lemma cell_one {g : G} : g ∈ C 1 ↔ g ∈ B := by
  constructor
  · rintro ⟨c, hc, n, hn, c', hc', rfl⟩
    exact mul_mem (mul_mem hc ((P.ker n).mp hn)) hc'
  · intro h
    have := mem_cell (B := B) (q := q) (1 : N)
    rw [map_one] at this
    simpa using cell_left h this

/-- The third axiom for double cosets. -/
lemma mul_left {i : I} {w : W} {g h : G} (hg : g ∈ C (s i)) (hh : h ∈ C w) :
    g * h ∈ C w ∨ g * h ∈ C (s i * w) := by
  obtain ⟨b, hb, n, hn, b', hb', rfl⟩ := hg
  obtain ⟨c, hc, m, hm, c', hc', rfl⟩ := hh
  have e : b * n * b' * (c * m * c') = b * (n * (b' * c) * m) * c' := by group
  rw [e]
  exact (P.ax3 i w n m _ hn hm (mul_mem hb' hc)).imp
    (fun h => cell_right hc' (cell_left hb h)) fun h => cell_right hc' (cell_left hb h)
/-- The inverse form of the third axiom. -/
lemma mul_right {i : I} {w : W} {g h : G} (hg : g ∈ C w) (hh : h ∈ C (s i)) :
    g * h ∈ C w ∨ g * h ∈ C (w * s i) := by
  have := P.mul_left (i := i) (P.s_inv i ▸ cell_inv hh) (cell_inv hg)
  rw [← mul_inv_rev] at this
  refine this.imp (fun h => ?_) fun h => ?_
  · simpa using cell_inv h
  · simpa [P.s_inv] using cell_inv h

/-- Step 1. The double cosets `BwB` cover `G`. -/
theorem cover (g : G) : ∃ w, g ∈ C w := by
  have hN (l : List I) : ∀ n : N, q n = (l.map s).prod → ∀ g, (∃ w, g ∈ C w) →
      ∃ w, (n : G) * g ∈ C w := by
    induction l with
    | nil =>
      rintro n hn g ⟨w, hw⟩
      exact ⟨w, cell_left ((P.ker n).mp hn) hw⟩
    | cons i l ih =>
      intro n hn g hg
      obtain ⟨m, hm⟩ := P.surj (s i)
      obtain ⟨w, hw⟩ := ih (m⁻¹ * n) (by rw [map_mul, map_inv, hm, hn]; simp) g hg
      have hm' : (m : G) ∈ C (s i) := hm ▸ mem_cell m
      have := P.mul_left hm' hw
      have e : (m : G) * ((m⁻¹ * n : N) * g) = n * g := by push_cast; group
      rw [e] at this
      exact this.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  let U : Subgroup G :=
    { carrier := {x | (∀ g, (∃ w, g ∈ C w) → ∃ w, x * g ∈ C w) ∧
        ∀ g, (∃ w, g ∈ C w) → ∃ w, x⁻¹ * g ∈ C w}
      one_mem' := ⟨fun g h => by simpa using h, fun g h => by simpa using h⟩
      mul_mem' := fun {x y} hx hy => ⟨fun g h => by
        rw [mul_assoc]; exact hx.1 _ (hy.1 g h), fun g h => by
        rw [mul_inv_rev, mul_assoc]; exact hy.2 _ (hx.2 g h)⟩
      inv_mem' := fun {x} hx => ⟨hx.2, by simpa using hx.1⟩ }
  have hU : U = ⊤ := top_le_iff.mp (P.gen ▸ sup_le
    (fun b hb => ⟨fun g ⟨w, h⟩ => ⟨w, cell_left hb h⟩,
      fun g ⟨w, h⟩ => ⟨w, cell_left (inv_mem hb) h⟩⟩)
    fun n hn => by
      obtain ⟨l, hl⟩ := P.word (q ⟨n, hn⟩)
      obtain ⟨l', hl'⟩ := P.word (q ⟨n, hn⟩⁻¹)
      exact ⟨hN l ⟨n, hn⟩ hl.symm, hN l' ⟨n, hn⟩⁻¹ hl'.symm⟩)
  have : g ∈ U := by rw [hU]; trivial
  simpa using this.1 1 ⟨1, (P.cell_one).mpr (one_mem _)⟩

/-- Step 1. Different double cosets are disjoint. -/
theorem disjoint {g : G} {u w : W} (hu : g ∈ C u) (hw : g ∈ C w) : u = w := by
  have key (k : ℕ) : ∀ u w g, len s u = k → len s u ≤ len s w → g ∈ C u → g ∈ C w → u = w := by
    induction k with
    | zero =>
      intro u w g hk _ hu hw
      have hu1 : u = 1 := by
        by_contra h
        obtain ⟨_, _, _, h⟩ := P.first u h
        omega
      subst hu1
      -- `w ⊆ B`
      obtain ⟨b, hb, n, rfl, b', hb', rfl⟩ := hw
      have h := (P.cell_one).mp hu
      have : (n : G) = b⁻¹ * (b * n * b') * b'⁻¹ := by group
      exact ((P.ker n).mpr (this ▸ mul_mem (mul_mem (inv_mem hb) h) (inv_mem hb'))).symm
    | succ k ih =>
      intro u w g hk hle hu hw
      have hu1 : u ≠ 1 := by rintro rfl; rw [len_one] at hk; omega
      obtain ⟨i, u', rfl, hl⟩ := P.first u hu1
      obtain ⟨b, hb, n, hn, b', hb', rfl⟩ := hu
      obtain ⟨m, hm⟩ := P.surj (s i)
      -- `u'B = suB ⊆ sBwB`
      have h1 : (m * n * b' : G) ∈ C u' := by
        refine cell_right hb' ?_
        have := mem_cell (B := B) (q := q) (m * n)
        rwa [map_mul, hm, hn, P.ss] at this
      have h2 : (n * b' : G) ∈ C w := by
        have := cell_left (inv_mem hb) hw
        rwa [mul_assoc b, inv_mul_cancel_left] at this
      have h3 := P.mul_left (hm ▸ mem_cell m : (m : G) ∈ C (s i)) h2
      rw [← mul_assoc] at h3
      have hs := P.len_left i (s i * w)
      rw [P.ss] at hs
      rcases h3 with h3 | h3
      · have := ih u' w _ (by omega) (by omega) h1 h3
        subst this; omega
      · rw [ih u' _ _ (by omega) (by omega) h1 h3, P.ss]
  rcases le_total (len s u) (len s w) with h | h
  · exact key _ u w g rfl h hu hw
  · exact (key _ w u g rfl h hw hu).symm

/-- Step 2, first part. If `ℓ(sw) ≥ ℓ(w)`, then `BsBwB = BswB`. -/
theorem up (k : ℕ) : ∀ (i : I) (w : W), len s w = k → len s w ≤ len s (s i * w) →
    ∀ g h, g ∈ C (s i) → h ∈ C w → g * h ∈ C (s i * w) := by
  induction k with
  | zero =>
    intro i w hk _ g h hg hh
    have : w = 1 := by
      by_contra h
      obtain ⟨_, _, _, h⟩ := P.first w h
      omega
    subst this
    rw [mul_one]; exact cell_right ((P.cell_one).mp hh) hg
  | succ k ih =>
    intro i w hk hle g h hg hh
    refine (P.mul_left hg hh).resolve_left fun hc => ?_
    have hw1 : w ≠ 1 := by rintro rfl; rw [len_one] at hk; omega
    obtain ⟨t, w', rfl, hl⟩ := P.last w hw1
    obtain ⟨b, hb, n, hn, b', hb', rfl⟩ := hh
    obtain ⟨m, hm⟩ := P.surj (s t)
    have hm' : (m : G) ∈ C (s t) := hm ▸ mem_cell m
    -- `sBw'` meets `Bw'tBt`
    have h1 : b * (n * m : N) ∈ C w' := by
      refine cell_left hb ?_
      have := mem_cell (B := B) (q := q) (n * m)
      rwa [map_mul, hn, hm, P.ss'] at this
    have hll : len s w' ≤ len s (s i * w') := by
      have := P.len_right t (s i * w')
      rw [mul_assoc] at this; omega
    have h2 := ih i w' (by omega) hll g _ hg h1
    have h3 := P.mul_right (cell_right (inv_mem hb') hc) hm'
    have e : g * (b * n * b') * b'⁻¹ * m = g * (b * (n * m : N)) := by push_cast; group
    rw [e, P.ss'] at h3
    rcases h3 with h3 | h3
    · have := P.disjoint h2 h3
      rw [← this, P.ss] at hle
      rw [← this] at hl
      omega
    · exact P.ne_one i (mul_eq_right.mp (P.disjoint h2 h3))

/-- Step 2. `sBs` is not contained in `B`. -/
lemma not_sub (i : I) (n : N) (hn : q n = s i) : ∃ b ∈ B, (n * b * (n : G)⁻¹ : G) ∉ B := by
  by_contra h
  push Not at h
  refine P.ax4 i n hn (Set.Subset.antisymm ?_ fun g hg => ?_)
  · rintro _ ⟨b, hb, rfl⟩; exact h b hb
  · have h2 : (n * n : G) ∈ B := (P.ker (n * n)).mp (by rw [map_mul, hn, P.sq])
    refine ⟨n * ((n * n : G)⁻¹ * g * (n * n)) * (n : G)⁻¹,
      h _ (mul_mem (mul_mem (inv_mem h2) hg) h2), by group⟩

/-- Step 2. `BsBsB` contains `BsB`. -/
lemma double (i : I) {h : G} (hh : h ∈ C (s i)) : ∃ g ∈ C (s i), ∃ g' ∈ C (s i), h = g * g' := by
  obtain ⟨m, hm⟩ := P.surj (s i)
  have hm' : (m : G) ∈ C (s i) := hm ▸ mem_cell m
  have hm'' : (m : G)⁻¹ ∈ C (s i) := P.s_inv i ▸ cell_inv hm'
  obtain ⟨b, hb, hn⟩ := P.not_sub i m hm
  have h1 : (m * b * (m : G)⁻¹ : G) ∈ C (s i) := by
    refine (P.mul_left (cell_right hb hm') hm'').resolve_right fun h => hn ?_
    rw [P.sq] at h; exact (P.cell_one).mp h
  obtain ⟨c, hc, n, hn, c', hc', e⟩ := h1
  obtain ⟨d, hd, n', hn', d', hd', rfl⟩ := hh
  -- both elements are in the same double coset
  have ht : ((n⁻¹ * n' : N) : G) ∈ B := (P.ker _).mp (by rw [map_mul, map_inv, hn, hn']; simp)
  refine ⟨d * c⁻¹ * (m * b), cell_left (mul_mem hd (inv_mem hc)) (cell_right hb hm'),
    (m : G)⁻¹ * (c'⁻¹ * (n⁻¹ * n' : N) * d'),
    cell_right (mul_mem (mul_mem (inv_mem hc') ht) hd') hm'', ?_⟩
  have : d * c⁻¹ * (m * b) * ((m : G)⁻¹ * (c'⁻¹ * (n⁻¹ * n' : N) * d')) =
    d * c⁻¹ * (m * b * (m : G)⁻¹) * c'⁻¹ * (n⁻¹ * n' : N) * d' := by group
  rw [this, e]; push_cast; group

/-- Step 2. `ℓ(sw) ≠ ℓ(w)`. -/
theorem len_ne (i : I) (w : W) : len s (s i * w) ≠ len s w := by
  intro h
  obtain ⟨n, hn⟩ := P.surj w
  obtain ⟨m, hm⟩ := P.surj (s i)
  have hm' : (m : G) ∈ C (s i) := hm ▸ mem_cell m
  have hn' : (n : G) ∈ C w := hn ▸ mem_cell n
  obtain ⟨g, hg, g', hg', e⟩ := P.double i hm'
  have h1 := P.up _ i w rfl h.ge _ _ hm' hn'
  have h2 := P.up _ i (s i * w) rfl (by rw [P.ss, h]) _ _ hg (P.up _ i w rfl h.ge _ _ hg' hn')
  rw [P.ss, ← mul_assoc, ← e] at h2
  exact P.ne_one i (mul_eq_right.mp (P.disjoint h1 h2))

/-- Step 2. If `ℓ(sw) > ℓ(w)`, then `BsBwB = BswB`; if `ℓ(sw) < ℓ(w)`, then
`BsBwB = BwB ∪ BswB`. -/
theorem products (i : I) (w : W) :
    (len s w < len s (s i * w) → {x | ∃ g ∈ C (s i), ∃ h ∈ C w, x = g * h} = C (s i * w)) ∧
    (len s (s i * w) < len s w →
      {x | ∃ g ∈ C (s i), ∃ h ∈ C w, x = g * h} = C w ∪ C (s i * w)) := by
  have split (v : W) {x} (hx : x ∈ C (s i * v)) : ∃ g ∈ C (s i), ∃ h ∈ C v, x = g * h := by
    obtain ⟨b, hb, n, hn, b', hb', rfl⟩ := hx
    obtain ⟨m, hm⟩ := P.surj (s i)
    refine ⟨b * m, cell_left hb (hm ▸ mem_cell m), (m⁻¹ * n : N) * b', cell_right hb' ?_, by
      push_cast; group⟩
    have := mem_cell (B := B) (q := q) (m⁻¹ * n)
    rwa [map_mul, map_inv, hm, hn, inv_mul_cancel_left] at this
  constructor
  · intro h
    ext x
    exact ⟨by rintro ⟨g, hg, h', hh, rfl⟩; exact P.up _ i w rfl h.le _ _ hg hh, split w⟩
  · intro h
    ext x
    refine ⟨by rintro ⟨g, hg, h', hh, rfl⟩; exact P.mul_left hg hh, ?_⟩
    rintro (hx | hx)
    · rw [← P.ss i w] at hx
      obtain ⟨g, hg, y, hy, rfl⟩ := split _ hx
      obtain ⟨g₁, h1, g₂, h2, rfl⟩ := P.double i hg
      have := P.up _ i (s i * w) rfl (by rw [P.ss]; exact h.le) _ _ h2 hy
      rw [P.ss] at this
      exact ⟨g₁, h1, _, this, by group⟩
    · exact split w hx
end IsBNPair
end Arche.Lessons.Buildings.DoubleCosets
