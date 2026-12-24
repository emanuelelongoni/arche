import Arche.Lessons.SecondProofs.Crossing
import Arche.Lessons.SecondProofs.Hex
import Mathlib.Analysis.Convex.PathConnected
noncomputable section
namespace Arche.Lessons.SecondProofs.HexOneWinner
open Set Hex Hex.Colour

/-- A cell as a point of the real plane. -/
def place (p : Pt) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

lemma place_injective : Function.Injective place := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simpa [place] using h

/-- Step 1. On a board with one cell the two sequences cannot both exist. -/
lemma step1 {c : Pt → Colour} (r : Connects 1 c red Prod.fst) (b : Connects 1 c blue Prod.snd) :
    False := by
  have only : ∀ p ∈ Hex.Board 1, p = (1, 1) := by
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    simp only [Nat.cast_one, Prod.mk.injEq] at *
    omega
  obtain ⟨_, s, hs, -⟩ := r
  obtain ⟨_, t, ht, -⟩ := b
  have a1 := hs 0 (Nat.zero_le _)
  have a2 := ht 0 (Nat.zero_le _)
  rw [only _ a1.1] at a1
  rw [only _ a2.1] at a2
  exact absurd (a1.2.symm.trans a2.2) (by decide)

/-- The difference of two neighbours, up to exchanging them. -/
lemma upward {z z' : Pt} (h : Adj z z') : ∃ (p : Pt) (u v : ℤ),
    ((u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 1)) ∧
    ((p = z ∧ (p.1 + u, p.2 + v) = z') ∨ (p = z' ∧ (p.1 + u, p.2 + v) = z)) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨a', b'⟩ := z'
  simp only [adj_iff] at h
  rcases h with h | h | h | h | h | h
  · exact ⟨(a, b), 1, 0, by simp, Or.inl ⟨rfl, by ext <;> simp <;> omega⟩⟩
  · exact ⟨(a', b'), 1, 0, by simp, Or.inr ⟨rfl, by ext <;> simp <;> omega⟩⟩
  · exact ⟨(a, b), 0, 1, by simp, Or.inl ⟨rfl, by ext <;> simp <;> omega⟩⟩
  · exact ⟨(a', b'), 0, 1, by simp, Or.inr ⟨rfl, by ext <;> simp <;> omega⟩⟩
  · exact ⟨(a, b), 1, 1, by simp, Or.inl ⟨rfl, by ext <;> simp <;> omega⟩⟩
  · exact ⟨(a', b'), 1, 1, by simp, Or.inr ⟨rfl, by ext <;> simp <;> omega⟩⟩

/-- A point of a segment between neighbours is an end, or it lies strictly inside an edge that
goes to the right, upwards, or along a diagonal. -/
lemma on_edge {z z' : Pt} (h : Adj z z') {q : ℝ × ℝ} (hq : q ∈ segment ℝ (place z) (place z')) :
    (q = place z ∨ q = place z') ∨ ∃ (p : Pt) (u v : ℤ) (t : ℝ), 0 < t ∧ t < 1 ∧
      ((u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 1)) ∧
      q.1 = p.1 + t * u ∧ q.2 = p.2 + t * v ∧
      ({z, z'} : Set Pt) = {p, (p.1 + u, p.2 + v)} := by
  obtain ⟨p, u, v, dir, e⟩ := upward h
  have hq' : q ∈ segment ℝ (place p) (place (p.1 + u, p.2 + v)) := by
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hq
    · rw [segment_symm]; exact hq
  have ends : q = place p ∨ q = place (p.1 + u, p.2 + v) → q = place z ∨ q = place z' := by
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact id
    · exact Or.symm
  have pair : ({z, z'} : Set Pt) = {p, (p.1 + u, p.2 + v)} := by
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact pair_comm _ _
  rw [segment_eq_image'] at hq'
  obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := hq'
  rcases t0.eq_or_lt with rfl | t0
  · left; apply ends; left; simp
  rcases t1.eq_or_lt with rfl | t1
  · left; apply ends; right; simp
  · right
    exact ⟨p, u, v, t, t0, t1, dir, by simp [place], by simp [place], pair⟩

/-- Two integers that differ by less than `1` are equal. -/
lemma same {a b : ℤ} {s t : ℝ} (hs : 0 < s ∧ s < 1) (ht : 0 < t ∧ t < 1)
    (h : (a : ℝ) + s = b + t) : a = b := by
  have h1 : (a : ℝ) < b + 1 := by linarith
  have h2 : (b : ℝ) < a + 1 := by linarith
  have h1 : a < b + 1 := by exact_mod_cast h1
  have h2 : b < a + 1 := by exact_mod_cast h2
  omega

lemma no_integer {a b : ℤ} {s : ℝ} (hs : 0 < s ∧ s < 1) (h : (a : ℝ) + s = b) : False := by
  have h1 : (a : ℝ) < b := by linarith
  have h2 : (b : ℝ) < a + 1 := by linarith
  have h1 : a < b := by exact_mod_cast h1
  have h2 : b < a + 1 := by exact_mod_cast h2
  omega

/-- A point strictly inside an edge is not a cell. -/
lemma inside_not_cell {p w : Pt} {u v : ℤ} {t : ℝ} (ht : 0 < t ∧ t < 1)
    (dir : (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 1))
    (h1 : (place w).1 = p.1 + t * u) (h2 : (place w).2 = p.2 + t * v) : False := by
  rcases dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_integer ht (by simpa [place] using h1.symm)
  · exact no_integer ht (by simpa [place] using h2.symm)
  · exact no_integer ht (by simpa [place] using h1.symm)

/-- A cell on a segment between neighbours is one of its ends. -/
lemma cell_on_edge {z z' w : Pt} (h : Adj z z') (hw : place w ∈ segment ℝ (place z) (place z')) :
    w = z ∨ w = z' := by
  rcases on_edge h hw with e | ⟨p, u, v, t, t0, t1, dir, e1, e2, -⟩
  · exact e.imp (fun h => place_injective h) (fun h => place_injective h)
  · exact (inside_not_cell ⟨t0, t1⟩ dir e1 e2).elim

/-- A common point of two different edges is an end of both. -/
lemma common_end {z z' w w' : Pt} (hz : Adj z z') (hw : Adj w w')
    (ne : ({z, z'} : Set Pt) ≠ {w, w'}) {q : ℝ × ℝ}
    (h1 : q ∈ segment ℝ (place z) (place z')) (h2 : q ∈ segment ℝ (place w) (place w')) :
    ∃ x : Pt, q = place x ∧ (x = z ∨ x = z') ∧ (x = w ∨ x = w') := by
  rcases on_edge hz h1 with e | ⟨p, u, v, t, t0, t1, dir, e1, e2, P⟩
  · rcases e with rfl | rfl
    · exact ⟨z, rfl, Or.inl rfl, cell_on_edge hw h2⟩
    · exact ⟨z', rfl, Or.inr rfl, cell_on_edge hw h2⟩
  rcases on_edge hw h2 with e | ⟨p', u', v', t', t0', t1', dir', e1', e2', P'⟩
  · rcases e with rfl | rfl <;> exact (inside_not_cell ⟨t0, t1⟩ dir e1 e2).elim
  -- Strictly inside both edges: then the edges are equal.
  exfalso
  apply ne
  rw [P, P']
  have ht := And.intro t0 t1
  have ht' := And.intro t0' t1'
  rw [e1] at e1'
  rw [e2] at e2'
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := p'
  rcases dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases dir' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero] at e1' e2'
  · obtain rfl := same ht ht' e1'
    obtain rfl : b = b' := by exact_mod_cast e2'
    rfl
  · exact (no_integer ht e1').elim
  · exact (no_integer ht' e2'.symm).elim
  · exact (no_integer ht' e1'.symm).elim
  · obtain rfl := same ht ht' e2'
    obtain rfl : a = a' := by exact_mod_cast e1'
    rfl
  · exact (no_integer ht' e1'.symm).elim
  · exact (no_integer ht e2').elim
  · exact (no_integer ht e1').elim
  · obtain rfl := same ht ht' e1'
    obtain rfl := same ht ht' e2'
    rfl

/-- Step 2. Two different segments between neighbours have at most one point in common, and
this is an end of both. -/
lemma step2 {z z' w w' : Pt} (hz : Adj z z') (hw : Adj w w')
    (ne : ({z, z'} : Set Pt) ≠ {w, w'}) :
    (segment ℝ (place z) (place z') ∩ segment ℝ (place w) (place w')).Subsingleton ∧
    ∀ q ∈ segment ℝ (place z) (place z') ∩ segment ℝ (place w) (place w'),
      ∃ x : Pt, q = place x ∧ (x = z ∨ x = z') ∧ (x = w ∨ x = w') := by
  refine ⟨?_, fun q hq => common_end hz hw ne hq.1 hq.2⟩
  rintro q ⟨a, b⟩ q' ⟨a', b'⟩
  obtain ⟨x, rfl, hx, hx'⟩ := common_end hz hw ne a b
  obtain ⟨y, rfl, hy, hy'⟩ := common_end hz hw ne a' b'
  by_contra no
  have xy : x ≠ y := fun h => no (congrArg place h)
  apply ne
  have both : ∀ {a b : Pt}, (x = a ∨ x = b) → (y = a ∨ y = b) → ({a, b} : Set Pt) = {x, y} := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact absurd rfl xy
    · rfl
    · exact pair_comm _ _
    · exact absurd rfl xy
  rw [both hx hy, both hx' hy']

/-- The polygonal path through the cells `s 0, …, s m`: each of its points is one of the cells
or lies on a segment between two consecutive ones. -/
lemma polygon (s : ℕ → Pt) (m : ℕ) : ∃ γ : Path (place (s 0)) (place (s m)),
    ∀ t, (∃ i ≤ m, γ t = place (s i)) ∨
      ∃ i < m, γ t ∈ segment ℝ (place (s i)) (place (s (i + 1))) := by
  induction m with
  | zero => exact ⟨Path.refl _, fun t => Or.inl ⟨0, le_rfl, rfl⟩⟩
  | succ m ih =>
    obtain ⟨γ, h⟩ := ih
    refine ⟨γ.trans (Path.segment _ _), fun t => ?_⟩
    have := mem_range_self (f := γ.trans (Path.segment (place (s m)) (place (s (m + 1))))) t
    rw [Path.trans_range, Path.range_segment] at this
    rcases this with ⟨u, hu⟩ | hu
    · rw [← hu]
      rcases h u with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
      · exact Or.inl ⟨i, by omega, e⟩
      · exact Or.inr ⟨i, by omega, e⟩
    · exact Or.inr ⟨m, by omega, hu⟩

lemma place_mem {n : ℕ} {p : Pt} (h : p ∈ Hex.Board n) :
    place p ∈ Icc (1 : ℝ) n ×ˢ Icc (1 : ℝ) n := by
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  simp only [place, mem_prod, mem_Icc]
  exact_mod_cast (⟨⟨a, b⟩, c, d⟩ : (1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n)

/-- Step 3. For `n ≥ 2` the two sequences cannot both exist. -/
lemma step3 {n : ℕ} (hn : 2 ≤ n) {c : Pt → Colour} (r : Connects n c red Prod.fst)
    (b : Connects n c blue Prod.snd) : False := by
  obtain ⟨m, s, hs, as, s0, s1⟩ := r
  obtain ⟨l, t, ht, at', t0, t1⟩ := b
  obtain ⟨γ, hγ⟩ := polygon s m
  obtain ⟨δ, hδ⟩ := polygon t l
  have conv : Convex ℝ (Icc (1 : ℝ) n ×ˢ Icc (1 : ℝ) n) := (convex_Icc _ _).prod (convex_Icc _ _)
  have γR : ∀ u, γ u ∈ Icc (1 : ℝ) n ×ˢ Icc (1 : ℝ) n := by
    intro u
    rcases hγ u with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · rw [e]; exact place_mem (hs i hi).1
    · exact conv.segment_subset (place_mem (hs i hi.le).1) (place_mem (hs _ hi).1) e
  have δR : ∀ u, δ u ∈ Icc (1 : ℝ) n ×ˢ Icc (1 : ℝ) n := by
    intro u
    rcases hδ u with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · rw [e]; exact place_mem (ht i hi).1
    · exact conv.segment_subset (place_mem (ht i hi.le).1) (place_mem (ht _ hi).1) e
  have h1n : (1 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨u, u', q⟩ := Crossing.meetPath h1n h1n γ δ γR δR
    (by simp [place, s0]) (by simp [place, s1]) (by simp [place, t0]) (by simp [place, t1])
  -- In every case the common point is a cell that is both red and blue.
  have clash : ∀ x : Pt, c x = red → c x = blue → False := fun x a b =>
    absurd (a.symm.trans b) (by decide)
  rcases hγ u with ⟨i, hi, e⟩ | ⟨i, hi, e⟩ <;> rcases hδ u' with ⟨j, hj, e'⟩ | ⟨j, hj, e'⟩
  · have : s i = t j := place_injective (e.symm.trans (q.trans e'))
    exact clash _ (hs i hi).2 (this ▸ (ht j hj).2)
  · rw [← q, e] at e'
    rcases cell_on_edge (at' j hj) e' with h | h
    · exact clash _ (hs i hi).2 (h ▸ (ht j hj.le).2)
    · exact clash _ (hs i hi).2 (h ▸ (ht _ hj).2)
  · rw [q, e'] at e
    rcases cell_on_edge (as i hi) e with h | h
    · exact clash _ (h ▸ (hs i hi.le).2) (ht j hj).2
    · exact clash _ (h ▸ (hs _ hi).2) (ht j hj).2
  · have ne : ({s i, s (i + 1)} : Set Pt) ≠ {t j, t (j + 1)} := by
      intro h
      have : s i ∈ ({t j, t (j + 1)} : Set Pt) := h ▸ mem_insert _ _
      rcases this with h | h
      · exact clash _ (hs i hi.le).2 (h ▸ (ht j hj.le).2)
      · exact clash _ (hs i hi.le).2 (h ▸ (ht _ hj).2)
    obtain ⟨x, -, hx, hx'⟩ := (step2 (as i hi) (at' j hj) ne).2 (γ u) ⟨e, q ▸ e'⟩
    refine clash x ?_ ?_
    · rcases hx with rfl | rfl
      · exact (hs i hi.le).2
      · exact (hs _ hi).2
    · rcases hx' with rfl | rfl
      · exact (ht j hj.le).2
      · exact (ht _ hj).2

/-- top.second-proofs.hex-one-winner.proof. There cannot be both a red connection from the left
to the right and a blue connection from the bottom to the top; so exactly one of them exists. -/
theorem oneWinner (n : ℕ) (hn : 1 ≤ n) (c : Pt → Colour) :
    ¬ (Connects n c red Prod.fst ∧ Connects n c blue Prod.snd) ∧
    Xor (Connects n c red Prod.fst) (Connects n c blue Prod.snd) := by
  have main : ¬ (Connects n c red Prod.fst ∧ Connects n c blue Prod.snd) := by
    rintro ⟨r, b⟩
    rcases hn.eq_or_lt with rfl | h
    · exact step1 r b
    · exact step3 h r b
  refine ⟨main, ?_⟩
  rcases hex n hn c with h | h
  · exact Or.inl ⟨h, fun h' => main ⟨h, h'⟩⟩
  · exact Or.inr ⟨h, fun h' => main ⟨h', h⟩⟩

end Arche.Lessons.SecondProofs.HexOneWinner
