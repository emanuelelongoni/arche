import Arche.Lessons.SurfaceWords.PlanSteps
import Arche.Lessons.SurfaceWords.Realisation
import Arche.Lessons.SurfaceWords.Rotations
import Arche.Lessons.SurfaceWords.CutFold

/-! top.surfaces.words.proof, Step 2: triangles are attached to a polygon one after the other.

`Stage K T U ω F` is a polygon with the sides `U`, and `F` maps it to `|K|`, onto the triangles of `T`: the
sides go to edges, an inner point has the same image as no other point, and each triangle of `T` has a copy
in the polygon. `first`, `rotated` and `attach` are the steps. -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.CutFold
open Arche.Lessons.SurfaceWords.Rotations Arche.Lessons.SurfaceWords.Complexes
open Arche.Lessons.SurfaceWords.Plans Arche.Lessons.SurfaceWords.PlanSteps
open Arche.Lessons.SurfaceWords.Realisation
namespace Arche.Lessons.SurfaceWords.Stages
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A polygon that is made of the triangles of `T`. -/
structure Stage (K T : Finset (Finset V)) (U : List (V × V)) (ω : V → V → V → Bool) (F : Disc → V → ℝ) : Prop
    extends Plan K T U ω where
  cont : Continuous F
  bord : ∀ (i : ℕ) (hi : i < U.length), ∀ t ∈ I, F (circ U.length (i + t)) = lin U[i].1 U[i].2 t
  image : ∀ y, y ∈ range F ↔ ∃ s ∈ T, y ∈ Simplex s
  inj : ∀ z z' : Disc, ‖(z : ℂ)‖ < 1 → F z = F z' → z = z'
  inner : ∀ z : Disc, ‖(z : ℂ)‖ < 1 → supp (F z) ∈ T ∨
    ∃ a b, a ≠ b ∧ supp (F z) = {a, b} ∧ ∀ x, Tri K a b x → Tri T a b x
  sect : ∀ s ∈ T, ∃ E : Simplex s → Disc, Continuous E ∧ ∀ y, F (E y) = y

variable {K T : Finset (Finset V)} {ω : V → V → V → Bool} {F : Disc → V → ℝ}

omit [DecidableEq V] in
/-- An injective continuous map of the disc onto a simplex has a continuous inverse. -/
lemma exists_section {s : Finset V} {Δ : Disc → V → ℝ} (cΔ : Continuous Δ) (iΔ : Function.Injective Δ)
    (r : ∀ y, y ∈ range Δ ↔ y ∈ Simplex s) : ∃ E : Simplex s → Disc, Continuous E ∧ ∀ y, Δ (E y) = y := by
  let e := (cΔ.isClosedEmbedding iΔ).isEmbedding.toHomeomorph
  refine ⟨fun y => e.symm ⟨y, (r y).mpr y.2⟩, by fun_prop, fun y => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨y, (r y).mpr y.2⟩)

/-- Start with one triangle. -/
theorem first (s : IsSurface K) {u v w : V} (t : Tri K u v w) :
    ∃ F, Stage K {{u, v, w}} [(u, v), (v, w), (w, u)] (pos u v w) F := by
  obtain ⟨Δ, cΔ, iΔ, sides, r, inn⟩ := exists_triangle t.1 t.2.1 t.2.2.1
  refine ⟨Δ, { start s t with
    cont := cΔ
    bord := fun i hi t ht => ?_
    image := fun y => by simpa using r y
    inj := fun z z' _ h => iΔ h
    inner := fun z hz => Or.inl (by rw [inn z hz]; exact Finset.mem_singleton_self _)
    sect := fun s hs => by
      obtain rfl := Finset.mem_singleton.mp hs
      exact exists_section cΔ iΔ r }⟩
  have hi : i < 3 := hi
  obtain ⟨h1, h2, h3⟩ := sides t ht
  interval_cases i
  · change Δ (circ 3 ((0 : ℕ) + t)) = _
    rw [Nat.cast_zero, zero_add]; exact h1
  · change Δ (circ 3 ((1 : ℕ) + t)) = _
    rw [Nat.cast_one]; exact h2
  · change Δ (circ 3 ((2 : ℕ) + t)) = _
    rw [Nat.cast_two]; exact h3

/-- Begin with another side. -/
theorem rotated {A B : List (V × V)} (h : Stage K T (A ++ B) ω F) : ∃ F, Stage K T (B ++ A) ω F := by
  let n := (A ++ B).length
  have l : (B ++ A).length = n := by simp [n, add_comm]
  let r := turn (circ n A.length) (norm_circ _ _)
  have hr (x : ℝ) : r (circ n x) = circ n (x + A.length) := by
    rw [add_comm]; exact turn_circ n A.length x
  have nr (z : Disc) : ‖(r z : ℂ)‖ = ‖(z : ℂ)‖ := by
    change ‖(circ n A.length : ℂ) * z‖ = _
    rw [norm_mul, norm_circ, one_mul]
  refine ⟨F ∘ r, { perm h.toPlan List.perm_append_comm with
    cont := h.cont.comp r.continuous
    bord := fun i hi t ht => ?_
    image := fun y => by rw [r.surjective.range_comp]; exact h.image y
    inj := fun z z' hz e => r.injective (h.inj _ _ (by rwa [nr]) e)
    inner := fun z hz => h.inner (r z) (by rwa [nr])
    sect := fun s hs => by
      obtain ⟨E, cE, hE⟩ := h.sect s hs
      exact ⟨r.symm ∘ E, r.symm.continuous.comp cE, fun y => by simp [hE]⟩ }⟩
  rw [l] at hi
  rw [l]
  change F (r _) = _
  rw [hr]
  have ln : n = A.length + B.length := List.length_append
  by_cases k : i < B.length
  · have := h.bord (i + A.length) (by change _ < n; omega) t ht
    rw [List.getElem_append_left k]
    rw [List.getElem_append_right (by omega)] at this
    simp only [Nat.add_sub_cancel] at this
    rw [← this]; congr 2; push_cast; ring
  · have := h.bord (i - B.length) (by change _ < n; omega) t ht
    rw [List.getElem_append_right (by omega)]
    rw [List.getElem_append_left (by omega)] at this
    rw [← this]
    have e : (i : ℝ) + t + A.length = ((i - B.length : ℕ) : ℝ) + t + n := by
      rw [Nat.cast_sub (by omega), ln]; push_cast; ring
    rw [e, circ_add _ (by omega)]

/-- Attach a triangle to the polygon along one side. -/
theorem attach (s : IsSurface K) {P : List (V × V)} {p q x : V} (h : Stage K T (P ++ [(p, q)]) ω F)
    (hP : P ≠ []) (t : Tri K p q x) (new : {p, q, x} ∉ T) :
    ∃ F', Stage K (insert {p, q, x} T) (P ++ [(p, x), (x, q)]) (extend ω p q x) F' := by
  let m := P.length
  have hm : 0 < m := List.length_pos_iff.mpr hP
  have l1 : (P ++ [(p, q)]).length = m + 1 := by simp [m]
  have l2 : (P ++ [(p, x), (x, q)]).length = m + 2 := by simp [m]
  have es : ({p, x, q} : Finset V) = {p, q, x} := by ext; simp; tauto
  have pq := t.1; have px := t.2.1; have qx := t.2.2.1
  obtain ⟨Δ, cΔ, iΔ, sides, rΔ, inn⟩ := exists_triangle px pq qx.symm
  rw [es] at rΔ inn
  obtain ⟨f, cf, sf, f1, f2, f3, f4⟩ := exists_cut hm two_pos
  obtain ⟨c1, c2, -, -⟩ := alone s h.toPlan t new
  -- the values of `F` on the sides
  have b1 (i : ℕ) (hi : i < m) (t : ℝ) (ht : t ∈ I) : F (circ (m + 1) (i + t)) = lin P[i].1 P[i].2 t := by
    have := h.bord i (by omega) t ht
    rw [List.getElem_append_left hi] at this
    rw [← this]; congr 2; exact l1.symm
  have b2 (t : ℝ) (ht : t ∈ I) : F (circ (m + 1) (m + t)) = lin p q t := by
    have := h.bord m (by omega) t ht
    rw [List.getElem_append_right le_rfl] at this
    simp only [m, Nat.sub_self, List.getElem_cons_zero] at this
    rw [← this]; congr 2; exact l1.symm
  -- the values on the two copies of the diagonal agree
  have b3 (t : ℝ) (ht : t ∈ I) : Δ (circ 3 (2 + (1 - t))) = lin p q t := by
    rw [(sides (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.2, lin_symm]
  let g : Disc ⊕ Disc → V → ℝ := Sum.elim F Δ
  have cg : Continuous g := h.cont.sumElim cΔ
  have two : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have fib (u u') (e : f u = f u') : g u = g u' := by
    rcases f4 u u' e with rfl | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · change F _ = Δ _
      rw [b2 t ht, two, b3 t ht]
    · change Δ _ = F _
      rw [b2 t ht, two, b3 t ht]
  let F' : Disc → V → ℝ := fun w => g (sf w).choose
  have hF (u) : F' (f u) = g u := fib _ _ (sf (f u)).choose_spec
  have cF : Continuous F' := (cf.isClosedMap.isQuotientMap cf sf).continuous_iff.mpr (by
    rw [show F' ∘ f = g from funext hF]; exact cg)
  -- the points inside the new polygon
  have cases (w : Disc) (hw : ‖(w : ℂ)‖ < 1) : (∃ z : Disc, ‖(z : ℂ)‖ < 1 ∧ w = f (Sum.inl z)) ∨
      (∃ t ∈ Ioo (0 : ℝ) 1, w = f (Sum.inl (circ (m + 1) (m + t)))) ∨
      ∃ z : Disc, ‖(z : ℂ)‖ < 1 ∧ w = f (Sum.inr z) := by
    have no (x : ℝ) : w ≠ circ (m + 2) x := fun e => by rw [e, norm_circ] at hw; exact lt_irrefl _ hw
    obtain ⟨z | z, rfl⟩ := sf w
    · rcases (mem_closedBall_zero_iff.mp z.2).lt_or_eq with hz | hz
      · exact Or.inl ⟨z, hz, rfl⟩
      · right; left
        obtain ⟨x, hx, e⟩ := circ_surj (Nat.succ_pos m) hz
        obtain rfl : circ (m + 1) x = z := Subtype.ext e
        have hx2 : x ≤ m + 1 := by exact_mod_cast hx.2
        have h1 : (m : ℝ) < x := not_le.mp fun k => no x (f1 x ⟨hx.1, k⟩)
        have h2 : x < m + 1 := lt_of_le_of_ne hx2 fun e => by
          have h3 : circ (m + 1) x = circ (m + 1) 0 := by
            rw [e, ← circ_zero (m + 1) (Nat.succ_pos m)]; push_cast; rfl
          exact no 0 (by rw [h3]; exact f1 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
        exact ⟨x - m, ⟨by linarith, by linarith⟩, by rw [add_sub_cancel]⟩
    · rcases (mem_closedBall_zero_iff.mp z.2).lt_or_eq with hz | hz
      · exact Or.inr (Or.inr ⟨z, hz, rfl⟩)
      · right; left
        obtain ⟨x, hx, e⟩ := circ_surj (Nat.succ_pos 2) hz
        obtain rfl : circ 3 x = z := Subtype.ext e
        have hx2 : x ≤ 3 := by have := hx.2; norm_num at this; exact this
        have h1 : (2 : ℝ) < x := not_le.mp fun k => no _ (f2 x ⟨hx.1, by rw [two]; exact k⟩)
        have h2 : x < 3 := lt_of_le_of_ne hx2 fun e => by
          have h3 : circ 3 x = circ 3 0 := by
            rw [e, ← circ_zero 3 (by norm_num)]; norm_num
          exact no (m + 0) (by rw [h3]; exact f2 0 ⟨le_rfl, by norm_num⟩)
        refine ⟨3 - x, ⟨by linarith, by linarith⟩, ?_⟩
        rw [f3 (3 - x) ⟨by linarith, by linarith⟩]
        congr 3
        rw [two]; ring
  -- a side with the same edge as the diagonal is the diagonal
  have only (z : Disc) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (e : F z = lin p q t) : z = circ (m + 1) (m + t) := by
    have ht' : t ∈ I := ⟨ht.1.le, ht.2.le⟩
    rcases (mem_closedBall_zero_iff.mp z.2).lt_or_eq with hz | hz
    · exact h.inj z _ hz (e.trans (b2 t ht').symm)
    · obtain ⟨y, hy, e'⟩ := circ_surj (Nat.succ_pos m) hz
      obtain rfl : circ (m + 1) y = z := Subtype.ext e'
      have hy2 : y ≤ m + 1 := by exact_mod_cast hy.2
      obtain ⟨i, hi, r, hr, rfl⟩ : ∃ i : ℕ, i < m + 1 ∧ ∃ r ∈ I, y = i + r := by
        rcases hy2.eq_or_lt with k | k
        · exact ⟨m, by omega, 1, by simp, k⟩
        · exact ⟨⌊y⌋₊, (Nat.floor_lt hy.1).mpr (by exact_mod_cast k), y - ⌊y⌋₊,
            ⟨by linarith [Nat.floor_le hy.1], by linarith [Nat.lt_floor_add_one y]⟩, by ring⟩
      have sp := supp_lin pq ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · -- then `P` contains the edge
        exfalso
        have mem := List.getElem_mem hi
        rw [b1 i hi r hr] at e
        rw [← e] at sp
        have sub := (lin_mem P[i].1 P[i].2 hr).2.2
        rw [sp] at sub
        have h1 := sub (Finset.mem_insert_self p {q})
        have h2 := sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact pq (h1.trans h2.symm)
        · exact List.count_eq_zero.mp c1 (by rw [h1, h2]; exact mem)
        · exact List.count_eq_zero.mp c2 (by rw [h1, h2]; exact mem)
        · exact pq (h1.trans h2.symm)
      · rw [b2 r hr] at e
        have := congrFun e q
        rw [lin_snd pq, lin_snd pq] at this
        rw [this]
  -- an image point of the old polygon does not have the new triangle as support
  have old (z : Disc) : supp (F z) ≠ {p, q, x} := by
    intro e
    obtain ⟨τ, hτ, hy⟩ := (h.image _).mp ⟨z, rfl⟩
    have sub := hy.2.2
    rw [e] at sub
    have c := (Finset.mem_filter.mp (h.sub hτ)).2
    have c' : ({p, q, x} : Finset V).card = 3 := Finset.card_eq_three.mpr ⟨p, q, x, pq, px, qx, rfl⟩
    exact new (Finset.eq_of_subset_of_card_le sub (by omega) ▸ hτ)
  -- an inner point of the old polygon is not in the new triangle
  have old' (z : Disc) (hz : ‖(z : ℂ)‖ < 1) : ¬ supp (F z) ⊆ {p, q, x} := by
    intro sub
    rcases h.inner z hz with k | ⟨a, b, ab, k, all⟩
    · have c := (Finset.mem_filter.mp (h.sub k)).2
      have c' : ({p, q, x} : Finset V).card = 3 := Finset.card_eq_three.mpr ⟨p, q, x, pq, px, qx, rfl⟩
      exact old z (Finset.eq_of_subset_of_card_le sub (by omega))
    · rw [k] at sub
      have ha := sub (Finset.mem_insert_self a {b})
      have hb := sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      -- then `ab` is an edge of the new triangle, which would be used
      have hc : ∃ c, Tri K a b c ∧ ({a, b, c} : Finset V) = {p, q, x} := by
        have t' := t
        have r1 := Tri.rot t'
        have r2 := Tri.rot r1
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first
          | exact absurd rfl ab
          | exact ⟨_, t', by ext; simp⟩
          | exact ⟨_, t'.swap, by ext; simp; tauto⟩
          | exact ⟨_, r1, by ext; simp; tauto⟩
          | exact ⟨_, r1.swap, by ext; simp; tauto⟩
          | exact ⟨_, r2, by ext; simp; tauto⟩
          | exact ⟨_, r2.swap, by ext; simp; tauto⟩
      obtain ⟨c, hc, e⟩ := hc
      exact new (e ▸ (all c hc).2.2.2)
  have third (z : Disc) : supp (Δ z) ⊆ {p, q, x} := ((rΔ _).mp ⟨z, rfl⟩).2.2
  have T' {a b c : V} (k : Tri T a b c) : Tri (insert {p, q, x} T) a b c :=
    ⟨k.1, k.2.1, k.2.2.1, Finset.mem_insert_of_mem k.2.2.2⟩
  refine ⟨F', { PlanSteps.attach s h.toPlan t new with
    cont := cF
    bord := fun i hi t ht => ?_
    image := fun y => ?_
    inj := fun w w' hw e => ?_
    inner := fun w hw => ?_
    sect := fun r hr => ?_ }⟩
  · rw [l2] at hi
    rw [l2]
    have h0 := ht.1; have h1 := ht.2
    rcases (by omega : i < m ∨ i = m ∨ i = m + 1) with hi | rfl | rfl
    · have : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
      rw [← f1 _ ⟨by positivity, by linarith⟩, hF, List.getElem_append_left hi]
      exact b1 i hi t ht
    · rw [← f2 t ⟨h0, by rw [two]; linarith⟩, hF, List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact (sides t ht).1
    · rw [show ((m + 1 : ℕ) : ℝ) + t = m + (1 + t) by push_cast; ring,
        ← f2 (1 + t) ⟨by linarith, by rw [two]; linarith⟩, hF, List.getElem_append_right (by omega)]
      simp only [m, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
      exact (sides t ht).2.1
  · constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨z | z, rfl⟩ := sf w <;> rw [hF]
      · obtain ⟨r, hr, k⟩ := (h.image _).mp ⟨z, rfl⟩
        exact ⟨r, Finset.mem_insert_of_mem hr, k⟩
      · exact ⟨_, Finset.mem_insert_self _ _, (rΔ _).mp ⟨z, rfl⟩⟩
    · rintro ⟨r, hr, k⟩
      rcases Finset.mem_insert.mp hr with rfl | hr
      · obtain ⟨z, hz⟩ := (rΔ y).mpr k
        exact ⟨f (Sum.inr z), (hF _).trans hz⟩
      · obtain ⟨z, hz⟩ := (h.image y).mpr ⟨r, hr, k⟩
        exact ⟨f (Sum.inl z), (hF _).trans hz⟩
  · obtain ⟨u, rfl⟩ := sf w'
    rw [hF] at e
    rcases cases w hw with ⟨z, hz, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨z, hz, rfl⟩ <;> rw [hF] at e
    · rcases u with z' | z'
      · rw [h.inj z z' hz e]
      · refine (old' z hz ?_).elim
        change F z = Δ z' at e
        rw [e]; exact third z'
    · have ht' : t ∈ I := ⟨ht.1.le, ht.2.le⟩
      change F _ = _ at e
      rw [b2 t ht'] at e
      rcases u with z' | z'
      · rw [only z' ht e.symm]
      · rw [f3 t ht', two, iΔ ((b3 t ht').trans e)]
    · rcases u with z' | z'
      · refine (old z' ?_).elim
        change Δ z = F z' at e
        rw [← e]; exact inn z hz
      · rw [iΔ e]
  · rcases cases w hw with ⟨z, hz, rfl⟩ | ⟨t', ht, rfl⟩ | ⟨z, hz, rfl⟩ <;> rw [hF]
    · rcases h.inner z hz with k | ⟨a, b, ab, k, all⟩
      · exact Or.inl (Finset.mem_insert_of_mem k)
      · exact Or.inr ⟨a, b, ab, k, fun c hc => T' (all c hc)⟩
    · right
      refine ⟨p, q, pq, ?_, fun z hz => ?_⟩
      · change supp (F _) = _
        rw [b2 t' ⟨ht.1.le, ht.2.le⟩, supp_lin pq ht]
      · obtain ⟨-, -, d1, -⟩ := alone s h.toPlan t new
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (d1 ▸ one_pos : 0 < deg T ω p q)
        have hy := (Finset.mem_filter.mp hy).2.1
        have yx : y ≠ x := fun e => new (e ▸ hy.2.2.2)
        obtain ⟨u, v, -, huv⟩ := two_triangles s (t.adj s)
        have k1 := (huv x).mp t
        have k2 := (huv y).mp (tri_sub h.sub hy)
        have k3 := (huv z).mp hz
        have : z = x ∨ z = y := by
          rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl <;> rcases k3 with rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl yx
        rcases this with rfl | rfl
        · exact ⟨hz.1, hz.2.1, hz.2.2.1, Finset.mem_insert_self _ _⟩
        · exact T' hy
    · exact Or.inl (Finset.mem_insert.mpr (Or.inl (inn z hz)))
  · rcases Finset.mem_insert.mp hr with rfl | hr
    · obtain ⟨E, cE, hE⟩ := exists_section cΔ iΔ rΔ
      exact ⟨fun y => f (Sum.inr (E y)), cf.comp (continuous_inr.comp cE), fun y => (hF _).trans (hE y)⟩
    · obtain ⟨E, cE, hE⟩ := h.sect r hr
      exact ⟨fun y => f (Sum.inl (E y)), cf.comp (continuous_inl.comp cE), fun y => (hF _).trans (hE y)⟩

end
end Arche.Lessons.SurfaceWords.Stages
