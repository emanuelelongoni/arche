import Arche.Lessons.Astra.ClaimsRotations1.Restrict

namespace Arche.Lessons.Astra.ClaimsRotations1.Pins

open Plane Set
open scoped Real ComplexConjugate
noncomputable section

def root (n : ℕ) := Complex.exp (2 * π * Complex.I / n)

lemma primitive {n : ℕ} (h : 2 ≤ n) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n (by omega)

lemma root_ne {n : ℕ} (h : 2 ≤ n) : root n ≠ 1 := by
  intro e
  have a := (primitive h).eq_orderOf
  rw [e, orderOf_one] at a
  omega

def turn (p : ℂ) (n : ℕ) : Motion :=
  ⟨root n,(1-root n)*p,by
    by_cases h : n = 0
    · simp [root,h]
    · exact (Complex.isPrimitiveRoot_exp n h).norm'_eq_one h⟩

def pins (p q : ℂ) (m n : ℕ) : Subgroup Motion :=
  Subgroup.closure {turn p m, turn q n}

/-- The two products have the same angle but distinct translation parts. -/
private lemma hidden {p q : ℂ} (hp : p ≠ q) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ v ∈ shifts (pins p q m n), v ≠ 0 := by
  let G := pins p q m n
  let g := turn p m
  let h := turn q n
  have hg : g ∈ G := Subgroup.subset_closure (by simp [g])
  have hh : h ∈ G := Subgroup.subset_closure (by simp [h])
  let v := (1-root m)*(1-root n)*(p-q)
  have he : shift v * (h*g) = g*h := by
    ext1 <;> simp [g,h,turn,v] <;> ring
  refine ⟨v,?_,mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (root_ne hm).symm)
    (sub_ne_zero.mpr (root_ne hn).symm)) (sub_ne_zero.mpr hp)⟩
  change shift v ∈ G
  rw [← mul_inv_cancel_right (shift v) (h*g), he]
  exact G.mul_mem (G.mul_mem hg hh) (G.inv_mem (G.mul_mem hh hg))

private lemma sameGrid (x y : ℂ) (pm : x^4 = 1 ∨ x^6 = 1) (pn : y^4 = 1 ∨ y^6 = 1)
    (both : (x*y)^4 = 1 ∨ (x*y)^6 = 1) :
    (x^4 = 1 ∧ y^4 = 1) ∨ (x^6 = 1 ∧ y^6 = 1) := by
  rw [mul_pow,mul_pow] at both
  rcases pm with pm | pm
  · rcases pn with pn | pn
    · exact Or.inl ⟨pm,pn⟩
    · rcases both with a|a
      · rw [pm,one_mul] at a
        exact Or.inl ⟨pm,a⟩
      · rw [pn,mul_one] at a
        exact Or.inr ⟨a,pn⟩
  · rcases pn with pn | pn
    · rcases both with a|a
      · rw [pn,mul_one] at a
        exact Or.inl ⟨a,pn⟩
      · rw [pm,one_mul] at a
        exact Or.inr ⟨pm,a⟩
    · exact Or.inr ⟨pm,pn⟩

private lemma compatible {p q : ℂ} (hp : p ≠ q) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : Tidy (pins p q m n)) : (m ∣ 4 ∧ n ∣ 4) ∨ (m ∣ 6 ∧ n ∣ 6) := by
  have t := hidden hp hm hn
  have a : turn p m ∈ pins p q m n := Subgroup.subset_closure (by simp)
  have b : turn q n ∈ pins p q m n := Subgroup.subset_closure (by simp)
  have pm := Restrict.powers h t a
  have pn := Restrict.powers h t b
  have both := Restrict.powers h t ((pins p q m n).mul_mem a b)
  rw [rot_mul] at both
  have he := sameGrid _ _ pm pn both
  simp only [turn, (primitive hm).pow_eq_one_iff_dvd, (primitive hn).pow_eq_one_iff_dvd] at he
  exact he

private structure Grid where
  q : ℂ
  k : ℤ
  quadratic : q^2 = k*q-1
  im : q.im ≠ 0

private def lattice (L : Grid) : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b*L.q}
  one_mem' := ⟨1,0,by simp⟩
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c-b*d,a*d+b*c+b*d*L.k,?_⟩
    push_cast
    linear_combination (b:ℂ)*d*L.quadratic

private lemma finite_grid (L : Grid) (C : Set ℂ) (hc : IsCompact C) :
    (C ∩ (lattice L : Set ℂ)).Finite := by
  let y (z : ℂ) := z.im / L.q.im
  let x (z : ℂ) := z.re - y z * L.q.re
  have cy : Continuous y := by unfold y; fun_prop
  have cx : Continuous x := by unfold x; fun_prop
  let A := ((↑) : ℤ → ℝ) ⁻¹' (x '' C)
  let B := ((↑) : ℤ → ℝ) ⁻¹' (y '' C)
  have fa : A.Finite := (Int.isClosedEmbedding_coe_real.isCompact_preimage
    (hc.image cx)).finite_of_discrete
  have fb : B.Finite := (Int.isClosedEmbedding_coe_real.isCompact_preimage
    (hc.image cy)).finite_of_discrete
  refine ((fa.prod fb).image (fun t => (t.1:ℂ) + t.2*L.q)).subset ?_
  rintro _ ⟨hz,a,b,rfl⟩
  have ey : y ((a:ℂ) + b*L.q) = b := by simp [y, Complex.mul_im, L.im]
  refine ⟨(a,b),⟨⟨_,hz,?_⟩,⟨_,hz,ey⟩⟩,rfl⟩
  simp [x,ey,Complex.mul_re]

private def motions (L : Grid) (p d : ℂ) : Subgroup Motion where
  carrier := {g | g.rot ∈ lattice L ∧ g.rot⁻¹ ∈ lattice L ∧ (g • p - p)/d ∈ lattice L}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨gr,gi,gt⟩ ⟨hr,hi,ht⟩
    refine ⟨(lattice L).mul_mem gr hr,?_,?_⟩
    · rw [rot_mul,mul_inv]
      exact (lattice L).mul_mem gi hi
    · have eq : ((g*h) • p - p)/d = g.rot*((h • p - p)/d) + (g • p - p)/d := by
        simp only [act,rot_mul,trans_mul,div_eq_mul_inv]
        ring
      rw [eq]
      exact (lattice L).add_mem ((lattice L).mul_mem gr ht) gt
  inv_mem' := by
    rintro g ⟨gr,gi,gt⟩
    refine ⟨gi,by rwa [rot_inv,inv_inv],?_⟩
    have eq : (g⁻¹ • p - p)/d = -g.rot⁻¹*((g • p - p)/d) := by
      rw [← mul_div_assoc]
      congr 1
      simp only [act,rot_inv,trans_inv]
      field_simp [g.nz]
      ring
    rw [eq]
    exact (lattice L).mul_mem ((lattice L).neg_mem gi) gt

private lemma tidy_grid (L : Grid) (p d : ℂ) (hd : d ≠ 0) : Tidy (motions L p d) := by
  intro x r
  let C := (fun z : ℂ => z/d) '' Metric.closedBall 0 (r + 2 * ‖p-x‖)
  have hc : IsCompact C := (isCompact_closedBall _ _).image (by fun_prop)
  refine Set.Finite.of_injOn (f := fun g : Motion => (g.rot,(g • p - p)/d)) ?_ ?_
    ((finite_grid L _ (isCompact_closedBall 0 1)).prod (finite_grid L C hc))
  · rintro g ⟨⟨gr,_,gt⟩,h⟩
    refine ⟨⟨by simp [Metric.mem_closedBall,g.unit],gr⟩,⟨_,?_,rfl⟩,gt⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    calc
      _ = ‖(g • p - g • x) + (g • x - x) + (x-p)‖ := by congr 1; abel
      _ ≤ ‖g • p - g • x‖ + ‖g • x - x‖ + ‖x-p‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := by
        have eq : g • p - g • x = g.rot*(p-x) := by rw [act,act]; ring
        rw [eq,norm_mul,g.unit,norm_sub_rev x p]
        linarith
  · intro g _ h _ eq
    obtain ⟨e,a⟩ := Prod.mk.inj eq
    have b := (div_left_inj₀ hd).mp a
    rw [act,act,e] at b
    exact Motion.ext e (add_left_cancel (sub_left_inj.mp b))

private lemma nonreal {n : ℕ} (h : 2 < n) : (root n).im ≠ 0 := by
  intro hi
  have prim := primitive h.le
  have eq : (root n)⁻¹ = root n := by
    rw [Complex.inv_eq_conj (prim.norm'_eq_one (by omega))]
    apply Complex.ext <;> simp [hi]
  have sq : root n ^ 2 = 1 := by
    have h0 := mul_inv_cancel₀ (show root n ≠ 0 from Complex.exp_ne_zero _)
    rwa [eq,← pow_two] at h0
  exact h.not_ge (Nat.le_of_dvd (by decide : 0 < 2) ((prim.pow_eq_one_iff_dvd 2).mp sq))

private lemma make (d : ℕ) (hd : d = 4 ∨ d = 6) : ∃ L : Grid, L.q = root d := by
  rcases hd with rfl | rfl
  · have prim := primitive (by decide : 2 ≤ 4)
    have h : (root 4 ^ 2)^2 = 1 := by rw [← pow_mul]; exact prim.pow_eq_one
    have e := (sq_eq_one_iff.mp h).resolve_left (by rw [prim.pow_eq_one_iff_dvd]; decide)
    exact ⟨⟨root 4,0,by simp [e],nonreal (by decide)⟩,rfl⟩
  · have prim := primitive (by decide : 2 ≤ 6)
    have h : (root 6 ^ 3)^2 = 1 := by rw [← pow_mul]; exact prim.pow_eq_one
    have e := (sq_eq_one_iff.mp h).resolve_left (by rw [prim.pow_eq_one_iff_dvd]; decide)
    refine ⟨⟨root 6,1,?_,nonreal (by decide)⟩,rfl⟩
    have ne : root 6 + 1 ≠ 0 := by
      intro hx
      have h2 : root 6 ^ 2 = 1 := by rw [eq_neg_of_add_eq_zero_left hx]; norm_num
      rw [prim.pow_eq_one_iff_dvd] at h2
      contradiction
    apply mul_left_cancel₀ ne
    rw [Int.cast_one,one_mul]
    linear_combination e

private lemma good {p q : ℂ} (hp : p ≠ q) {m n d : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hd : d = 4 ∨ d = 6) (am : m ∣ d) (an : n ∣ d) : Tidy (pins p q m n) := by
  obtain ⟨L,hl⟩ := make d hd
  have ne : q-p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hroot : root d ∈ lattice L := ⟨0,1,by simp [hl]⟩
  let : NeZero d := ⟨by omega⟩
  have mem (z : ℂ) (hz : z^d = 1) : z ∈ lattice L := by
    obtain ⟨i,_,rfl⟩ := (primitive (by omega : 2 ≤ d)).eq_pow_of_pow_eq_one hz
    exact (lattice L).pow_mem hroot i
  have sub : pins p q m n ≤ motions L p (q-p) := by
    rw [pins,Subgroup.closure_le]
    rintro g (rfl | rfl)
    · have h := ((primitive hm).pow_eq_one_iff_dvd d).mpr am
      refine ⟨mem _ h, mem _ (by simp only [turn,inv_pow,h,inv_one]), ?_⟩
      rw [show turn p m • p - p = 0 by simp [act,turn]; ring]
      simp
    · have h := ((primitive hn).pow_eq_one_iff_dvd d).mpr an
      refine ⟨mem _ h, mem _ (by simp only [turn,inv_pow,h,inv_one]), ?_⟩
      rw [show turn q n • p - p = (1-root n)*(q-p) by simp [act,turn]; ring,
        mul_div_cancel_right₀ _ ne]
      exact (lattice L).sub_mem (lattice L).one_mem (mem _ h)
  exact fun x r => (tidy_grid L p (q-p) ne x r).subset fun _ e => ⟨sub e.1,e.2⟩

theorem certificate (p q : ℂ) (hp : p ≠ q) (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Tidy (pins p q m n) ↔
      ((m = 2 ∨ m = 4) ∧ (n = 2 ∨ n = 4)) ∨
      ((m = 2 ∨ m = 3 ∨ m = 6) ∧ (n = 2 ∨ n = 3 ∨ n = 6)) := by
  have four (j : ℕ) (hj : 2 ≤ j) : j ∣ 4 ↔ j = 2 ∨ j = 4 := by
    constructor
    · intro h
      have := Nat.le_of_dvd (by decide : 0 < 4) h
      interval_cases j <;> first | decide | exact absurd h (by decide)
    · rintro (rfl|rfl) <;> decide
  have six (j : ℕ) (hj : 2 ≤ j) : j ∣ 6 ↔ j = 2 ∨ j = 3 ∨ j = 6 := by
    constructor
    · intro h
      have := Nat.le_of_dvd (by decide : 0 < 6) h
      interval_cases j <;> first | decide | exact absurd h (by decide)
    · rintro (rfl|rfl|rfl) <;> decide
  rw [← four m hm,← four n hn,← six m hm,← six n hn]
  refine ⟨compatible hp hm hn,?_⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact good hp hm hn (Or.inl rfl) a b
  · exact good hp hm hn (Or.inr rfl) a b

end
end Arche.Lessons.Astra.ClaimsRotations1.Pins
