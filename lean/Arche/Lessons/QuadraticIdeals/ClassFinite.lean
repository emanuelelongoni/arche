import Mathlib
noncomputable section
namespace Arche.Lessons.QuadraticIdeals.ClassFinite
open Ideal
variable {R C : Type} [CommRing R] [CharZero R] [CommGroup C]
abbrev N (I : Ideal R) := Nat.card (R ⧸ I)
def bound (D : ℤ) := 1 + |D| + (D^2-D)/4

structure Data (R C : Type) [CommRing R] [CommGroup C] (D : ℤ) where
  w : R
  basis : Function.Injective (fun z : ℤ × ℤ => (z.1 : R) + z.2*w)
  fin : ∀ I : Ideal R, I ≠ ⊥ → Finite (R ⧸ I)
  norm : ∀ x y : ℤ, (x:R)+y*w ≠ 0 →
    (N (span {(x:R)+y*w}) : ℤ) = |x^2 + D*x*y + ((D^2-D)/4)*y^2|
  div : ∀ I : Ideal R, I ≠ ⊥ → ∀ a ∈ I, a ≠ 0 → ∃ K, span {a} = I*K
  mul : ∀ I K : Ideal R, I ≠ ⊥ → K ≠ ⊥ → N (I*K) = N I*N K
  cl : Ideal R → C
  rep : ∀ c, ∃ I, I ≠ ⊥ ∧ cl I = c
  principal : ∀ I K : Ideal R, ∀ a : R, a ≠ 0 → span {a} = I*K → cl I * cl K = 1

variable {D : ℤ} (F : Data R C D)
include F

omit [CharZero R] in
lemma small (I : Ideal R) (h : I ≠ ⊥) :
    ∃ a ∈ I, a ≠ 0 ∧ (N (span {a}) : ℤ) ≤ bound D * N I := by
  let := F.fin I h
  let := Fintype.ofFinite (R ⧸ I)
  let m := (N I).sqrt
  let A := Fin (m+1) × Fin (m+1)
  let f (z : A) := (z.1.val : R) + z.2.val*F.w
  obtain ⟨u,v,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun z => Ideal.Quotient.mk I (f z)) (by
      simp only [A,Fintype.card_prod,Fintype.card_fin,← Nat.card_eq_fintype_card (α := R ⧸ I)]
      exact Nat.lt_succ_sqrt (N I))
  let x : ℤ := u.1.val - (v.1.val : ℤ)
  let y : ℤ := u.2.val - (v.2.val : ℤ)
  have E : f u - f v = (x:R)+y*F.w := by unfold f x y; push_cast; ring
  have nz : (x:R)+y*F.w ≠ 0 := by
    intro eq
    have q := @F.basis (x,y) (0,0) (by simpa using eq)
    simp [x,y] at q
    exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  refine ⟨_,E ▸ (Ideal.Quotient.eq.mp e : f u - f v ∈ I),nz,?_⟩
  rw [F.norm x y nz]
  have hx : |x| ≤ (m : ℤ) := by unfold x; rw [abs_le]; omega
  have hy : |y| ≤ (m : ℤ) := by unfold y; rw [abs_le]; omega
  have hm : (m : ℤ)*m ≤ N I := by exact_mod_cast Nat.sqrt_le (N I)
  have aux (a b : ℤ) (ha : |a| ≤ m) (hb : |b| ≤ m) : |a*b| ≤ N I := by
    rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans hm
  have pos : 0 ≤ (D^2-D)/4 := by
    have : 0 ≤ D^2-D := by by_cases hD : D ≤ 0 <;> nlinarith [show D ≤ 0 ∨ D ≥ 1 by omega]
    omega
  unfold bound
  rw [mul_assoc D, sq x, sq y]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul D,abs_mul ((D^2-D)/4),abs_of_nonneg pos,add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add (aux x x hx hx)
    (mul_le_mul_of_nonneg_left (aux x y hx hy) (abs_nonneg D)))
    (mul_le_mul_of_nonneg_left (aux y y hy hy) pos)

omit [CharZero R] in
lemma representatives (c : C) :
    ∃ K, K ≠ (⊥ : Ideal R) ∧ F.cl K = c ∧ (N K : ℤ) ≤ bound D := by
  obtain ⟨I,i,ci⟩ := F.rep c⁻¹
  obtain ⟨a,m,n,b⟩ := small F I i
  obtain ⟨K,e⟩ := F.div I i a m n
  have k : K ≠ ⊥ := by intro z; simp [z,n] at e
  have cl := F.principal I K a n e
  rw [ci,inv_mul_eq_one] at cl
  refine ⟨K,k,cl.symm,?_⟩
  let := F.fin I i
  have pos : 0 < N I := Nat.card_pos
  rw [e,F.mul I K i k,Nat.cast_mul,mul_comm (bound D)] at b
  exact le_of_mul_le_mul_left b (by positivity)

lemma fixed (n : ℕ) (hn : 0 < n) :
    Set.Finite {I : Ideal R | I ≠ ⊥ ∧ N I = n} := by
  let J : Ideal R := span {(n:R)}
  let := F.fin J (by simp [J,hn.ne'])
  let f := Ideal.Quotient.mk J
  have back (I : Ideal R) (h : I ≠ ⊥ ∧ N I = n) :
      comap f (map f I) = I := by
    rw [comap_map_of_surjective f Ideal.Quotient.mk_surjective]
    have ker : comap f ⊥ = J := Ideal.mk_ker
    rw [ker,sup_eq_left, span_singleton_le_iff_mem]
    let := F.fin I h.1
    let := Fintype.ofFinite (R ⧸ I)
    rw [← h.2,← Ideal.Quotient.eq_zero_iff_mem,map_natCast]
    unfold N
    rw [Nat.card_eq_fintype_card,← nsmul_one,card_nsmul_eq_zero]
  apply Finite.of_injective (fun I : {I : Ideal R // I ≠ ⊥ ∧ N I = n} =>
    (map f I.val : Set (R ⧸ J)))
  intro I K e
  have eq : map f I.val = map f K.val := SetLike.coe_injective e
  exact Subtype.ext ((back _ I.property).symm.trans ((congrArg (comap f) eq).trans (back _ K.property)))

/-- nt.ideals.class-finite.proof-by-pigeonholes. Absolute element norms are principal indices. -/
theorem classFinite :
    (∀ I : Ideal R, I ≠ ⊥ → ∃ a ∈ I, a ≠ 0 ∧ (N (span {a}) : ℤ) ≤ bound D * N I) ∧
    (∀ c, ∃ K, K ≠ ⊥ ∧ F.cl K = c ∧ (N K : ℤ) ≤ bound D) ∧ Finite C := by
  refine ⟨small F, representatives F, ?_⟩
  have fin := (Set.finite_Icc 1 (bound D).toNat).biUnion (fun n hn => fixed F n hn.1)
  have all : Set.univ ⊆ F.cl '' (⋃ n ∈ Set.Icc 1 (bound D).toNat,
      {I : Ideal R | I ≠ ⊥ ∧ N I = n}) := by
    intro c _
    obtain ⟨K,k,e,b⟩ := representatives F c
    let := F.fin K k
    have p : 0 < N K := Nat.card_pos
    exact ⟨K,Set.mem_iUnion₂.mpr ⟨N K,⟨p,by omega⟩,k,rfl⟩,e⟩
  exact Set.finite_univ_iff.mp ((fin.image F.cl).subset all)
end Arche.Lessons.QuadraticIdeals.ClassFinite
