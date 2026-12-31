import Arche.Lessons.ExactSequences.CyclicHom
import Arche.Lessons.Next.N9Scalars.Watts

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Values
noncomputable section

open Arche.Lessons.Next.N9Scalars.Watts
open Arche.Lessons.ExactSequences TensorProduct DirectSum
open scoped Pointwise

variable (n : ℕ) (M : Type*) [AddCommGroup M]

def times : M →ₗ[ℤ] M := n • (LinearMap.id : M →ₗ[ℤ] M)

private def reduce : (ZMod n ⊗[ℤ] M) ≃ₗ[ℤ] M ⧸ (times n M).range := by
  let e : (ℤ ⧸ Ideal.span {(n:ℤ)}) ≃ₗ[ℤ] ZMod n :=
    (Int.quotientSpanNatEquivZMod n).toAddEquiv.toIntLinearEquiv
  refine (TensorProduct.congr e.symm (LinearEquiv.refl ℤ M)).trans
    ((TensorProduct.quotTensorEquivQuotSMul M (Ideal.span {(n:ℤ)})).trans
      (Submodule.quotEquivOfEq _ _ ?_))
  rw [Submodule.ideal_span_singleton_smul]
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists]
  simp [times]

private theorem cyclic (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    Nat.card (ZMod n ⊗[ℤ] ZMod k) = n.gcd k := by
  obtain ⟨e⟩ := (CyclicHom.compute n k hn hk).1
  let : NeZero (n.gcd k) := ⟨(Nat.gcd_pos_of_pos_left k hn).ne'⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

private theorem count [Finite M] :
    Nat.card {x : M // n • x = 0} = Nat.card (M ⧸ (times n M).range) := by
  let f := times n M
  change Nat.card f.ker = Nat.card (M ⧸ f.range)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card f.range from Nat.card_pos)
  symm
  rw [mul_comm, ← Submodule.card_eq_card_quotient_mul_card,
    ← Nat.card_congr f.quotKerEquivRange.toEquiv,← Submodule.card_eq_card_quotient_mul_card]

theorem finiteCount (hn : 1 ≤ n) [Finite M] :
    Nat.card {x : M // n • x = 0} = Nat.card (M ⧸ (times n M).range) ∧
    ∀ k : ℕ, 1 ≤ k →
      Nat.card {x : ZMod k // n • x = 0} = n.gcd k ∧
      Nat.card (ZMod k ⧸ (times n (ZMod k)).range) = n.gcd k := by
  refine ⟨count n M, ?_⟩
  intro k hk
  let : NeZero k := ⟨by omega⟩
  rw [count, ← Nat.card_congr (reduce n (ZMod k)).toEquiv, cyclic n hn k hk]
  exact ⟨rfl,rfl⟩

universe w
variable (F : Construction.{0,w} ℤ)

private lemma mapped (A : Type) [AddCommGroup A] (x : F.obj A) :
    F.map (times n A) x = n • x := by
  induction n with
  | zero =>
    have e := F.map_add (0 : A →ₗ[ℤ] A) 0
    rw [add_zero] at e
    have z : F.map (0 : A →ₗ[ℤ] A) = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
    simp [times,z]
  | succ n ih =>
    unfold times at *
    rw [succ_nsmul, F.map_add, F.map_id, AddMonoidHom.add_apply, ih, succ_nsmul]
    rfl

theorem clock (hc : F.KeepsCokernels) (_hn : 1 ≤ n) :
    Nonempty (F.obj (ZMod n) ≃ₗ[ℤ] F.obj ℤ ⧸ (times n (F.obj ℤ)).range) := by
  let π := (Int.castAddHom (ZMod n)).toIntLinearMap
  have hex : Function.Exact (times n ℤ) π := by
    intro x
    change (x : ZMod n) = 0 ↔ ∃ k : ℤ, n • k = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [nsmul_eq_mul, dvd_def, eq_comm]
  obtain ⟨h,s⟩ := hc _ _ _ _ _ hex ZMod.intCast_surjective
  let q := (F.map π).toIntLinearMap
  have e : q.ker = (times n (F.obj ℤ)).range := by
    ext x
    change F.map π x = 0 ↔ ∃ y, n • y = x
    rw [h x]
    exact exists_congr fun y => by rw [mapped]
  exact ⟨(q.quotKerEquivOfSurjective s).symm.trans (Submodule.quotEquivOfEq _ _ e)⟩

theorem forced (hc : F.KeepsCokernels) (hs : F.KeepsSums) (e : F.obj ℤ ≃+ ZMod 6) :
    Nat.card (F.obj (ZMod 4)) = 2 ∧ Subsingleton (F.obj (ZMod 35)) ∧ Subsingleton (F.obj ℚ) := by
  have size (k : ℕ) (hk : 1 ≤ k) : Nat.card (F.obj (ZMod k)) = k.gcd 6 := by
    obtain ⟨a⟩ := clock k F hc hk
    let b := TensorProduct.congr (LinearEquiv.refl ℤ (ZMod k)) e.toIntLinearEquiv
    rw [Nat.card_congr a.toEquiv, ← Nat.card_congr (reduce k (F.obj ℤ)).toEquiv,
      Nat.card_congr b.toEquiv, cyclic k hk 6 (by decide)]
  refine ⟨size 4 (by decide), (Nat.card_eq_one_iff_unique.mp (size 35 (by decide))).1, ?_⟩
  have onto {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →ₗ[ℤ] B)
      (hf : Function.Surjective f) : Function.Surjective (F.map f) := by
    exact (hc _ _ _ f.ker.subtype f (by
      intro x
      exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩) hf).2
  obtain ⟨g,hg⟩ := cover (R := ℤ) ℚ
  have killed (x : F.obj ℚ) : 6 • x = 0 := by
    obtain ⟨y,rfl⟩ := onto g hg x
    obtain ⟨z,rfl⟩ := (hs ℚ (fun _ => ℤ)).2 y
    have hz : 6 • z = 0 := by
      ext i
      change (6 • z) i = 0
      rw [DFinsupp.smul_apply]
      apply e.injective
      rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [← map_nsmul, ← map_nsmul, hz, map_zero, map_zero]
  have zero (x : F.obj ℚ) : x = 0 := by
    have sur : Function.Surjective (times 6 ℚ) := fun y => ⟨y / 6, by simp [times, nsmul_eq_mul]; ring⟩
    obtain ⟨y,rfl⟩ := onto _ sur x
    rw [mapped, killed]
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

end
end Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Values
