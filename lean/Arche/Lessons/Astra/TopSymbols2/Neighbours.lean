import Arche.Lessons.Symbolic.Hedlund
namespace Arche.Lessons.Astra.TopSymbols2.Neighbours
open Arche.Lessons.Symbolic.Subshift Arche.Lessons.Symbolic.Hedlund
abbrev X := ↥(Set.univ : Set (Arche.Lessons.Symbolic.Subshift.Seq (Fin 2)))
def code (x : X) : X := ⟨fun i => x.val i + x.val (i+1), trivial⟩

def chain (u : ℕ → Fin 2) (b : Fin 2) : ℕ → Fin 2
  | 0 => b
  | n+1 => chain u b n + u n

def source (y : X) (b : Fin 2) : X :=
  ⟨fun i => if 0 ≤ i then chain (fun n => y.val n) b i.toNat
    else chain (fun n => y.val (-(n:ℤ)-1)) b (-i).toNat, trivial⟩

lemma pos (y : X) (b : Fin 2) (n : ℕ) :
    (source y b).val n = chain (fun k => y.val k) b n := by simp [source]

lemma neg (y : X) (b : Fin 2) (n : ℕ) :
    (source y b).val (-(n:ℤ)) = chain (fun k => y.val (-(k:ℤ)-1)) b n := by
  cases n
  · simp [source, chain]
  · simp [source]; intro; omega

lemma cancel (a b : Fin 2) : a + (a + b) = b := by decide +revert

lemma right (y : X) (b : Fin 2) : code (source y b) = y := by
  apply Subtype.ext
  funext i
  change (source y b).val i + (source y b).val (i+1) = y.val i
  rcases le_or_gt 0 i with h|h
  · lift i to ℕ using h
    rw [← Nat.cast_succ, pos, pos, chain, cancel]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = -((n+1 : ℕ):ℤ) := ⟨(-i-1).toNat, by omega⟩
    rw [hn, show -((n+1 : ℕ):ℤ)+1 = - (n:ℤ) by omega, neg, neg, chain, add_comm, cancel]
    rw [Nat.cast_succ, neg_add, sub_eq_add_neg]

lemma det {x z : X} {N : ℕ} (h : x.val 0 = z.val 0)
    (e : Agree N (code x).val (code z).val) : Agree N x.val z.val := by
  intro i
  induction i using Int.induction_on with
  | zero => exact fun _ _ => h
  | succ n ih =>
    intro lo hi
    have d := e n (by omega) (by omega)
    change x.val n + x.val (n+1) = z.val n + z.val (n+1) at d
    rw [ih (by omega) (by omega)] at d
    exact add_left_cancel d
  | pred n ih =>
    intro lo hi
    have d := e (-↑n-1) (by omega) (by omega)
    change x.val _ + x.val (-↑n-1+1) = z.val _ + z.val (-↑n-1+1) at d
    rw [sub_add_cancel, ih (by omega) (by omega)] at d
    exact add_right_cancel d

lemma at_zero (y : X) (b : Fin 2) : (source y b).val 0 = b := by simp [source, chain]

theorem neighbours :
    (∀ x i, (code x).val i = x.val i + x.val (i+1)) ∧
    IsBlockCode code ∧
    (∀ y : X, Nonempty ({x : X // code x = y} ≃ Fin 2)) ∧
    (¬ ∃ ψ : X → X, IsBlockCode ψ ∧ Function.RightInverse ψ code) ∧
    ∃ ψ : X → X, Function.RightInverse ψ code ∧ (∀ y, (ψ y).val 0 = 0) ∧
      Continuous ψ ∧ ¬ Commutes ψ := by
  have bad (ψ : X → X) (hr : Function.RightInverse ψ code) : ¬ Commutes ψ := by
    intro hs
    let y : X := ⟨fun _ => 1, trivial⟩
    have e : (ψ y).val 0 = (ψ y).val 1 := congrFun (hs y trivial) 0
    have a : (ψ y).val 0 + (ψ y).val 1 = 1 :=
      congrArg (fun w : X => w.val 0) (hr y)
    rw [e] at a
    have z : ∀ b : Fin 2, b+b ≠ 1 := by decide
    exact z _ a
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, fun y => source y 0, fun y => right y 0,
    fun y => at_zero y 0, ?_, bad _ (fun y => right y 0)⟩
  · refine ⟨1, fun w => w.val[1]?.getD 0 + w.val[2]?.getD 0, ?_⟩
    intro x i
    change x.val i + x.val (i+1) = _
    simp [word, List.ofFn_succ]
  · intro y
    refine ⟨⟨fun x => x.val.val 0, fun b => ⟨source y b, right y b⟩, ?_, at_zero y⟩⟩
    intro x
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact det (N := i.natAbs) (at_zero y (x.val.val 0) : (source y _).val 0 = x.val.val 0)
      (by rw [right, x.property]; exact fun _ _ _ => rfl) i (by omega) (by omega)
  · rintro ⟨ψ, hc, hr⟩
    exact bad _ hr (blockCode_continuous hc).2
  · refine continuous_iff.mpr fun x n => ⟨n, fun y h => ?_⟩
    apply det
    · simp [at_zero]
    · simpa only [right] using h

end Arche.Lessons.Astra.TopSymbols2.Neighbours
