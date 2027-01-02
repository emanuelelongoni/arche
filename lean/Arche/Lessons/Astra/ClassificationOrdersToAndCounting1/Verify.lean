import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Search
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Witnesses
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Auto
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Listings
import Mathlib
namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Verify
open Witnesses AutoData
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
lemma data (n i p : ℕ) (h : n = 8 ∧ p = 2 ∨ n = 8 ∧ p = 3 ∨ n = 12 ∧ p = 2)
    (hi : i < 5) : ∃ ws, exhaust n i p ws = true ∧ ws.all (valid n i p) = true := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> interval_cases i
  · exact ⟨_,row8_2_0_ok⟩
  · exact ⟨_,row8_2_1_ok⟩
  · exact ⟨_,row8_2_2_ok⟩
  · exact ⟨_,row8_2_3_ok⟩
  · exact ⟨_,row8_2_4_ok⟩
  · exact ⟨_,row8_3_0_ok⟩
  · exact ⟨_,row8_3_1_ok⟩
  · exact ⟨_,row8_3_2_ok⟩
  · exact ⟨_,row8_3_3_ok⟩
  · exact ⟨_,row8_3_4_ok⟩
  · exact ⟨_,row12_2_0_ok⟩
  · exact ⟨_,row12_2_1_ok⟩
  · exact ⟨_,row12_2_2_ok⟩
  · exact ⟨_,row12_2_3_ok⟩
  · exact ⟨_,row12_2_4_ok⟩

theorem lookup {n i p r z : ℕ} (h : n = 8 ∧ p = 2 ∨ n = 8 ∧ p = 3 ∨ n = 12 ∧ p = 2)
    (hi : i < 5) (hr : r ∈ autos n i) (hz : z < n) (ha : admissible n i p r z = true) :
    ∃ j : ℕ, j < (if n*p = 16 then 14 else 15) ∧ ∃ u : Fin (n*p) ≃ Fin (n*p),
      ∀ a b c : Fin (n*p), c.val = extOp n i p r z a.val b.val →
        (u c).val = Tables.op (n*p) (target (n*p) j) (u a).val (u b).val := by
  obtain ⟨ws,hex,hv⟩ := data n i p h hi
  have all := (test _ _).mp (List.all_eq_true.mp hex r hr) z hz
  simp only [ha,Bool.not_true,Bool.false_or,List.any_eq_true] at all
  obtain ⟨⟨r',z',j,u,v⟩,mem,eq⟩ := all
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  have val := List.all_eq_true.mp hv _ mem
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,test,beq_iff_eq] at val
  let f : Fin (n*p) → Fin (n*p) := fun x => ⟨atIdx u x.val,(val.2 x.val x.isLt).1.1⟩
  have inj : Function.Injective f := by
    intro x y he
    apply Fin.ext
    have inv (w : Fin (n*p)) : atIdx v (f w).val = w.val := (val.2 w.val w.isLt).1.2
    exact (inv x).symm.trans ((congrArg (fun w : Fin (n*p) => atIdx v w.val) he).trans (inv y))
  refine ⟨j,val.1,Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),?_⟩
  intro a b c hc
  change atIdx u c.val = _
  rw [hc]
  exact (val.2 a.val a.isLt).2 b.val b.isLt


set_option linter.unusedSectionVars false
variable {M : Type} [Group M] [Finite M] {n i p : ℕ} (e : M ≃ Fin n)

def index (p : ℕ) (a : M × Fin p) : Fin (n*p) :=
  ⟨(e a.1).val + n * a.2.val, by
    have h := Nat.mul_le_mul_left n a.2.isLt
    rw [Nat.mul_succ] at h
    omega⟩

lemma low (a : M × Fin p) : (index e p a).val % n = (e a.1).val := by
  simp [index,Nat.mod_eq_of_lt (e a.1).isLt]

lemma high (a : M × Fin p) : (index e p a).val / n = a.2.val := by
  have h := Nat.zero_lt_of_lt (e a.1).isLt
  simp [index,Nat.add_mul_div_left _ _ h,Nat.div_eq_of_lt (e a.1).isLt]

lemma bij (p : ℕ) : Function.Bijective (index e p) := by
  have inj : Function.Injective (index e p) := by
    intro x y eq
    refine Prod.ext (e.injective (Fin.ext ?_)) (Fin.ext ?_)
    · rw [← low e x,← low e y,eq]
    · rw [← high e x,← high e y,eq]
  have eq : Nat.card (M × Fin p) = n*p := by rw [Nat.card_prod,Nat.card_congr e,Nat.card_fin,Nat.card_fin]
  exact ⟨inj,inj.surjective_of_finite (Finite.equivFinOfCardEq eq)⟩


lemma matchRule (h : n = 8 ∧ p = 2 ∨ n = 8 ∧ p = 3 ∨ n = 12 ∧ p = 2)
    (hi : i < 5) (he : ∀ a b, (e (a*b)).val = Tables.op n (Tables.table n i) (e a).val (e b).val)
    (φ : MulAut M) (z : M) (fix : φ z = z) (pow : φ ^ p = MulAut.conj z) :
    ∃ j : ℕ, j < (if n*p = 16 then 14 else 15) ∧ ∃ u : M × Fin p ≃ Fin (n*p),
      ∀ a b, (u (Search.rule φ z a b)).val =
        Tables.op (n*p) (target (n*p) j) (u a).val (u b).val := by
  obtain ⟨r,hr,acts⟩ := Auto.complete n i ⟨by omega,hi⟩ e he φ
  have act (k : ℕ) (x : M) : (e ((φ ^ k) x)).val = iter r (e x).val k := by
    induction k with
    | zero => simp [iter]
    | succ k ih => rw [pow_succ',MulAut.mul_apply,acts,ih,iter]
  have ha : admissible n i p r (e z).val = true := by
    rw [admissible,Bool.and_eq_true,beq_iff_eq,← acts,fix,test]
    refine ⟨rfl,fun x hx => ?_⟩
    obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
    rw [beq_iff_eq,← show (e y).val = x by rw [hy],← act,← he,← he,pow]
    simp
  obtain ⟨j,hj,u,hu⟩ := lookup h hi hr (e z).isLt ha
  refine ⟨j,hj,(Equiv.ofBijective _ (bij e p)).trans u,fun a b => hu _ _ _ ?_⟩
  change (index e p (Search.rule φ z a b)).val = extOp _ _ _ _ _ (index e p a).val (index e p b).val
  simp only [extOp,low,high,← act,← he]
  by_cases carry : p ≤ a.2.val + b.2.val
  · simp only [index,Search.rule,ite_eq_left carry,he]
  · simp only [index,Search.rule,ite_eq_right carry,mul_one]


lemma shape {n p : ℕ} (hp : p.Prime) (h : n*p = 16 ∨ n*p = 24) :
    n = 8 ∧ p = 2 ∨ n = 8 ∧ p = 3 ∨ n = 12 ∧ p = 2 := by
  have d : p ∣ 16 ∨ p ∣ 24 := by
    rcases h with h|h
    · exact Or.inl ⟨n,by rw [Nat.mul_comm,h]⟩
    · exact Or.inr ⟨n,by rw [Nat.mul_comm,h]⟩
  have q : p = 2 ∨ p = 3 := by
    have le : p ≤ 24 := d.elim (fun a => (Nat.le_of_dvd (by decide) a).trans (by decide))
      (Nat.le_of_dvd (by decide))
    exact (by decide : ∀ a : Fin 25, a.val.Prime → (a.val ∣ 16 ∨ a.val ∣ 24) →
      a.val = 2 ∨ a.val = 3) ⟨p,by omega⟩ hp d
  rcases q with rfl|rfl <;> omega

theorem count (k : ℕ) (hk : k = 16 ∨ k = 24) : Shared.gnu k = (if k = 16 then 14 else 15) := by
  apply Listings.big k hk
  intro A
  obtain ⟨M,hn,hp,φ,z,E,fix,pow,law⟩ := Search.search (G := A.carrier)
    (by rw [A.size];omega) (by rw [A.size];omega)
  have size : Nat.card M * M.index = k := M.card_mul_index.trans A.size
  have h := shape hp (by rw [size]; exact hk)
  obtain ⟨i,hi,u,hu⟩ := Listings.small (G := M) (Nat.card M) (by omega) rfl
  obtain ⟨j,hj,v,hv⟩ := matchRule u h hi hu φ z fix pow
  let w := finCongr size
  refine ⟨j,by rwa [size] at hj,(E.symm.trans v).trans w,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := E.surjective x
  obtain ⟨b,rfl⟩ := E.surjective y
  simp only [← law,Equiv.trans_apply,E.symm_apply_apply]
  change (v (Search.rule φ z a b)).val = Tables.op k (target k j) (v a).val (v b).val
  exact (hv a b).trans (by simp only [size])

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Verify
