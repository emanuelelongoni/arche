import Mathlib
import Arche.Lessons.Padic.Hensel
open Polynomial PadicInt Filter Topology
namespace Arche.Lessons.Padic.RootsOfUnity
open Hensel
variable {p : ℕ} [hp : Fact p.Prime]

def Classification (p : ℕ) [Fact p.Prime] :=
  Nat.card (rootsOfUnity (p-1) ℚ_[p]) = p-1 ∧
  (∀ x : ℚ_[p], x^(p-1) = 1 → ∃ b : ℤ_[p], ↑b = x) ∧
  (∀ a : (ZMod p)ˣ, ∃! b : ℤ_[p], b^(p-1) = 1 ∧ toZMod b = a) ∧
  IsCyclic (rootsOfUnity (p-1) ℚ_[p])

lemma count (h : ∀ a : (ZMod p)ˣ, ∃ b : ℤ_[p], b^(p-1) = 1 ∧ toZMod b = a) :
    Classification p := by
  let : NeZero (p-1) := ⟨(Nat.sub_pos_of_lt hp.out.one_lt).ne'⟩
  choose b hb hr using h
  let F (a : (ZMod p)ˣ) : rootsOfUnity (p-1) ℚ_[p] :=
    rootsOfUnity.mkOfPowEq (↑(b a) : ℚ_[p]) (by rw [← PadicInt.coe_pow,hb]; simp)
  have val (a) : ((F a).val.val : ℚ_[p]) = ↑(b a) := rfl
  have inj : Function.Injective F := by
    intro a c eq
    have e := PadicInt.coe_inj.mp ((val a).symm.trans ((congrArg (fun z => z.val.val) eq).trans (val c)))
    exact Units.ext (by rw [← hr a,← hr c,e])
  have card : Nat.card (ZMod p)ˣ = p-1 := by rw [Nat.card_units,Nat.card_zmod]
  have size := le_antisymm (card_rootsOfUnity ℚ_[p] (p-1))
    (card.symm.le.trans (Nat.card_le_card_of_injective F inj))
  have sur := ((Nat.bijective_iff_injective_and_card F).mpr ⟨inj,card.trans size.symm⟩).2
  have allRoots (x : ℚ_[p]) (hx : x^(p-1) = 1) : ∃ a, (b a : ℚ_[p]) = x := by
    obtain ⟨a,ha⟩ := sur (rootsOfUnity.mkOfPowEq x hx)
    exact ⟨a,(val a).symm.trans (congrArg (fun z => z.val.val) ha)⟩
  refine ⟨size,fun x hx => ?_,fun a => ⟨b a,⟨hb a,hr a⟩,?_⟩,by infer_instance⟩
  · obtain ⟨a,ha⟩ := allRoots x hx
    exact ⟨_,ha⟩
  rintro x ⟨hx,ex⟩
  obtain ⟨c,hc⟩ := allRoots x (by rw [← PadicInt.coe_pow,hx]; simp)
  have ec := PadicInt.coe_inj.mp hc
  have ca : c = a := Units.ext (by rw [← hr c,ec,ex])
  exact ca ▸ ec.symm

/-- nt.padic.roots-of-unity.proof-by-lifting -/
theorem lifting (p : ℕ) [hp : Fact p.Prime] : Classification p := by
  apply count
  intro a
  let f : ℤ_[p][X] := X^(p-1)-1
  let x : ℤ_[p] := (a.val.val : ℕ)
  have rx : toZMod x = a := by simp [x]
  have hf : toZMod (f.eval x) = 0 := by
    simp [f,rx,ZMod.pow_card_sub_one_eq_one a.ne_zero]
  have hn : ((p-1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_sub hp.out.one_le]; simp
  have hd : toZMod (f.derivative.eval x) ≠ 0 := by
    simp [f,derivative_X_pow,rx,hn,a.ne_zero]
  simpa [f,rx,sub_eq_zero] using (simple f x hf hd).2.exists

lemma gain (x y : ℤ_[p]) (k : ℕ) (hk : 1 ≤ k) (h : (p : ℤ_[p])^k ∣ x-y) :
    (p : ℤ_[p])^(k+1) ∣ x^p-y^p := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨c,hc⟩ := (X^p : ℤ_[p][X]).binomExpansion y (x-y)
  rw [add_sub_cancel] at hc
  simp only [eval_pow,eval_X,derivative_X_pow,eval_mul,eval_C,hz] at hc
  rw [hc,add_assoc,add_sub_cancel_left]
  apply dvd_add
  · exact ⟨y^(p-1)*z, by rw [pow_succ]; ring⟩
  rw [mul_pow,← pow_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _

/-- nt.padic.roots-of-unity.proof-by-repeated-powers -/
theorem repeated (p : ℕ) [hp : Fact p.Prime] : Classification p := by
  apply count
  intro a
  let s (n : ℕ) : ℤ_[p] := (a.val.val : ℤ_[p])^(p^n)
  have shift (n) : s (n+1) = s n ^ p := by simp [s,pow_succ p n,pow_mul]
  have r : toZMod (s 0) = a := by simp [s]
  have h (n : ℕ) : (p : ℤ_[p])^(n+1) ∣ s (n+1)-s n := by
    induction n with
    | zero => rw [shift,pow_one,← residue,map_pow,ZMod.pow_card]
    | succ n ih => rw [shift (n+1),shift n]; rw [shift n] at ih; exact gain _ _ _ (by omega) ih
  obtain ⟨w,hw,hm⟩ := compatible s h
  have rem : toZMod w = a := ((residue _ _).mpr (by simpa using hm 0)).trans r
  have eq : w^p = w := tendsto_nhds_unique (hw.pow p)
    (by simpa only [Function.comp_def,shift] using hw.comp (tendsto_add_atTop_nat 1))
  have nw : w ≠ 0 := fun h0 => a.ne_zero (by rw [← rem,h0,map_zero])
  refine ⟨w,mul_right_cancel₀ nw ?_,rem⟩
  rw [← pow_succ,Nat.sub_add_cancel hp.out.one_le,eq,one_mul]

end Arche.Lessons.Padic.RootsOfUnity
