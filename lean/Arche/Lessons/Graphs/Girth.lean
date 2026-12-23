import Mathlib
import Arche.Lessons.Graphs.Basic

open SimpleGraph Finset
namespace Arche.Lessons.Graphs.Girth
open scoped Classical
noncomputable section
open Real
variable {V : Type} [Fintype V] {l a n k : ℕ} {p : ℝ}

abbrev Sample (V : Type) := Sym2 V → Bool
def mass (p : ℝ) (b : Bool) := if b then p else 1-p
def weight (p : ℝ) (w : Sample V) := ∏ e, mass p (w e)
def hit (b : Bool) (s : Finset (Sym2 V)) (w : Sample V) := ∀ e ∈ s, w e = b

lemma cylinder (p : ℝ) (s : Finset (Sym2 V)) (b : Bool) :
    (∑ w : Sample V, weight p w * (if hit b s w then 1 else 0)) = mass p b ^ s.card := by
  let f (e : Sym2 V) (v : Bool) := if e ∈ s → v = b then mass p v else 0
  have one (e : Sym2 V) : ∑ v, f e v = if e ∈ s then mass p b else 1 := by
    by_cases h : e ∈ s <;> cases b <;> simp [f,h,mass]
  have each (w : Sample V) :
      weight p w * (if hit b s w then 1 else 0) = ∏ e, f e (w e) := by
    unfold f
    rw [Fintype.prod_ite_zero]
    by_cases h : hit b s w
    · rw [ite_eq_left h,ite_eq_left (show ∀ i, i ∈ s → w i = b from h),mul_one]; rfl
    · rw [ite_eq_right h,ite_eq_right (show ¬∀ i, i ∈ s → w i = b from h),mul_zero]
  simp_rw [each]
  rw [← Fintype.prod_sum f]
  simp_rw [one]
  rw [prod_ite_mem_eq,prod_const]

lemma expectation {I : Type} (t : Finset I) (edges : I → Finset (Sym2 V)) (p : ℝ) (b : Bool) :
    (∑ w : Sample V, weight p w * (#{i ∈ t | hit b (edges i) w} : ℝ)) =
      ∑ i ∈ t, mass p b ^ (edges i).card := by
  simp_rw [← sum_boole, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => cylinder _ _ _

abbrev Seq (V : Type) (j : ℕ) := ZMod (j+3) ↪ V
abbrev Cycles (V : Type) (l : ℕ) := Σ j : Fin (l-2), Seq V j.val
def ringEdges {j : ℕ} (f : Seq V j) :=
  univ.image (fun i => s(f i,f (i+1)))
def circuit (c : Cycles V l) := ringEdges c.2
def short (l : ℕ) (w : Sample V) :=
  univ.filter (fun c : Cycles V l => hit true (circuit c) w)
def pairs (s : Finset V) := s.offDiag.image Sym2.mk.uncurry
def bad (a : ℕ) (w : Sample V) :=
  (univ.powersetCard a).filter (fun s => hit false (pairs s) w)

omit [Fintype V] in
lemma ringSize {j : ℕ} (f : Seq V j) : (ringEdges f).card = j+3 := by
  have inj : Function.Injective (fun i => s(f i,f (i+1))) := by
    intro x y e
    rcases Sym2.eq_iff.mp e with h|h
    · exact f.injective h.1
    have e1 := f.injective h.1
    have e2 := f.injective h.2
    have z : (2 : ZMod (j+3)) = 0 := by linear_combination e2 - e1
    have hz := congrArg ZMod.val z
    rw [show (2 : ZMod (j+3)) = ((2:ℕ) : ZMod (j+3)) by norm_num,
      ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hz
    omega
  rw [ringEdges,card_image_of_injective _ inj,card_univ,ZMod.card]

lemma shortMean (hp : 0 ≤ p) (h : 1 ≤ (Fintype.card V : ℝ)*p) (l : ℕ) :
    (∑ w : Sample V, weight p w * ((short l w).card : ℝ)) ≤
      l * ((Fintype.card V : ℝ)*p)^l := by
  unfold short
  rw [expectation, Fintype.sum_sigma]
  have term (j : Fin (l-2)) :
      (∑ f : Seq V j.val, mass p true ^ (circuit (l := l) ⟨j,f⟩).card) ≤
        ((Fintype.card V : ℝ)*p)^l := by
    have count : Fintype.card (Seq V j.val) ≤ Fintype.card V ^ (j.val+3) := by
      have le := Fintype.card_le_of_injective (fun f : Seq V j.val => (f : ZMod (j.val+3) → V))
        (fun _ _ e => Function.Embedding.ext (congrFun e))
      simpa [Fintype.card_fun,ZMod.card] using le
    simp only [circuit,ringSize,mass,ite_true,sum_const,card_univ,nsmul_eq_mul]
    apply le_trans _ (pow_le_pow_right₀ h (show j.val+3 ≤ l by omega))
    rw [mul_pow]
    gcongr
    exact_mod_cast count
  apply (sum_le_sum (s := univ) (fun j _ => term j)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  gcongr
  omega

lemma badMean (hp : p ≤ 1) (a : ℕ) :
    (∑ w : Sample V, weight p w * ((bad a w).card : ℝ)) ≤
      (Fintype.card V : ℝ)^a * (1-p)^a.choose 2 := by
  unfold bad
  rw [expectation]
  have eq (s : Finset V) (hs : s ∈ univ.powersetCard a) :
      mass p false ^ (pairs s).card = (1-p)^a.choose 2 := by
    rw [pairs,Sym2.card_image_offDiag,(mem_powersetCard.mp hs).2]
    rfl
  rw [sum_congr rfl eq,sum_const,card_powersetCard,card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
  exact_mod_cast Nat.choose_le_pow _ _

lemma avoidLarge (hn : 0 < (n:ℝ)) (big : 3 ≤ log n)
    (_hp : 0 < p) (hp' : p ≤ 1) (ha : 3*log n ≤ p*a) :
    (n:ℝ)^a * (1-p)^a.choose 2 < 1/2 := by
  have apos : 1 ≤ a := by
    by_contra! e
    rw [show a = 0 by omega] at ha
    norm_num at ha
    linarith
  have ch : 2 * (a.choose 2 : ℝ) = a * ((a:ℝ)-1) := by
    have d : 2 * a.choose 2 = a*(a-1) := by
      rw [Nat.choose_two_right,Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one a)]
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub apos]
    exact_mod_cast d
  have base : log n - p*((a:ℝ)-1)/2 ≤ -1 := by linarith
  calc
    _ ≤ (n:ℝ)^a * (exp (-p))^a.choose 2 := by
      have low : 1-p ≤ exp (-p) := by linarith [add_one_le_exp (-p)]
      gcongr
    _ = exp ((a:ℝ)*log n + (a.choose 2 : ℝ)*(-p)) := by
      rw [exp_add,exp_natCast_mul,exp_natCast_mul,exp_log hn]
    _ ≤ exp (-1) := by
      apply exp_le_exp.mpr
      have aa : (1:ℝ) ≤ a := by exact_mod_cast apos
      have e : (a:ℝ)*log n + (a.choose 2 : ℝ)*(-p) =
          a*(log n - p*((a:ℝ)-1)/2) := by linear_combination -p/2 * ch
      rw [e]
      nlinarith
    _ < 1/2 := by
      rw [exp_neg,inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.exp_one_gt_d9])

set_option maxHeartbeats 650000 in
lemma parameters (hk : 3 ≤ k) (hl : 3 ≤ l) :
    ∃ (n a : ℕ) (p : ℝ), 0 < (n:ℝ) ∧ 0 < p ∧ p ≤ 1 ∧ 1 ≤ n*p ∧
      2*(l:ℝ)*(n*p)^l < n/2 ∧ (n:ℝ)^a * (1-p)^a.choose 2 < 1/2 ∧
      2*k*a < n := by
  obtain ⟨u,hu⟩ := exists_nat_gt (exp 3 + 32*k*l + 4*l + 1)
  have kl : (3:ℝ) ≤ k := by exact_mod_cast hk
  have ll : (3:ℝ) ≤ l := by exact_mod_cast hl
  have up : 1 < (u:ℝ) := by nlinarith [exp_pos 3]
  let t := u^2
  let n := t^(2*l)
  have ut : (u:ℝ) ≤ t := by unfold t; push_cast; nlinarith
  have tn : (t:ℝ) ≤ n := by
    unfold n
    push_cast
    exact le_self_pow₀ (by linarith) (by omega)
  have np : 0 < (n:ℝ) := by linarith
  let p : ℝ := t / (n:ℝ)
  have pp : 0 < p := div_pos (by linarith) np
  have ps : p ≤ 1 := (div_le_one np).mpr tn
  have eq : n*p = (t:ℝ) := mul_div_cancel₀ _ np.ne'
  have big : 3 ≤ log n := (le_log_iff_exp_le np).mpr (by nlinarith)
  let a := ⌈3*log n / p⌉₊
  have lo : 3*log n ≤ p*a := by
    rw [mul_comm p]
    exact (div_le_iff₀ pp).mp (Nat.le_ceil _)
  refine ⟨n,a,p,np,pp,ps,by rw [eq]; linarith,?_,avoidLarge np big pp ps lo,?_⟩
  · rw [eq]
    have bigT : 4*(l:ℝ) < (t:ℝ)^l := by
      have le : (t:ℝ) ≤ (t:ℝ)^l := le_self_pow₀ (by linarith) (by omega)
      nlinarith [exp_pos 3]
    have sq : (n:ℝ) = ((t:ℝ)^l)^2 := by unfold n; rw [mul_comm 2,pow_mul]; push_cast; rfl
    rw [sq]
    nlinarith
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ 3*log n / p from div_nonneg (by linarith) pp.le)
  have hi : p*a ≤ 4*log n := by
    have le : (a:ℝ) - 1 < 3*log n / p := by unfold a; linarith
    linarith [(lt_div_iff₀ pp).mp le]
  have logBound : log n ≤ 4*l*u := by
    unfold n t
    push_cast
    rw [log_pow,log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0 < (u:ℝ) by linarith))
      (show 0 ≤ (l:ℝ) by positivity)]
  have last : 8*(k:ℝ)*log n < t := by
    have uu : 32*(k:ℝ)*l < u := by linarith [exp_pos 3]
    unfold t
    push_cast
    nlinarith [mul_lt_mul_of_pos_right uu (show 0 < (u:ℝ) by linarith),
      mul_le_mul_of_nonneg_left logBound (show 0 ≤ (k:ℝ) by positivity)]
  have goal : 2*(k:ℝ)*a < n := by
    apply lt_of_mul_lt_mul_right _ pp.le
    rw [eq]
    nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ (k:ℝ) by positivity)]
  exact_mod_cast goal

lemma normalized (p : ℝ) : ∑ w : Sample V, weight p w = 1 := by
  have h := cylinder (V := V) p ∅ true
  have trivialHit (w : Sample V) : hit true ∅ w := by simp [hit]
  simp only [trivialHit,ite_true,mul_one,card_empty,pow_zero] at h
  exact h

set_option maxHeartbeats 650000 in
lemma select (nv : Fintype.card V = n) (hn : 0 < (n:ℝ)) (hp : 0 < p) (ps : p ≤ 1) (h : 1 ≤ n*p)
    (hc : 2*(l:ℝ)*(n*p)^l < n/2) (hb : (n:ℝ)^a * (1-p)^a.choose 2 < 1/2) :
    ∃ w : Sample V, 2*(short l w).card < n ∧ bad a w = ∅ := by
  have total : ∑ w : Sample V, weight p w = 1 := normalized (V := V) p
  have c := shortMean (V := V) hp.le (by rw [nv]; exact h) l
  have b := badMean (V := V) ps a
  rw [nv] at c b
  by_contra! no
  have cost (w : Sample V) :
      weight p w * n ≤ 2*(weight p w * (short l w).card) +
        n*(weight p w * (bad a w).card) := by
    have nonneg : 0 ≤ weight p w := by
      apply prod_nonneg
      intro i _
      unfold mass
      split <;> linarith
    have low : n ≤ 2*(short l w).card + n*(bad a w).card := by
      by_cases small : 2*(short l w).card < n
      · have pos := card_pos.mpr (no w small)
        exact le_add_left (Nat.le_mul_of_pos_right _ pos)
      omega
    have r : (n:ℝ) ≤ 2*((short l w).card : ℝ) + n*((bad a w).card : ℝ) := by exact_mod_cast low
    linarith only [mul_le_mul_of_nonneg_left r nonneg]
  have sum := sum_le_sum (s := univ) (fun w _ => cost w)
  rw [← sum_mul,total,one_mul,sum_add_distrib,← mul_sum,← mul_sum] at sum
  linarith only [sum,c,hc,mul_lt_mul_of_pos_left (b.trans_lt hb) hn]

def graph (w : Sample V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ w s(x,y) = true
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def removed (l : ℕ) (w : Sample V) := (short l w).image fun c => c.2 0
abbrev LeftOver (l : ℕ) (w : Sample V) := ↥((removed l w)ᶜ : Finset V)

lemma repaired (w : Sample V) (l : ℕ) (j : ℕ) (le : j+3 ≤ l)
    (f : Seq (LeftOver l w) j) :
    ¬∀ i, ((graph w).induce (↑((removed l w)ᶜ : Finset V) : Set V)).Adj (f i) (f (i+1)) := by
  intro adj
  let g : Seq V j := f.trans (Function.Embedding.subtype _)
  let c : Cycles V l := ⟨⟨j,by omega⟩,g⟩
  have hc : c ∈ short l w := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (adj i).2
  exact (mem_compl.mp (f 0).property) (mem_image.mpr ⟨c,hc,rfl⟩)

lemma independent (w : Sample V) (hb : bad a w = ∅) (s : Finset V)
    (stable : ∀ x ∈ s, ∀ y ∈ s, ¬(graph w).Adj x y) : s.card ≤ a := by
  by_contra! h
  obtain ⟨t,sub,size⟩ := exists_subset_card_eq h.le
  have mem : t ∈ bad a w := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,?_⟩
    intro e he
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp he
    obtain ⟨ix,iy,ne⟩ := mem_offDiag.mp hx
    exact Bool.eq_false_iff.mpr fun b => stable x (sub ix) y (sub iy) ⟨ne,b⟩
  simp [hb] at mem

lemma many (w : Sample V) (hb : bad a w = ∅) (S : Finset V) :
    S.card ≤ a * ((graph w).induce (↑S : Set V)).chromaticNumber.toNat := by
  let H := (graph w).induce (↑S : Set V)
  obtain ⟨c⟩ := H.colorable_chromaticNumber_of_fintype
  let d := H.chromaticNumber.toNat
  have fiber (i : Fin d) : #{v | c v = i} ≤ a := by
    let T := univ.filter (fun v => c v = i)
    let e : (↑S : Set V) ↪ V := Function.Embedding.subtype _
    change T.card ≤ a
    rw [← card_map (f := e)]
    apply independent w hb
    intro x hx y hy adj
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact c.valid (show H.Adj u v from adj)
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  calc
    _ = ∑ i : Fin d, #{v | c v = i} := by
      rw [← card_eq_sum_card_fiberwise (f := c) (fun _ _ => mem_univ _)]
      simp
    _ ≤ ∑ _ : Fin d, a := sum_le_sum fun i _ => fiber i
    _ = _ := by simp [d,H,mul_comm]

lemma finish (w : Sample V) (few : 2*(short l w).card < Fintype.card V)
    (good : bad a w = ∅) (large : 2*k*a < Fintype.card V) :
    k < ((graph w).induce (↑((removed l w)ᶜ : Finset V) : Set V)).chromaticNumber.toNat := by
  let S := (removed l w)ᶜ
  have small : (removed l w).card ≤ (short l w).card := card_image_le
  have size : S.card = Fintype.card V - (removed l w).card := card_compl _
  by_contra! low
  have le := (many w good S).trans (Nat.mul_le_mul_left a low)
  rw [mul_comm a k] at le
  rw [mul_assoc] at large
  omega

/-- comb.graphs.girth.proof. A simple cycle of length j+3 is an injective
cyclic sequence of that length, with all successive pairs adjacent. -/
theorem existence (hk : 3 ≤ k) (hl : 3 ≤ l) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      (∀ j, j+3 ≤ l → ∀ f : Seq W j, ¬∀ i, G.Adj (f i) (f (i+1))) ∧
      k < G.chromaticNumber.toNat := by
  obtain ⟨n,a,p,hn,hp,ps,h,hc,hb,large⟩ := parameters hk hl
  obtain ⟨w,few,good⟩ := select (Fintype.card_fin n) hn hp ps h hc hb
  have few' : 2*(short l w).card < Fintype.card (Fin n) := by simpa using few
  have big : 2*k*a < Fintype.card (Fin n) := by simpa using large
  exact ⟨LeftOver l w,inferInstance,_,repaired w l,finish w few' good big⟩
end
end Arche.Lessons.Graphs.Girth
