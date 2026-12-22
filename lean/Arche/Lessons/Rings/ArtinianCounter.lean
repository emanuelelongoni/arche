import Mathlib

/-! A triangular counterexample with two-sided DCC, built from a quantum torus. -/
namespace Arche.ArtinianCounter
noncomputable section
open Finsupp Module
abbrev V := (ℤ × ℕ) →₀ ℚ
abbrev E := End ℚ V
def q (i : ℤ) := (2 : ℚ)^i
lemma qne (i : ℤ) : q i ≠ 0 := by unfold q; positivity
lemma qinj : Function.Injective q := zpow_right_injective₀ (by norm_num) (by norm_num)
lemma qa (i j : ℤ) : q (i+j) = q i * q j := zpow_add₀ (by norm_num) _ _
@[simp] lemma q0 : q 0 = 1 := by simp [q]

def S (i : ℤ) : E where
  toFun v := ofSupportFinite (fun p => v (p.1-i,p.2)) (by
    apply (v.support.finite_toSet.image fun p => (p.1+i,p.2)).subset
    rintro ⟨j,n⟩ h
    exact ⟨(j-i,n),mem_support_iff.mpr h,by simp⟩)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def Y : E where
  toFun v := ofSupportFinite (fun p => q p.1 * (v p + v (p.1,p.2+1))) (by
    apply (v.support.finite_toSet.union
      (v.support.finite_toSet.image fun p => (p.1,p.2-1))).subset
    rintro ⟨i,n⟩ h
    change q i * (v (i,n) + v (i,n+1)) ≠ 0 at h
    by_cases h0 : v (i,n) = 0
    · exact Or.inr ⟨(i,n+1),mem_support_iff.mpr (by intro h1; simp [h0,h1] at h),rfl⟩
    exact Or.inl (mem_support_iff.mpr h0))
  map_add' v w := by
    ext p
    change q _ * ((v _ + w _) + (v _ + w _)) = q _ * (v _ + v _) + q _ * (w _ + w _)
    ring
  map_smul' c v := by
    ext p
    change q _ * (c * v _ + c * v _) = c * (q _ * (v _ + v _))
    ring

lemma Yval (v : V) (i : ℤ) (n : ℕ) :
    Y v (i,n) = q i * (v (i,n) + v (i,n+1)) := rfl
lemma Sval (k : ℤ) (v : V) (i : ℤ) (n : ℕ) :
    S k v (i,n) = v (i-k,n) := rfl
@[simp] lemma Szero : S 0 = 1 := by
  apply LinearMap.ext
  intro v
  ext ⟨i,n⟩
  simp [Sval]
lemma SS (i j : ℤ) : S i * S j = S (i+j) := by
  apply LinearMap.ext
  intro v
  ext ⟨k,n⟩
  simp [Sval, sub_sub]
lemma YS (i : ℤ) : Y * S i = q i • (S i * Y) := by
  apply LinearMap.ext
  intro v
  ext ⟨k,n⟩
  simp only [mul_apply_eq_comp,Yval,Sval,LinearMap.smul_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [← mul_assoc, ← qa,add_sub_cancel]

def low (n : ℕ) (v : V) := ∀ i k, n ≤ k → v (i,k) = 0
lemma bounded (v : V) : ∃ n, low n v := by
  refine ⟨v.support.sup Prod.snd + 1, fun i k hk => ?_⟩
  by_contra h
  exact Nat.not_lt_of_ge (Finset.le_sup (f := Prod.snd) (mem_support_iff.mpr h)) hk

lemma Ylow (v : V) (n : ℕ) : low n (Y v) ↔ low n v := by
  constructor
  · intro h i k hk
    obtain ⟨b,hb⟩ := bounded v
    suffices ∀ d : ℕ, ∀ j, n ≤ j → b ≤ j+d → v (i,j) = 0 from this b k hk (by omega)
    intro d
    induction d with
    | zero => exact fun j _ hj => hb i j hj
    | succ d ih =>
      intro j hj hle
      simpa [Yval,qne,ih (j+1) (by omega) (by omega)] using h i j hj
  · intro h i k hk
    simp [Yval,h i k hk,h i (k+1) (by omega)]

lemma bij : Function.Bijective Y := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h := (Ylow v 0).mp (by rw [hv]; exact fun _ _ _ => rfl)
    ext ⟨i,n⟩
    exact h i n (Nat.zero_le _)
  · intro v
    change v ∈ LinearMap.range Y
    induction v using induction_linear with
    | zero => exact Submodule.zero_mem _
    | add f g hf hg => exact Submodule.add_mem _ hf hg
    | single p c =>
      obtain ⟨i,n⟩ := p
      induction n generalizing c with
      | zero =>
        refine ⟨single (i,0) (c / q i), ?_⟩
        ext ⟨j,k⟩
        by_cases e : i = j
        · subst j
          cases k <;> simp [Yval,mul_div_cancel₀ _ (qne _)]
        · simp [Yval,e]
      | succ n ih =>
        have e : Y (single (i,n+1) (c / q i)) = single (i,n+1) c + single (i,n) c := by
          ext ⟨j,k⟩
          by_cases h : i = j
          · subst j
            simp only [Yval,Finsupp.add_apply,single_apply,Prod.mk.injEq,true_and,Nat.succ.injEq,mul_add]
            split_ifs <;> simp [mul_div_cancel₀ _ (qne _)]
          · simp [Yval,h]
        exact (Submodule.add_mem_iff_left _ (ih c)).mp ⟨_,e⟩

def U : Eˣ :=
  let e := LinearEquiv.ofBijective Y bij
  ⟨Y, e.symm.toLinearMap, LinearMap.ext (fun v => e.apply_symm_apply v),
    LinearMap.ext (fun v => e.symm_apply_apply v)⟩
def P (j : ℤ) : E := ↑(U^j)
@[simp] lemma Pzero : P 0 = 1 := by simp [P]
lemma Pone : P 1 = Y := by simp [P,U]
lemma PP (i j : ℤ) : P i * P j = P (i+j) := by simp [P,zpow_add]
lemma PS (i j : ℤ) : P j * S i = q (i*j) • (S i * P j) := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [← PP,Pone,mul_assoc,YS,mul_smul_comm,← mul_assoc,ih,
      smul_mul_assoc,mul_assoc,smul_smul,mul_add,mul_one,qa,mul_comm (q i)]
  | pred j ih =>
    apply_fun fun t => Y * t using fun a b h => by
      exact LinearMap.ext fun v => bij.1 (LinearMap.congr_fun h v)
    dsimp only
    rw [← mul_assoc,← Pone,PP,show 1 + (-↑j - 1 : ℤ) = -↑j by omega,ih,
      mul_smul_comm,← mul_assoc,Pone,YS,smul_mul_assoc,mul_assoc,← Pone,PP,
      show 1 + (-↑j - 1 : ℤ) = -↑j by omega,smul_smul,← qa]
    ring_nf

abbrev Pair := ℤ × ℤ
def mon (d : Pair) : E := S d.1 * P d.2
lemma mm (d e : Pair) : mon d * mon e = q (e.1*d.2) • mon (d+e) := by
  simp only [mon,Prod.fst_add,Prod.snd_add]
  rw [mul_assoc,← mul_assoc (P _) (S _),PS,smul_mul_assoc,mul_smul_comm,
    ← mul_assoc (S _) (S _ * _),← mul_assoc,SS,mul_assoc,PP]
def W := Submodule.span ℚ (Set.range mon)
lemma mW (d : Pair) : mon d ∈ W := Submodule.subset_span ⟨_,rfl⟩
lemma W1 : 1 ∈ W := by simpa [mon] using mW (0,0)
lemma Wmul {u v : E} (hu : u ∈ W) (hv : v ∈ W) : u*v ∈ W := by
  unfold W at hu hv
  induction hu using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul]; exact W.add_mem ha hb
  | smul c x _ hx => rw [smul_mul_assoc]; exact W.smul_mem c hx
  | mem u hu =>
    obtain ⟨d,rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add]; exact W.add_mem ha hb
    | smul c x _ hx => rw [mul_smul_comm]; exact W.smul_mem c hx
    | mem v hv =>
      obtain ⟨e,rfl⟩ := hv
      rw [mm]
      exact W.smul_mem _ (mW _)

def T : Subalgebra ℚ E where
  carrier := W
  zero_mem' := W.zero_mem
  one_mem' := W1
  add_mem' := W.add_mem
  mul_mem' := Wmul
  algebraMap_mem' c := by rw [Algebra.algebraMap_eq_smul_one]; exact W.smul_mem c W1

lemma sT (i : ℤ) : S i ∈ T := by
  change _ ∈ W
  simpa [mon] using mW (i,0)
lemma pT (j : ℤ) : P j ∈ T := by
  change _ ∈ W
  simpa [mon] using mW (0,j)

lemma conjP (d : Pair) : P 1 * mon d * P (-1) = q d.1 • mon d := by
  unfold mon
  rw [← mul_assoc,PS,mul_one,smul_mul_assoc,smul_mul_assoc,mul_assoc,PP,mul_assoc,PP]
  simp
lemma conjS (d : Pair) : S (-1) * mon d * S 1 = q d.2 • mon d := by
  unfold mon
  rw [← mul_assoc,SS,mul_assoc,PS,one_mul,mul_smul_comm,← mul_assoc,SS]
  simp

lemma isolate (H : Submodule ℚ E)
    (stable : ∀ a b : E, a ∈ T → b ∈ T → ∀ u ∈ H, a*u*b ∈ H)
    (s : Finset Pair) (c : Pair → ℚ) (d : Pair) (hd : d ∈ s) (hcd : c d ≠ 0)
    (h : ∑ e ∈ s, c e • mon e ∈ H) : mon d ∈ H := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases h0 : ∀ e ∈ s, e = d
    · have eq : s = {d} := by ext x; simp; exact ⟨h0 x,fun e => e.symm ▸ hd⟩
      rw [eq,Finset.sum_singleton] at h
      simpa [smul_smul,hcd] using H.smul_mem (c d)⁻¹ h
    push Not at h0
    obtain ⟨e,he,ne⟩ := h0
    have sep : ∃ (a b : E) (w : Pair → ℚ), a ∈ T ∧ b ∈ T ∧ w d ≠ w e ∧
        ∀ x, a*mon x*b = w x • mon x := by
      by_cases h1 : d.1 = e.1
      · exact ⟨S (-1), S 1, fun p => q p.2, sT _,sT _,
          fun h2 => ne (Prod.ext h1 (qinj h2)).symm,conjS⟩
      exact ⟨P 1, P (-1),fun p => q p.1,pT _,pT _,fun h2 => h1 (qinj h2),conjP⟩
    obtain ⟨a,b,w,ha,hb,wd,hw⟩ := sep
    apply ih (s.erase e) (Finset.erase_ssubset he) (fun x => c x * (w x - w e))
      (Finset.mem_erase.mpr ⟨Ne.symm ne,hd⟩) (mul_ne_zero hcd (sub_ne_zero.mpr wd))
    rw [Finset.sum_erase s (by simp)]
    have hi := H.sub_mem (stable a b ha hb _ h) (H.smul_mem (w e) h)
    rw [Finset.mul_sum,Finset.sum_mul,Finset.smul_sum,← Finset.sum_sub_distrib] at hi
    convert hi using 1
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_smul_comm,smul_mul_assoc,hw,smul_smul,smul_smul,← sub_smul,mul_sub,mul_comm (w e)]

lemma simple (H : Submodule ℚ E)
    (stable : ∀ a b : E, a ∈ T → b ∈ T → ∀ u ∈ H, a*u*b ∈ H)
    (u : E) (hu : u ∈ T) (hn : u ≠ 0) (hh : u ∈ H) : 1 ∈ H := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show u ∈ Submodule.span ℚ (Set.range mon) from hu)
  obtain ⟨d,hd⟩ : c.support.Nonempty := by
    by_contra! h
    exact hn (by rw [← hc,Finsupp.sum,h,Finset.sum_empty])
  have hm := isolate H stable c.support c d hd (mem_support_iff.mp hd) (by rw [← hc] at hh; exact hh)
  have h := stable _ _ (sT (-d.1)) (pT (-d.2)) _ hm
  rw [mon,← mul_assoc,SS,neg_add_cancel,Szero,one_mul,PP,add_neg_cancel,Pzero] at h
  exact h

def levels (n : ℕ) : Submodule ℚ V where
  carrier := {v | low n v}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {v w} hv hw i k h => by rw [Finsupp.add_apply,hv i k h,hw i k h,add_zero]
  smul_mem' := fun c v hv i k h => by rw [Finsupp.smul_apply,hv i k h,smul_zero]

lemma levels_closed (n : ℕ) {u : E} (hu : u ∈ T) {v : V} (hv : v ∈ levels n) :
    u v ∈ levels n := by
  change u ∈ Submodule.span ℚ (Set.range mon) at hu
  induction hu using Submodule.span_induction with
  | zero => exact (levels n).zero_mem
  | add _ _ _ _ ha hb => exact (levels n).add_mem ha hb
  | smul c _ _ h => exact (levels n).smul_mem c h
  | mem _ h =>
    obtain ⟨⟨i,j⟩,rfl⟩ := h
    have hp : low n (P j v) := by
      induction j using Int.induction_on with
      | zero => rw [Pzero]; exact hv
      | succ j ih =>
        rw [add_comm,← PP,Pone,mul_apply_eq_comp]
        exact (Ylow _ _).mpr ih
      | pred j ih =>
        apply (Ylow _ _).mp
        rw [← mul_apply_eq_comp,← Pone,PP,show 1 + (-↑j - 1 : ℤ) = -↑j by omega]
        exact ih
    exact fun k m hkm => hp (k-i) m hkm

lemma from_support (B : Submodule ℚ V) (w : V)
    (h : ∀ i n, w (i,n) ≠ 0 → single (i,n) (w (i,n)) ∈ B) : w ∈ B := by
  rw [← w.sum_single]
  exact B.sum_mem fun ⟨i,n⟩ hp => h i n (mem_support_iff.mp hp)

lemma row (B : Submodule ℚ V) (st : ∀ u ∈ T, ∀ v ∈ B, u v ∈ B)
    (n : ℕ) (v : V) (hv : v ∈ B) (lo : low (n+1) v)
    (top : ∃ i, v (i,n) ≠ 0) : levels (n+1) ≤ B := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n lower =>
    let s := v.support.image Prod.fst
    have bound : ∀ j, v (j,n) ≠ 0 → j ∈ s := fun j h =>
      Finset.mem_image.mpr ⟨_,mem_support_iff.mpr h,rfl⟩
    clear_value s
    induction s using Finset.strongInductionOn generalizing v with
    | _ s ih =>
      obtain ⟨i,hi⟩ := top
      let w := Y v - q i • v
      have hw : w ∈ B := B.sub_mem (st Y (Pone ▸ pT 1) v hv) (B.smul_mem _ hv)
      have val (j : ℤ) (k : ℕ) :
          w (j,k) = q j * (v (j,k) + v (j,k+1)) - q i * v (j,k) := rfl
      have wt (j : ℤ) : w (j,n) = (q j - q i) * v (j,n) := by
        rw [val,lo j (n+1) le_rfl]; ring
      have hwlo : low (n+1) w := fun j k hk => by
        simp [val,lo j k hk,lo j (k+1) (by omega)]
      by_cases multiple : ∃ j, j ≠ i ∧ v (j,n) ≠ 0
      · obtain ⟨j,hji,hj⟩ := multiple
        apply ih (s.erase i) (Finset.erase_ssubset (bound i hi)) w hw hwlo
          ⟨j, by rw [wt]; exact mul_ne_zero (sub_ne_zero.mpr (qinj.ne hji)) hj⟩
        intro k hk
        rw [wt] at hk
        exact Finset.mem_erase.mpr ⟨by intro h; simp [h] at hk,
          bound k fun h => hk (by rw [h,mul_zero])⟩
      push Not at multiple
      have below : levels n ≤ B := by
        cases n with
        | zero =>
          intro u hu
          have e : u = 0 := by ext ⟨j,k⟩; exact hu j k (Nat.zero_le _)
          rw [e]; exact B.zero_mem
        | succ m =>
          apply lower m (by omega) w hw
          · intro j k hk
            rcases hk.eq_or_lt with rfl|lt
            · rw [wt]
              by_cases e : j = i
              · simp [e]
              rw [multiple j e,mul_zero]
            exact hwlo j k lt
          refine ⟨i, ?_⟩
          rw [val,mul_add,add_sub_cancel_left]
          exact mul_ne_zero (qne _) hi
      have iso : single (i,n) (v (i,n)) ∈ B := by
        apply (B.sub_mem_iff_right hv).mp
        apply below
        intro j k hk
        rcases hk.eq_or_lt with rfl|lt
        · by_cases e : j = i
          · simp [e]
          simp [multiple j e,Ne.symm e]
        simp [lo j k lt,lt.ne]
      intro u hu
      apply from_support
      intro j k h
      have kle : k ≤ n := le_of_not_gt fun hlt => h (hu j k hlt)
      rcases kle.eq_or_lt with rfl|lt
      · have move := st _ (sT (j-i)) _ iso
        have eq : S (j-i) (single (i,k) (v (i,k))) = single (j,k) (v (i,k)) := by
          ext ⟨b,t⟩
          simp only [Sval,single_apply,Prod.mk.injEq]
          simp only [show i = b-(j-i) ↔ j = b by omega]
        rw [eq] at move
        simpa [← single_smul,smul_eq_mul,hi] using B.smul_mem (u (j,k) / v (i,k)) move
      apply below
      intro b t ht
      rw [single_apply,ite_eq_right (by simp; omega)]

lemma fills (B : Submodule ℚ V) (st : ∀ u ∈ T, ∀ v ∈ B, u v ∈ B)
    (n : ℕ) (v : V) (hv : v ∈ B) (h : ¬ low n v) : levels (n+1) ≤ B := by
  obtain ⟨b,hb⟩ := bounded v
  induction b with
  | zero => exact (h fun i k _ => hb i k (Nat.zero_le _)).elim
  | succ b ih =>
    by_cases t : ∃ i, v (i,b) ≠ 0
    · have nb : n ≤ b := by
        by_contra! e
        exact h fun i k hk => hb i k (by omega)
      exact le_trans (show levels (n+1) ≤ levels (b+1) from
        fun _ h' i k hk => h' i k (by omega)) (row B st b v hv hb t)
    push Not at t
    apply ih
    intro i k hk
    rcases hk.eq_or_lt with rfl|lt
    · exact t i
    exact hb i k lt

@[ext] structure R where
  a : T
  v : V
  b : ℚ

instance : Add R := ⟨fun x y => ⟨x.a+y.a,x.v+y.v,x.b+y.b⟩⟩
instance : Zero R := ⟨⟨0,0,0⟩⟩
instance : Neg R := ⟨fun x => ⟨-x.a,-x.v,-x.b⟩⟩
instance : One R := ⟨⟨1,0,1⟩⟩
instance : Mul R := ⟨fun x y => ⟨x.a*y.a,x.a.val y.v + y.b • x.v,x.b*y.b⟩⟩
lemma addR (x y : R) : x+y = ⟨x.a+y.a,x.v+y.v,x.b+y.b⟩ := rfl
lemma zeroR : (0 : R) = ⟨0,0,0⟩ := rfl
lemma negR (x : R) : -x = ⟨-x.a,-x.v,-x.b⟩ := rfl
lemma oneR : (1 : R) = ⟨1,0,1⟩ := rfl
lemma mulR (x y : R) : x*y = ⟨x.a*y.a,x.a.val y.v + y.b • x.v,x.b*y.b⟩ := rfl

instance : Ring R := by
  apply Ring.ofMinimalAxioms
  all_goals
    intros
    apply R.ext <;> simp only [addR,zeroR,negR,oneR,mulR] <;>
      try simp [add_smul,smul_add,← mul_smul,add_assoc,add_left_comm,add_comm,mul_assoc]
  · apply Subtype.ext; exact add_neg_cancel _
  · rw [mul_comm]
  · exact mul_add ..
  · exact mul_add ..
  · exact add_mul ..
  · exact add_mul ..

def L (a : T) : R := ⟨a,0,0⟩
def C (v : V) : R := ⟨0,v,0⟩
def D (b : ℚ) : R := ⟨0,0,b⟩
abbrev J := TwoSidedIdeal R

lemma split (I : J) (x : R) : x ∈ I ↔ L x.a ∈ I ∧ C x.v ∈ I ∧ D x.b ∈ I := by
  constructor
  · intro hx
    refine ⟨?_,?_,?_⟩
    · simpa only [L,mulR,zero_smul,smul_zero,map_zero,zero_add,one_mul,mul_one,zero_mul] using
        I.mul_mem_right _ (L 1) (I.mul_mem_left (L 1) _ hx)
    · simpa [C,L,D,mulR] using I.mul_mem_right _ (D 1) (I.mul_mem_left (L 1) _ hx)
    · simpa [D,mulR] using I.mul_mem_right _ (D 1) (I.mul_mem_left (D 1) _ hx)
  · rintro ⟨ha,hv,hb⟩
    simpa [L,C,D,addR] using I.add_mem ha (I.add_mem hv hb)

def corner (I : J) : Submodule ℚ V where
  carrier := {v | C v ∈ I}
  zero_mem' := I.zero_mem
  add_mem' := fun {v w} hv hw => by
    change C (v+w) ∈ I
    simpa [C,addR] using I.add_mem (show C v ∈ I from hv) (show C w ∈ I from hw)
  smul_mem' := fun c v hv => by
    change C (c • v) ∈ I
    simpa [C,D,mulR] using I.mul_mem_right (C v) (D c) hv

lemma stable (I : J) : ∀ u ∈ T, ∀ v ∈ corner I, u v ∈ corner I := by
  intro u hu v hv
  change C (u v) ∈ I
  simpa [L,C,mulR] using I.mul_mem_left (L ⟨u,hu⟩) (C v) hv

def diag (I : J) : Submodule ℚ E where
  carrier := {u | ∃ a : T, a.val = u ∧ L a ∈ I}
  zero_mem' := ⟨0,rfl,I.zero_mem⟩
  add_mem' := by
    rintro u v ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    exact ⟨a+b,rfl,by simpa [L,addR] using I.add_mem ha hb⟩
  smul_mem' := by
    rintro c u ⟨a,rfl,ha⟩
    refine ⟨c • a,rfl,?_⟩
    simpa [L,mulR,Algebra.smul_def] using I.mul_mem_left (L (algebraMap ℚ T c)) _ ha

lemma fullL (I : J) (x : T) (hx : x ≠ 0) (h : L x ∈ I) (y : T) : L y ∈ I := by
  have st : ∀ a b : E, a ∈ T → b ∈ T → ∀ u ∈ diag I, a*u*b ∈ diag I := by
    rintro a b ha hb u ⟨z,rfl,hz⟩
    refine ⟨(⟨a,ha⟩ : T)*z*⟨b,hb⟩,rfl,?_⟩
    simpa [L,mulR] using I.mul_mem_right _ (L ⟨b,hb⟩) (I.mul_mem_left (L ⟨a,ha⟩) _ hz)
  obtain ⟨a,ha,h1⟩ := simple (diag I) st x.val x.property
    (fun e => hx (Subtype.ext e)) ⟨x,rfl,h⟩
  have e : a = 1 := Subtype.ext ha
  simpa [e,L,mulR] using I.mul_mem_left (L y) _ h1

lemma fullD (I : J) (x : ℚ) (hx : x ≠ 0) (h : D x ∈ I) (y : ℚ) : D y ∈ I := by
  simpa [D,mulR,hx] using I.mul_mem_left (D (y/x)) _ h

lemma stops (c : ℕ → J) : ∃ n, ∀ m, corner (c n) ≤ corner (c m) := by
  classical
  let bad (k : ℕ) := ∃ i, ¬ levels k ≤ corner (c i)
  by_cases h : ∃ k, bad k
  · obtain ⟨i,hi⟩ := Nat.find_spec h
    refine ⟨i,fun m v hv => ?_⟩
    have lowv : low (Nat.find h - 1) v := by
      by_contra hn
      have inc := fills _ (stable (c i)) _ v hv hn
      exact hi (le_trans (show levels (Nat.find h) ≤ levels (Nat.find h-1+1)
        from fun _ hh j t ht => hh j t (by omega)) inc)
    by_cases hz : Nat.find h = 0
    · have eq : v = 0 := by
        ext ⟨j,t⟩
        exact lowv j t (by omega)
      exact eq.symm ▸ (corner (c m)).zero_mem
    exact (of_not_not (fun e => Nat.find_min h (show Nat.find h-1 < Nat.find h by omega)
      ⟨m,e⟩) : levels (Nat.find h-1) ≤ corner (c m)) lowv
  · refine ⟨0,fun m v _ => ?_⟩
    obtain ⟨n,hn⟩ := bounded v
    exact (of_not_not (fun e => h ⟨n,m,e⟩) : levels n ≤ corner (c m)) hn

lemma diagonalStops {α : Type} [Zero α] (f : α → R) (fz : f 0 = 0)
    (all : ∀ I : J, ∀ x : α, x ≠ 0 → f x ∈ I → ∀ y, f y ∈ I) (c : ℕ → J) :
    ∃ n, ∀ m x, f x ∈ c n → f x ∈ c m := by
  by_cases h : ∃ i x, f x ∉ c i
  · obtain ⟨i,x,hx⟩ := h
    refine ⟨i,fun m y hy => ?_⟩
    by_cases z : y = 0
    · rw [z,fz]; exact (c m).zero_mem
    exact (hx (all (c i) y z hy x)).elim
  exact ⟨0,fun m x _ => of_not_not fun e => h ⟨m,x,e⟩⟩

theorem descending (c : ℕ → J) (hc : Antitone c) : ∃ n, ∀ m ≥ n, c m = c n := by
  obtain ⟨i,hi⟩ := diagonalStops L rfl fullL c
  obtain ⟨j,hj⟩ := stops c
  obtain ⟨k,hk⟩ := diagonalStops D rfl fullD c
  refine ⟨i+j+k,fun m hm => le_antisymm (hc hm) ?_⟩
  intro x hx
  obtain ⟨ha,hv,hb⟩ := (split _ _).mp hx
  exact (split _ _).mpr ⟨hi m _ (hc (show i ≤ i+j+k by omega) ha),
    hj m (show x.v ∈ corner (c j) from hc (show j ≤ i+j+k by omega) hv),
    hk m _ (hc (show k ≤ i+j+k by omega) hb)⟩

def ker : J := TwoSidedIdeal.mk' {x | x.a = 0} rfl
  (fun {x y} hx hy => by change x.a+y.a = 0; rw [show x.a = 0 from hx,show y.a = 0 from hy,add_zero])
  (fun {x} hx => by change -x.a = 0; rw [show x.a = 0 from hx]; apply Subtype.ext; exact (show -(0 : E) = 0 by simp))
  (fun {x y} hy => by change x.a*y.a = 0; rw [show y.a = 0 from hy,mul_zero])
  (fun {x y} hx => by change x.a*y.a = 0; rw [show x.a = 0 from hx,zero_mul])
lemma kermem (x : R) : x ∈ ker ↔ x.a = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem maximal : IsCoatom ker := by
  constructor
  · intro h
    have hh := (kermem 1).mp (h.symm ▸ TwoSidedIdeal.mem_top R)
    exact one_ne_zero (show (1 : E) = 0 from congrArg Subtype.val hh)
  intro I hi
  obtain ⟨x,hx,hk⟩ := Set.not_subset.mp (show ¬ (I : Set R) ⊆ ker from hi.not_ge)
  apply TwoSidedIdeal.eq_top
  exact (split _ _).mpr ⟨fullL _ x.a (mt (kermem _).mpr hk) ((split _ _).mp hx).1 _,
    hi.le ((kermem _).mpr rfl), hi.le ((kermem _).mpr rfl)⟩

def upper (B : Submodule ℚ V) (hs : ∀ u ∈ T, ∀ v ∈ B, u v ∈ B) : J :=
  TwoSidedIdeal.mk' {x | x.a = 0 ∧ x.b = 0 ∧ x.v ∈ B} ⟨rfl,rfl,B.zero_mem⟩
    (by
      rintro x y ⟨hx,bx,vx⟩ ⟨hy,by',vy⟩
      exact ⟨by simp [addR,hx,hy],by simp [addR,bx,by'],B.add_mem vx vy⟩)
    (by
      rintro x ⟨hx,bx,vx⟩
      exact ⟨by simp [negR,hx]; apply Subtype.ext; exact (show -(0 : E) = 0 by simp),by simp [negR,bx],B.neg_mem vx⟩)
    (by
      rintro x y ⟨hy,by',vy⟩
      refine ⟨by simp [mulR,hy],by simp [mulR,by'],?_⟩
      simpa [mulR,by'] using hs x.a x.a.property y.v vy)
    (by
      rintro x y ⟨hx,bx,vx⟩
      refine ⟨by simp [mulR,hx],by simp [mulR,bx],?_⟩
      simpa [mulR,hx] using B.smul_mem y.b vx)

lemma uppermem {B : Submodule ℚ V} {hs} {x : R} :
    x ∈ upper B hs ↔ x.a = 0 ∧ x.b = 0 ∧ x.v ∈ B := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

def I : J := upper ⊤ (fun _ _ _ _ => trivial)
def chain (n : ℕ) := upper (levels n) (fun _ hu _ hv => levels_closed n hu hv)

lemma strict : StrictMono chain := by
  apply strictMono_nat_of_lt_succ
  intro n
  constructor
  · intro x hx
    obtain ⟨ha,hb,hv⟩ := uppermem.mp hx
    exact uppermem.mpr ⟨ha,hb,fun i k h => hv i k (by omega)⟩
  · intro h
    have t : C (single (0,n) 1) ∈ chain (n+1) := by
      refine uppermem.mpr ⟨rfl,rfl,?_⟩
      intro i k hk
      change single (0,n) (1 : ℚ) (i,k) = 0
      rw [single_apply,ite_eq_right (by simp; omega)]
    have hh := (uppermem.mp (h t)).2.2 0 n le_rfl
    simp [C] at hh

lemma noncommuting : ∃ a b : R, a*b ≠ b*a := by
  let v : V := single (0,0) 1
  refine ⟨L 1,C v,fun h => ?_⟩
  have bad := congrArg (fun x : R => x.v (0,0)) h
  simp [mulR,L,C,v] at bad

theorem counter :
    (∃ a b : R, a*b ≠ b*a) ∧
    (∀ c : ℕ → J, Antitone c → ∃ n, ∀ m ≥ n, c m = c n) ∧ IsCoatom ker ∧
    (∀ x ∈ ker, ∀ y ∈ I, x*y = 0) ∧ (∀ n, chain n ≤ I) ∧ StrictMono chain ∧
    ¬ (∀ c : ℕ → J, (∀ n, c n ≤ I) → Monotone c → ∃ n, ∀ m ≥ n, c m = c n) := by
  have inside : ∀ n, chain n ≤ I := by
    intro n x hx
    obtain ⟨ha,hb,_⟩ := uppermem.mp hx
    exact uppermem.mpr ⟨ha,hb,trivial⟩
  refine ⟨noncommuting,descending,maximal,?_,inside,strict,?_⟩
  · intro x hx y hy
    obtain ⟨_,hb,_⟩ := uppermem.mp hy
    simp [mulR,(kermem _).mp hx,hb,zeroR]
  · intro h
    obtain ⟨n,hn⟩ := h chain inside strict.monotone
    exact (strict (Nat.lt_succ_self n)).ne (hn _ (Nat.le_succ n)).symm

end
end Arche.ArtinianCounter
