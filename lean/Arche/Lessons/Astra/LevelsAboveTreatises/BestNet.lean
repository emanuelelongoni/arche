import Mathlib

namespace Arche.Lessons.Astra.LevelsAboveTreatises.BestNet
open Finset
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Orient each thread arbitrarily and allow negative currents. -/
structure Net (V E : Type*) where
  l : E → V
  r : E → V
  w : E → ℝ
  pos : ∀ i, 0 < w i

variable (G : Net V E) (s t : V)
def drop (p : V → ℝ) (i : E) := p (G.l i) - p (G.r i)
def flux (f : E → ℝ) (v : V) :=
  ∑ i, ((if G.l i = v then f i else 0) - (if G.r i = v then f i else 0))
def Flow (f : E → ℝ) (F : ℝ) :=
  flux G f s = F ∧ ∀ v, v ≠ s → v ≠ t → flux G f v = 0

lemma collect (f : E → ℝ) (p : V → ℝ) :
    ∑ i, f i * drop G p i = ∑ v, flux G f v * p v := by
  simp only [flux,sum_mul]
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun i _ => ?_
  simp [drop,sub_mul,sum_sub_distrib,mul_sub]

theorem line (f : E → ℝ) (F : ℝ) (h : Flow G s t f F) (p : V → ℝ) :
    ∑ i, f i * drop G p i = F * (p s - p t) := by
  let q := fun v => p v - p t
  have eq : drop G p = drop G q := by ext i; simp [drop,q]
  rw [eq,collect,sum_eq_single_of_mem s (mem_univ _),h.1]
  · intro v _ hv
    by_cases ht : v = t
    · simp [ht,q]
    rw [h.2 _ hv ht,zero_mul]

def P (p : V → ℝ) := ∑ i, G.w i * (drop G p i)^2
def Q (f : E → ℝ) := ∑ i, (f i)^2 / G.w i
def current (p : V → ℝ) (i : E) := G.w i * drop G p i

theorem squeeze (p : V → ℝ) (f : E → ℝ) (hs : p s = 1) (ht : p t = 0)
    (hf : Flow G s t f 1) : 0 < Q G f ∧ 1/Q G f ≤ P G p := by
  have aux := sum_mul_sq_le_sq_mul_sq univ (fun i => f i / Real.sqrt (G.w i))
    (fun i => Real.sqrt (G.w i) * drop G p i)
  have e (i : E) : f i / Real.sqrt (G.w i) * (Real.sqrt (G.w i) * drop G p i) =
      f i * drop G p i := by
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (G.pos i)).ne']
  have a (i : E) : (f i / Real.sqrt (G.w i))^2 = (f i)^2 / G.w i := by
    rw [div_pow, Real.sq_sqrt (G.pos i).le]
  have b (i : E) : (Real.sqrt (G.w i) * drop G p i)^2 = G.w i * (drop G p i)^2 := by
    rw [mul_pow, Real.sq_sqrt (G.pos i).le]
  simp only [a,b,e,line G s t f 1 hf p,hs,ht,sub_zero,one_mul,one_pow] at aux
  change 1 ≤ Q G f * P G p at aux
  have hq : 0 ≤ Q G f := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (G.pos i).le
  have hp : 0 < Q G f := lt_of_le_of_ne hq (by intro h; rw [← h,zero_mul] at aux; norm_num at aux)
  exact ⟨hp,(div_le_iff₀ hp).mpr (by rw [mul_comm]; exact aux)⟩

/-- Edge-connected means a predicate invariant across each edge is
constant. In particular this applies to indicators of maximum sets. -/
def Connected : Prop := ∀ U : V → Prop, (∀ i, U (G.l i) ↔ U (G.r i)) →
  ∀ x y, U x → U y

def Harmonic (p : V → ℝ) :=
  p s = 1 ∧ p t = 0 ∧ ∀ v, v ≠ s → v ≠ t → flux G (current G p) v = 0

def system : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun p v := if v = s ∨ v = t then p v else flux G (current G p) v
  map_add' p q := by
    ext v
    simp only [Pi.add_apply]
    split
    · rfl
    unfold flux
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [current,drop,Pi.add_apply]
    split_ifs <;> ring
  map_smul' a p := by
    ext v
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    split
    · rfl
    unfold flux
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [current,drop,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring

/-- A positive maximum with grounded terminals propagates along every
wire, so it reaches a terminal, a contradiction. -/
lemma maximum (conn : Connected G) (p : V → ℝ) (hp : system G s t p = 0) :
    ∀ x, p x ≤ 0 := by
  obtain ⟨m,_,hm⟩ := univ.exists_max_image p ⟨s,mem_univ _⟩
  have terminal (v : V) (hv : v = s ∨ v = t) : p v = 0 := by
    simpa only [system,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left hv,Pi.zero_apply] using congrFun hp v
  suffices h : p m ≤ 0 from fun x => (hm x (mem_univ _)).trans h
  by_contra! h
  have along (v : V) (hv : p v = p m) (i : E) (hi : G.l i = v ∨ G.r i = v) :
      p (G.l i) = p (G.r i) := by
    have mid : ¬ (v = s ∨ v = t) := fun he => h.ne ((terminal _ he).symm.trans hv)
    have hz : flux G (current G p) v = 0 := by
      simpa only [system,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right mid,Pi.zero_apply] using congrFun hp v
    have high (x : V) : p x ≤ p v := (hm x (mem_univ _)).trans_eq hv.symm
    unfold flux at hz
    have nonneg : ∀ j ∈ univ, 0 ≤ (if G.l j = v then current G p j else 0) -
        (if G.r j = v then current G p j else 0) := by
      intro j _
      simp only [current,drop]
      split_ifs with a b b
      · simp
      · rw [a,sub_zero]
        exact mul_nonneg (G.pos j).le (sub_nonneg.mpr (high _))
      · rw [b,zero_sub]
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (G.pos j).le
          (sub_nonpos.mpr (high _)))
      · simp
    have eq := (sum_eq_zero_iff_of_nonneg nonneg).mp hz i (mem_univ _)
    simp only [current,drop] at eq
    split_ifs at eq with a b b
    · rw [a,b]
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (sub_eq_zero.mp eq)).resolve_left (G.pos i).ne')
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (sub_eq_zero.mp eq).symm).resolve_left (G.pos i).ne')
    · exact (hi.elim a b).elim
  have all := conn (fun v => p v = p m)
    (fun i => ⟨fun a => (along _ a i (.inl rfl)).symm.trans a,
      fun b => (along _ b i (.inr rfl)).trans b⟩) m s rfl
  exact h.ne ((terminal _ (.inl rfl)).symm.trans all)

theorem existence (conn : Connected G) (ne : s ≠ t) :
    ∃! p, Harmonic G s t p := by
  have inj : Function.Injective (system G s t) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have neg := maximum G s t conn (-p) (by rw [map_neg,hp,neg_zero])
    ext x
    exact le_antisymm (maximum G s t conn p hp x) (neg_nonpos.mp (neg x))
  obtain ⟨p,hp⟩ := LinearMap.surjective_of_injective inj (Pi.single s 1)
  refine ⟨p,⟨?_,?_,?_⟩,?_⟩
  · simpa [system] using congrFun hp s
  · simpa [system,Pi.single_apply,ne.symm] using congrFun hp t
  · intro v a b
    simpa [system,Pi.single_apply,a,b] using congrFun hp v
  · rintro q ⟨a,b,c⟩
    apply inj
    rw [hp]
    ext v
    by_cases vs : v = s
    · simp [system,vs,a]
    by_cases vt : v = t
    · simp [system,vt,b,ne.symm]
    simp [system,vs,vt,c v vs vt]

omit [Fintype V] [DecidableEq V] in
lemma positive (conn : Connected G) (p : V → ℝ) (hs : p s = 1) (ht : p t = 0) :
    0 < P G p := by
  have some : ∃ i, drop G p i ≠ 0 := by
    by_contra! h
    have e (i : E) := sub_eq_zero.mp (show p (G.l i) - p (G.r i) = 0 from h i)
    have u := conn (fun v => p v = 1) (fun i => by rw [e i]) s t hs
    exact zero_ne_one (ht.symm.trans u)
  obtain ⟨i,hi⟩ := some
  exact sum_pos' (fun j _ => mul_nonneg (G.pos j).le (sq_nonneg _))
    ⟨i,mem_univ _,mul_pos (G.pos i) (sq_pos_of_ne_zero hi)⟩

omit [Fintype V] in
lemma scale (f : E → ℝ) (C : ℝ) (v : V) :
    flux G (fun i => f i/C) v = flux G f v / C := by
  simp only [flux,sum_div,sub_div,ite_div,zero_div]

theorem meets (conn : Connected G) (p : V → ℝ) (hp : Harmonic G s t p) :
    let C := flux G (current G p) s
    let f := fun i => current G p i / C
    0 < C ∧ P G p = C ∧ Flow G s t f 1 ∧ Q G f = 1/C ∧ 1/Q G f = P G p := by
  let C := flux G (current G p) s
  have a : P G p = C := by
    have eq := line G s t (current G p) C ⟨rfl,hp.2.2⟩ p
    simpa only [P,current,pow_two,← mul_assoc,hp.1,hp.2.1,sub_zero,mul_one] using eq
  have pos : 0 < C := a ▸ positive G s t conn p hp.1 hp.2.1
  have b : Q G (fun i => current G p i/C) = 1/C := by
    calc
      _ = P G p/C^2 := by
        unfold Q P
        rw [sum_div]
        apply sum_congr rfl
        intro i _
        unfold current
        have := G.pos i
        field_simp
      _ = 1/C := by rw [a]; field_simp
  refine ⟨pos,a,⟨?_,?_⟩,b,?_⟩
  · rw [scale]
    exact div_self pos.ne'
  · intro v vs vt
    rw [scale,hp.2.2 v vs vt,zero_div]
  · change 1 / Q G (fun i => current G p i/C) = P G p
    rw [b,a,one_div,one_div,inv_inv]

omit [Fintype V] in
lemma localMean (p : V → ℝ) (v : V)
    (incident : ∃ i, G.l i = v ∨ G.r i = v) :
    flux G (current G p) v = 0 ↔
    p v = (∑ i, ((if G.l i = v then G.w i * p (G.r i) else 0) +
      (if G.r i = v then G.w i * p (G.l i) else 0))) /
      (∑ i, ((if G.l i = v then G.w i else 0) + (if G.r i = v then G.w i else 0))) := by
  let w := fun i => (if G.l i = v then G.w i else 0) + (if G.r i = v then G.w i else 0)
  have pos : 0 < ∑ i, w i := by
    obtain ⟨i,hi⟩ := incident
    refine sum_pos' ?_ ⟨i,mem_univ _,?_⟩
    · intro j _
      have h := G.pos j
      unfold w
      split_ifs <;> linarith
    · have h := G.pos i
      unfold w
      rcases hi with a|a <;> rw [a] <;> split_ifs <;> first | contradiction | linarith
  rw [eq_div_iff pos.ne',← sub_eq_zero (a := p v * _),mul_sum,←sum_sub_distrib]
  apply Iff.of_eq
  congr 1
  unfold flux
  apply sum_congr rfl
  intro i _
  unfold current drop w
  split_ifs with a b b
  · rw [a,b]; ring
  · rw [a]; ring
  · rw [b]; ring
  · ring

end
end Arche.Lessons.Astra.LevelsAboveTreatises.BestNet
