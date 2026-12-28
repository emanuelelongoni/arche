import Arche.Lessons.RiemannSurfaces.Shared

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Atlas
open Arche.Lessons.RiemannSurfaces.Shared OnePoint Set
noncomputable section

abbrev P := ℂ × ℂ
abbrev Z := ℂ × (ℕ → OnePoint ℂ)

/-- Chart k has the book's index k+1. Include λ₀ = 1/B and λₙ = A. -/
def patch (k : ℕ) (p : P) : Z :=
  (p.1*p.2, fun i => if i ≤ k then flip ((p.2 * (p.1*p.2)^(k-i) : ℂ) : OnePoint ℂ)
     else ((p.1 * (p.1*p.2)^(i-k-1) : ℂ) : OnePoint ℂ))

def Y (n : ℕ) := {z : Z | ∃ k < n, ∃ p, patch k p = z}

def coords (k : ℕ) (z : Z) := (finChart (z.2 (k+1)), infChart (z.2 k))
def domain (k : ℕ) := {z : Z | z.2 (k+1) ≠ ∞ ∧ z.2 k ≠ ((0 : ℂ) : OnePoint ℂ)}

lemma continuous_patch (k : ℕ) : Continuous (patch k) := by
  refine Continuous.prodMk (by fun_prop) (continuous_pi fun i => ?_)
  split
  · exact continuous_flip.comp (continuous_coe.comp (by fun_prop))
  · exact continuous_coe.comp (by fun_prop)

lemma open_domain (k : ℕ) : IsOpen (domain k) :=
  (isOpen_ne_fun ((continuous_apply _).comp continuous_snd) continuous_const).inter
    (isOpen_ne_fun ((continuous_apply _).comp continuous_snd) continuous_const)

lemma continuous_coords (k : ℕ) : ContinuousOn (coords k) (domain k) := by
  refine ContinuousOn.prodMk (finChart.continuousOn.comp
    ((continuous_apply _).comp continuous_snd).continuousOn ?_)
    (infChart.continuousOn.comp ((continuous_apply _).comp continuous_snd).continuousOn ?_)
  · intro z hz; simpa using hz.1
  · intro z hz; simpa using hz.2

@[simp] lemma rightcoord (k : ℕ) (p : P) : (patch k p).2 (k+1) = (p.1 : OnePoint ℂ) := by
  simp [patch]

@[simp] lemma leftcoord (k : ℕ) (p : P) : (patch k p).2 k = flip (p.2 : OnePoint ℂ) := by
  simp [patch]

@[simp] lemma recover (k : ℕ) (p : P) : coords k (patch k p) = p := by
  simp [coords, infChart_apply, Arche.Lessons.RiemannSurfaces.Shared.flip_flip]

lemma inside (k : ℕ) (p : P) : patch k p ∈ domain k := by
  simp only [domain, mem_ofPred_eq, rightcoord, leftcoord]
  refine ⟨coe_ne_infty _,fun h => ?_⟩
  have := congrArg Arche.Lessons.RiemannSurfaces.Shared.flip h
  rw [Arche.Lessons.RiemannSurfaces.Shared.flip_flip, flip_zero] at this
  exact coe_ne_infty _ this

lemma step (k : ℕ) (a b : ℂ) (ha : a ≠ 0) :
    patch k (a,b) = patch (k+1) (a^2*b,a⁻¹) := by
  have e : a^2*b*a⁻¹ = a*b := by field_simp
  apply Prod.ext e.symm
  funext i
  simp only [patch,e]
  by_cases h : i ≤ k
  · rw [ite_eq_left h, ite_eq_left (by omega : i ≤ k+1), show k+1-i = k-i+1 by omega, pow_succ]
    congr 2
    field_simp
  by_cases h' : i = k+1
  · subst i
    simp [flip_coe (inv_ne_zero ha)]
  rw [ite_eq_right h, ite_eq_right (by omega : ¬ i ≤ k+1), show i-k-1 = i-(k+1)-1+1 by omega, pow_succ]
  congr 1
  ring

lemma inverse {n : ℕ} (i : ℕ) {z : Z} (hz : z ∈ Y n) (h : z ∈ domain i) :
    patch i (coords i z) = z := by
  obtain ⟨k,hk,⟨a,b⟩,rfl⟩ := hz
  clear hk n
  induction dist : (i-k)+(k-i) using Nat.strong_induction_on generalizing k a b with
  | ind d ih =>
    rcases lt_trichotomy k i with lt|rfl|gt
    · have ha : a ≠ 0 := by
        intro e
        apply h.2
        simp [patch, not_le.mpr lt,e]
      rw [step k a b ha] at h ⊢
      exact ih _ (by omega : i-(k+1)+(k+1-i) < d) _ _ _ h rfl
    · rw [recover]
    · have hb : b ≠ 0 := by
        intro e
        apply h.1
        simp [patch, show i+1 ≤ k by omega,e]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      have back : patch (j+1) (a,b) = patch j (b⁻¹,a*b^2) := by
        rw [step j _ _ (inv_ne_zero hb), inv_inv, show (b⁻¹)^2*(a*b^2) = a by field_simp]
      rw [back] at h ⊢
      exact ih _ (by omega : i-j+(j-i) < d) _ _ _ h rfl


lemma overlap (i k : ℕ) (p : P) (h : patch k p ∈ domain i) :
    DifferentiableAt ℂ (coords i ∘ patch k) p := by
  rcases lt_trichotomy i k with lt|rfl|gt
  · let f := fun q : P => q.2 * (q.1*q.2)^(k-(i+1))
    have nz : f p ≠ 0 := by
      intro he
      apply h.1
      simp only [patch, ite_eq_left (show i+1 ≤ k by omega), show p.2 * (p.1*p.2)^(k-(i+1)) = 0 from he, flip_zero]
    have df : Differentiable ℂ f := by unfold f; fun_prop
    have d : DifferentiableAt ℂ (fun q : P => ((f q)⁻¹,q.2 * (q.1*q.2)^(k-i))) p :=
      ((df p).inv nz).prodMk (by fun_prop)
    apply d.congr_of_eventuallyEq
    filter_upwards [df.continuous.continuousAt.eventually_ne nz] with q hq
    simp [coords, patch, show i+1 ≤ k by omega, lt.le, infChart_apply,
      Arche.Lessons.RiemannSurfaces.Shared.flip_flip, flip_coe (show q.2 * (q.1*q.2)^(k-(i+1)) ≠ 0 from hq), f]
  · have e : coords i ∘ patch i = id := funext (recover i)
    rw [e]; fun_prop
  · let f := fun q : P => q.1 * (q.1*q.2)^(i-k-1)
    have nz : f p ≠ 0 := by
      intro he
      apply h.2
      simp only [patch, ite_eq_right (not_le.mpr gt), show p.1 * (p.1*p.2)^(i-k-1) = 0 from he]
    have df : Differentiable ℂ f := by unfold f; fun_prop
    have d : DifferentiableAt ℂ (fun q : P => (q.1 * (q.1*q.2)^(i+1-k-1),(f q)⁻¹)) p :=
      DifferentiableAt.prodMk (by fun_prop) ((df p).inv nz)
    apply d.congr_of_eventuallyEq
    filter_upwards [df.continuous.continuousAt.eventually_ne nz] with q hq
    simp [coords, patch, not_le.mpr gt, show ¬ i+1 ≤ k by omega,
      infChart_coe (show q.1 * (q.1*q.2)^(i-k-1) ≠ 0 from hq), f]

def proj (n : ℕ) (z : Z) := (finChart (z.2 n), infChart (z.2 0), z.1)

lemma formula {n k : ℕ} (hk : k < n) (p : P) :
    proj n (patch k p) = (p.1*(p.1*p.2)^(n-k-1),p.2*(p.1*p.2)^k,p.1*p.2) := by
  simp [proj,patch,not_le.mpr hk,infChart_apply,Arche.Lessons.RiemannSurfaces.Shared.flip_flip]


lemma endpoints {n : ℕ} {z : Z} (hz : z ∈ Y n) :
    z.2 n = ((proj n z).1 : OnePoint ℂ) ∧
    z.2 0 = Arche.Lessons.RiemannSurfaces.Shared.flip ((proj n z).2.1 : OnePoint ℂ) := by
  obtain ⟨k,hk,p,rfl⟩ := hz
  rw [formula hk]; simp [patch,not_le.mpr hk]

lemma continuous_proj (n : ℕ) : ContinuousOn (proj n) (Y n) := by
  refine ContinuousOn.prodMk (finChart.continuousOn.comp
    ((continuous_apply _).comp continuous_snd).continuousOn ?_) (ContinuousOn.prodMk
    (infChart.continuousOn.comp ((continuous_apply _).comp continuous_snd).continuousOn ?_)
    continuous_fst.continuousOn)
  · intro z hz
    change z.2 n ∈ finChart.source
    rw [(endpoints hz).1, finChart_source]
    exact coe_ne_infty _
  · intro z hz
    change z.2 0 ∈ infChart.source
    rw [(endpoints hz).2, infChart_source]
    intro h
    change Arche.Lessons.RiemannSurfaces.Shared.flip _ = ((0 : ℂ) : OnePoint ℂ) at h
    have := congrArg Arche.Lessons.RiemannSurfaces.Shared.flip h
    rw [Arche.Lessons.RiemannSurfaces.Shared.flip_flip, flip_zero] at this
    exact coe_ne_infty _ this

lemma bounded {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hr : 1 ≤ R) {z : Z} (hz : z ∈ Y n)
    (h : ‖proj n z‖ ≤ R) : ∃ k < n, ∃ p : P, ‖p‖ ≤ R ∧ patch k p = z := by
  classical
  let good := fun i : ℕ => i+1 = n ∨ ∃ a : ℂ, z.2 (i+1) = (a : OnePoint ℂ) ∧ ‖a‖ ≤ 1
  have ex : ∃ i, good i := ⟨n-1,Or.inl (by omega)⟩
  let k := Nat.find ex
  have hk : k < n := by
    have : k ≤ n-1 := Nat.find_min' ex (Or.inl (by omega))
    omega
  have ha : ∃ a : ℂ, z.2 (k+1) = (a : OnePoint ℂ) ∧ ‖a‖ ≤ R := by
    rcases (show good k from Nat.find_spec ex) with e | ⟨a,e,le⟩
    · exact ⟨_, e.symm ▸ (endpoints hz).1, (norm_fst_le _).trans h⟩
    · exact ⟨a,e,le.trans hr⟩
  have hb : ∃ b : ℂ, z.2 k = Arche.Lessons.RiemannSurfaces.Shared.flip (b : OnePoint ℂ) ∧ ‖b‖ ≤ R := by
    by_cases zero : k = 0
    · rw [zero]; exact ⟨_, (endpoints hz).2, (norm_fst_le _).trans ((norm_snd_le _).trans h)⟩
    induction e : z.2 k using OnePoint.rec with
    | infty => exact ⟨0,flip_zero.symm, by simp; linarith⟩
    | coe x =>
      have big : 1 < ‖x‖ := by
        by_contra! le
        exact Nat.find_min ex (show k-1 < k by omega)
          (Or.inr ⟨x,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)],le⟩)
      have nz : x ≠ 0 := by intro hx; simp [hx] at big; linarith
      exact ⟨x⁻¹, by rw [flip_coe (inv_ne_zero nz), inv_inv],
        by rw [norm_inv]; exact (inv_le_one_of_one_le₀ big.le).trans hr⟩
  obtain ⟨a,ea,la⟩ := ha
  obtain ⟨b,eb,lb⟩ := hb
  have mem : z ∈ domain k := by
    have t := inside k (a,b)
    simp only [domain, mem_ofPred_eq, leftcoord, rightcoord, ea, eb] at t ⊢
    exact t
  refine ⟨k,hk,coords k z,?_,inverse k hz mem⟩
  simp [coords,ea,eb,infChart_apply,Arche.Lessons.RiemannSurfaces.Shared.flip_flip,Prod.norm_def,la,lb]


lemma proper {n : ℕ} (hn : 2 ≤ n) (K : Set (ℂ × ℂ × ℂ)) (hK : IsCompact K) :
    IsCompact (Y n ∩ proj n ⁻¹' K) := by
  obtain ⟨R,hr⟩ := hK.isBounded.exists_norm_le
  let T := ⋃ k : Fin n, patch k '' Metric.closedBall (0 : P) (max 1 R)
  have tc : IsCompact T := isCompact_iUnion fun k =>
    (isCompact_closedBall _ _).image (continuous_patch _)
  have ty : T ⊆ Y n := by
    intro z hz
    obtain ⟨k,p,_,rfl⟩ := mem_iUnion.mp hz
    exact ⟨k,k.isLt,p,rfl⟩
  have eq : Y n ∩ proj n ⁻¹' K = T ∩ proj n ⁻¹' K := by
    refine le_antisymm (fun z hz => ⟨?_,hz.2⟩) (inter_subset_inter_left _ ty)
    obtain ⟨k,hk,p,lp,e⟩ := bounded hn (le_max_left 1 R) hz.1
      ((hr _ hz.2).trans (le_max_right _ _))
    exact mem_iUnion.mpr ⟨⟨k,hk⟩,p,by simpa using lp,e⟩
  rw [eq]
  let : CompactSpace T := isCompact_iff_compactSpace.mp tc
  have cl := hK.isClosed.preimage (continuousOn_iff_continuous_domRestrict.mp ((continuous_proj n).mono ty))
  rw [show T ∩ proj n ⁻¹' K = Subtype.val '' (T.domRestrict (proj n) ⁻¹' K) by
    ext z; constructor
    · exact fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩]
  exact cl.isCompact.image continuous_subtypeVal

lemma equation {n : ℕ} {z : Z} (hz : z ∈ Y n) :
    (proj n z).1 * (proj n z).2.1 = (proj n z).2.2 ^ n := by
  obtain ⟨k,hk,⟨a,b⟩,rfl⟩ := hz
  rw [formula hk]; dsimp
  calc
    _ = (a*b)^((n-k-1)+k+1) := by rw [pow_succ,pow_add]; ring
    _ = _ := by congr 1; omega



abbrev Triple := ℂ × ℂ × ℂ
def onA (q : Triple) : P := (q.1,q.2.2/q.1)
def onB (q : Triple) : P := (q.2.2/q.2.1,q.2.1)

lemma inA {n : ℕ} (hn : 2 ≤ n) {z : Z} (hz : z ∈ Y n) (ha : (proj n z).1 ≠ 0) :
    patch (n-1) (onA (proj n z)) = z := by
  have dom : z ∈ domain (n-1) := by
    constructor
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ n), (endpoints hz).1]
      exact coe_ne_infty _
    obtain ⟨k,hk,p,rfl⟩ := hz
    by_cases h : k = n-1
    · subst k; exact (inside _ _).2
    rw [formula hk] at ha
    dsimp at ha
    simp only [patch, ite_eq_right (by omega : ¬ n-1 ≤ k), ne_eq, coe_eq_coe]
    intro e
    apply ha
    rw [show n-k-1 = n-1-k-1+1 by omega, pow_succ, ← mul_assoc, e, zero_mul]
  have hi := inverse _ hz dom
  generalize coords (n-1) z = p at hi
  subst z
  rw [formula (by omega : n-1 < n)]
  simp only [onA,show n-(n-1)-1 = 0 by omega,pow_zero,mul_one]
  rw [formula (by omega : n-1 < n)] at ha
  simp only [show n-(n-1)-1 = 0 by omega,pow_zero,mul_one] at ha
  rw [mul_div_cancel_left₀ _ ha]

lemma inB {n : ℕ} (hn : 2 ≤ n) {z : Z} (hz : z ∈ Y n) (hb : (proj n z).2.1 ≠ 0) :
    patch 0 (onB (proj n z)) = z := by
  have dom : z ∈ domain 0 := by
    constructor
    · obtain ⟨k,hk,p,rfl⟩ := hz
      by_cases h : k = 0
      · subst k; exact (inside _ _).1
      rw [formula hk] at hb
      dsimp at hb
      have nz : p.2*(p.1*p.2)^(k-1) ≠ 0 := by
        intro e
        apply hb
        rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ, ← mul_assoc,e,zero_mul]
      simp only [patch, ite_eq_left (by omega : 0+1 ≤ k), flip_coe nz]
      exact coe_ne_infty _
    · rw [(endpoints hz).2, flip_coe hb]
      exact fun he => inv_ne_zero hb (coe_eq_coe.mp he)
  have hi := inverse _ hz dom
  generalize coords 0 z = p at hi
  subst z
  rw [formula (by omega : 0 < n)] at hb ⊢
  simp only [onB,pow_zero,mul_one] at hb ⊢
  rw [mul_div_cancel_right₀ _ hb]


lemma fibre {n : ℕ} (hn : 2 ≤ n) (q : Triple) (rel : q.1*q.2.1 = q.2.2^n)
    (nz : q ≠ 0) : ∃! z : Z, z ∈ Y n ∧ proj n z = q := by
  obtain ⟨a,b,c⟩ := q
  change a*b = c^n at rel
  by_cases ha : a ≠ 0
  · refine ⟨patch (n-1) (onA (a,b,c)), ⟨⟨_,by omega,_,rfl⟩,?_⟩,?_⟩
    · rw [formula (by omega : n-1 < n)]
      simp only [onA,show n-(n-1)-1=0 by omega,pow_zero,mul_one,mul_div_cancel₀ _ ha]
      rw [div_mul_eq_mul_div, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n), ← rel,
        mul_div_cancel_left₀ _ ha]
    · rintro z ⟨h,hq⟩
      rw [← hq]
      exact (inA hn h (by rw [hq]; exact ha)).symm
  have hb : b ≠ 0 := by
    intro hz
    have hc : c = 0 := eq_zero_of_pow_eq_zero (by rw [← rel, hz, mul_zero] : c^n = 0)
    exact nz (by rw [not_ne_iff.mp ha,hz,hc]; rfl)
  refine ⟨patch 0 (onB (a,b,c)), ⟨⟨0,by omega,_,rfl⟩,?_⟩,?_⟩
  · rw [formula (by omega : 0 < n)]
    simp only [onB,pow_zero,mul_one,div_mul_cancel₀ _ hb, Nat.sub_zero]
    rw [div_mul_eq_mul_div, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n), ← rel,
      mul_div_cancel_right₀ _ hb]
  · rintro z ⟨h,hq⟩
    rw [← hq]
    exact (inB hn h (by rw [hq]; exact hb)).symm

lemma holo (k n : ℕ) (hk : k < n) :
    Differentiable ℂ (proj n ∘ patch k) := by
  simp only [Function.comp_def,formula hk]
  fun_prop



end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Atlas
