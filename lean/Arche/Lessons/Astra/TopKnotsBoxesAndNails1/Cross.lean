import Mathlib

noncomputable section
open Set Topology Filter
open scoped unitInterval
namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Cross

structure Point where
  u : ℝ
  v : ℝ
  z : ℝ

abbrev G := FreeGroup Bool
def a : G := FreeGroup.of true
def b : G := FreeGroup.of false
def high (x : Point) : G := if 1 < x.z then a else 1
def low (x : Point) : G := if x.z < -1 then b else 1
def first (x y : Point) : G :=
  if 0 < x.u ∨ 0 < y.u then (high x)⁻¹ * high y else 1
def second (x y : Point) : G :=
  if 0 < x.v ∨ 0 < y.v then (low x)⁻¹ * low y else 1
def edge (x y : Point) := first x y * second x y

def regular (x : Point) := (x.u ≠ 0 ∨ x.z ≠ 1) ∧ (x.v ≠ 0 ∨ x.z ≠ -1)
variable {X : Type} [TopologicalSpace X] {f : X → Point}

lemma localRatio (u z : X → ℝ) (hu : Continuous u) (hz : Continuous z)
    (p : X) (hp : u p ≠ 0 ∨ z p ≠ 1) (g : G) :
    ∃ k : X → G, ∀ᶠ q in 𝓝 (p,p), let x := q.1; let y := q.2;
        (if 0 < u x ∨ 0 < u y then
          (if 1 < z x then g else 1)⁻¹ * (if 1 < z y then g else 1) else 1) =
          (k x)⁻¹ * k y := by
  rcases hp with hp|hp
  · rcases lt_or_gt_of_ne hp with h|h
    · refine ⟨fun _ => 1, ?_⟩
      filter_upwards [continuousAt_fst.eventually (hu.continuousAt.eventually (gt_mem_nhds h)),continuousAt_snd.eventually (hu.continuousAt.eventually (gt_mem_nhds h))] with q hx hy
      simp [(show u q.1 < 0 from hx).not_gt, (show u q.2 < 0 from hy).not_gt]
    · refine ⟨fun x => if 1 < z x then g else 1, ?_⟩
      filter_upwards [continuousAt_fst.eventually (hu.continuousAt.eventually (lt_mem_nhds h)),continuousAt_snd.eventually (hu.continuousAt.eventually (lt_mem_nhds h))] with q hx hy
      simp [show 0 < u q.1 from hx]
  · rcases lt_or_gt_of_ne hp with h|h
    · refine ⟨fun _ => 1, ?_⟩
      filter_upwards [continuousAt_fst.eventually (hz.continuousAt.eventually (gt_mem_nhds h)),continuousAt_snd.eventually (hz.continuousAt.eventually (gt_mem_nhds h))] with q hx hy
      simp [(show z q.1 < 1 from hx).not_gt, (show z q.2 < 1 from hy).not_gt]
    · refine ⟨fun _ => 1, ?_⟩
      filter_upwards [continuousAt_fst.eventually (hz.continuousAt.eventually (lt_mem_nhds h)),continuousAt_snd.eventually (hz.continuousAt.eventually (lt_mem_nhds h))] with q hx hy
      simp [show 1 < z q.1 from hx, show 1 < z q.2 from hy]


lemma chartAt (hu : Continuous fun x => (f x).u) (hv : Continuous fun x => (f x).v)
    (hz : Continuous fun x => (f x).z) (p : X) (hp : regular (f p)) :
    ∃ k : X → G, ∀ᶠ q in 𝓝 (p,p), edge (f q.1) (f q.2) = (k q.1)⁻¹ * k q.2 := by
  rcases lt_or_ge 0 (f p).z with h|h
  · obtain ⟨k,hk⟩ := localRatio _ _ hu hz p hp.1 a
    have hz' := hz.continuousAt.eventually (lt_mem_nhds (show -1 < (f p).z by linarith))
    refine ⟨k, ?_⟩
    filter_upwards [hk, continuousAt_fst.eventually hz', continuousAt_snd.eventually hz'] with q he hx hy
    have dx : -1 < (f q.1).z := hx
    have dy : -1 < (f q.2).z := hy
    simpa [edge,first,second,low,high,dx.not_gt,dy.not_gt] using he
  · obtain ⟨k,hk⟩ := localRatio _ _ hv hz.neg p
      (hp.2.imp_right fun he hn => he (by change -(f p).z = 1 at hn; linarith)) b
    have hz' := hz.continuousAt.eventually (gt_mem_nhds (show (f p).z < 1 by linarith))
    refine ⟨k, ?_⟩
    filter_upwards [hk, continuousAt_fst.eventually hz', continuousAt_snd.eventually hz'] with q he hx hy
    have dx : (f q.1).z < 1 := hx
    have dy : (f q.2).z < 1 := hy
    simpa [edge,first,second,low,high,dx.not_gt,dy.not_gt,lt_neg] using he


def near (x y : Point) : Prop := (x.z < 1 ∧ y.z < 1) ∨ (-1 < x.z ∧ -1 < y.z)
abbrev Sq := I × I
structure Sheet (f : Sq → Point) : Prop where
  hu : Continuous fun x => (f x).u
  hv : Continuous fun x => (f x).v
  hz : Continuous fun x => (f x).z
  hr : ∀ x, regular (f x)

lemma patches (F : Fin 4 → Sq → Point) (h : ∀ i, Sheet (F i)) (p : Sq) :
    ∃ s : Set Sq, IsOpen s ∧ p ∈ s ∧ ∀ i, ∃ k : Sq → G, ∀ x ∈ s, ∀ y ∈ s,
      edge (F i x) (F i y) = (k x)⁻¹ * k y ∧ near (F i x) (F i y) := by
  choose k hk using fun i => chartAt (h i).hu (h i).hv (h i).hz p ((h i).hr p)
  have hn (i) : ∀ᶠ q in 𝓝 (p,p), near (F i q.1) (F i q.2) := by
    by_cases hp : (F i p).z < 1
    · have hh := (h i).hz.continuousAt.eventually (gt_mem_nhds hp)
      filter_upwards [continuousAt_fst.eventually hh,continuousAt_snd.eventually hh] with q hx hy
      exact .inl ⟨hx,hy⟩
    · have hh := (h i).hz.continuousAt.eventually
        (lt_mem_nhds (show -1 < (F i p).z by linarith))
      filter_upwards [continuousAt_fst.eventually hh,continuousAt_snd.eventually hh] with q hx hy
      exact .inr ⟨hx,hy⟩
  obtain ⟨s,hs,t,ht,he⟩ := mem_nhds_prod_iff.mp
    (eventually_all.mpr fun i => (hk i).and (hn i))
  obtain ⟨u,hu,ho,hp⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  exact ⟨u,ho,hp,fun i => ⟨k i,fun x hx y hy =>
    he (a := (x,y)) ⟨(hu hx).1,(hu hy).2⟩ i⟩⟩

def walk (x : ℕ → Point) : ℕ → G
  | 0 => 1
  | n+1 => walk x n * edge (x n) (x (n+1))

lemma telescope (x : ℕ → Point) (k : ℕ → G)
    (h : ∀ i, edge (x i) (x (i+1)) = (k i)⁻¹ * k (i+1)) (n : ℕ) :
    walk x n = (k 0)⁻¹ * k n := by
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [walk, ih, h]; group


lemma rectangle (x : ℕ → ℕ → Point)
    (h : ∀ i j, edge (x i j) (x (i+1) j) * edge (x (i+1) j) (x (i+1) (j+1)) =
      edge (x i j) (x i (j+1)) * edge (x i (j+1)) (x (i+1) (j+1))) (m n : ℕ) :
    walk (fun i => x i 0) m * walk (x m) n =
    walk (x 0) n * walk (fun i => x i n) m := by
  have strip (j l : ℕ) : walk (fun i => x i j) l * edge (x l j) (x l (j+1)) =
      edge (x 0 j) (x 0 (j+1)) * walk (fun i => x i (j+1)) l := by
    induction l with
    | zero => simp [walk]
    | succ l ih => rw [walk,walk.eq_2,mul_assoc,h,← mul_assoc,ih,mul_assoc]
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [walk.eq_2,← mul_assoc,ih,mul_assoc,strip,walk.eq_2,mul_assoc]


def inA (i : Fin 4) := i = 0 ∨ i = 1
def inB (i : Fin 4) := i = 1 ∨ i = 2
instance (i : Fin 4) : Decidable (inA i) := by unfold inA; infer_instance
instance (i : Fin 4) : Decidable (inB i) := by unfold inB; infer_instance

def part (i : Fin 4) (x : Point) :=
  (if inA i then high x else 1) * (if inB i then low x else 1)
structure Arc (i : Fin 4) (x : Point) : Prop where
  u : if inA i then 0 ≤ x.u else x.u ≤ 0
  v : if inB i then 0 ≤ x.v else x.v ≤ 0
  aboveZ : x.u = 0 → 1 < x.z
  belowZ : x.v = 0 → x.z < -1

lemma arcRatio {i : Fin 4} {x y : Point} (hx : Arc i x) (hy : Arc i y)
    (hn : near x y) : edge x y = (part i x)⁻¹ * part i y := by
  have ha : first x y = (if inA i then high x else 1)⁻¹ * (if inA i then high y else 1) := by
    have h := hx.u
    have k := hy.u
    unfold first
    by_cases e : inA i <;> simp [e] at h k ⊢
    · intro ex ey
      simp [high, hx.aboveZ (by grind), hy.aboveZ (by grind)]
    · simp [h.not_gt, k.not_gt]
  have hb : second x y = (if inB i then low x else 1)⁻¹ * (if inB i then low y else 1) := by
    have h := hx.v
    have k := hy.v
    unfold second
    by_cases e : inB i <;> simp [e] at h k ⊢
    · intro ex ey
      simp [low, hx.belowZ (by grind), hy.belowZ (by grind)]
    · simp [h.not_gt, k.not_gt]
  rw [edge,ha,hb]
  rcases hn with h|h
  · simp [part,high,h.1.not_gt,h.2.not_gt]
  · simp [part,low,h.1.not_gt,h.2.not_gt]


theorem obstruction (F : Fin 4 → Sq → Point) (h : ∀ i, Sheet (F i))
    (arc : ∀ i t, Arc i (F i (t,0)))
    (starts : ∀ i, if i = 0 ∨ i = 2 then (F i (0,0)).u = 0 else (F i (0,0)).v = 0)
    (join : ∀ i t, F i (1,t) = F (i+1) (0,t))
    (last : ∀ i t, F i (t,1) = F i (0,1)) : False := by
  choose s ho hp hk using patches F h
  obtain ⟨t, t0, mono, ⟨n,hn⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self ho
      (fun p _ => mem_iUnion.mpr ⟨p,hp p⟩)
  have tn := hn n le_rfl
  have step (j : ℕ) := mono (Nat.le_succ j)
  let w (i : Fin 4) := walk (fun j => F i (0,t j)) n
  have rect (i : Fin 4) :
      (part i (F i (0,0)))⁻¹ * part i (F i (1,0)) * w (i+1) = w i := by
    let x := fun j l => F i (t j,t l)
    have sq (j l : ℕ) : edge (x j l) (x (j+1) l) * edge (x (j+1) l) (x (j+1) (l+1)) =
        edge (x j l) (x j (l+1)) * edge (x j (l+1)) (x (j+1) (l+1)) ∧
        near (x j l) (x (j+1) l) := by
      obtain ⟨p,hs⟩ := sub j l
      obtain ⟨k,hk'⟩ := hk p i
      have h00 := hs (a := (t j,t l)) ⟨left_mem_Icc.mpr (step j),left_mem_Icc.mpr (step l)⟩
      have h10 := hs (a := (t (j+1),t l)) ⟨right_mem_Icc.mpr (step j),left_mem_Icc.mpr (step l)⟩
      have h01 := hs (a := (t j,t (l+1))) ⟨left_mem_Icc.mpr (step j),right_mem_Icc.mpr (step l)⟩
      have h11 := hs (a := (t (j+1),t (l+1))) ⟨right_mem_Icc.mpr (step j),right_mem_Icc.mpr (step l)⟩
      refine ⟨?_, (hk' _ h00 _ h10).2⟩
      unfold x
      rw [(hk' _ h00 _ h10).1, (hk' _ h10 _ h11).1, (hk' _ h00 _ h01).1, (hk' _ h01 _ h11).1]
      group
    have r := rectangle x (fun j l => (sq j l).1) n n
    rw [telescope _ (fun j => part i (x j 0)) (fun j =>
      arcRatio (by unfold x; rw [t0]; apply arc) (by unfold x; rw [t0]; apply arc) (sq j 0).2),
      telescope (fun j => x j n) (fun _ => 1) (by
        intro j
        simp [x,tn,last,edge,first,second])] at r
    simpa [x,t0,tn,join,w] using r


  have h0 := (arc 0 0).aboveZ (by simpa using starts 0)
  have h1 := (arc 1 0).belowZ (by simpa using starts 1)
  have h2 := (arc 2 0).aboveZ (by simpa using starts 2)
  have h3 := (arc 3 0).belowZ (by simpa using starts 3)
  have l1 : ¬ 1 < (F 1 (0,0)).z := by linarith
  have l2 : ¬ (F 2 (0,0)).z < -1 := by linarith
  have r0 := rect 0
  have r1 := rect 1
  have r2 := rect 2
  have r3 := rect 3
  norm_num [part,inA,inB,join,high,low,h0,h1,h2,h3,l1,l2,
    show (1:Fin 4)+1 = 2 by decide, show (2:Fin 4)+1 = 3 by decide,
    show (3:Fin 4)+1 = 0 by decide] at r0 r1 r2 r3
  have bad : a⁻¹ * b⁻¹ * a * b = 1 := by
    apply mul_right_cancel (b := w 0)
    rw [one_mul,mul_assoc,mul_assoc,mul_assoc,r3,r2,← mul_assoc b⁻¹,r1,r0,r3]
  have eq : FreeGroup.mk [(true,false),(false,false),(true,true),(false,true)] = 1 := bad
  have ee := congrArg FreeGroup.toWord eq
  rw [FreeGroup.toWord_mk,FreeGroup.toWord_one] at ee
  exact absurd ee (by decide)

end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Cross

