import PaperB

/- Appendix B, lines 2982–2995. Independent analysis inputs:
   (i) C⁰ mapping-space omega lemma (Abraham–Marsden–Ratiu, Manifolds,
       Tensor Analysis, and Applications, Omega Lemma, order zero);
   (ii) smooth uniform contraction principle (Banach implicit function
       theorem for x−T(p,x), with its inverse given by a Neumann series);
   (iii) Teschl, Ordinary Differential Equations and Dynamical Systems,
       Thm 2.11, applied locally at an arbitrary initial time.
   No input concerns a metric, boundary value problem or minimization.
   J below is a compact real interval. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge.BVP
open Set Metric Filter
open scoped Topology RealInnerProductSpace ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

/-- Two path arguments are used to avoid an isomorphism of path spaces.
The conclusion applies to any function realizing the substitution locally. -/
def PathOmega : Prop :=
  ∀ {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {r : ℕ} (p : E) (x v : E → C(↥J,X)) (u : E → ℝ)
    (f : (X × ℝ) × X → Y) (h : E → C(↥J,Y)),
    NearC r x p → NearC r v p → NearC r u p →
    (∀ t : ↥J, NearC r f ((x p t,u p),v p t)) →
    (∀ᶠ q in 𝓝 p, ∀ t : ↥J, h q t = f ((x q t,u q),v q t)) →
    NearC r h p

def SmoothContraction : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r : ℕ} (I : Set ℝ) (D : Set E) (T : ℝ × E → E) (w : ℝ → E)
    (c : ℝ), 1 ≤ r → IsOpen I → IsOpen D → 0 ≤ c → c < 1 →
    (∀ u ∈ I, ∀ a ∈ D, NearC r T (u,a)) →
    (∀ u ∈ I, ∀ a ∈ D, ∀ b ∈ D, ‖T (u,a) - T (u,b)‖ ≤ c * ‖a-b‖) →
    (∀ u ∈ I, w u ∈ D ∧ T (u,w u) = w u) → ∀ u ∈ I, NearC r w u

def SmoothInitialValue : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} (f : (X × ℝ) × X → X) (x v : ℝ → ℝ → X) (t u : ℝ),
    1 ≤ r → NearC r f ((x t u,u),v t u) → NearC r (x t) u → NearC r (v t) u →
    (∀ᶠ q in 𝓝 (t,u), HasDerivAt (fun s => x s q.2) (v q.1 q.2) q.1 ∧
      HasDerivAt (fun s => v s q.2) (f ((x q.1 q.2,q.2),v q.1 q.2)) q.1) →
    NearC r (track x) (t,u) ∧ NearC r (track v) (t,u)

variable {M : MetricFamily} {r : ℕ} {z y : Plane}

def spatialD (M : MetricFamily) (p : Plane × ℝ) :=
  (fderiv ℝ (Function.uncurry M) p).comp (ContinuousLinearMap.inl ℝ Plane ℝ)

theorem spatialD_eq (p : Plane × ℝ) (hp : NearC (r+1) (Function.uncurry M) p) :
    fderiv ℝ (familyAt M p.2) p.1 = spatialD M p := by
  have hi : HasFDerivAt (fun x : Plane => (x,p.2))
      (ContinuousLinearMap.inl ℝ Plane ℝ) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const _ _)
  exact ((hp.diff (by omega)).hasFDerivAt.comp p.1 hi).fderiv

def acceleration (M : MetricFamily) (p : (Plane × ℝ) × Plane) :=
  accel (familyAt M p.1.2) p.1.1 p.2

theorem acceleration_regular (p : Plane × ℝ) (v : Plane)
    (hp : NearC (r+1) (Function.uncurry M) p) (hn : M p.1 p.2 ≠ 0) :
    NearC r (acceleration M) (p,v) := by
  let g := Function.uncurry M
  have hg : NearC r g p := hp.mono (by omega)
  have nz : ∀ᶠ q in 𝓝 p, g q ≠ 0 :=
    hg.at_point.continuousAt.tendsto.eventually (isOpen_compl_singleton.mem_nhds (show g p ∈ ({0} : Set ℝ)ᶜ from hn))
  have hforce : NearC r (fun q : Plane × ℝ => Virial.force (familyAt M q.2) q.1) p := by
    have haux : NearC r (fun q => Virial.riesz ((1/g q) • spatialD M q)) p := by
      filter_upwards [hp,hg,nz] with q hq hq' hq0
      have hd : ContDiffAt ℝ r (fderiv ℝ g) q := hq.fderiv_right (by exact_mod_cast (show r + 1 ≤ r + 1 from le_rfl))
      have hs : ContDiffAt ℝ r (spatialD M) q := hd.clm_comp contDiffAt_const
      have hc : ContDiff ℝ r Virial.riesz :=
        (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
      exact hc.contDiffAt.comp q ((contDiffAt_const.div hq' hq0).smul hs)
    apply haux.congr
    filter_upwards [hp.around] with q hq
    unfold Virial.force
    rw [spatialD_eq q hq]
    <;> rfl
  have hf : NearC r (fun q : (Plane × ℝ) × Plane =>
      Virial.force (familyAt M q.1.2) q.1.1) (p,v) :=
    NearC.comp (f := @Prod.fst (Plane × ℝ) Plane) (x := (p,v))
      (g := fun q : Plane × ℝ => Virial.force (familyAt M q.2) q.1)
      hforce (NearC.of_contDiff contDiff_fst (p,v))
  filter_upwards [hf] with q hq
  have hv : ContDiffAt ℝ r (@Prod.snd (Plane × ℝ) Plane) q := contDiffAt_snd
  exact (((hv.inner ℝ hv).div_const 2).smul hq).sub ((hv.inner ℝ hq).smul hv)

def anchor : ↥J := ⟨1, by constructor <;> norm_num⟩
def resetMap : Space →L[ℝ] Space :=
  integ - (ContinuousLinearMap.const ℝ (↥J) : Plane →L[ℝ] Space).comp
    ((ContinuousMap.evalCLM ℝ anchor : Space →L[ℝ] Plane).comp (integ.comp integ))

def base (z y : Plane) : Space :=
  ⟨fun t => chord z y t, by unfold chord; fun_prop⟩
def pathX (z y : Plane) (p : ℝ × Space) : Space := base z y + integ p.2
def pathV (z y : Plane) (p : ℝ × Space) : Space := ContinuousMap.const _ (y-z) + p.2

def raw (M : MetricFamily) (z y : Plane) (p : ℝ × Space) : Space := by
  classical
  let f := fun t : ↥J => acceleration M ((pathX z y p t,p.1),pathV z y p t)
  exact if h : Continuous f then ⟨f,h⟩ else 0

def D : Set Space := Metric.ball 0 (1/24)

theorem raw_eq {u : ℝ} (h : SmallField (familyAt M u))
    (hz : z ∈ K) (hy : y ∈ K) (a : Ball) :
    raw M z y (u,a) = rhs h hz hy a := by
  have he : (fun t : ↥J => acceleration M ((pathX z y (u,a) t,u),pathV z y (u,a) t)) =
      (fun t : ↥J => accel (familyAt M u) (pos z y a t) (vel z y a t)) := by
    funext t
    unfold vel
    rw [cut_eq t.property] <;> rfl
  unfold raw
  dsimp only
  have hc := Small_cont h hz hy a
  rw [← he] at hc
  rw [dif_pos hc]
  exact ContinuousMap.ext (congrFun he)

theorem raw_formula {u : ℝ} {a : Space} (h : SmallField (familyAt M u))
    (hz : z ∈ K) (hy : y ∈ K) (ha : a ∈ D) (t : ↥J) :
    raw M z y (u,a) t = acceleration M ((pathX z y (u,a) t,u),pathV z y (u,a) t) := by
  let b : Ball := ⟨a,ball_subset_closedBall ha⟩
  have h1 := raw_eq h hz hy b
  change raw M z y (u,b) t = _
  rw [h1]
  change accel (familyAt M u) (pos z y b t) (y-z + b.val (cut ↑t)) = _
  rw [cut_eq t.property] <;> rfl

theorem fixed_path (ho : PathOmega) (hi : SmoothContraction)
    (hr : 2 ≤ r) (hM : WindowC (r+1) M) (hf : NearFlat (1/1024) M)
    (hz : z ∈ K) (hy : y ∈ K) (w : ℝ → Ball)
    (hw : ∀ u : ℝ, ∀ hu : u ∈ Window,
      reset (rhs (NearFlat.small hr hf hM hu) hz hy (w u)) = (w u : Space)) :
    ∀ u ∈ Window, NearC r (fun v => (w v : Space)) u := by
  let T := fun p => resetMap (raw M z y p)
  refine hi (r:=r) Window D T (fun v => (w v : Space)) (1/8) (by omega) isOpen_Ioo isOpen_ball
    (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro u hu a ha
    let b : Ball := ⟨a,ball_subset_closedBall ha⟩
    have hs : SmallField (familyAt M u) := NearFlat.small hr hf hM hu
    have hX : ContDiff ℝ r (pathX z y) :=
      contDiff_const.add (integ.contDiff.comp contDiff_snd)
    have hV : ContDiff ℝ r (pathV z y) := contDiff_const.add contDiff_snd
    apply NearC.comp (g:=resetMap) (f:=raw M z y)
      (NearC.of_contDiff resetMap.contDiff _)
    refine ho (u,a) (pathX z y) (pathV z y) Prod.fst (acceleration M) _
      (NearC.of_contDiff hX _) (NearC.of_contDiff hV _) (NearC.of_contDiff contDiff_fst _) ?_ ?_
    · intro t
      have hx : pathX z y (u,a) t ∈ U := pos_inside hz hy b t
      exact acceleration_regular _ _ (hM _ hx u hu)
        (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hs.pos _ hx)))
    · have hopen : IsOpen (Window ×ˢ D) := isOpen_Ioo.prod isOpen_ball
      filter_upwards [hopen.mem_nhds (show (u,a) ∈ Window ×ˢ D from ⟨hu,ha⟩)] with q hq
      exact raw_formula (NearFlat.small hr hf hM hq.1) hz hy hq.2
  · intro u hu a ha b hb
    let x : Ball := ⟨a,ball_subset_closedBall ha⟩
    let y' : Ball := ⟨b,ball_subset_closedBall hb⟩
    have hs := NearFlat.small hr hf hM hu
    change ‖reset (raw M z y (u,x)) - reset (raw M z y (u,y'))‖ ≤
      1/8 * ‖(x:Space)-y'‖
    rw [raw_eq hs hz hy x,raw_eq hs hz hy y',reset_sub]
    exact (reset_le _).trans (by linarith [rhs_change hs hz hy x y',norm_nonneg ((x:Space)-y')])
  · intro u hu
    have hs := NearFlat.small hr hf hM hu
    refine ⟨?_,?_⟩
    · rw [D,mem_ball,dist_zero_right,← hw u hu]
      exact (reset_le _).trans_lt (by linarith [rhs_le hs hz hy (w u)])
    · change reset (raw M z y (u,w u)) = _
      rw [raw_eq hs hz hy (w u)]
      exact hw u hu

theorem regularity (ho : PathOmega) (hi : SmoothContraction) (hd : SmoothInitialValue) :
    FixedRegularity := by
  intro r M hr hM hf z y hz hy _ w hw
  have hpath := fixed_path ho hi hr hM hf hz hy w hw
  let X := fun t u => pos z y (w u) t
  let V := fun t u => vel z y (w u) t
  have hXV (t : ℝ) (ht : t ∈ seg) (u : ℝ) (hu : u ∈ Window) :
      NearC r (track X) (t,u) ∧ NearC r (track V) (t,u) := by
    let t' : ↥J := ⟨t,insideJ ht⟩
    have hx : X t u ∈ U := pos_inside hz hy (w u) t'
    have hs := NearFlat.small hr hf hM hu
    have hA := acceleration_regular _ (V t u) (hM _ hx u hu)
      (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hs.pos _ hx)))
    refine hd (r:=r) (acceleration M) X V t u (by omega) hA ?_ ?_ ?_
    · let L : Space →L[ℝ] Plane := (ContinuousMap.evalCLM ℝ t').comp integ
      have hc : ContDiff ℝ r (fun a : Space => chord z y t + L a) :=
        contDiff_const.add L.contDiff
      exact (NearC.of_contDiff hc _).comp (hpath u hu)
    · let L : Space →L[ℝ] Plane := ContinuousMap.evalCLM ℝ (cut t)
      have hc : ContDiff ℝ r (fun a : Space => y-z + L a) := contDiff_const.add L.contDiff
      exact (NearC.of_contDiff hc _).comp (hpath u hu)
    · let O := Ioo (-1/32:ℝ) (33/32)
      have ht' : t ∈ O := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have hO : IsOpen (O ×ˢ Window) := isOpen_Ioo.prod isOpen_Ioo
      filter_upwards [hO.mem_nhds (show (t,u) ∈ O ×ˢ Window from ⟨ht',hu⟩)] with q hq
      refine ⟨pos_deriv z y (w q.2) q.1,?_⟩
      let f := rhs (NearFlat.small hr hf hM hq.2) hz hy (w q.2)
      have he : (w q.2 : Space) = reset f := (hw q.2 hq.2).symm
      have h1 := ((anti_deriv f q.1).sub_const (mean (integ f))).const_add (y-z)
      have h2 : f (cut q.1) = acceleration M ((X q.1 q.2,q.2),V q.1 q.2) := by
        rw [cut_eq (Ioo_subset_Icc_self hq.1)] <;> rfl
      rw [h2] at h1
      apply h1.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hq.1] with s hs'
      change y-z + (w q.2 : Space) (cut s) = _
      rw [he,cut_eq (Ioo_subset_Icc_self hs')] <;> rfl
  refine ⟨fun t ht u hu => (hXV t ht u hu).1,?_⟩
  intro t ht u hu
  obtain ⟨hx,hv⟩ := hXV t ht u hu
  have hx' : X t u ∈ U := pos_inside hz hy (w u) ⟨t,insideJ ht⟩
  have hp : NearC r (fun q : Time => (track X q,q.2)) (t,u) :=
    hx.pair (NearC.of_contDiff contDiff_snd _)
  have hm := NearC.comp (x := (t,u)) (f := fun q : Time => (track X q,q.2))
    (g := Function.uncurry M) ((hM _ hx' u hu).mono (show r ≤ r+1 by omega)) hp
  filter_upwards [hm,hv] with q hq hq'
  exact hq.smul hq'

theorem affine_from_analysis (ho : PathOmega) (hi : SmoothContraction)
    (hd : SmoothInitialValue) : AffineDisk :=
  affine_of_regular (regularity ho hi hd)

end Helmholtz.Concentration.BTwo.Ge.BVP
end


noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Helmholtz.P1S5Flow
open Helmholtz.Simple (PaperConcentration)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Concentration.BTwo.Ge.BVP

theorem concentration_from_analysis (ho : PathOmega) (hi : SmoothContraction)
    (hd : SmoothInitialValue) {B e β : ℝ} {l : ℕ}
    (hb : 1 ≤ B) (hm : 5 ≤ (l:ℝ)+β) (hβ : 0 < β) (hv : β ≤ 1) (he : 0 < e) :
    PaperConcentration (boundaryMeasure B) (smallClass l β e) twoSize
      (arcDistance B) ((l:ℝ)+β) :=
  concentration_of_regular_evaluation (regularity ho hi hd) hb hm hβ hv he
end Helmholtz.Concentration.P1S5Geometry
end
