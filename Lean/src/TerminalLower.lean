import CloseRegular
import FinishB2Contraction
import WFB3FinishForward
import CnIncidentEquation
import CnPhysicalRows
import CnGrafTheorem
import HourDCanonical
import HourDConvention
import CnOutside
import B8Axis
import WFB3FinishCanonical
import FinishB4Prior
import HourAnnular
import InxClosure
import InxActualTail
import HourDSpectrum
import HourDifference
import CnOpticalFlow
import HourDOptics
import NextB3Symbol
import GeWKBHankelModel
import MainLower
import FinishB2Travel
import WFB3ArcMeasure
import WFB3ArcContinuity
import HourEAssembly
import Helmholtz.MainSimple
import HourEFlat
import HourDRegular
import FinishB4Family
import PeanoGlobal
import FinishB4Open
import FinishB4Small
import HourUpper
import FinishB4Rates
import FinishB1Launch
import NextB1Ready
import FinishB1Polar
import FinishB3Ready

-- review/B8/optimal/B8Path.lean
section

/- B8Omega.lean -/

/-! Appendix B. Ordinary real differentiability of substitution on the
compact parameter interval. The symbol need only be smooth near the
image of one path. No global extension, bounded derivatives or uniform
choice of a chart on the target are required. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge.BVP.Path
open Set Filter
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {x : C(↥J,X)} {n : ℕ}

def lift (f : X → Y) (x : C(↥J,X)) : C(↥J,Y) := by
  classical
  exact if h : Continuous (fun t => f (x t)) then ⟨_,h⟩ else 0

theorem apply_lift (h : ∀ t, NearC n f (x t)) (s : ↥J) : lift f x s = f (x s) := by
  have hc : Continuous (fun t => f (x t)) := continuous_iff_continuousAt.mpr
    fun t => (h t).at_point.continuousAt.comp x.continuous.continuousAt
  rw [lift,dif_pos hc]
  rfl

theorem tube (h : ∀ t, NearC n f (x t)) : ∀ᶠ y in 𝓝 x, ∀ t, NearC n f (y t) := by
  suffices ∀ᶠ y in 𝓝 x, ∀ t ∈ (univ : Set ↥J), NearC n f (y t) by simpa using this
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro t _
  have e : Continuous (fun p : C(↥J,X) × ↥J => p.1 p.2) := continuous_eval
  exact (e.tendsto (x,t)).eventually (h t).around

theorem continuous_lift (h : ∀ t, NearC 0 f (x t)) :
    ContDiffAt ℝ 0 (lift f) x := by
  apply contDiffAt_zero.mpr
  refine ⟨{y | ∀ t, NearC 0 f (y t)},tube h,?_⟩
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  have e : Continuous (fun p : C(↥J,X) × ↥J => p.1 p.2) := continuous_eval
  apply ContinuousOn.congr (f := fun p => f (p.1 p.2))
  · intro p hp
    exact ((hp.1 p.2).at_point.continuousAt.comp (f := fun p : C(↥J,X) × ↥J => p.1 p.2) e.continuousAt).continuousWithinAt
  · intro p hp
    exact apply_lift hp.1 p.2

def applyL (A : C(↥J,X →L[ℝ] Y)) : C(↥J,X) →L[ℝ] C(↥J,Y) where
  toFun u := ⟨fun t => A t (u t),A.continuous.clm_apply u.continuous⟩
  map_add' u v := by ext t; exact map_add (A t) _ _
  map_smul' a u := by ext t; exact map_smul (A t) _ _
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have e : Continuous (fun p : C(↥J,X) × ↥J => p.1 p.2) := continuous_eval
    exact (A.continuous.comp continuous_snd).clm_apply e

def pointwise : C(↥J,X →L[ℝ] Y) →L[ℝ] C(↥J,X) →L[ℝ] C(↥J,Y) :=
  LinearMap.mkContinuous
    {toFun := applyL (X:=X) (Y:=Y)
     map_add' := by intros; apply ContinuousLinearMap.ext; intro u; apply ContinuousMap.ext; intro t; rfl
     map_smul' := by intros; apply ContinuousLinearMap.ext; intro u; apply ContinuousMap.ext; intro t; rfl} 1 (by
       intro A
       rw [one_mul]
       refine (applyL A).opNorm_le_bound (norm_nonneg A) ?_
       intro u
       apply (ContinuousMap.norm_le _ (by positivity)).mpr
       intro t
       exact ((A t).le_opNorm (u t)).trans (mul_le_mul (A.norm_coe_le_norm _)
         (u.norm_coe_le_norm t) (norm_nonneg (u t)) (norm_nonneg A)))

theorem around_deriv (h : ∀ t, NearC (n+1) f (x t)) :
    ∀ t, NearC n (fderiv ℝ f) (x t) := by
  intro t
  filter_upwards [h t] with z hz
  exact hz.fderiv_right (by simp)

theorem lift_derivative (h : ∀ t, NearC (n+1) f (x t)) :
    HasFDerivAt (lift f) (pointwise (lift (fderiv ℝ f) x)) x := by
  apply HasFDerivAt.of_isLittleO
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro ε hε
  have hhalf : 0 < ε/2 := by positivity
  let P (y : C(↥J,X)) (s : ↥J) := ‖f (y s) - f (x s) -
    fderiv ℝ f (x s) (y s - x s)‖ ≤ ε*‖y s - x s‖
  have hP : ∀ᶠ y in 𝓝 x, ∀ s ∈ (univ : Set ↥J), P y s := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have hh := ((h t).at_point.hasStrictFDerivAt (by simp)).isLittleO.bound hhalf
    have e : Continuous (fun p : C(↥J,X) × ↥J => p.1 p.2) := continuous_eval
    have b : Continuous (fun p : C(↥J,X) × ↥J => x p.2) := x.continuous.comp continuous_snd
    have hh' := ((e.prodMk b).tendsto (x,t)).eventually hh
    have hd : ∀ᶠ p : C(↥J,X) × ↥J in 𝓝 (x,t),
        ‖fderiv ℝ f (x p.2) - fderiv ℝ f (x t)‖ < ε / 2 := by
      simpa only [Metric.mem_ball,dist_eq_norm,Function.comp_apply] using
        (((around_deriv h t).at_point.continuousAt.tendsto.comp (b.tendsto (x,t))).eventually
          (Metric.ball_mem_nhds _ hhalf))
    filter_upwards [hh',hd] with p hp hq
    let w := p.1 p.2 - x p.2
    let D := fderiv ℝ f (x p.2) - fderiv ℝ f (x t)
    have hT : ‖D w‖ ≤ ε / 2 * ‖w‖ :=
      (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hq.le (norm_nonneg _))
    change ‖f (p.1 p.2) - f (x p.2) - fderiv ℝ f (x t) w‖ ≤ ε/2 * ‖w‖ at hp
    unfold P
    have hsum := norm_sub_le (f (p.1 p.2) - f (x p.2) - fderiv ℝ f (x t) w) (D w)
    have hbd := hsum.trans (add_le_add hp hT)
    change ‖f (p.1 p.2) - f (x p.2) - fderiv ℝ f (x p.2) w‖ ≤ ε * ‖w‖
    rw [show ε * ‖w‖ = ε/2 * ‖w‖ + ε/2 * ‖w‖ by ring]
    unfold D at hbd
    rw [sub_apply, show f (p.1 p.2) - f (x p.2) - fderiv ℝ f (x t) w -
      (fderiv ℝ f (x p.2) w - fderiv ℝ f (x t) w) = f (p.1 p.2) - f (x p.2) - fderiv ℝ f (x p.2) w by abel] at hbd
    exact hbd
  filter_upwards [tube h,hP] with y hy hR
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖lift f y t - lift f x t - lift (fderiv ℝ f) x t (y t - x t)‖ ≤ ε * ‖y-x‖
  rw [apply_lift hy,apply_lift h,apply_lift (around_deriv h)]
  exact (hR t trivial).trans (mul_le_mul_of_nonneg_left ((y-x).norm_coe_le_norm t) hε.le)

theorem lift_smooth (h : ∀ t, NearC n f (x t)) : NearC n (lift f) x := by
  induction n generalizing Y with
  | zero =>
    filter_upwards [tube h] with y hy
    exact continuous_lift hy
  | succ n ih =>
    have hD := ih (around_deriv h)
    have hp : ContDiff ℝ n (pointwise (X:=X) (Y:=Y)) := ContinuousLinearMap.contDiff _
    have hL := NearC.comp (NearC.of_contDiff hp _) hD
    filter_upwards [tube h,hL] with y hy hD'
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    exact ⟨_,⟨_,tube hy,fun _ hz => lift_derivative hz⟩,hD'⟩

def pairL : (C(↥J,X) × C(↥J,Y)) →L[ℝ] C(↥J,X × Y) where
  toFun p := p.1.prodMk p.2
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (C(↥J,X) × C(↥J,Y)) × ↥J => (p.1.1 p.2,p.1.2 p.2))
    fun_prop

def constL : X →L[ℝ] C(↥J,X) where
  toFun := ContinuousMap.const _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst

theorem path_omega : PathOmega := by
  intro E _ _ _ X _ _ _ Y _ _ _ r p x v u f h hx hv hu hf hh
  have hc := NearC.comp (NearC.of_contDiff constL.contDiff _) hu
  have ha := NearC.comp (NearC.of_contDiff pairL.contDiff _) (hx.pair hc)
  have hb := NearC.comp (NearC.of_contDiff pairL.contDiff _) (ha.pair hv)
  have hd := NearC.comp (g:=lift f) (lift_smooth hf) hb
  apply hd.congr
  filter_upwards [hh,hb.at_point.continuousAt.tendsto.eventually (tube hf)] with q hq hz
  ext t
  rw [apply_lift hz t]
  exact hq t

#print axioms path_omega
end Helmholtz.Concentration.BTwo.Ge.BVP.Path
end

/- B8IVP.lean -/

/-! A local continuous-parameter version of the IVP principle used in
Appendix B. Rescaling [0,1] about the initial time makes the path
derivative of the implicit residual equal to the identity. No estimate
on solutions beyond continuity of the known branch is required. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge.BVP.Path
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

abbrev State := Space × Space
abbrev Force := (Plane × ℝ) × Plane → Plane
variable {t u : ℝ} {x v : ℝ → ℝ → Plane} {r : ℕ} {f : Force}

theorem solve_branch {p : Time} {z : Time → State} {R : Time × State → State}
    (hr : 1 ≤ r) (hR : ContDiffAt ℝ r R (p,z p))
    (h0 : ∀ b, R (p,b) = b - z p) (hz : ContinuousAt z p)
    (h : ∀ᶠ q in 𝓝 p, R (q,z q) = 0) : NearC r z p := by
  have hn : (r:ℕ∞ω) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have ham : HasFDerivAt (fun b => R (p,b)) (ContinuousLinearMap.id ℝ State) (z p) := by
    simp_rw [h0]
    exact (hasFDerivAt_id (𝕜:=ℝ) (z p)).sub_const (z p)
  have hd := (hR.differentiableAt hn).hasFDerivAt.comp (z p)
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) p (z p))
  have hi : (fderiv ℝ R (p,z p) ∘L ContinuousLinearMap.inr ℝ Time State).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ State,ham.unique hd⟩
  have hc : ContDiffAt ℝ r z p := by
    apply (hR.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq
    have hQ : Tendsto (fun q => (q,z q)) (𝓝 p) (𝓝 (p,z p)) :=
      tendsto_id.prodMk_nhds hz.tendsto
    filter_upwards [h,hQ.eventually (hR.eventually_apply_eq_iff_implicitFunction hn hi)] with q hq he
    exact (he.mp (hq.trans ((h0 (z p)).trans (sub_self _)).symm)).symm
  exact hc.eventually (by simp)

def stretch (t : ℝ) (p : Time) (s : ℝ) := t+(p.1-t)*s

theorem tube_time {P : Time → Prop} (h : ∀ᶠ q in 𝓝 (t,u), P q) :
    ∀ᶠ p in 𝓝 (t,u), ∀ s : ↥J, P (stretch t p s,p.2) := by
  suffices ∀ᶠ p in 𝓝 (t,u), ∀ s ∈ (univ : Set ↥J), P (stretch t p s,p.2) by simpa using this
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro s _
  let g := fun q : Time × ↥J => (stretch t q.1 q.2,q.1.2)
  have hg : Continuous g := by unfold g stretch; fun_prop
  have hq : g ((t,u),s) = (t,u) := by simp [g,stretch]
  have hgt := hg.tendsto ((t,u),s)
  rw [hq] at hgt
  exact hgt.eventually h

def rescale (x : ℝ → ℝ → Plane) (hx : ∀ b, Continuous (fun a => x a b)) (t : ℝ)
    (p : Time) : Space :=
  ⟨fun s => x (stretch t p s) p.2,(hx p.2).comp (show Continuous
    (fun s : ↥J => stretch t p s) by unfold stretch; fun_prop)⟩

theorem rescale_cont (hx : ∀ b, Continuous (fun a => x a b))
    (h : ContinuousAt (track x) (t,u)) :
    ContinuousAt (rescale x hx t) (t,u) := by
  change Tendsto _ _ _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : 0 < ε/2 := by positivity
  have he : ∀ᶠ q in 𝓝 (t,u), dist (track x q) (track x (t,u)) < ε/2 :=
    Metric.tendsto_nhds.mp h.tendsto _ hh
  filter_upwards [tube_time he] with p hp
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.dist_le hh.le).mpr
  intro s
  simpa only [rescale,ContinuousMap.coe_mk,track,stretch,sub_self,zero_mul,add_zero]
    using (hp s).le

theorem stretch_deriv (t : ℝ) (p : Time) (s : ℝ) :
    HasDerivAt (stretch t p) (p.1-t) s := by
  simpa only [stretch,mul_one] using!
    (((hasDerivAt_id' s).const_mul (p.1-t)).const_add t)

theorem collect_path (X : ℝ → Plane) (C : ℝ) (G : Space)
    (h : ∀ s : ↥J, HasDerivAt X (C • G s) s) (s : ↥J) :
    X s = X 0 + C • integ G s := by
  have h0 : (0:ℝ) ∈ J := by norm_num [J]
  have hi : ∀ t ∈ uIcc (0:ℝ) (s:ℝ), HasDerivAt X (C • G (cut t)) t := by
    intro t ht
    have hp := uIcc_subset_Icc h0 s.property ht
    rw [cut_eq hp]
    exact h ⟨t,hp⟩
  have hc : Continuous (fun t => C • G (cut t)) :=
    (G.continuous.comp cut_cont).const_smul C
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hi (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul] at hI
  change X s = X 0 + C • (∫ t in (0:ℝ)..(s:ℝ), G (cut t))
  rw [hI]
  abel

def param (q : Time × State) : C(↥J,(Plane × ℝ) × Plane) :=
  pairL (pairL (q.2.1,constL q.1.2),q.2.2)

def residual (f : Force) (x v : ℝ → ℝ → Plane) (t : ℝ) (q : Time × State) : State :=
  q.2 - (constL (x t q.1.2) + (q.1.1-t) • integ q.2.2,
    constL (v t q.1.2) + (q.1.1-t) • integ (lift f (param q)))

theorem residual_smooth {p : Time × State} (hx : NearC r (x t) p.1.2)
    (hv : NearC r (v t) p.1.2) (hf : ∀ s, NearC r f (param p s)) :
    ContDiffAt ℝ r (residual f x v t) p := by
  have h₁ : ContDiffAt ℝ r (fun q : Time × State => q.1.2) p :=
    contDiffAt_snd.comp p contDiffAt_fst
  have h₂ : ContDiffAt ℝ r (fun q : Time × State => q.1.1 - t) p :=
    (contDiffAt_fst.comp p contDiffAt_fst).sub contDiffAt_const
  have h₃ : ContDiffAt ℝ r (fun q : Time × State => q.2.2) p :=
    contDiffAt_snd.comp p contDiffAt_snd
  have h₄ : ContDiffAt ℝ r (fun q : Time × State => q.2.1) p :=
    contDiffAt_fst.comp p contDiffAt_snd
  have hR : ContDiff ℝ r (constL (X:=ℝ)) := ContinuousLinearMap.contDiff _
  have hP : ContDiff ℝ r (constL (X:=Plane)) := ContinuousLinearMap.contDiff _
  have hA : ContDiff ℝ r (pairL (X:=Plane) (Y:=ℝ)) := ContinuousLinearMap.contDiff _
  have hB : ContDiff ℝ r (pairL (X:=Plane × ℝ) (Y:=Plane)) := ContinuousLinearMap.contDiff _
  have hQ : ContDiffAt ℝ r param p := hB.contDiffAt.comp p
    ((hA.contDiffAt.comp p (h₄.prodMk (hR.contDiffAt.comp p h₁))).prodMk h₃)
  have hf' := (lift_smooth hf).at_point.comp p hQ
  have hI : ContDiff ℝ r integ := integ.contDiff
  exact contDiffAt_snd.sub (((hP.contDiffAt.comp p (hx.at_point.comp p h₁)).add
    (h₂.smul (hI.contDiffAt.comp p h₃))).prodMk ((hP.contDiffAt.comp p (hv.at_point.comp p h₁)).add
    (h₂.smul (hI.contDiffAt.comp p hf'))))

theorem local_ivp (hr : 1 ≤ r)
    (hf : NearC r f ((x t u,u),v t u))
    (hx : NearC r (x t) u) (hv : NearC r (v t) u)
    (hxc : ∀ b, Continuous (fun a => x a b)) (hvc : ∀ b, Continuous (fun a => v a b))
    (hxt : ContinuousAt (track x) (t,u)) (hvt : ContinuousAt (track v) (t,u))
    (h : ∀ᶠ q in 𝓝 (t,u), HasDerivAt (fun s => x s q.2) (v q.1 q.2) q.1 ∧
      HasDerivAt (fun s => v s q.2) (f ((x q.1 q.2,q.2),v q.1 q.2)) q.1) :
    NearC r (track x) (t,u) ∧ NearC r (track v) (t,u) := by
  let z := fun p : Time => (rescale x hxc t p,rescale v hvc t p)
  have hz : ContinuousAt z (t,u) :=
    (rescale_cont hxc hxt).prodMk (rescale_cont hvc hvt)
  have hQ : ∀ a : ↥J, NearC r f (param ((t,u),z (t,u)) a) := by
    intro a
    change NearC r f ((x (stretch t (t,u) a) u,u),v (stretch t (t,u) a) u)
    simpa only [stretch,sub_self,zero_mul,add_zero] using! hf
  have hQ' : ContDiffAt ℝ r (residual f x v t) ((t,u),z (t,u)) :=
    residual_smooth hx hv hQ
  have hfull : NearC r z (t,u) := by
    refine solve_branch hr hQ' ?flat hz ?branch
    case branch =>
      have hp : ContinuousAt (fun p => param (p,z p)) (t,u) := by
        have hcon : Continuous param := by unfold param; fun_prop
        exact hcon.continuousAt.comp (continuousAt_id.prodMk hz)
      filter_upwards [tube_time h,hp.tendsto.eventually (tube hQ)] with p hp hsup
      apply sub_eq_zero.mpr
      apply Prod.ext
      · apply ContinuousMap.ext
        intro a
        have hI := collect_path (fun s => x (stretch t p s) p.2) (p.1-t) (z p).2
          (fun b => (hp b).1.scomp (b:ℝ) (stretch_deriv t p b)) a
        rw [show stretch t p 0 = t by simp [stretch]] at hI
        exact hI
      · apply ContinuousMap.ext
        intro a
        have hI := collect_path (fun s => v (stretch t p s) p.2) (p.1-t)
          (lift f (param (p,z p))) (by
            intro b
            rw [apply_lift hsup]
            exact (hp b).2.scomp (b:ℝ) (stretch_deriv t p b)) a
        rw [show stretch t p 0 = t by simp [stretch]] at hI
        exact hI
    case flat =>
      intro b
      have h₁ : (z (t,u)).1 = constL (x t u) := by
        apply ContinuousMap.ext
        intro s
        change x (stretch t (t,u) s) u = x t u
        simp [stretch]
      have h₂ : (z (t,u)).2 = constL (v t u) := by
        apply ContinuousMap.ext
        intro s
        change v (stretch t (t,u) s) u = v t u
        simp [stretch]
      have hz₀ (a : Space) : (0:ℝ) • a = 0 := by
        apply ContinuousMap.ext
        intro b
        exact zero_smul ℝ (a b)
      simp only [residual,sub_self,hz₀,add_zero]
      rw [← h₁,← h₂]
  let e : ↥J := ⟨1,by norm_num [J]⟩
  let A : State →L[ℝ] Plane := (ContinuousMap.evalCLM ℝ e).comp (ContinuousLinearMap.fst ℝ Space Space)
  let B : State →L[ℝ] Plane := (ContinuousMap.evalCLM ℝ e).comp (ContinuousLinearMap.snd ℝ Space Space)
  constructor
  · apply (NearC.comp (NearC.of_contDiff A.contDiff _) hfull).congr
    filter_upwards with p
    change x p.1 p.2 = x (stretch t p 1) p.2
    simp [stretch]
  · apply (NearC.comp (NearC.of_contDiff B.contDiff _) hfull).congr
    filter_upwards with p
    change v p.1 p.2 = v (stretch t p 1) p.2
    simp [stretch]

#print axioms local_ivp
end Helmholtz.Concentration.BTwo.Ge.BVP.Path
end

/- B8Affine.lean -/

/-! Appendix B. Neither the mapping-space omega lemma nor a general
theorem on smooth dependence for ODEs is required for this branch. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge.BVP
open Set Metric Filter
open scoped Topology RealInnerProductSpace ContDiff
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

theorem regularity_local :
    FixedRegularity := by
  intro r M hr hM hf z y hz hy _ w hw
  have hpath := fixed_path Path.path_omega smooth_contraction hr hM hf hz hy w hw
  let X := fun t u => pos z y (w u) t
  let V := fun t u => vel z y (w u) t
  have hXV (t : ℝ) (ht : t ∈ seg) (u : ℝ) (hu : u ∈ Window) :
      NearC r (track X) (t,u) ∧ NearC r (track V) (t,u) := by
    let t' : ↥J := ⟨t,insideJ ht⟩
    have hx : X t u ∈ U := pos_inside hz hy (w u) t'
    have hs := NearFlat.small hr hf hM hu
    have hA := acceleration_regular _ (V t u) (hM _ hx u hu)
      (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hs.pos _ hx)))
    have hw' : ContinuousAt (fun q : Time => (w q.2 : Space)) (t,u) :=
      (hpath u hu).at_point.continuousAt.comp (f:=@Prod.snd ℝ ℝ)
        (x:=(t,u)) (g:=fun a : ℝ => (w a : Space)) continuousAt_snd
    have hcut : ContinuousAt (fun q : Time => cut q.1) (t,u) :=
      cut_cont.continuousAt.comp continuousAt_fst
    have hev : Continuous (fun q : Space × ↥J => q.1 q.2) := continuous_eval
    refine Path.local_ivp (x:=X) (v:=V) (t:=t) (u:=u) (by omega) hA ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · let L : Space →L[ℝ] Plane := (ContinuousMap.evalCLM ℝ t').comp integ
      have hc : ContDiff ℝ r (fun a : Space => chord z y t + L a) :=
        contDiff_const.add L.contDiff
      exact (NearC.of_contDiff hc _).comp (hpath u hu)
    · let L : Space →L[ℝ] Plane := ContinuousMap.evalCLM ℝ (cut t)
      have hc : ContDiff ℝ r (fun a : Space => y-z + L a) := contDiff_const.add L.contDiff
      exact (NearC.of_contDiff hc _).comp (hpath u hu)
    · intro b
      exact continuous_iff_continuousAt.mpr (fun a => (pos_deriv z y (w b) a).continuousAt)
    · intro b
      exact continuous_const.add ((w b : Space).continuous.comp cut_cont)
    · have hcont : ContinuousAt (fun q : Time => integ (w q.2 : Space)) (t,u) :=
        integ.continuous.continuousAt.comp hw'
      have haux : ContinuousAt (fun q : Time => chord z y q.1 + integ (w q.2 : Space) (cut q.1))
          (t,u) := by
        have hc : Continuous (fun q : Time => chord z y q.1) := by unfold chord; fun_prop
        exact hc.continuousAt.add (hev.continuousAt.comp (hcont.prodMk hcut))
      apply haux.congr_of_eventuallyEq
      have ht' : t ∈ Ioo (-1/32:ℝ) (33/32) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      filter_upwards [continuous_fst.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds ht')]
        with q hq
      rw [cut_eq (Ioo_subset_Icc_self hq)] <;> rfl
    · exact continuousAt_const.add (hev.continuousAt.comp (hw'.prodMk hcut))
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


theorem affine_disk_direct : AffineDisk := affine_of_regular regularity_local

#print axioms affine_disk_direct
end Helmholtz.Concentration.BTwo.Ge.BVP
end
end

-- review/B8/optimal/B8Tail.lean
section

/- B8Native.lean -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Helmholtz.HourD.B8Native
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.Control
open Helmholtz.Simple.Diff.Regularization (FixedIncident)
open Helmholtz.Paper.SmoothRows (rawForced)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball)
open Helmholtz.Concentration.Virial (flatOutside)
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1024

def InteriorC2 : Prop :=
  ∀ (m : Plane → ℝ) (u f : Plane → ℂ) (k : ℝ),
    ContDiff ℝ 1 m → Continuous u → ContDiff ℝ 1 f → rawForced k m u f →
    ContDiff ℝ 2 u ∧ ∀ x, laplacian u x + (k:ℂ)^2 * (m x:ℂ) * u x = -f x

theorem normal_direction (θ : ℝ) : normalAt θ = direction θ := by
  rw [direction_eq]
  ext i
  fin_cases i <;> simp [normalAt, Helmholtz.Concentration.basisVec,
    Helmholtz.Optimality.AngularParity.Disk.axis]

theorem strong_out {m : Plane → ℝ} {k : ℝ} {v F : Plane → ℂ}
    (g : ClassicalGreen) (h : OutgoingDisk m v F k 2) : outgoing k v := by
  obtain ⟨A,hA,b⟩ := g.expansion v k 3 (g.regular m v F k 2 3 h (by norm_num)) h.outgoing
  intro ε he
  filter_upwards [b,eventually_gt_atTop (max 1 (A/ε^2))] with r hr hR θ
  have hr1 : 1 < r := (le_max_left _ _).trans_lt hR
  have h0 : 0 < r := by linarith
  have hlt := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp ((le_max_right _ _).trans_lt hR)
  have hθ := (hr θ).2
  unfold outgoingError atCircle dr at hθ
  rw [normal_direction] at hθ
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  rw [mul_pow,Real.sq_sqrt h0.le]
  refine lt_of_mul_lt_mul_left ?_ h0.le
  apply lt_of_le_of_lt _ (show A < r*ε^2 by linarith)
  apply le_trans _ hθ
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr1.le)]

def forcing (a : Data.Medium) (k θ : ℝ) (x : Plane) :=
  (k:ℂ)^2 * ((a.n x:ℂ)-1) * incident k θ x

theorem fixed_incident {H : Radial.Profile} (c : ClassicalFacts H)
    (reg : InteriorC2) : FixedIncident := by
  intro a ha k hk θ
  have hp : ContDiff ℝ 2 (incident k θ) := by rw [incident_eq];exact incident_smooth _ _
  have hs : ContDiff ℝ 1 (forcing a k θ) := by
    have h1 : ContDiff ℝ 1 (incident k θ) := hp.of_le (by norm_num)
    unfold forcing
    have hm : ContDiff ℝ 1 (fun x => (a.n x : ℂ)) := Complex.ofRealCLM.contDiff.comp ha
    exact (contDiff_const.mul (hm.sub contDiff_const)).mul h1
  have hz (x : Plane) (hx : 1 ≤ ‖x‖) : forcing a k θ x = 0 := by
    simp [forcing,a.exterior x hx]
  have hc : HasCompactSupport (forcing a k θ) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) 1)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
    exact hz x hx.le
  have hm : MemLp (forcing a k θ) 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  have hf : flatOutside a.n (3/2) := fun x hx => a.exterior x (by linarith)
  obtain ⟨R,hR,_⟩ := canonical_exists c.nicholson c.relations c.green c.unique ha a.pos hf hk
    (by norm_num : (3:ℝ)/2 < 2)
  obtain ⟨v,F,hv,hF,_⟩ := hR (hm.toLp _)
  have he : F =ᵐ[volume] forcing a k θ := by
    filter_upwards [hF,hm.coeFn_toLp] with x hx hy
    rw [hx]
    by_cases h : x ∈ ball 2
    · rw [indicator_of_mem h];exact hy
    rw [indicator_of_notMem h]
    simp only [ball,Metric.mem_ball,dist_zero_right,not_lt] at h
    exact (hz x (by linarith)).symm
  have hw : rawForced k a.n v (forcing a k θ) := by
    intro φ hφ ht
    apply zeroTest.change (hv.weak φ hφ ht)
    filter_upwards [he] with x hx
    rw [hx]
  obtain ⟨hd,hpde⟩ := reg _ _ _ _ ha hv.continuousU hs hw
  have ht : ContDiff ℝ 2 (incident k θ + v) := hp.add hd
  refine ⟨v,ht,hd,strong_out c.integration hv,?_⟩
  intro x
  have hb := laplace_sub ht hd x
  rw [add_sub_cancel_right,laplace_eq ht,laplace_eq hd] at hb
  have hi : Direct.Acoustic.laplace (incident k θ) x = -(k:ℂ)^2 * incident k θ x := by
    rw [incident_eq,laplace_inc]
  rw [hi] at hb
  have h := hpde x
  unfold forcing at h
  rw [Pi.add_apply]
  linear_combination h - hb

#print axioms fixed_incident
end Helmholtz.HourD.B8Native
end
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Helmholtz.HourD.B8Native
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.Control
open Helmholtz.Simple.Diff.Regularization (FixedIncident)
open Helmholtz.Paper.SmoothRows (rawForced)
set_option maxHeartbeats 1600000

/-- Distributional interior regularity for the ordinary negative Laplacian.
No frequency, medium, scattering assumption or uniform norm estimate occurs here. -/
def PoissonRegularity : Prop :=
  ∀ u g : Plane → ℂ, Continuous u → Continuous g → rawForced 0 1 u g →
    ContDiff ℝ 1 u ∧ (ContDiff ℝ 1 g →
      ContDiff ℝ 2 u ∧ ∀ x, laplacian u x = -g x)

theorem interior (p : PoissonRegularity) : InteriorC2 := by
  intro m u f k hm hu hf h
  let a : Plane → ℂ := fun x => (k:ℂ)^2 * (m x : ℂ)
  have ha : ContDiff ℝ 1 a :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hm)
  have H : rawForced 0 1 u (f + a * u) := by
    intro φ hφ ht
    apply zeroTest.change (h φ hφ ht)
    filter_upwards with x
    simp only [Pi.add_apply,Pi.mul_apply,a,Complex.ofReal_zero]
    ring
  obtain ⟨h1,h2⟩ := p u _ hu (hf.continuous.add (ha.continuous.mul hu)) H
  obtain ⟨h3,h4⟩ := h2 (hf.add (ha.mul h1))
  refine ⟨h3,fun x => ?_⟩
  rw [h4]
  simp only [Pi.add_apply,Pi.mul_apply,a]
  ring

theorem fixed_from_poisson {H : Radial.Profile} (c : ClassicalFacts H)
    (reg : PoissonRegularity) : FixedIncident := fixed_incident c (interior reg)
#print axioms fixed_from_poisson
end Helmholtz.HourD.B8Native
end


/- B8RawTail.lean -/

/-! Lemma 5.8. The annular modes and the constants are fixed before
any of the physical representatives or measurement sets are chosen. -/
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Simple.Diff.Regularization
open Set Filter MeasureTheory
open scoped ContDiff Topology
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.P1S5Flow (smallClass)
open Helmholtz.Nontrapping.PhysicalPrior (vacuum carrier C11 Sobolev)
open Helmholtz.Concentration.Virial (allLaunches escapes)
open Helmholtz.Optimality.AngularParity.Disk (basicGeometry)
open Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Acoustic (ForwardProblem)
set_option maxHeartbeats 2100000

variable {s β ε : ℝ} {l : ℕ} {a b : Medium} {F : Forward}

theorem realizes_raw (f : ForwardProblem differentiableMedia F) :
    ∃ W : Direct.Acoustic.Forward, Direct.Acoustic.Realizes W ∧
      Labels differentiableMedia F W := by
  obtain ⟨W,hW,hw⟩ := choose_data f
  refine ⟨W,?_,hw⟩
  intro n hn k hk θ
  obtain ⟨u,hu⟩ := Smoothing.realize_medium hn.1.continuous hn.2.1 hn.2.2
  have hd : ContDiff ℝ 1 u.n := by rw [hu]; exact hn.1.of_le (by norm_num)
  obtain ⟨V,hV⟩ := hW n ⟨u,hd,hu⟩ k hk
  exact ⟨fun x => V x θ,hV θ⟩

theorem annular_energy (a b : Medium) : energyError a b = Direct.Acoustic.distanceL2 a.n b.n := by
  let v := a.l2-b.l2
  have hn : ‖v‖^2 = ∫ z, ‖v z‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜:=ℝ) v v
  change ‖v‖ = Real.sqrt (∫ z, (a.n z - b.n z)^2)
  rw [← Real.sqrt_sq (norm_nonneg v),hn]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub a.l2 b.l2,a.l2_ae,b.l2_ae] with z hz ha hb
  dsimp only [v]
  rw [hz,Pi.sub_apply,ha,hb,sub_sub_sub_cancel_right,Real.norm_eq_abs,sq_abs]

theorem annular_prior (h : Regular l β ε s a.n) : Sobolev s 1 a := by
  have he : Direct.Comparison.contrast a.n vacuum.n =
      (fun x => (differenceFromOne a.n x:ℂ)) := by
    funext x
    simp [Direct.Comparison.contrast,vacuum,differenceFromOne]
  unfold Sobolev
  rw [prior_transfer,prior_integral,he]
  refine ⟨h.1,?_⟩
  have hh : Real.sqrt (∫ ξ, sobolevDensity s (differenceFromOne a.n) ξ) ≤ 1 := h.2.1
  exact (Real.sqrt_le_iff.mp hh).2

theorem annular_lipschitz (h : Regular l β ε s a.n) : C11 1 a := by
  let u := differenceFromOne a.n
  have hu : a ∈ regular 1 1 1 := h.2.2.1
  obtain ⟨hd,B,D,hD,hc,hB,ht⟩ := h.2.2.1
  have hs : 0 ≤ ∑ j ∈ Finset.range (1+1), B j :=
    Finset.sum_nonneg fun j hj =>
      (norm_nonneg _).trans (hB j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) 0)
  have hle : D ≤ 1 := by linarith
  have hd' (x : Plane) : HasFDerivAt (carrier a)
      (Complex.ofRealCLM.comp (fderiv ℝ u x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hd.differentiable (by norm_num) x).hasFDerivAt
  refine ⟨fun x => ?_,fun x => (hd' x).differentiableAt,?_⟩
  · simpa only [carrier, Complex.ofRealCLM_apply, Complex.norm_real] using regular_pointwise hu x
  intro x y
  have hh : ‖iteratedFDeriv ℝ 1 u y - iteratedFDeriv ℝ 1 u x‖ ≤ 1*‖y-x‖ := by
    have hb := ht y x
    rw [Real.rpow_one] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  rw [(hd' y).fderiv,(hd' x).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,← map_sub,Complex.ofRealCLM_apply,Complex.norm_real]
  have hh' := (iteratedFDeriv ℝ 1 u y - iteratedFDeriv ℝ 1 u x).le_opNorm (fun _ => v)
  simp only [ContinuousMultilinearMap.sub_apply,iteratedFDeriv_one_apply,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

def AnnularPrior (l : ℕ) (β ε s : ℝ) (a : Medium) :=
  ContDiff ℝ ∞ a.n ∧ C11 1 a ∧ Sobolev s 1 a ∧
    allLaunches a.n ∧ escapes a.n ∧
    (s = (l:ℝ)+β → a ∈ smallClass l β ε) ∧ basicGeometry a.n

theorem annular_medium {n : Plane → ℝ} (hg : basicGeometry n) (hr : Regular l β ε s n) :
    ∃ a : Medium, a.n = n ∧ AnnularPrior l β ε s a := by
  obtain ⟨a,rfl⟩ := Smoothing.realize_medium hg.1.continuous
    (fun x => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hg.2.2 x).1)
    (fun x hx => hg.2.1 x (by linarith))
  exact ⟨a,rfl,hg.1,annular_lipschitz hr,annular_prior hr,
    hr.2.2.2.2.1,hr.2.2.2.2.2,hr.2.2.2.1,hg⟩

#print axioms annular_medium
#print axioms realizes_raw
end Helmholtz.Simple.Diff.LowerAudit
end

noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.HourD Helmholtz.P1S5Flow
open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Concentration.Virial (allLaunches escapes)
open Helmholtz2D.Radius (radius)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.HourD.B8Native (PoissonRegularity fixed_from_poisson)
set_option maxHeartbeats 2600000

theorem physical_tail_all {H : Radial.Profile} (c : ClassicalFacts H)
    (p : PoissonRegularity) (ex : ExteriorExpansion) :
    ∃ F : Forward, Acoustic.ForwardProblem differentiableMedia F ∧
    ∀ k₀ K₀ : ℝ, 0 < k₀ → k₀ < K₀ → ∀ l : ℕ, ∀ s β ε : ℝ,
    2 ≤ s → 0 < β → β ≤ 1 → 0 < ε →
    ∃ b d : ℝ, 0 < b ∧ 0 < d ∧
      (∀ n, UniformLimit s b n → allLaunches n ∧ escapes n) ∧
      ∀ K ≥ K₀, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ (N : ℕ) (u v : Medium), 1 ≤ N ∧ u.n = samples N b s false ∧
        v.n = samples N b s true ∧ AnnularPrior l β ε s u ∧ AnnularPrior l β ε s v ∧
        d*(radius K δ)^(-s) ≤ energyError u v ∧ onSet F (Icc k₀ K) δ u v ∧
        ∀ G T : Forward, Acoustic.ForwardProblem {u} G → Acoustic.ForwardProblem {v} T →
          ∀ I : Set ℝ, I.Nonempty → I ⊆ Icc k₀ K →
            maximum (fun k => ‖G u k - T v k‖) I ≤ δ := by
  obtain ⟨F,hf,uniq⟩ := one_map (fixed_from_poisson c p) ex c
  refine ⟨F,hf,?_⟩
  intro k₀ K₀ hk₀ hk l s β ε hs hb hv he
  have hp := Helmholtz.Optimality.AngularParity.Disk.LogTail.B8.axis
  obtain ⟨W,hW,labels⟩ := realizes_raw hf
  obtain ⟨b,d,hb',hd,hr,h⟩ := Direct.Acoustic.physical_tail hp c.relations c.nicholson
    c.hankel (Direct.Acoustic.physical_source c) hk₀ hk l hs hb hv he
  refine ⟨b,d,hb',hd,fun _ hn => escape_on_closure hp hs hb hv he hr hn,?_⟩
  intro K hK δ hδ hδ'
  obtain ⟨N,hN,hg,hgap,ht⟩ := h K hK δ hδ hδ'
  obtain ⟨u,hu,pu⟩ := annular_medium (hg false).1 (hg false).2
  obtain ⟨v,hv',pv⟩ := annular_medium (hg true).1 (hg true).2
  have ad : u ∈ differentiableMedia := show ContDiff ℝ 1 u.n from pu.1.of_le (by norm_num)
  have bd : v ∈ differentiableMedia := show ContDiff ℝ 1 v.n from pv.1.of_le (by norm_num)
  have point : onSet F (Icc k₀ K) δ u v := by
    intro t hmem
    rw [labels.error ad bd (hk₀.trans_le hmem.1),hu,hv']
    exact (ht W hW).1 t hmem
  refine ⟨N,u,v,hN,hu,hv',pu,pv,?_,point,?_⟩
  · rw [annular_energy,hu,hv']
    exact hgap
  intro G T g t I hI hsub
  have ueq := uniq {u} (singleton_subset_iff.mpr ad) G g u (mem_singleton u)
  have veq := uniq {v} (singleton_subset_iff.mpr bd) T t v (mem_singleton v)
  refine csSup_le (hI.image _) ?_
  rintro _ ⟨k,hk,rfl⟩
  have hpos := hk₀.trans_le (hsub hk).1
  change ‖G u k - T v k‖ ≤ δ
  rw [← ueq k hpos,← veq k hpos]
  exact point k (hsub hk)

#print axioms physical_tail_all
end Helmholtz.Simple.Diff.LowerAudit
end

/- B8Metric.lean -/

/-! Uniform escape is converted from Hamilton time to optical time.
The order of the quantifiers in the final assertion fixes the entire
prior before choosing the bandwidth or the tolerance. -/
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Simple.Diff.Regularization (differentiableMedia)
open Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Concentration.Virial (allLaunches escapes energy solves)
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz2D.Radius (radius)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.HourD.B8Native (PoissonRegularity)
set_option maxHeartbeats 2400000

def EscapeEight (m : Plane → ℝ) : Prop :=
  ∀ z : ℝ → Plane × Plane, geodesic m z → (∀ t, m (z t).1*‖(z t).2‖^2 = 1) →
    ∀ R s t : ℝ, ‖(z s).1‖ ≤ R → 8*R < |t-s| → R < ‖(z t).1‖

theorem optical_escape {m : Plane → ℝ} (hd : ContDiff ℝ 1 m)
    (hp : ∀ x, 0 < m x) (he : escapes m) : EscapeEight m := by
  intro z hz hu R s t hs ht
  let w := dilatePath 2 z
  let X := fun r => (lift m (w r)).1
  let P := fun r => (lift m (w r)).2
  have hq : solves m X P := (hz.dilate 2).to_actual hp (hd.differentiable one_ne_zero)
  have hX (r : ℝ) : X (r/2) = (z r).1 := by
    change (z (2*(r/2))).1 = _
    rw [show 2*(r/2) = r by ring]
  have hE : energy m X P (s/2) = 1 := by
    change level m (lift m (w (s/2))) = 1
    rw [lift_level hp]
    change m (z (2*(s/2))).1 * ‖(2:ℝ) • (z (2*(s/2))).2‖^2 / 4 = 1
    rw [show 2*(s/2) = s by ring,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    linarith [hu s]
  have hspan : 4*R < |t/2-s/2| := by
    rw [← sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith
  rw [← hX s] at hs
  rw [← hX t]
  exact he X P hq R (s/2) (t/2) hE hs hspan

theorem EscapeEight.nontrapping {m : Plane → ℝ} (h : EscapeEight m) :
    Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping m := by
  intro z hz he K hk
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Plane => x) K)
  let R := max B ‖(z 0).1‖
  have avoid (t : ℝ) (ht : 8*R < |t|) : (z t).1 ∉ K := by
    have hr := h z hz he R 0 t (le_max_right _ _) (by simpa using ht)
    exact fun ht' => (not_le_of_gt hr) ((hB _ ht').trans (le_max_left _ _))
  constructor
  · filter_upwards [eventually_gt_atTop (8*R)] with t ht
    exact avoid t (ht.trans_le (le_abs_self _))
  filter_upwards [eventually_lt_atBot (-(8*R))] with t ht
  exact avoid t ((by linarith : 8*R < -t).trans_le (neg_le_abs _))

def Family (l : ℕ) (β ε s b : ℝ) : Set Medium :=
  {a | AnnularPrior l β ε s a ∧ ∃ N : ℕ, 1 ≤ N ∧ ∃ i, a.n = samples N b s i}

theorem annular_limits {l : ℕ} {β ε s b : ℝ}
    (h : ∀ n, UniformLimit s b n → allLaunches n ∧ escapes n) :
    Escapes (Family l β ε s b) := by
  rintro m hd ⟨u,hu,ht⟩
  have hg (i : ℕ) : Helmholtz.Optimality.AngularParity.Disk.basicGeometry (u i).n :=
    (hu i).1.2.2.2.2.2.2
  have hp (x : Plane) : 0 < m x := by
    have ha : (1:ℝ)/2 ≤ m x :=
      ge_of_tendsto (limit_value ht x) (Eventually.of_forall fun i =>
        ((hg i).2.2 x).1)
    linarith
  have hm : UniformLimit s b m := by
    intro δ hδ
    obtain ⟨j,hj⟩ := (ht (δ/2) (half_pos hδ)).exists
    obtain ⟨N,hN,i,hi⟩ := (hu j).2
    refine ⟨N,hN,i,?_⟩
    intro x
    rw [← hi,abs_sub_comm]
    exact (hj x).1.trans_lt (half_lt_self hδ)
  exact (optical_escape hd hp (h m hm).2).nontrapping

theorem lemma_5_8 {H : Radial.Profile} (c : ClassicalFacts H)
    (p : PoissonRegularity) (ex : ExteriorExpansion)
    {k₀ K₀ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ < K₀)
    (l : ℕ) {s β ε : ℝ} (hs : 2 ≤ s) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) :
    ∃ (A : Set Medium) (d : ℝ), 0 < d ∧ Escapes A ∧
      (∀ a ∈ A, AnnularPrior l β ε s a) ∧
      (∃ F : Forward, Acoustic.ForwardProblem A F) ∧
      ∀ K ≥ K₀, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ u ∈ A, ∃ v ∈ A, d*(radius K δ)^(-s) ≤ energyError u v ∧
      ∀ G : Forward, Acoustic.ForwardProblem A G →
        maximum (mismatch G u v) (Icc k₀ K) ≤ δ := by
  obtain ⟨F,hF,h⟩ := physical_tail_all c p ex
  obtain ⟨b,d,_,hd,hl,tail⟩ := h k₀ K₀ hk₀ hk l s β ε hs hb hv he
  let A := Family l β ε s b
  have ha : A ⊆ differentiableMedia := by
    intro a ha
    exact show ContDiff ℝ 1 a.n from ha.1.1.of_le (by norm_num)
  refine ⟨A,d,hd,annular_limits hl,fun _ hu => hu.1,⟨F,fun a h => hF a (ha h)⟩,?_⟩
  intro K hK δ hδ hδ'
  obtain ⟨N,u,v,hN,hu,hv',pu,pv,gap,_,data⟩ := tail K hK δ hδ hδ'
  have au : u ∈ A := ⟨pu,N,hN,false,hu⟩
  have av : v ∈ A := ⟨pv,N,hN,true,hv'⟩
  refine ⟨u,au,v,av,gap,?_⟩
  intro G hG
  have hsingle (a : Medium) (ha : a ∈ A) : Acoustic.ForwardProblem {a} G :=
    fun x hx => hG x ((singleton_subset_iff.mpr ha) hx)
  exact data G G (hsingle u au) (hsingle v av) _
    (nonempty_Icc.mpr (hk.le.trans hK)) Subset.rfl

#print axioms optical_escape
#print axioms EscapeEight.nontrapping
#print axioms annular_limits
#print axioms lemma_5_8
end Helmholtz.Simple.Diff.LowerAudit
end
end

-- review/B8/optimal/B8Hankel.lean
section

/- pending/FinishB3HankelLaw.lean -/

/-! Differentiate the two exact first-order identities for Hankel
orders 0 and 1 after removing the outgoing oscillation. In particular
no estimate is differentiated. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell.OrdersB8
open Helmholtz.Radial (Profile Relations nextD)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift (wave)
open Filter Set
open scoped Real ContDiff Topology
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

theorem raw_phaseB8 (H : Profile) (ν : ℕ) (t : ℝ) :
    raw H ν t = PhaseLift.wave (π/4-t) * H ν t := rfl

def X (H : Profile) (j : ℕ) := iteratedDeriv j (raw H 0)
def Y (H : Profile) (j : ℕ) := iteratedDeriv j (raw H 1)
def u (t : ℝ) : ℂ := (t⁻¹ : ℝ)

def lhs (x y : ℂ) := -Complex.I*x-y
def rhs (t : ℝ) (x y f : ℂ) := x-Complex.I*y-u t*y+f

def Law (H : Profile) (j : ℕ) (F : ℝ → ℂ) :=
  ∀ t : ℝ, 0 < t →
    HasDerivAt (X H j) (lhs (X H j t) (Y H j t)) t ∧
    HasDerivAt (Y H j) (rhs t (X H j t) (Y H j t) (F t)) t

variable {H : Profile} {j : ℕ} {F G : ℝ → ℂ} {t : ℝ}

theorem du (ht : 0 < t) : HasDerivAt u (-(u t)^2) t := by
  have h : HasDerivAt (fun s : ℝ => s⁻¹) (-(t⁻¹)^2) t := by
    simpa [div_eq_mul_inv,inv_pow] using! (hasDerivAt_id' t).inv ht.ne'
  simpa only [u, Complex.ofReal_neg, Complex.ofReal_pow] using! h.ofReal_comp

theorem carrier (t : ℝ) :
    HasDerivAt (fun s => PhaseLift.wave (π/4-s)) (-Complex.I*PhaseLift.wave (π/4-t)) t := by
  convert! ((((hasDerivAt_id' t).const_sub (π/4)).ofReal_comp).mul_const Complex.I).cexp using 1
  unfold PhaseLift.wave
  push_cast
  ring

theorem law₀ (h : Relations H) : Law H 0 0 := by
  intro t ht
  simp only [X,Y,iteratedDeriv_zero,Pi.zero_apply]
  constructor
  · convert! (carrier t).mul (h.1 t ht) using 1
    simp only [lhs,raw_phaseB8]
    ring
  convert! (carrier t).mul (h.2 0 t ht) using 1
  simp only [rhs,raw_phaseB8,u,nextD,Nat.zero_add,Nat.cast_one,Complex.real_smul,one_div]
  ring

theorem Law.identities (h : Law H j F) (ht : 0 < t) :
    X H (j+1) t = lhs (X H j t) (Y H j t) ∧
    Y H (j+1) t = rhs t (X H j t) (Y H j t) (F t) := by
  simp only [X,Y,iteratedDeriv_succ]
  exact ⟨(h t ht).1.deriv,(h t ht).2.deriv⟩

theorem Law.derivatives (h : Law H j F) (ht : 0 < t) :
    HasDerivAt (X H j) (X H (j+1) t) t ∧ HasDerivAt (Y H j) (Y H (j+1) t) t := by
  rw [(h.identities ht).1,(h.identities ht).2]
  exact h t ht

theorem Law.next (h : Law H j F)
    (hf : ∀ t : ℝ, 0 < t → HasDerivAt F (G t - u t ^ 2 * Y H j t) t) :
    Law H (j+1) G := by
  intro t ht
  obtain ⟨hx,hy⟩ := h.derivatives ht
  constructor
  · have he : X H (j+1) =ᶠ[𝓝 t] fun s => lhs (X H j s) (Y H j s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (h.identities hs).1
    exact ((hx.const_mul (-Complex.I)).sub hy).congr_of_eventuallyEq he
  have he : Y H (j+1) =ᶠ[𝓝 t] fun s => rhs s (X H j s) (Y H j s) (F s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (h.identities hs).2
  have hd := (((hx.sub (hy.const_mul Complex.I)).sub ((du ht).mul hy)).add (hf t ht))
  convert! hd.congr_of_eventuallyEq he using 1
  unfold rhs
  ring

def f₁ (H : Profile) (t : ℝ) := u t ^ 2 * Y H 0 t
def f₂ (H : Profile) (t : ℝ) := 2*u t ^ 2 * Y H 1 t - 2*u t ^ 3 * Y H 0 t
def f₃ (H : Profile) (t : ℝ) :=
  3*u t ^ 2 * Y H 2 t - 6*u t ^ 3 * Y H 1 t + 6*u t ^ 4 * Y H 0 t

theorem law₁ (h : Relations H) : Law H 1 (f₁ H) := by
  apply (law₀ h).next
  intro t _
  simpa only [f₁,sub_self] using! hasDerivAt_const t (0:ℂ)

theorem law₂ (h : Relations H) : Law H 2 (f₂ H) := by
  apply (law₁ h).next
  intro t ht
  convert! ((du ht).pow 2).mul ((law₀ h).derivatives ht).2 using 1
  unfold f₂
  norm_num
  <;> ring

theorem law₃ (h : Relations H) : Law H 3 (f₃ H) := by
  apply (law₂ h).next
  intro t ht
  have h₁ := (((du ht).pow 2).const_mul 2).mul ((law₁ h).derivatives ht).2
  have h₀ := (((du ht).pow 3).const_mul 2).mul ((law₀ h).derivatives ht).2
  convert! h₁.sub h₀ using 1
  unfold f₃
  norm_num
  <;> ring

theorem Law.regular (h : Law H j F) (hf : ContinuousOn F (Ioi 0)) (ht : 0 < t) :
    ContDiffAt ℝ 1 (X H j) t ∧ ContDiffAt ℝ 1 (Y H j) t := by
  have hx : DifferentiableOn ℝ (X H j) (Ioi 0) :=
    fun s hs => (h s hs).1.differentiableAt.differentiableWithinAt
  have hy : DifferentiableOn ℝ (Y H j) (Ioi 0) :=
    fun s hs => (h s hs).2.differentiableAt.differentiableWithinAt
  have hr {v : ℝ → ℂ} (hd : DifferentiableOn ℝ v (Ioi 0))
      (hc : ContinuousOn (deriv v) (Ioi 0)) : ContDiffAt ℝ 1 v t := by
    have hu : ContDiffOn ℝ 1 v (Ioi 0) := by
      rw [show (1:WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      simpa [contDiffOn_zero] using And.intro hd hc
    exact hu.contDiffAt (Ioi_mem_nhds ht)
  have hu : ContinuousOn u (Ioi 0) := fun s hs => (du hs).continuousAt.continuousWithinAt
  have hi : ContinuousOn (fun _ : ℝ => Complex.I) (Ioi 0) := continuousOn_const
  have hx' : ContinuousOn (fun s => lhs (X H j s) (Y H j s)) (Ioi 0) :=
    (hi.neg.mul hx.continuousOn).sub hy.continuousOn
  have hy' : ContinuousOn (fun s => rhs s (X H j s) (Y H j s) (F s)) (Ioi 0) :=
    ((hx.continuousOn.sub (hi.mul hy.continuousOn)).sub (hu.mul hy.continuousOn)).add hf
  exact ⟨hr hx (hx'.congr fun s hs => (h s hs).1.deriv),
    hr hy (hy'.congr fun s hs => (h s hs).2.deriv)⟩

theorem regular (h : Relations H) (hj : j ≤ 3) (ht : 0 < t) :
    ContDiffAt ℝ 1 (X H j) t ∧ ContDiffAt ℝ 1 (Y H j) t := by
  have hu : ContinuousOn u (Ioi 0) := fun s hs => (du hs).continuousAt.continuousWithinAt
  have hy {i : ℕ} {f : ℝ → ℂ} (hl : Law H i f) : ContinuousOn (Y H i) (Ioi 0) :=
    fun s hs => (hl s hs).2.continuousAt.continuousWithinAt
  have y₀ := hy (law₀ h)
  have y₁ := hy (law₁ h)
  have y₂ := hy (law₂ h)
  interval_cases j
  · exact (law₀ h).regular continuousOn_const ht
  · exact (law₁ h).regular ((hu.pow 2).mul y₀) ht
  · have hc : ContinuousOn (f₂ H) (Ioi 0) :=
      ((continuousOn_const.mul (hu.pow 2)).mul y₁).sub
        ((continuousOn_const.mul (hu.pow 3)).mul y₀)
    exact (law₂ h).regular hc ht
  have hc : ContinuousOn (f₃ H) (Ioi 0) :=
    (((continuousOn_const.mul (hu.pow 2)).mul y₂).sub
      ((continuousOn_const.mul (hu.pow 3)).mul y₁)).add
        ((continuousOn_const.mul (hu.pow 4)).mul y₀)
  exact (law₃ h).regular hc ht

#print axioms law₃
end Helmholtz.Simple.Upper.Defect.Shell.OrdersB8
end

/- pending/FinishB3HankelRate.lean -/

/-! Positive-axis rates from the two terms of the undifferentiated
Hankel expansion. All inequalities used after this point are real
one-dimensional estimates for orders zero and one. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell.OrdersB8
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift (wave wave_norm wave_add)
open Filter Set
open scoped Real ContDiff Topology
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

def Rate (j : ℕ) (f : ℝ → ℂ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t : ℝ in atTop, ‖f t‖ ≤ A/(Real.sqrt t*t^j)

variable {H : Profile} {j i : ℕ} {f g : ℝ → ℂ} {t : ℝ}

theorem Rate.transfer (h : Rate j f) (he : ∀ t : ℝ, 0 < t → g t = f t) : Rate j g := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,eventually_gt_atTop 0] with t ht hp
  rw [he t hp]
  exact ht

theorem Rate.add (h : Rate j f) (q : Rate j g) : Rate j (fun t => f t + g t) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := q
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with t ht ht'
  rw [add_div]
  exact (norm_add_le _ _).trans (add_le_add ht ht')

theorem Rate.sub (h : Rate j f) (q : Rate j g) : Rate j (fun t => f t - g t) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := q
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with t ht ht'
  rw [add_div]
  exact (norm_sub_le _ _).trans (add_le_add ht ht')

theorem Rate.scale (h : Rate j f) (c : ℂ) : Rate j (fun t => c*f t) := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨‖c‖*A,by positivity,?_⟩
  filter_upwards [ha] with t ht
  rw [norm_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem Rate.lower (h : Rate j f) (hij : i ≤ j) : Rate i f := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,eventually_ge_atTop 1] with t ht hp
  have ht' := zero_lt_one.trans_le hp
  exact ht.trans (div_le_div_of_nonneg_left hA (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hij) (Real.sqrt_nonneg _)))

theorem Rate.weight (h : Rate j f) (i : ℕ) : Rate (j+i) (fun t => u t ^ i*f t) := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,eventually_gt_atTop 0] with t ht hp
  rw [norm_mul,norm_pow,u,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  simp only [pow_add,div_eq_mul_inv,mul_inv,inv_pow]
  ring

def root (t : ℝ) := (hankelRoot t : ℂ)

theorem root_eq (ht : 0 < t) : hankelRoot t = Real.sqrt (2/π)/Real.sqrt t := by
  rw [hankelRoot,div_mul_eq_div_div,Real.sqrt_div (by positivity)]

theorem root_rate : Rate 0 root := by
  refine ⟨Real.sqrt (2/π),Real.sqrt_nonneg _,?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [root,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ hankelRoot t from Real.sqrt_nonneg _),
    root_eq ht,pow_zero,mul_one]

theorem phases (t : ℝ) :
    PhaseLift.wave (π/4-t)*PhaseLift.wave (t-π/4) = 1 ∧
    PhaseLift.wave (π/4-t)*PhaseLift.wave (t-π/2-π/4) = -Complex.I := by
  constructor
  · rw [← Helmholtz.Simple.PhaseLift.wave_add,show π/4-t+(t-π/4) = 0 by ring]
    simp [PhaseLift.wave]
  apply mul_right_cancel₀ Complex.I_ne_zero
  rw [neg_mul,Complex.I_mul_I,neg_neg,← wave_quarter,
    ← Helmholtz.Simple.PhaseLift.wave_add,← Helmholtz.Simple.PhaseLift.wave_add,
    show π/4-t+(t-π/2-π/4)+π/2 = 0 by ring]
  simp [PhaseLift.wave]

def e₀ (H : Profile) (t : ℝ) :=
  X H 0 t - root t * (1-Complex.I*u t/8)
def e₁ (H : Profile) (t : ℝ) :=
  Y H 0 t - root t * (-Complex.I+3*u t/8)

theorem two_errors (h : TwoOrders H) : Rate 2 (e₀ H) ∧ Rate 2 (e₁ H) := by
  have he (ν : ℕ) (hn : ν ≤ 1) : Rate 2
      (fun t => raw H ν t - PhaseLift.wave (π/4-t)*hankelFirst ν t) := by
    obtain ⟨C,T,hC,hT,hh⟩ := h.2
    refine ⟨C*Real.sqrt (2/π),by positivity,?_⟩
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [raw_phaseB8,← mul_sub,norm_mul,wave_norm,one_mul]
    refine (hh ν hn t ht).trans_eq ?_
    rw [root_eq (hT.trans_le ht),← mul_div_assoc,← div_mul_eq_div_div]
  have factor (W a w b : ℂ) : W*(a*w*b) = a*(W*w)*b := by ring
  constructor
  · apply (he 0 (by decide)).transfer
    intro t ht
    simp only [e₀,X,iteratedDeriv_zero,hankelFirst,root,u]
    congr 1
    simp only [Nat.cast_zero,zero_mul,zero_div,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    rw [factor (PhaseLift.wave _),(phases t).1]
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    <;> ring
  apply (he 1 le_rfl).transfer
  intro t ht
  simp only [e₁,Y,iteratedDeriv_zero,hankelFirst,root,u,Nat.cast_one,one_mul,one_pow,mul_one]
  congr 1
  rw [factor (PhaseLift.wave _),(phases t).2]
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp
  <;> ring_nf
  <;> simp only [Complex.I_sq]
  <;> ring

end Helmholtz.Simple.Upper.Defect.Shell.OrdersB8
end

/- pending/FinishB3HankelEnergy.lean -/

/-! An energy inequality at infinity for the differentiated pair.
Multiplication by t³ absorbs the singular first-order term. The
preliminary t^(-5/2) bound suffices at the upper endpoint. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell.OrdersB8
open Helmholtz.Radial (Profile)
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {H : Profile} {F : ℝ → ℂ} {j : ℕ} {t T A : ℝ}

theorem skew (z : ℂ) : inner ℝ z (Complex.I*z) = 0 := by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  simp [Complex.mul_re,Complex.mul_im,mul_comm] <;> ring

theorem balance (t : ℝ) (x y f : ℂ) :
    inner ℝ x (lhs x y) + inner ℝ y (rhs t x y f) =
      inner ℝ y f - t⁻¹ * ‖y‖^2 := by
  have hr : u t * y = t⁻¹ • y := by rw [u,Complex.real_smul]
  rw [lhs,rhs,neg_mul,hr]
  simp only [inner_add_right,inner_sub_right,inner_neg_right,real_inner_smul_right,
    skew,real_inner_self_eq_norm_sq,real_inner_comm y x]
  ring

def charge (A : ℝ) (X Y : ℝ → ℂ) (t : ℝ) :=
  t^3*(‖X t‖^2+‖Y t‖^2) - A^2*(t⁻¹)^4

def slope (A t : ℝ) (x y f : ℂ) :=
  3*t^2*(‖x‖^2+‖y‖^2) + 2*t^3*(inner ℝ y f - t⁻¹*‖y‖^2) + 4*A^2/t^5

theorem Law.charge_deriv (h : Law H j F) (ht : 0 < t) (A : ℝ) :
    HasDerivAt (charge A (X H j) (Y H j))
      (slope A t (X H j t) (Y H j t) (F t)) t := by
  obtain ⟨hx,hy⟩ := h t ht
  have h₁ := ((hasDerivAt_id' t).pow 3).mul (hx.norm_sq.add hy.norm_sq)
  have h₂ := (((hasDerivAt_id' t).inv ht.ne').pow 4).const_mul (A^2)
  convert! h₁.sub h₂ using 1
  rw [slope,← balance t (X H j t)]
  norm_num
  <;> field_simp
  <;> ring

theorem slope_nonneg (ht : 0 < t) (x y f : ℂ)
    (hf : ‖f‖ ≤ A/(Real.sqrt t*t^4)) : 0 ≤ slope A t x y f := by
  have he : t^4*‖f‖^2 ≤ A^2/t^5 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf 2)
      (show 0 ≤ t^4 by positivity)).trans_eq ?_
    rw [div_pow,mul_pow,Real.sq_sqrt ht.le]
    field_simp <;> ring
  have hid : slope A t x y f =
      3*t^2*‖x‖^2 + t^2*‖y+t • f‖^2 + (A^2/t^5-t^4*‖f‖^2) + 3*A^2/t^5 := by
    rw [slope,norm_add_sq_real,norm_smul,Real.norm_of_nonneg ht.le,real_inner_smul_right]
    field_simp
    <;> ring
  rw [hid]
  have h₀ := sub_nonneg.mpr he
  positivity

theorem Law.monotone (h : Law H j F) (hT : 0 < T)
    (hf : ∀ t ≥ T, ‖F t‖ ≤ A/(Real.sqrt t*t^4)) :
    MonotoneOn (charge A (X H j) (Y H j)) (Ici T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun t ht => (h.charge_deriv (hT.trans_le ht) A).continuousAt.continuousWithinAt
  · exact fun t ht =>
      (h.charge_deriv (hT.trans_le (interior_subset ht)) A).differentiableAt.differentiableWithinAt
  intro t ht
  have hp := hT.trans_le (show T ≤ t from interior_subset ht)
  rw [(h.charge_deriv hp A).deriv]
  exact slope_nonneg hp _ _ _ (hf t (interior_subset ht))

theorem decay_bound {x y : ℝ → ℂ} {B C : ℝ} (ht : 0 < t)
    (hx : ‖x t‖ ≤ B/(Real.sqrt t*t^2)) (hy : ‖y t‖ ≤ C/(Real.sqrt t*t^2)) :
    charge A x y t ≤ (B^2+C^2)*(t⁻¹)^2 := by
  refine (sub_le_self _ (by positivity : 0 ≤ A^2*(t⁻¹)^4)).trans ?_
  have hh := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (pow_le_pow_left₀ (norm_nonneg _) hy 2)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ t^3)).trans_eq ?_
  rw [div_pow,div_pow,mul_pow,Real.sq_sqrt ht.le]
  field_simp
  <;> ring

theorem improve (ht : 0 < t) (hA : 0 ≤ A) {x y : ℝ → ℂ}
    (he : charge A x y t ≤ 0) :
    ‖x t‖ ≤ A/(Real.sqrt t*t^3) ∧ ‖y t‖ ≤ A/(Real.sqrt t*t^3) := by
  have h₁ : ‖x t‖^2+‖y t‖^2 ≤ (A/(Real.sqrt t*t^3))^2 := by
    have hh := sub_nonpos.mp he
    refine ((le_div_iff₀' (show 0 < t^3 by positivity)).mpr hh).trans_eq ?_
    rw [div_pow,mul_pow,Real.sq_sqrt ht.le]
    field_simp <;> ring
  have hp : 0 ≤ A/(Real.sqrt t*t^3) := by positivity
  exact ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h₁) hp,
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans h₁) hp⟩

theorem Law.sharpen (h : Law H j F) (hx : Rate 2 (X H j)) (hy : Rate 2 (Y H j))
    (hf : Rate 4 F) : Rate 3 (X H j) ∧ Rate 3 (Y H j) := by
  obtain ⟨A,hA,h₀⟩ := hf
  obtain ⟨B,_,hb⟩ := hx
  obtain ⟨C,_,hc⟩ := hy
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h₀.and (eventually_gt_atTop 0))
  have hT' := (hT T le_rfl).2
  have hm := h.monotone hT' (fun t ht => (hT t ht).1)
  have hu : ∀ᶠ t in atTop,
      ‖X H j t‖ ≤ A/(Real.sqrt t*t^3) ∧ ‖Y H j t‖ ≤ A/(Real.sqrt t*t^3) := by
    filter_upwards [eventually_ge_atTop T] with t ht
    apply improve (hT t ht).2 hA
    have hh : Tendsto (fun s : ℝ => (B^2+C^2)*(s⁻¹)^2) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop
        (𝓝 0)).pow 2).const_mul (B^2+C^2)
    apply ge_of_tendsto hh
    filter_upwards [hb,hc,eventually_ge_atTop t] with s hs hs' hts
    exact (hm ht (ht.trans hts) hts).trans (decay_bound (hT s (ht.trans hts)).2 hs hs')
  exact ⟨⟨A,hA,hu.mono fun _ h => h.1⟩,A,hA,hu.mono fun _ h => h.2⟩

#print axioms Law.sharpen
end Helmholtz.Simple.Upper.Defect.Shell.OrdersB8
end

/- pending/FinishB3HankelRough.lean -/

/-! The leading and next coefficient cancel in the second derivative.
This gives all orders through two, a preliminary third-derivative
estimate and the faster rate of the third equation's source. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell.OrdersB8
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.WKB
open Filter Set
open scoped Real
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1024

variable {H : Profile}

def sumI (H : Profile) (t : ℝ) := Y H 0 t + Complex.I * X H 0 t
def tailI (H : Profile) (t : ℝ) := sumI H t - u t * X H 0 t/2

theorem cancel (hh : TwoOrders H) :
    Rate 0 (X H 0) ∧ Rate 0 (Y H 0) ∧ Rate 1 (sumI H) ∧ Rate 2 (tailI H) := by
  obtain ⟨h₀,h₁⟩ := two_errors hh
  have hd : Rate 1 (fun t => root t-X H 0 t) := by
    apply (((root_rate.weight 1).scale (Complex.I/8)).sub (h₀.lower (by decide : 1 ≤ 2))).transfer
    intro t _
    unfold e₀
    ring
  have hx : Rate 0 (X H 0) := by
    apply (root_rate.sub (hd.lower (by decide))).transfer
    intro t _
    ring
  have hmix : Rate 2 (fun t => sumI H t - u t * root t/2) := by
    apply (h₁.add (h₀.scale Complex.I)).transfer
    intro t _
    unfold sumI e₀ e₁
    ring_nf
    <;> simp only [Complex.I_sq]
    <;> ring
  have hs : Rate 1 (sumI H) := by
    apply ((hmix.lower (by decide : 1 ≤ 2)).add ((root_rate.weight 1).scale (1/2))).transfer
    intro t _
    ring
  have hy : Rate 0 (Y H 0) := by
    apply ((hs.lower (by decide : 0 ≤ 1)).sub (hx.scale Complex.I)).transfer
    intro t _
    unfold sumI
    ring
  refine ⟨hx,hy,hs,?_⟩
  apply (hmix.add ((hd.weight 1).scale (1/2))).transfer
  intro t _
  unfold tailI
  ring

theorem sharp_two (h : Relations H) (hh : TwoOrders H) :
    Rate 0 (X H 0) ∧ Rate 0 (Y H 0) ∧ Rate 1 (X H 1) ∧ Rate 1 (Y H 1) ∧
      Rate 2 (X H 2) ∧ Rate 2 (Y H 2) := by
  obtain ⟨hx,hy,hs,ht⟩ := cancel hh
  have h₁ : Rate 1 (X H 1) := by
    apply (hs.scale (-1)).transfer
    intro t hp
    rw [((law₀ h).identities hp).1]
    unfold lhs sumI
    ring
  have h₂ : Rate 1 (Y H 1) := by
    apply ((hs.scale (-Complex.I)).sub (hy.weight 1)).transfer
    intro t hp
    rw [((law₀ h).identities hp).2]
    simp only [rhs,sumI,Pi.zero_apply]
    ring_nf
    <;> simp only [Complex.I_sq]
    <;> ring
  have h₃ : Rate 2 (X H 2) := by
    apply ((ht.scale (2*Complex.I)).add (hs.weight 1)).transfer
    intro t hp
    rw [((law₁ h).identities hp).1,((law₀ h).identities hp).1,((law₀ h).identities hp).2]
    simp only [lhs,rhs,tailI,sumI,Pi.zero_apply]
    ring_nf
    <;> simp only [Complex.I_sq]
    <;> ring
  refine ⟨hx,hy,h₁,h₂,h₃,?_⟩
  apply (((h₃.scale Complex.I).sub (h₂.weight 1)).add (hy.weight 2)).transfer
  intro t hp
  rw [((law₁ h).identities hp).2,((law₁ h).identities hp).1]
  unfold lhs rhs f₁
  ring_nf
  <;> simp only [Complex.I_sq]
  <;> ring

theorem rough_three (h : Relations H) (hh : TwoOrders H) :
    Rate 2 (X H 3) ∧ Rate 2 (Y H 3) ∧ Rate 4 (f₃ H) := by
  obtain ⟨_,hy,_,hy₁,hx₂,hy₂⟩ := sharp_two h hh
  have hf : Rate 3 (f₂ H) := by
    apply (((hy₁.weight 2).scale 2).sub ((hy.weight 3).scale 2)).transfer
    intro t _
    unfold f₂
    ring
  refine ⟨?_,?_,?_⟩
  · apply ((hx₂.scale (-Complex.I)).sub hy₂).transfer
    intro t hp
    exact ((law₂ h).identities hp).1
  · apply (((hx₂.sub (hy₂.scale Complex.I)).sub
      ((hy₂.weight 1).lower (by decide : 2 ≤ 3))).add (hf.lower (by decide))).transfer
    intro t hp
    rw [((law₂ h).identities hp).2]
    simp only [rhs,pow_one]
  apply ((((hy₂.weight 2).scale 3).sub ((hy₁.weight 3).scale 6)).add
    ((hy.weight 4).scale 6)).transfer
  intro t _
  unfold f₃
  ring

#print axioms rough_three
end Helmholtz.Simple.Upper.Defect.Shell.OrdersB8
end

/- pending/FinishB3Hankel.lean -/

/-! Third derivatives in the annular estimates follow from the
already-used two undifferentiated terms and the two radial identities.
The outgoing profile is the one used in the Green representation. -/
noncomputable section
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.WKB (TwoOrders)
open Filter Set
open scoped ContDiff Topology
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

namespace Helmholtz.Simple.Upper.Defect.Shell

open OrdersB8

theorem symbol_of_two_orders_b8 {H : Profile} (h : Relations H) (hh : TwoOrders H) :
    HankelSymbol H := by
  obtain ⟨hx,hy,hx₁,hy₁,hx₂,hy₂⟩ := sharp_two h hh
  obtain ⟨hr,hs,hf⟩ := rough_three h hh
  obtain ⟨hx₃,hy₃⟩ := (law₃ h).sharpen hr hs hf
  have hall (ν j : ℕ) (hn : ν ≤ 1) (hj : j ≤ 3) :
      Rate j (iteratedDeriv j (raw H ν)) := by
    interval_cases ν <;> interval_cases j
    · exact hx
    · exact hx₁
    · exact hx₂
    · exact hx₃
    · exact hy
    · exact hy₁
    · exact hy₂
    exact hy₃
  let I := Fin 2 × Fin 4
  have hrates (p : I) : Rate p.2.val (iteratedDeriv p.2.val (raw H p.1.val)) :=
    hall _ _ (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)
  unfold Rate at hrates
  choose C hC he using hrates
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0:ℝ)).and (eventually_all.mpr he))
  refine ⟨max 1 B,T,zero_lt_one.trans_le (le_max_left _ _),(hT T le_rfl).1,?_⟩
  intro ν hn j hj t ht
  obtain ⟨hp,ha⟩ := hT t ht
  let p : I := (⟨ν,by omega⟩,⟨j,by omega⟩)
  constructor
  · have hv := OrdersB8.regular h hj hp
    interval_cases ν
    · exact hv.1
    exact hv.2
  have hu : C p ≤ max 1 B := (show C p ≤ B from hB ⟨p,rfl⟩).trans (le_max_right _ _)
  exact (ha p).trans (div_le_div_of_nonneg_right hu (by positivity))

#print axioms symbol_of_two_orders_b8
end Helmholtz.Simple.Upper.Defect.Shell

end
end

-- review/B8/optimal/B8Terminal.lean
section

/- B8Physical.lean -/

/- B8Exact.lean -/

noncomputable section
namespace Helmholtz.Main.B8Exact
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.Concentration.P1S5Geometry (arcSquare arcDistance lemma_5_9_measurable)
open Helmholtz.Concentration.BTwo.Ge.BVP (affine_disk_direct)
set_option maxHeartbeats 2700000
variable {s β ε k₀ K₀ B : ℝ} {l : ℕ}
theorem lemma_5_9_physical
    (hB : 1 ≤ B) (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) :
    let m := (l:ℝ)+β
    ∀ M : ℝ, 0 < M → ∃ c C h₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧
      ∀ h ∈ Ioo 0 h₀, ∃ u ∈ smallClass l β ε, ∃ v ∈ smallClass l β ε,
        max (twoSize u) (twoSize v) ≤ C*h^(m-2) ∧
        c*h^m ≤ uniformError u v ∧ c*h^(m+1/2) ≤ energyError u v ∧
        ∃ E ⊆ arcSquare B, MeasurableSet E ∧ volume E ≤ ENNReal.ofReal (C*h^2) ∧
          ∀ q ∈ arcSquare B, q ∉ E → |arcDistance B u q - arcDistance B v q| ≤ C*h^M :=
  lemma_5_9_measurable affine_disk_direct hB hm hb hv he

#print axioms lemma_5_9_physical
end Helmholtz.Main.B8Exact
end

/-!
main.tex 2084–2095. Class C. Replace the exceptional cover by the
actual set of violating pairs, retaining both size estimates and the
same constant. The good pairs have more than half the full arclength
area. The media differ at a point inside their prescribed support.
-/
noncomputable section
namespace Helmholtz.Main.B8Exact
open Set Filter MeasureTheory Metric
open scoped Real ENNReal
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.Concentration.P1S5Geometry (arcSquare arcDistance arc_continuous)
set_option maxHeartbeats 2000000

variable {B ε β : ℝ} {l : ℕ} {u v : Medium}

/-- A positive energy difference cannot be an artefact of the choice of representatives. -/
theorem small_point_separation (hu : u ∈ smallClass l β ε) (hv : v ∈ smallClass l β ε)
    (he : 0 < energyError u v) :
    ∃ x ∈ closedBall (0:Plane) (1/2), u.n x ≠ v.n x := by
  by_contra! h
  have ha (x) : u.n x = v.n x := by
    by_cases hx : x ∈ closedBall (0:Plane) (1/2)
    · exact h x hx
    have away (w : Medium) (hw : w ∈ smallClass l β ε) : w.n x = 1 := by
      by_contra hn
      have ht : x ∈ tsupport (fun y => w.n y - 1) :=
        subset_closure (show x ∈ Function.support (fun y => w.n y - 1) from sub_ne_zero.mpr hn)
      exact hx (hw.1 ht)
    exact (away u hu).trans (away v hv).symm
  have hl : u.l2 = v.l2 := by
    apply Lp.ext
    filter_upwards [u.l2_ae,v.l2_ae] with x hx hy
    rw [hx,hy,ha x]
  simp [energyError,hl] at he

theorem arc_full_area (hb : 0 < B) :
    volume (arcSquare B) = ENNReal.ofReal ((2*π*B)^2) := by
  rw [arcSquare,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,
    sub_zero,← ENNReal.ofReal_mul (by positivity),sq]

def violatingPairs (B : ℝ) (u v : Medium) (r : ℝ) :=
  {q ∈ arcSquare B | r < |arcDistance B u q - arcDistance B v q|}

theorem measurable_violations (hb : 0 < B) (u v : Medium) (r : ℝ) :
    MeasurableSet (violatingPairs B u v r) := by
  have hc := ((arc_continuous hb u).sub (arc_continuous hb v)).abs
  exact (measurableSet_Ico.prod measurableSet_Ico).inter
    (isOpen_lt continuous_const hc).measurableSet

theorem many_good_pairs {E : Set (ℝ × ℝ)} {r : ℝ} (hb : 0 < B)
    (hr : 0 ≤ r) (hr' : r < (2*π*B)^2/2) (hE : volume E ≤ ENNReal.ofReal r) :
    ENNReal.ofReal ((2*π*B)^2/2) < volume (arcSquare B \ E) := by
  by_contra! h
  have hs : arcSquare B ⊆ E ∪ (arcSquare B \ E) := by
    intro x hx
    by_cases he : x ∈ E
    · exact Or.inl he
    exact Or.inr ⟨hx,he⟩
  have ha := (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add hE h))
  rw [arc_full_area hb,← ENNReal.ofReal_add hr (by positivity)] at ha
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (by positivity)] at he
  linarith

theorem lemma_5_9_exact
    (hB : 1 ≤ B) (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) :
    let m := (l:ℝ)+β
    ∀ M : ℝ, 0 < M → ∃ c C h₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧
      ∀ h ∈ Ioo 0 h₀, ∃ u ∈ smallClass l β ε, ∃ v ∈ smallClass l β ε,
        (∃ x ∈ closedBall (0:Plane) (1/2), u.n x ≠ v.n x) ∧
        max (twoSize u) (twoSize v) ≤ C*h^(m-2) ∧
        c*h^m ≤ uniformError u v ∧ c*h^(m+1/2) ≤ energyError u v ∧
        let E := violatingPairs B u v (C*h^M)
        MeasurableSet E ∧ volume E ≤ ENNReal.ofReal (C*h^2) ∧
        ENNReal.ofReal ((2*π*B)^2/2) < volume (arcSquare B \ E) ∧
          ∀ q ∈ arcSquare B, q ∉ E → |arcDistance B u q - arcDistance B v q| ≤ C*h^M := by
  dsimp only
  intro M hM
  obtain ⟨c,C,h₀,hc,hC,hh₀,H⟩ := lemma_5_9_physical hB hm hb hv he M hM
  have hb' := zero_lt_one.trans_le hB
  let R := (2*π*B)^2/2
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨c,C,min h₀ (min 1 (R/C)),hc,hC,lt_min hh₀ (lt_min one_pos (div_pos hR hC)),?_⟩
  intro h hh
  have h₁ := hh.1
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp hh.2
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp h₃
  obtain ⟨u,hu,v,hv',hs,hm',hg,U,_,_,hU,hg'⟩ := H h ⟨h₁,h₂⟩
  have harea : C*h^2 < R := calc
    C*h^2 ≤ C*h := mul_le_mul_of_nonneg_left (by nlinarith) hC.le
    _ < R := by rw [mul_comm]; exact (lt_div_iff₀ hC).mp h₅
  have hs' : violatingPairs B u v (C*h^M) ⊆ U := by
    intro q hq
    by_contra he
    exact (not_lt_of_ge (hg' q hq.1 he)) hq.2
  have harr := (measure_mono hs').trans hU
  exact ⟨u,hu,v,hv',small_point_separation hu hv'
    ((mul_pos hc (Real.rpow_pos_of_pos h₁ _)).trans_le hg),hs,hm',hg,
    measurable_violations hb' _ _ _,harr,many_good_pairs hb' (by positivity) harea harr,
    fun q hq hn => le_of_not_gt (fun ht => hn ⟨hq,ht⟩)⟩

#print axioms small_point_separation
#print axioms arc_full_area
#print axioms measurable_violations
#print axioms many_good_pairs
#print axioms lemma_5_9_exact
end Helmholtz.Main.B8Exact
end

/-! The lower half of Theorem 1.2 requires no a priori upper stability.
The two norms may use different witnesses. Each witness is simultaneously
valid on every subset of the band. -/
noncomputable section
namespace Helmholtz.Simple
open Set Filter MeasureTheory Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.P1S5Flow.Perturb (two_perturbations)
open Helmholtz.Concentration.P1S5Geometry (ChordObservation optical_of_chord lemma_5_9_affine)
open Helmholtz.Concentration.BTwo.Ge.BVP
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Interfaces.RayForms (boundary_finite)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Simple.Diff
set_option maxHeartbeats 1800000

variable {l : ℕ} {B β ε W d D : ℝ} {H : Radial.Profile} {F : Forward}

theorem three_terms_exact (c : ClassicalFacts H) (h : Acoustic.ForwardProblem (smallClass l β ε) F)
    (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hB : 1 ≤ B) (hW : 0 < W) (hD : 0 < D) (hd : 0 < d)
    (hopt : ChordObservation B (smallClass l β ε) F W) :
    let m := (l:ℝ)+β
    let S := smallClass l β ε
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      ∀ I : Set ℝ, I ⊆ Data.band K →
        (r * psi2 m K δ (effectiveRadius K δ) ≤ Data.omega S F energyError I δ ∧
         r * psiInf m K δ (effectiveRadius K δ) ≤ Data.omega S F uniformError I δ) ∧
        (Real.exp (-(D*K)) ≤ δ →
         r * psi2 m K δ K ≤ Data.omega S F energyError I δ ∧
         r * psiInf m K δ K ≤ Data.omega S F uniformError I δ) := by
  intro m S
  let : IsFiniteMeasure (boundaryMeasure B) := boundary_finite B
  have htail := physical_tail_small c h hm hb hv he
  have hpert := two_perturbations (D:=D) hm hb hv he hd
    (perturbationsE_of_chord c h hm hb hv he hB hW hopt)
  have hconc := lemma_5_9_affine affine_disk_direct hB hm hb hv he
  have hopen := optical_of_chord (zero_lt_one.trans_le hB) hW.le hopt
  obtain ⟨c₀,hc,hs⟩ := all_samples hm hd hD htail supportCost_pos
    (fun u _ v _ => energy_le_uniform u v) hW hopen hconc hpert
  let a := c₀/3
  let L := D+3
  have ha : 0 < a := by unfold a; positivity
  have hL : 1 ≤ L := by unfold L; linarith
  have hL' := zero_lt_one.trans_le hL
  have hm' : 0 < m := by unfold m; positivity
  refine ⟨min a (a*L^(-m)),by positivity,?_⟩
  filter_upwards [hs,eventually_ge_atTop (2:ℝ)] with K hw hk
  intro δ hδ hδ' I hI
  have hk' : 0 < K := by linarith
  obtain ⟨h₂,h₀⟩ := hw δ hδ hδ'
  obtain ⟨u,hu,v,hv',t,b⟩ := lower_witness hc h₂
  obtain ⟨x,hx,y,hy,t',b'⟩ := lower_witness hc h₀
  have E : a*psi2 m K δ (effectiveRadius K δ) ≤ Data.omega S F energyError I δ :=
    (sandwich (S:=S) (P:=onSet F I δ) (J:=energyError)
      (fun _ hu _ hv _ => regular_energy_bound (small_regular hu) (small_regular hv))
      ⟨u,hu,v,hv',fun k z => t k (hI z),b⟩).1
  have U : a*psiInf m K δ (effectiveRadius K δ) ≤ Data.omega S F uniformError I δ :=
    (sandwich (S:=S) (P:=onSet F I δ) (J:=uniformError)
      (fun _ hu _ hv _ => regular_uniform_bound (small_regular hu) (small_regular hv))
      ⟨x,hx,y,hy,fun k z => t' k (hI z),b'⟩).1
  have hQ : 0 < effectiveRadius K δ := hk'.trans_le (Helmholtz2D.Radius.radius_ge hk' hδ)
  constructor
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by unfold psi2; positivity)).trans E,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by unfold psiInf; positivity)).trans U⟩
  intro hfloor

  have hR : effectiveRadius K δ ≤ L*K := Moduli.radius_ceiling hk hD hfloor
  have go (z : ℝ) (hz : 0 ≤ z) : min a (a*L^(-m)) * (z + K^(-m)) ≤
      a * (z + effectiveRadius K δ^(-m)) := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Moduli.compare_cost hm' hk' hL hQ hR hz) ha.le
  exact ⟨(go _ (by positivity)).trans E, (go _ (by positivity)).trans U⟩

#print axioms three_terms_exact
end Helmholtz.Simple
end

noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Data Helmholtz.P1S5Flow Helmholtz.Simple.Upper
open Helmholtz.HourD (ClassicalFacts Geometry forward_continuous)
open Helmholtz.Concentration.P1S5Geometry (small_mono)
open Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 2600000
variable {H : Radial.Profile} {U S T : Set Medium} {F G : Forward}
    {K δ M β ε d D : ℝ} {l : ℕ} {J : Medium → Medium → ℝ}

theorem uniform_exact (c : ClassicalFacts H) (s : Geometry (smallClass l β ε))
    (f : Acoustic.ForwardProblem (smallClass l β ε) F)
    (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hu : U ⊆ smallClass l β ε)
    (p : ∀ e, 0 < e → e ≤ ε → Smoothing.Approx (smallClass l β e) (U ∩ smallClass l β e))
    {v : Survey} {o : Observation} {k₀ : ℝ} {r : Defect.Settings v}
    (hpatch : Approximation H v o U k₀ r)
    (hD : 0 < D) (hd : 0 < d) :
    let m := (l:ℝ)+β
    let S := smallClass l β ε
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      ∀ G : Forward, Acoustic.ForwardProblem S G →
      BandLower S G energyError K δ D (a*psi2 m K δ (effectiveRadius K δ)) (a*psi2 m K δ K) ∧
      BandLower S G uniformError K δ D (a*psiInf m K δ (effectiveRadius K δ)) (a*psiInf m K δ K) := by
  intro m S
  have hl : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ l)
  have g : Acoustic.ForwardProblem U F := fun a h => f a (hu h)
  obtain ⟨e,B,W,he',heε,hB,hW,hch⟩ := choose_chord c s (subfamily s hu) f g hl he hpatch p
  have ht : smallClass l β e ⊆ S := fun _ h => small_mono h heε
  have ft : Acoustic.ForwardProblem (smallClass l β e) F := fun a h => f a (ht h)
  obtain ⟨b,hb',_⟩ := smallClass_distinct hm hb hv he'
  obtain ⟨a,ha,h⟩ := three_terms_exact c ft hm hb hv he' hB hW hD hd hch
  refine ⟨a,ha,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with K hK hK'
  intro δ hδ hδ' G hG
  obtain ⟨⟨h₂,h₀⟩,h'⟩ := hK δ hδ hδ' _ Subset.rfl
  obtain ⟨A,A'⟩ := dominate (J:=energyError) c s f hG hK' hδ ht ⟨b,hb'⟩
    (fun _ hx _ hy => regular_energy_bound (small_regular hx) (small_regular hy))
  obtain ⟨C,C'⟩ := dominate (J:=uniformError) c s f hG hK' hδ ht ⟨b,hb'⟩
    (fun _ hx _ hy => regular_uniform_bound (small_regular hx) (small_regular hy))
  exact ⟨⟨h₂.trans A, fun I hI hsub => ⟨h₂.trans (A' I hI hsub),
      fun hfloor => (h' hfloor).1.trans (A' I hI hsub)⟩⟩,
    ⟨h₀.trans C, fun I hI hsub => ⟨h₀.trans (C' I hI hsub),
      fun hfloor => (h' hfloor).2.trans (C' I hI hsub)⟩⟩⟩

#print axioms uniform_exact
end Helmholtz.Simple.Diff.LowerAudit
end

/- B8Geometry.lean -/

/-! A uniform near-vacuum geometry lemma. Every limit of the small
prior remains in the same C¹-neighborhood of the quadratic multiplier.
No global geodesic escape theorem is needed in the lower examples. -/
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Data (Plane Medium)
open Helmholtz.P1S5Flow (smallClass)
open Helmholtz.P1S5Flow.Perturb (flatE_local)
open Helmholtz.HourD
open Helmholtz.WaveWindow.Control (local_three_near)
set_option maxHeartbeats 1800000

theorem small_geometry_direct :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/3 ∧
      ∀ (l : ℕ) (β ε : ℝ), 2 ≤ l → 0 ≤ ε → ε ≤ η → Geometry (smallClass l β ε) := by
  obtain ⟨δ,hδ,near⟩ := local_three_near flatE_local
  refine ⟨min δ (1/3),by positivity,min_le_right _ _,?_⟩
  intro l β ε hl he hη
  obtain ⟨hd,hs⟩ := le_min_iff.mp hη
  have hb (u : Medium) (hu : u ∈ smallClass l β ε) (x : Plane) :
      1-ε ≤ u.n x ∧ u.n x ≤ 1+ε := by
    have hv := regular_pointwise (small_regular hu) x
    rw [Real.norm_eq_abs,abs_le] at hv
    constructor <;> linarith
  have hj (u : Medium) (hu : u ∈ smallClass l β ε) :=
    raw_lip he (regular_c11 hl (small_regular hu))
  refine from_limits (by linarith : 0 < 1-ε) hb (show 0 ≤ 6*ε by positivity)
    (fun _ hu => (hj _ hu).1) (fun _ hu => (hj _ hu).holder he (exterior _)) ?_
  rintro m ⟨_,hm,u,hu,ht⟩
  apply near
  intro x _
  constructor
  · change |m x - 1| ≤ δ
    rw [abs_le]
    constructor <;> linarith [(hm x).1,(hm x).2]
  have hgrad : ‖fderiv ℝ m x‖ ≤ δ :=
    le_of_tendsto (limit_derivative ht x).norm
      (Eventually.of_forall fun i => (regular_gradient hl (small_regular (hu i)) x).trans hd)
  change ‖fderiv ℝ m x - fderiv ℝ (fun _ : Plane => (1:ℝ)) x‖ ≤ δ
  simpa using hgrad

#print axioms small_geometry_direct
end Helmholtz.Simple.Diff.LowerAudit
end

/- B8Prior.lean -/

/-! Joint lower estimates. The optical input is kept separate so that
every theorem downstream can be checked before the general collar
construction. Only the smoothing family is used in that input. -/
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Simple.Diff.Regularization (FixedIncident)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Interfaces.RayForms (BoundaryLaunchFamily)
open Helmholtz.P1S5Prior (media)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Simple.Upper
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Defect.Cone (DiskFacts)
open Helmholtz.Simple.Diff.Regularization (one_map differentiableMedia)
open Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano (linearPeano)
open Set MeasureTheory Filter
open scoped Topology ContDiff
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2048

def UniformCollar : Prop :=
  ∀ (U : Set Medium) (s : SimpleFamily U), U.Nonempty →
    ∀ B : ℝ, Smoothing.SmoothBound U B →
    ∃ (γ : ℝ) (d : Collar s γ),
      JetBounds d ∧ RegularPolar s (1+3*γ) ∧
      ∀ a, BoundaryLaunchFamily (1+γ) (media s a)

def LowerRates (l : ℕ) (β ε D b : ℝ) : Prop :=
  let m := (l:ℝ)+β
  let S := smallClass l β ε
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-b) →
    ∀ G : Forward, Acoustic.ForwardProblem S G →
    BandLower S G energyError K δ D (a*psi2 m K δ (effectiveRadius K δ)) (a*psi2 m K δ K) ∧
    BandLower S G uniformError K δ D (a*psiInf m K δ (effectiveRadius K δ)) (a*psiInf m K δ K)

theorem lower_direct {H : Radial.Profile} (c : ClassicalFacts H)
    (p : FixedIncident) (ex : ExteriorExpansion) (h₂ : TwoOrders H)
    (hn : NormalVariationFormula) (hw : PolarJacobiFormula) (hl : SantaloIdentity)
    (hdisk : DiskFacts) (hc : UniformCollar) :
    ∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
      5 ≤ (l:ℝ)+β → 0 < ε → ε ≤ η → SimpleFamily (smallClass l β ε) →
      (∃ F : Forward, Acoustic.ForwardProblem (smallClass l β ε) F) ∧
      ∀ D b : ℝ, 0 < D → 0 < b → LowerRates l β ε D b := by
  obtain ⟨η,hη,_,hg⟩ := small_geometry_direct
  obtain ⟨F,hF,_⟩ := one_map p ex c
  refine ⟨η,hη,?_⟩
  intro l β ε hb hv hm he hε hs
  have hℓ : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ (l:ℝ))
  have geo := hg l β ε hℓ he.le hε
  have f : Acoustic.ForwardProblem (smallClass l β ε) F := by
    obtain ⟨_,_,_,_,_,hr,_⟩ := geo
    exact fun a ha => hF a (show a ∈ differentiableMedia from (hr a ha).1)
  refine ⟨⟨F,f⟩,?_⟩
  obtain ⟨U,B,_,hU,hu,hf,hd⟩ := Smoothing.smooth_small hs hb hv he hm
  have hne : U.Nonempty := by
    obtain ⟨a,ha,_⟩ := smallClass_distinct hm hb hv he
    obtain ⟨u,h,_⟩ := hd ε he le_rfl a ha
    exact ⟨u 0,(h 0).1⟩
  obtain ⟨γ,d,hj,polar,launch⟩ := hc U hU hne B hf
  have sym := Defect.Shell.symbol_of_two_orders_b8 c.relations h₂
  obtain ⟨_,_,_,_,⟨q⟩⟩ := hj.direct_fan hne polar hn hw hl launch c h₂ sym hdisk
  obtain ⟨_,_,hp⟩ := q.lower_approximation c h₂ (subfamily geo hu)
  intro D b hD hh
  exact uniform_exact c geo f hm hb hv he hu hd hp hD hh

/-- Main lower assertion, including the arithmetic mean and arbitrary
nonempty subsets of the band. The simplicity threshold is independent
of the Hölder order and of the measurement parameters. -/
theorem lower_of_collar {H : Radial.Profile} (c : ClassicalFacts H)
    (p : FixedIncident) (ex : ExteriorExpansion) (h₂ : TwoOrders H)
    (hc : UniformCollar) (hn : NormalVariationFormula) (hw : PolarJacobiFormula)
    (hl : SantaloIdentity) (hdisk : DiskFacts) :
    ∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
      5 ≤ (l:ℝ)+β → 0 < ε → ε ≤ η →
      SimpleFamily (smallClass l β ε) ∧
      (∃ F : Forward, Acoustic.ForwardProblem (smallClass l β ε) F) ∧
      ∀ D b : ℝ, 0 < D → 0 < b → LowerRates l β ε D b := by
  obtain ⟨a,ha,h⟩ := lower_direct c p ex h₂ hn hw hl hdisk hc
  obtain ⟨b,hb,_,s⟩ := Smoothing.small_simple linearPeano
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro l β ε hβ hv hm he hh
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hh
  have hs := s l β ε hβ hv hm he.le h₂
  exact ⟨hs,h l β ε hβ hv hm he h₁ hs⟩

#print axioms lower_direct
#print axioms lower_of_collar
end Helmholtz.Simple.Diff.LowerAudit
end

/- B8Rates.lean -/

/-! This bridge does not assume a bundled optimality statement.
A pointwise upper estimate for one physical representative is enough
to give the upper brackets for every representative, with the same
constant. The lower brackets arise separately from the constructions. -/
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.HourD (ClassicalFacts forward_continuous)
open Helmholtz.Simple.Diff.Regularization (differentiableMedia fixed_unique)
open Set MeasureTheory Filter
open scoped Topology ContDiff
set_option maxHeartbeats 2600000

variable {l : ℕ} {β ε K δ D d L L' U U' : ℝ}
  {S : Set Medium} {F G : Forward} {J : Medium → Medium → ℝ}

def TwoSided (S : Set Medium) (G : Forward) (J : Medium → Medium → ℝ)
    (K δ D L U L' U' : ℝ) : Prop :=
  let M (I : Set ℝ) := modulus S J (fun a b => maximum (mismatch G a b) I ≤ δ)
  L ≤ M (Data.band K) ∧ M (Data.band K) ≤ U ∧
  L ≤ modulus S J (onMean G K δ) ∧ modulus S J (onMean G K δ) ≤ U ∧
  (Real.exp (-(D*K)) ≤ δ → ∀ I : Set ℝ, I.Nonempty → I ⊆ Data.band K →
    L' ≤ M I ∧ M I ≤ U')

theorem brackets (hk : 0 < K) (hδ : 0 < δ) (hne : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, ContinuousOn (mismatch G a b) (Data.band K))
    (lo : BandLower S G J K δ D L L')
    (avg : ∀ a ∈ S, ∀ b ∈ S, onMean G K δ a b → J a b ≤ U)
    (point : ∀ a ∈ S, ∀ b ∈ S, ∀ k ∈ Data.band K, mismatch G a b k ≤ δ → J a b ≤ U') :
    TwoSided S G J K δ D L U L' U' := by
  obtain ⟨u,hu⟩ := hne
  have hw : (Data.band K).Nonempty := nonempty_Icc.mpr (by linarith : K/2 ≤ K)
  have basic (I : Set ℝ) (hi : I.Nonempty) (hs : I ⊆ Data.band K) (T : ℝ)
      (h : ∀ a ∈ S, ∀ b ∈ S, onSet G I δ a b → J a b ≤ T) :
      modulus S J (fun a b => maximum (mismatch G a b) I ≤ δ) ≤ T := by
    rw [← omega_supremum hi hs hc δ J]
    apply csSup_le
    · exact ⟨J u u,u,hu,u,hu,onSet_self _ _ hδ.le u,rfl⟩
    rintro _ ⟨a,ha,b,hb,e,rfl⟩
    exact h a ha b hb e
  refine ⟨(lo.2 _ hw Subset.rfl).1,basic _ hw Subset.rfl U ?_,lo.1,?_,?_⟩
  · intro a ha b hb e
    exact avg a ha b hb (mean_le hk ((hc a ha b hb).integrableOn_compact isCompact_Icc) e)
  · apply csSup_le
    · exact ⟨J u u,u,hu,u,hu,onMean_self _ _ hδ.le u,rfl⟩
    rintro _ ⟨a,ha,b,hb,e,rfl⟩
    exact avg a ha b hb e
  intro hf I hi hs
  refine ⟨(lo.2 I hi hs).2 hf,basic I hi hs U' ?_⟩
  obtain ⟨k,hk'⟩ := hi
  exact fun a ha b hb e => point a ha b hb k (hs hk') (e k hk')

theorem full_brackets {H : Radial.Profile} (c : ClassicalFacts H)
    (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (f : Acoustic.ForwardProblem (smallClass l β ε) F)
    (up : UpperRates (smallClass l β ε) F ((l:ℝ)+β))
    (lo : LowerRates l β ε D d) :
    let m := (l:ℝ)+β
    let S := smallClass l β ε
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      ∀ G : Forward, Acoustic.ForwardProblem S G →
      TwoSided S G energyError K δ D
        (a*psi2 m K δ (effectiveRadius K δ)) (C*psi2 m K δ (effectiveRadius K δ))
        (a*psi2 m K δ K) (C*psi2 m K δ K) ∧
      TwoSided S G uniformError K δ D
        (a*psiInf m K δ (effectiveRadius K δ)) (C*psiInf m K δ (effectiveRadius K δ))
        (a*psiInf m K δ K) (C*psiInf m K δ K) := by
  intro m S
  obtain ⟨a,ha,h⟩ := lo
  obtain ⟨C,hC,hup⟩ := up
  obtain ⟨u,hu,_⟩ := smallClass_distinct hm hb hv he
  have hne : S.Nonempty := ⟨u,hu⟩
  have hℓ : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ (l:ℝ))
  have hd : S ⊆ differentiableMedia :=
    fun _ hx => (Helmholtz.HourD.raw_lip he.le
      (Helmholtz.HourD.regular_c11 hℓ (small_regular hx))).1
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with K hK hk
  intro δ hδ hδ' G g
  have hp : 0 < K := by linarith
  have pos : Data.band K ⊆ Ioi (0:ℝ) := fun _ hx => (half_pos hp).trans_le hx.1
  have hc (x : Medium) (hx : x ∈ S) (y : Medium) (hy : y ∈ S) :
      ContinuousOn (mismatch G x y) (Data.band K) :=
    ((forward_continuous c g hx (hd hx)).sub (forward_continuous c g hy (hd hy))).norm.mono pos
  have same := Acoustic.forward_unique f g
    (fun _ hx _ hk _ _ _ => fixed_unique c (hd hx) hk)
  have sameE (x : Medium) (hx : x ∈ S) (y : Medium) (hy : y ∈ S) :
      EqOn (mismatch F x y) (mismatch G x y) (Data.band K) := by
    intro t ht
    rw [mismatch,mismatch,same x hx t (pos ht),same y hy t (pos ht)]
  have transfer (x : Medium) (hx : x ∈ S) (y : Medium) (hy : y ∈ S)
      (e : onMean G K δ x y) : onMean F K δ x y := by
    have eq : Data.mean (mismatch F x y) K = Data.mean (mismatch G x y) K := by
      unfold Data.mean
      apply congrArg (2/K * ·)
      exact setIntegral_congr_fun measurableSet_Icc (sameE x hx y hy)
    unfold onMean
    rw [eq]
    exact e
  obtain ⟨h₂,hinf⟩ := hK δ hδ hδ' G g
  constructor
  · refine brackets hp hδ hne hc h₂ (fun x hx y hy e =>
      ((hup K hk x hx y hy).2 δ hδ (transfer x hx y hy e)).1) ?_
    intro x hx y hy k ht e
    rw [← sameE x hx y hy ht] at e
    exact ((hup K hk x hx y hy).1 k ht).1.trans
      (mul_le_mul_of_nonneg_left (psi2_mono hm hp (show 0 ≤ mismatch F x y k from norm_nonneg _) e) hC.le)
  refine brackets hp hδ hne hc hinf (fun x hx y hy e =>
    ((hup K hk x hx y hy).2 δ hδ (transfer x hx y hy e)).2) ?_
  intro x hx y hy k ht e
  rw [← sameE x hx y hy ht] at e
  exact ((hup K hk x hx y hy).1 k ht).2.trans
    (mul_le_mul_of_nonneg_left (psiInf_mono hm hp (show 0 ≤ mismatch F x y k from norm_nonneg _) e) hC.le)

#print axioms brackets
#print axioms full_brackets
end Helmholtz.Simple.Diff.LowerAudit
end

/- B8Represent.lean -/

/-! Uniformity under a change of the physical representative and
assembly with the literal C² closure condition. -/
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.Interfaces (SimpleDisc SimpleFamily)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Simple.Diff.Regularization (differentiableMedia Agrees regular_inclusion)
open Helmholtz.Acoustic (ForwardProblem)
set_option maxHeartbeats 3000000

def SimpleClosure (S : Set Medium) :=
  ∀ (u : ℕ → Medium) (g : Plane → ℝ), (∀ i, u i ∈ S) → ContDiff ℝ 2 g →
    (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ j : ℕ, j ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ j (u i).n x - iteratedFDeriv ℝ j g x‖ < η) →
    ∃ n : Medium, n.n = g ∧ SimpleDisc n 1

def UniformRates (S : Set Medium) (m : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ G : Forward, ForwardProblem S G →
    ∀ K : ℝ, 2 ≤ K → ∀ u ∈ S, ∀ v ∈ S,
      (∀ k ∈ Data.band K,
        energyError u v ≤ C * psi2 m K (mismatch G u v k) K ∧
        uniformError u v ≤ C * psiInf m K (mismatch G u v k) K) ∧
      (∀ δ : ℝ, 0 < δ → onMean G K δ u v →
        energyError u v ≤ C * psi2 m K δ (effectiveRadius K δ) ∧
        uniformError u v ≤ C * psiInf m K δ (effectiveRadius K δ)) ∧
      (onMean G K 0 u v → u = v)

def OptimalRates (l : ℕ) (β ε D d : ℝ) : Prop :=
  let m := (l:ℝ)+β
  let S := smallClass l β ε
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
    ∀ G : Forward, ForwardProblem S G →
    TwoSided S G energyError K δ D
      (a*psi2 m K δ (effectiveRadius K δ)) (C*psi2 m K δ (effectiveRadius K δ))
      (a*psi2 m K δ K) (C*psi2 m K δ K) ∧
    TwoSided S G uniformError K δ D
      (a*psiInf m K δ (effectiveRadius K δ)) (C*psiInf m K δ (effectiveRadius K δ))
      (a*psiInf m K δ K) (C*psiInf m K δ K)

def Theorem12 : Prop :=
  (∀ (l : ℕ) (β M : ℝ), 0 < β → β ≤ 1 → 5 ≤ (l:ℝ)+β → 0 ≤ M →
    ∀ S : Set Medium, S ⊆ regular l β M → SimpleClosure S →
      (∃ F : Forward, ForwardProblem S F) ∧ UniformRates S ((l:ℝ)+β)) ∧
  (∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
    5 ≤ (l:ℝ)+β → 0 < ε → ε ≤ η → SimpleFamily (smallClass l β ε) ∧
    ∀ D d : ℝ, 0 < D → 0 < d → OptimalRates l β ε D d)

theorem uniform_transfer {F : Forward} {S : Set Medium} {m : ℝ}
    (hm : 5 ≤ m) (up : UpperRates S F m)
    (h : ∀ G : Forward, ForwardProblem S G → Agrees S F G) : UniformRates S m := by
  obtain ⟨C,hC,est⟩ := up
  have goal : UpperRates S F m := ⟨C,hC,est⟩
  refine ⟨C,hC,?_⟩
  intro G hG K hk x hx y hy
  have hp : 0 < K := by linarith
  have he := h G hG
  obtain ⟨a,b⟩ := est K hk x hx y hy
  have tr (δ : ℝ) (ht : onMean G K δ x y) : onMean F K δ x y := by
    rwa [onMean,he.average hx hy hp]
  refine ⟨?_,fun δ hδ ht => b δ hδ (tr δ ht),
    fun ht => goal.unique_mean hm hk hx hy (tr 0 ht)⟩
  intro k ht
  rw [← he.error hx hy ((half_pos hp).trans_le ht.1)]
  exact a k ht

theorem assemble {H : Radial.Profile} {F : Forward} (c : ClassicalFacts H)
    (f : ForwardProblem differentiableMedia F)
    (h : ∀ S ⊆ differentiableMedia, ∀ G : Forward, ForwardProblem S G → Agrees S F G)
    (up : ∀ (l : ℕ) (β M : ℝ), 0 < β → β ≤ 1 → 5 ≤ (l:ℝ)+β → 0 ≤ M →
      ∀ S : Set Medium, S ⊆ regular l β M → SimpleFamily S →
        ForwardProblem S F → UpperRates S F ((l:ℝ)+β))
    (lo : ∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
      5 ≤ (l:ℝ)+β → 0 < ε → ε ≤ η → SimpleFamily (smallClass l β ε) ∧
      (∃ G : Forward, ForwardProblem (smallClass l β ε) G) ∧
      ∀ D d : ℝ, 0 < D → 0 < d → LowerRates l β ε D d) : Theorem12 := by
  constructor
  · intro l β M hb hv hm hM S hr hl
    have hs : SimpleFamily S :=
      ⟨Smoothing.regular_class hb hv hm (lt_of_lt_of_le zero_lt_one (le_max_left 1 M))
        (hr.trans (Smoothing.increase (le_max_right 1 M))),hl⟩
    have hℓ : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
    have hd := regular_inclusion hℓ hr
    have fs : ForwardProblem S F := fun n hn => f n (hd hn)
    exact ⟨⟨F,fs⟩,uniform_transfer hm (up l β M hb hv hm hM S hr hs fs) (h S hd)⟩
  obtain ⟨η,hη,low⟩ := lo
  refine ⟨η,hη,?_⟩
  intro l β ε hb hv hm he hh
  obtain ⟨hs,_,rate⟩ := low l β ε hb hv hm he hh
  have hℓ : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  let S := smallClass l β ε
  have hr : S ⊆ regular l β ε := small_regular
  have fs : ForwardProblem S F := fun n hn => f n (regular_inclusion hℓ hr hn)
  have hu := up l β ε hb hv hm he.le S hr hs fs
  exact ⟨hs,fun D d hD hd => full_brackets c hm hb hv he fs hu (rate D d hD hd)⟩

#print axioms uniform_transfer
#print axioms assemble
end Helmholtz.Simple.Diff.LowerAudit
end

/- B8Complete.lean -/

noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.HourD.B8Native (PoissonRegularity fixed_from_poisson)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano (linearPeano)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Defect.Cone (DiskFacts)
open Set MeasureTheory Filter
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 2048

theorem collar_data (hj : JacobiSignFormula) (hl : SantaloIdentity) :
    UniformCollar := by
  intro U hs hne B hf
  obtain ⟨γ,d⟩ := collar_exists hs hne
  exact ⟨γ,d,Helmholtz.Simple.Upper.Uniform.reference_bounds d hne hf,
    d.polar hj (d.jets hne),d.launch (Smoothing.simple_open linearPeano) hl⟩

/-- Main lower assertion, including the arithmetic mean and arbitrary
nonempty subsets of the band. The simplicity threshold is independent
of the Hölder order and of the measurement parameters. -/
theorem theorem_1_2_lower {H : Radial.Profile} (c : ClassicalFacts H)
    (p : PoissonRegularity) (ex : ExteriorExpansion) (h₂ : TwoOrders H)
    (hj : JacobiSignFormula) (hn : NormalVariationFormula) (hw : PolarJacobiFormula)
    (hl : SantaloIdentity) (hdisk : DiskFacts) :
    ∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
      5 ≤ (l:ℝ)+β → 0 < ε → ε ≤ η →
      SimpleFamily (smallClass l β ε) ∧
      (∃ F : Forward, Acoustic.ForwardProblem (smallClass l β ε) F) ∧
      ∀ D b : ℝ, 0 < D → 0 < b → LowerRates l β ε D b :=
  lower_of_collar c (fixed_from_poisson c p) ex h₂ (collar_data hj hl) hn hw hl hdisk

#print axioms collar_data
#print axioms theorem_1_2_lower
end Helmholtz.Simple.Diff.LowerAudit
end
end
