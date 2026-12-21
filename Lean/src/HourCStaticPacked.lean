import HourCStaticPhaseJet

noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}


abbrev Tag := (Param × ℝ) × ℝ
abbrev Point := Tag × Pair × ℝ × Differential

def assemble (m : ℝ → Plane → ℝ) (h : ℝ) (τ : Tag) (z : Pair) : Point :=
  (τ,scalePhase h z,sampled m h z)

def zone : Set Point := {y | 0 < y.2.2.1}

theorem zone_open : IsOpen zone :=
  isOpen_lt continuous_const continuous_snd.snd.fst

def coefficientField (p : Program χ) (y : Point) : Pair :=
  let ξ := y.2.1.2
  let a := y.2.2.1
  let g := (InnerProductSpace.toDual ℝ Plane).symm y.2.2.2
  let r := a/(a+‖ξ‖^2)
  (-deriv (P1S4Exterior.profile p) r) •
    (r^2 • ((2/a) • ξ,(‖ξ‖^2/a^2) • g))

def amplitude (A : Family) (p : Program χ) (y : Point) :=
  fderiv ℝ (A.square y.1.1.1) (y.1.1.2,y.2.1) (1,y.1.2 • coefficientField p y)

theorem coefficient_smooth (p : Program χ) : ContDiffOn ℝ ∞ (coefficientField p) zone := by
  have hξ : ContDiff ℝ ∞ (fun y : Point => y.2.1.2) := contDiff_snd.fst.snd
  have ha : ContDiffOn ℝ ∞ (fun y : Point => y.2.2.1) zone := contDiff_snd.snd.fst.contDiffOn
  have hg : ContDiffOn ℝ ∞ (fun y : Point =>
      (InnerProductSpace.toDual ℝ Plane).symm y.2.2.2) zone :=
    ((InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      contDiff_snd.snd.snd).contDiffOn
  have h₂ : ContDiffOn ℝ ∞ (fun y : Point => ‖y.2.1.2‖^2) zone := (hξ.norm_sq ℝ).contDiffOn
  have hr : ContDiffOn ℝ ∞ (fun y : Point => y.2.2.1 / (y.2.2.1+‖y.2.1.2‖^2)) zone :=
    ha.div (ha.add h₂) (fun y hy =>
      (add_pos_of_pos_of_nonneg (show 0 < y.2.2.1 from hy) (sq_nonneg _)).ne')
  have hH : ContDiffOn ℝ ∞ (fun y : Point =>
      ((2/y.2.2.1) • y.2.1.2,(‖y.2.1.2‖^2/y.2.2.1^2) •
        (InnerProductSpace.toDual ℝ Plane).symm y.2.2.2)) zone :=
    ((contDiffOn_const.div ha (fun y hy => (show 0 < y.2.2.1 from hy).ne')).smul
      hξ.contDiffOn).prodMk ((h₂.div (ha.pow 2) (fun y hy =>
        (sq_pos_of_pos (show 0 < y.2.2.1 from hy)).ne')).smul hg)
  have hq : ContDiff ℝ ∞ (P1S4Exterior.profile p) :=
    Complex.reCLM.contDiff.comp (p.q.smooth _)
  have hd : ContDiff ℝ ∞ (deriv (P1S4Exterior.profile p)) :=
    (hq.fderiv_right (by simp)).clm_apply (contDiff_const (c:=(1:ℝ)))
  exact (hd.comp_contDiffOn hr).neg.smul ((hr.pow 2).smul hH)

theorem amplitude_smooth (A : Family) (p : Program χ) :
    ContDiffOn ℝ ∞ (amplitude A p) zone := by
  let f := fun z : ℝ × Pair => fun θ : Param => A.square θ z
  have hraw : ContDiff ℝ ∞ (fun q : (ℝ × Pair) × Param => A.raw q.2 q.1.1 q.1.2) :=
    A.smooth.comp ((contDiff_snd.prodMk contDiff_fst.fst).prodMk contDiff_fst.snd)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := by
    by_cases hc : A.complement = true
    · simpa only [Function.uncurry,f,Family.square,Family.test,hc,if_true] using!
        ((contDiff_const (c:=(1:ℝ))).sub hraw).pow 2
    simpa only [Function.uncurry,f,Family.square,Family.test,if_neg hc] using! hraw.pow 2
  have hd : ContDiff ℝ ∞ (fun y : Point => fderiv ℝ (A.square y.1.1.1) (y.1.1.2,y.2.1)) :=
    (P1S4Bundle.partial_smooth hf).comp
      ((contDiff_fst.fst.snd.prodMk contDiff_snd.fst).prodMk contDiff_fst.fst.fst)
  exact hd.contDiffOn.clm_apply (contDiffOn_const.prodMk
    (contDiff_fst.snd.contDiffOn.smul (coefficient_smooth p)))

def weight (A : Family) (p : Program χ) (a : Plane → ℝ) (τ : Tag) :=
  A.timePart τ.1.1 τ.1.2 + τ.2 • (A.xPart τ.1.1 τ.1.2 (clockField p a) +
    A.pPart τ.1.1 τ.1.2 (clockField p a))

theorem weight_as_jet (A : Family) (p : Program χ) (a : Plane → ℝ) (τ : Tag) :
    weight A p a τ = A.jet τ.1.1 τ.1.2 (fun z => (1,τ.2 • clockField p a z)) := by
  funext z
  let L := fderiv ℝ (A.square τ.1.1) (τ.1.2,z)
  let V := clockField p a z
  change L (1,0) + τ.2 • (L (0,V.1,0) + L (0,0,V.2)) = L (1,τ.2 • V)
  rw [←map_add,←map_smul,←map_add]
  simp [Prod.mk_add_mk,Prod.smul_mk]

theorem weight_factor (A : Family) (p : Program χ) (m : ℝ → Plane → ℝ) (h : ℝ) (τ : Tag) :
    weight A p (m h) τ ∘ scalePhase h = amplitude A p ∘ assemble m h τ := by
  rw [weight_as_jet]
  rfl

theorem assemble_jets {C : ℝ} (hc : 1 ≤ C) (hh : 0 < h) (hu : unit h ≤ 1)
    (hj : JetBound (sampled m h) N C) (τ : Tag) : JetBound (assemble m h τ) N C :=
  (constant_jet hc _ τ).pair ((phase_jets hc _ hh hu).pair hj)

#print axioms amplitude_smooth
#print axioms weight_factor
#print axioms assemble_jets
end Helmholtz.StaticConstruction
end
