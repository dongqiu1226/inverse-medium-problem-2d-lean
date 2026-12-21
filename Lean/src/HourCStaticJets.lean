import HourCStaticSandwich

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


theorem Family.uniform_near (A : Family) :
    ∃ R : ℝ, ∀ θ s, A.Region θ s → ∀ᶠ y in 𝓝 (θ,s), Limited R (A.raw y.1 y.2) := by
  classical
  let V := fun R : ℝ => interior {y : Param × ℝ | Limited R (A.raw y.1 y.2)}
  have hc : A.parameters ×ˢ A.times ⊆ ⋃ R, V R := by
    intro y hy
    obtain ⟨R,_,hR⟩ := A.support y.1 hy.1 y.2
    exact mem_iUnion.mpr ⟨R,mem_interior_iff_mem_nhds.mpr hR⟩
  obtain ⟨S,hs⟩ := (A.compact.prod A.interval).elim_finite_subcover V (fun _ => isOpen_interior) hc
  refine ⟨∑ j ∈ S, |j|,?_⟩
  intro θ s hθ
  obtain ⟨r,hr,hy⟩ := mem_iUnion₂.mp (hs (show (θ,s) ∈ A.parameters ×ˢ A.times from hθ))
  have hk : ∀ᶠ y in 𝓝 (θ,s), Limited r (A.raw y.1 y.2) := mem_interior_iff_mem_nhds.mp hy
  exact hk.mono fun y h => h.extend ((le_abs_self _).trans
    (Finset.single_le_sum (f:=fun j : ℝ => |j|) (fun j _ => abs_nonneg j) hr))

theorem Family.uniform_support (A : Family) :
    ∃ R : ℝ, ∀ y ∈ A.parameters ×ˢ A.times, Limited R (A.raw y.1 y.2) := by
  obtain ⟨R,hR⟩ := A.uniform_near
  exact ⟨R,fun y hy => (hR y.1 y.2 hy).self_of_nhds⟩

theorem bounded_tests : BoundedTests := by
  intro A
  obtain ⟨R,hR⟩ := A.uniform_support
  obtain ⟨C,hC,h⟩ := uniform_family (a:=fun y : Param × ℝ => A.raw y.1 y.2)
    (A.compact.prod A.interval) A.smooth hR
  refine ⟨‖(1:Op)‖+C,by positivity,?_⟩
  intro r hr θ s hθ
  unfold Family.quant
  split
  · exact (norm_sub_le _ _).trans (add_le_add le_rfl (h (θ,s) hθ _ hr))
  exact (h (θ,s) hθ _ hr).trans (le_add_of_nonneg_left (norm_nonneg _))

open scoped Gradient in
theorem smooth_clock (p : Program χ) (ha : ContDiff ℝ ∞ a) (hp : ∀ x, 0 < a x) :
    ContDiff ℝ ∞ (clockField p a) := by
  have hg : ContDiff ℝ ∞ (gradient a) :=
    (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (ha.fderiv_right (by simp))
  have h₁ : ContDiff ℝ ∞ (fun z : Pair => a z.1) := ha.comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun z : Pair => ‖z.2‖^2) := contDiff_snd.norm_sq ℝ
  have hr : ContDiff ℝ ∞ (reciprocal a) := h₁.div (h₁.add h₂)
    (fun z => (add_pos_of_pos_of_nonneg (hp z.1) (sq_nonneg _)).ne')
  have hH : ContDiff ℝ ∞ (Hamilton a) :=
    ((contDiff_const.div h₁ (fun z => (hp z.1).ne')).smul contDiff_snd).prodMk
      ((h₂.div (h₁.pow 2) (fun z => (sq_pos_of_pos (hp z.1)).ne')).smul (hg.comp contDiff_fst))
  have hq : ContDiff ℝ ∞ (P1S4Exterior.profile p) :=
    Complex.reCLM.contDiff.comp (p.q.smooth _)
  have hd : ContDiff ℝ ∞ (deriv (P1S4Exterior.profile p)) :=
    (hq.fderiv_right (by simp)).clm_apply (contDiff_const (c:=(1:ℝ)))
  exact (hd.comp hr).neg.smul ((hr.pow 2).smul hH)

namespace Family
variable (A : Family) (θ : Param)

def square (y : ℝ × Pair) := A.test θ y.1 y.2 ^ 2

def jet (s : ℝ) (V : Pair → ℝ × Pair) (z : Pair) :=
  fderiv ℝ (A.square θ) (s,z) (V z)

theorem square_smooth : ContDiff ℝ ∞ (A.square θ) :=
  (A.test_smooth θ).pow 2

theorem jet_limited (hθ : θ ∈ A.parameters) (s : ℝ) :
    ∃ R : ℝ, ∀ V : Pair → ℝ × Pair, ContDiff ℝ ∞ V → Limited R (A.jet θ s V) := by
  obtain ⟨R,_,hR⟩ := A.support θ hθ s
  refine ⟨R,?_⟩
  intro V hV
  refine ⟨(((A.square_smooth θ).fderiv_right (by simp)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply hV,?_⟩
  intro z hz
  have he : A.square θ =ᶠ[𝓝 (s,z)] (fun _ => if A.complement then 1 else 0) := by
    have h₁ : ∀ᶠ y in 𝓝 (s,z), Limited R (A.raw θ y.1) :=
      (show Tendsto (fun y : ℝ × Pair => (θ,y.1)) (𝓝 (s,z)) (𝓝 (θ,s)) from
        (continuous_const.prodMk continuous_fst).continuousAt).eventually hR
    have h₂ : ∀ᶠ y in 𝓝 (s,z), R < ‖y.2‖ :=
      continuous_snd.norm.continuousAt.eventually (Ioi_mem_nhds hz)
    filter_upwards [h₁,h₂] with y hy hu
    simp only [square,test,hy.vanish y.2 hu]
    split <;> norm_num
  rw [jet,he.fderiv_eq]
  simp

def timePart (s : ℝ) := A.jet θ s (fun _ => (1,0))
def xPart (s : ℝ) (W : Pair → Pair) := A.jet θ s (fun z => (0, (W z).1, 0))
def pPart (s : ℝ) (W : Pair → Pair) := A.jet θ s (fun z => (0, 0, (W z).2))

theorem split_principal (s t : ℝ) (W : Pair → Pair) :
    principal (A.test θ) W t s =
      A.timePart θ s + (t / |t|) • (A.xPart θ s W + A.pPart θ s W) := by
  funext z
  have hd : HasDerivAt (fun r : ℝ => (s+r,z+r • signed t (W z))) (1,signed t (W z)) 0 := by
    simpa only [one_smul] using!
      ((hasDerivAt_id' (0:ℝ)).const_add s).prodMk (((hasDerivAt_id' (0:ℝ)).smul_const
        (signed t (W z))).const_add z)
  have hg := (((A.square_smooth θ).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 hd
  have he : principal (A.test θ) W t s z =
      fderiv ℝ (A.square θ) (s,z) (1,signed t (W z)) := by
    simpa only [Helmholtz.P1S4Test.principal,directional,Function.comp_def,zero_smul,add_zero] using! hg.deriv
  rw [he]
  let L := fderiv ℝ (A.square θ) (s,z)
  let V := W z
  change L (1,(t/|t|) • V) = L (1,0) + (t/|t|) • (L (0,V.1,0) + L (0,0,V.2))
  rw [← map_add,← map_smul,← map_add]
  simp [Prod.mk_add_mk,Prod.smul_mk]

theorem action_split (hh : 0 < h) (hθ : θ ∈ A.parameters)
    (s t : ℝ) {W : Pair → Pair} (hw : ContDiff ℝ ∞ W) :
    action h (principal (A.test θ) W t s) =
      action h (A.timePart θ s) +
      (t / |t|) • (action h (A.xPart θ s W) + action h (A.pPart θ s W)) := by
  obtain ⟨R,hr⟩ := A.jet_limited θ hθ s
  have h₀ : Limited R (A.timePart θ s) := hr _ contDiff_const
  have h₁ : Limited R (A.xPart θ s W) :=
    hr _ (contDiff_const.prodMk (hw.fst.prodMk contDiff_const))
  have h₂ : Limited R (A.pPart θ s W) :=
    hr _ (contDiff_const.prodMk (contDiff_const.prodMk hw.snd))
  rw [A.split_principal,action_add hh h₀ ((h₁.add h₂).smul _),
    action_smul hh (h₁.add h₂),action_add hh h₁ h₂]
end Family

#print axioms bounded_tests
#print axioms smooth_clock
#print axioms Family.action_split
end Helmholtz.StaticConstruction
end
