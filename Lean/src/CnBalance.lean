import CnStripJet

/-!
Appendix A, lines 2773–2785. Integrate the material flux, including its tangential component. Periodicity makes its boundary contribution exactly zero.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

variable {m : Fn} {R L V t : ℝ} {P : ℝ → ℝ} {X : Family}
variable {a k K : Scalar} {n : ℕ}

theorem derivative_period {f : ℝ → ℝ} (hf : Function.Periodic f 1)
    (hd : Differentiable ℝ f) (u : ℝ) : deriv f (u+1) = deriv f u := by
  have h := (hd (u+1)).hasDerivAt.comp u ((hasDerivAt_id' u).add_const 1)
  have hh : (fun s ↦ f (s+1)) = f := funext hf
  have he : HasDerivAt f (deriv f (u+1)) u := by
    simpa only [Function.comp_def,hh,mul_one] using h
  exact he.deriv.symm

theorem same_flux (g : AngleStrip m R P X L a k K) (e : Extra P a k L)
    (ht : t ∈ Ioo 0 L) (V : ℝ) (n : ℕ) :
    stream V (width P) a k n t 1 = stream V (width P) a k n t 0 := by
  have h₁ := e.slipPeriod t ht 0
  have hp := g.periodic t (Ioo_subset_Icc_self ht)
  have h₂ := hp 0
  have h₃ := derivative_period hp (g.differentiable t ⟨ht.1,ht.2.le⟩) 0
  rw [zero_add] at h₁ h₂ h₃
  simp only [stream,zeta,invCurv,U,h₁,h₂,h₃]

theorem stream_cont (g : AngleStrip m R P X L a k K)
    (hv : 0 < V) (hk : ∀ u, 0 < k t u) (ht : t ∈ Ioc 0 L) (n : ℕ) :
    Continuous (streamU V (width P) a k n t) := by
  have hc : Continuous (k t) := g.joint.comp (continuous_const.prodMk continuous_id)
  have hd := g.spaceCont t ⟨ht.1.le,ht.2⟩
  obtain ⟨hu,ha,hb⟩ := slope_slice g ht
  have hz := (power_slice g hv hk ht n).1
  have h₁ := ((hd.mul hc).sub (hu.mul hu)).div (hc.pow 2)
    (fun u ↦ pow_ne_zero 2 (hk u).ne')
  have h₂ := hu.div hc (fun u ↦ (hk u).ne')
  have h₃ : Continuous (fun u ↦ dz n (zeta V k n t u) (k t u) (U k t u)) :=
    ((continuous_const.mul hz).mul hu).div hc (fun u ↦ (hk u).ne')
  exact ((hb.sub (continuous_const.mul h₁)).mul (hz.pow 2)).add
    ((ha.sub (continuous_const.mul h₂)).mul ((continuous_const.mul hz).mul h₃))

theorem zero_flux (g : AngleStrip m R P X L a k K) (e : Extra P a k L)
    (hv : 0 < V) (hk : ∀ u, 0 < k t u) (ht : t ∈ Ioo 0 L) (n : ℕ) :
    (∫ y in (0:ℝ)..1, streamU V (width P) a k n t y) = 0 := by
  have hi : t ∈ Ioc 0 L := ⟨ht.1,ht.2.le⟩
  have hd (u : ℝ) :
      HasDerivAt (stream V (width P) a k n t) (streamU V (width P) a k n t u) u := by
    obtain ⟨_,h,_⟩ := g.charts t hi u
    exact stream_derivative hv (hk u) h n
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    ((stream_cont g hv hk hi n).intervalIntegrable _ _),same_flux g e ht,sub_self]

theorem integrated_flux (g : AngleStrip m R P X L a k K) (e : Extra P a k L)
    (hv : 0 < V) (hk : ∀ s ∈ Icc 0 L, ∀ u, 0 < k s u)
    (ht : t ∈ Ioo 0 L) (n : ℕ) :
    averageU (panelT V (width P) k n) t +
      2*diss (width P t) (U (zeta V k n) t) ≤
        ∫ u in (0:ℝ)..1, potential (width P t) (K t) (zeta V k n t) n u := by
  have hi : t ∈ Ioc 0 L := ⟨ht.1,ht.2.le⟩
  have hp := hk t (Ioo_subset_Icc_self ht)
  have hf : ContinuousOn (panelT V (width P) k n t) (Icc 0 1) :=
    (panel_time_cont g e hv hk n).comp (continuousOn_const.prodMk continuousOn_id)
      (fun u hu ↦ ⟨ht,hu⟩)
  have h₁ : IntervalIntegrable (panelT V (width P) k n t) volume 0 1 :=
    (show ContinuousOn (panelT V (width P) k n t) (uIcc 0 1) by
      simpa only [uIcc_of_le zero_le_one] using hf).intervalIntegrable
  obtain ⟨hz,hb,_⟩ := power_slice g hv hp hi n
  have hK : Continuous (K t) := g.ambient.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (potential (width P t) (K t) (zeta V k n t) n) :=
    (continuous_const.mul hK).mul (hz.pow 2)
  have h₂ := (((hb.pow 2).div_const (width P t)).intervalIntegrable (μ := volume) 0 1).const_mul
    (2:ℝ)
  have h₃ := (stream_cont g hv hp hi n).intervalIntegrable (μ := volume) 0 1
  have h₄ := hc.intervalIntegrable (μ := volume) 0 1
  have he (u : ℝ) (_ : u ∈ Icc (0:ℝ) 1) :
      panelT V (width P) k n t u + 2*((U (zeta V k n) t u)^2/width P t) ≤
        streamU V (width P) a k n t u +
          potential (width P t) (K t) (zeta V k n t) n u := by
    obtain ⟨_,ha,hg⟩ := g.charts t hi u
    exact flux_upper hv (hp u) ha hg n
  have hs := intervalIntegral.integral_mono_on zero_le_one (h₁.add h₂) (h₃.add h₄) he
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_add h₃ h₄,
    intervalIntegral.integral_const_mul,zero_flux g e hv hp ht n,zero_add] at hs
  exact hs

#print axioms derivative_period
#print axioms same_flux
#print axioms stream_cont
#print axioms zero_flux
#print axioms integrated_flux

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
