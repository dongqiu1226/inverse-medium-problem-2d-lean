import CnSobolevExtension

/-!
Lemma 3.2. Choose the continuous representative by the explicit double
Fourier transform at the reflected point. Restriction restores the original
disk norm and the original weak derivatives even if the cost of extension
is large. This also supplies the compact extension used in Proposition 3.3.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)


variable {u v : Field} {r M : ℝ}

def inversionRep (v : Field) : Field := fun x ↦ hat (hat v) (-x)

theorem inversion_preserves (hp : PlaneInversion) (hi : Integrable v)
    (hs : Sobolev 2 v M) :
    Continuous (inversionRep v) ∧ v =ᵐ[volume] inversionRep v ∧
      Sobolev 2 (inversionRep v) M := by
  have ht := integrable_hat_h2 hi hs
  have he := hp v hi ht
  have hf : powerEnergy 2 v = powerEnergy 2 (inversionRep v) := by
    funext ξ
    have hh : hat v = hat (inversionRep v) := hat_congr_ae he
    rw [powerEnergy,hh,powerEnergy]
  exact ⟨(hat_continuous_l1 ht).comp continuous_neg,he,by rwa [Sobolev,← hf]⟩

theorem representative_cost (hex : DiskExtension) (hp : L1Plancherel)
    (hi : PlaneInversion) (hr : 0 < r) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : Field, ∀ M : ℝ, WeakTwo r u M →
      ∃ f : Field, Htwo r f M ∧ SameDisk r u f ∧
        HasCompactSupport f ∧ Sobolev 2 f (D*M) := by
  obtain ⟨D,hD,hd⟩ := hex _ hr
  refine ⟨D,hD,?_⟩
  intro u M hu
  obtain ⟨v,w,he,hv,_,hv₁,hw,hw₂,hg,hb⟩ := hd _ _ hu
  obtain ⟨hc,h₁,h₂⟩ := inversion_preserves hi hv₁ (hg.energy hp hw hw₂ hb)
  have he' : SameDisk r u (inversionRep v) := by
    filter_upwards [he,h₁] with x hx hy hr'
    exact (hx hr').trans hy
  exact ⟨inversionRep v,hu.continuous_rep hc he',he',compact_of_ae hv hc h₁,h₂⟩

theorem compact_extension (hex : DiskExtension) (hp : L1Plancherel)
    (hi : PlaneInversion) : CompactExtension := by
  intro r hr
  obtain ⟨D,hD,hd⟩ := representative_cost hex hp hi hr
  refine ⟨D,hD,?_⟩
  intro u M hu
  obtain ⟨f,hf,he,hc,hs⟩ := hd _ _ hu.weak
  exact ⟨f,hf.1,hc,he.symm.pointwise hf.1 hu.1,hs⟩

theorem weak_slice_rep (hex : DiskExtension) (hp : L1Plancherel) (hi : PlaneInversion)
    {n : Medium} {k : ℝ} (hu : WeakTwo 6 u M) (he : LocalEquation 6 n (k:ℂ) u) :
    ∃ v : Field, EntireSlice n k v M ∧ SameDisk 6 u v := by
  obtain ⟨_,_,hd⟩ := representative_cost hex hp hi (by norm_num : (0:ℝ)<6)
  obtain ⟨v,hv,ha,_,_⟩ := hd u M hu
  exact ⟨v,⟨hv,he.change ha⟩,ha⟩

theorem small_resolvent {R : Resolvent} {n : Medium} {k : ℝ}
    (h : cutResolvent R n k 7 7) : cutResolvent R n k 1 (9/8) := by
  intro d F f hc hs he hr hu
  have ha := h d F f hc (hs.trans (Metric.closedBall_subset_closedBall
    (by norm_num : (1:ℝ) ≤ 7))) he hr hu
  filter_upwards [ha] with x hx hx'
  exact hx (hx'.trans (by norm_num))

#print axioms inversion_preserves
#print axioms representative_cost
#print axioms compact_extension
#print axioms weak_slice_rep
#print axioms small_resolvent

end Helmholtz.Direct.Comparison
end
