import CnLeibniz

/-!
Appendix A. Space and time regularity needed for integration of the local Frenet identities. Joint continuity of the time derivative is used only in the open time strip.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

variable {m : Fn} {R L V t : ℝ} {P : ℝ → ℝ} {X : Family}
variable {a k K : Scalar} {n : ℕ}

structure Extra (P : ℝ → ℝ) (a k : Scalar) (L : ℝ) : Prop where
  widthCont : ContinuousOn (width P) (Icc 0 L)
  widthDiff : ContinuousOn (deriv (width P)) (Ioo 0 L)
  time : ContinuousOn (unpair (T k)) (openTimes L)
  slipPeriod : ∀ t ∈ Ioo 0 L, Function.Periodic (a t) 1

theorem inv_cont (g : AngleStrip m R P X L a k K)
    (hv : 0 < V) (hk : ∀ t ∈ Icc 0 L, ∀ u, 0 < k t u) :
    ContinuousOn (unpair (invCurv V k)) (box L) :=
  (continuousOn_const.mul g.joint.continuousOn).inv₀
    (fun z hz ↦ mul_ne_zero hv.ne' (hk _ hz.1 _).ne')

theorem panel_cont (g : AngleStrip m R P X L a k K) (e : Extra P a k L)
    (hv : 0 < V) (hk : ∀ t ∈ Icc 0 L, ∀ u, 0 < k t u) (n : ℕ) :
    ContinuousOn (unpair (panel (width P) (invCurv V k) n)) (box L) :=
  (e.widthCont.comp continuousOn_fst (fun _ hz ↦ hz.1)).mul
    (((inv_cont g hv hk).pow n).pow 2)

theorem sample_cont (g : AngleStrip m R P X L a k K) (e : Extra P a k L)
    (hv : 0 < V) (hk : ∀ t ∈ Icc 0 L, ∀ u, 0 < k t u) (hL : 0 ≤ L) (n : ℕ) :
    ContinuousOn (sample (width P) (invCurv V k) n) (Icc 0 L) :=
  average_local hL (panel_cont g e hv hk n)

theorem panel_time_cont (g : AngleStrip m R P X L a k K) (e : Extra P a k L)
    (hv : 0 < V) (hk : ∀ t ∈ Icc 0 L, ∀ u, 0 < k t u) (n : ℕ) :
    ContinuousOn (unpair (panelT V (width P) k n)) (openTimes L) := by
  have hs : openTimes L ⊆ box L := fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hw : ContinuousOn (fun z : ℝ × ℝ ↦ width P z.1) (openTimes L) :=
    e.widthCont.comp continuousOn_fst (fun _ hz ↦ (hs hz).1)
  have hd : ContinuousOn (fun z : ℝ × ℝ ↦ deriv (width P) z.1) (openTimes L) :=
    e.widthDiff.comp continuousOn_fst (fun _ hz ↦ hz.1)
  have hz : ContinuousOn (unpair (zeta V k n)) (openTimes L) :=
    ((inv_cont g hv hk).pow n).mono hs
  have hu : ContinuousOn (fun y ↦ dz n (unpair (zeta V k n) y) (unpair k y)
      (unpair (T k) y)) (openTimes L) :=
    ((continuousOn_const.mul hz).mul e.time).div g.joint.continuousOn
      (fun y hy ↦ (hk _ (hs hy).1 _).ne')
  exact (hd.mul (hz.pow 2)).add (hw.mul ((continuousOn_const.mul hz).mul hu))

theorem sample_derivative (g : AngleStrip m R P X L a k K) (e : Extra P a k L)
    (hv : 0 < V) (hk : ∀ t ∈ Icc 0 L, ∀ u, 0 < k t u) (ht : t ∈ Ioo 0 L) (n : ℕ) :
    HasDerivAt (sample (width P) (invCurv V k) n)
      (averageU (panelT V (width P) k n) t) t := by
  apply average_deriv (panel_cont g e hv hk n) (panel_time_cont g e hv hk n) _ ht
  intro s hs u _
  obtain ⟨θ,hθ,_⟩ := g.charts s ⟨hs.1,hs.2.le⟩ u
  exact panel_derivative hv (hk _ (Ioo_subset_Icc_self hs) _) hθ.here.dk hθ.here.dw n

theorem slope_slice (g : AngleStrip m R P X L a k K) (ht : t ∈ Ioc 0 L) :
    Continuous (U k t) ∧ Continuous (a t) ∧ Continuous (U a t) := by
  have h₁ : Continuous (U k t) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    obtain ⟨θ,hθ,_⟩ := g.charts t ht u
    exact hθ.second.continuousAt
  have h₂ : Continuous (a t) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    obtain ⟨θ,hθ,_⟩ := g.charts t ht u
    exact hθ.here.da.second.continuousAt
  have he : U a t = fun u ↦ deriv (width P) t + width P t*(k t u)^2 := by
    funext u
    obtain ⟨θ,hθ,_⟩ := g.charts t ht u
    linarith only [hθ.here.angular_velocity.1]
  have hc : Continuous (k t) := g.joint.comp (continuous_const.prodMk continuous_id)
  rw [he]
  exact ⟨h₁,h₂,continuous_const.add (continuous_const.mul (hc.pow 2))⟩

theorem power_slice (g : AngleStrip m R P X L a k K)
    (hv : 0 < V) (hk : ∀ u, 0 < k t u) (ht : t ∈ Ioc 0 L) (n : ℕ) :
    Continuous (zeta V k n t) ∧ Continuous (U (zeta V k n) t) ∧
      ∀ s, HasDerivAt (zeta V k n t) (U (zeta V k n) t s) s := by
  have hc : Continuous (k t) := g.joint.comp (continuous_const.prodMk continuous_id)
  have hz : Continuous (zeta V k n t) :=
    ((continuous_const.mul hc).inv₀ (fun s ↦ mul_ne_zero hv.ne' (hk s).ne')).pow n
  have hd (s : ℝ) : HasDerivAt (zeta V k n t)
      (dz n (zeta V k n t s) (k t s) (U k t s)) s := by
    obtain ⟨θ,hθ,_⟩ := g.charts t ht s
    exact zeta_space hv (hk s) hθ.here.dk n
  have he : U (zeta V k n) t = fun s ↦ dz n (zeta V k n t s) (k t s) (U k t s) :=
    funext fun s ↦ (hd s).deriv
  rw [he]
  exact ⟨hz,((continuous_const.mul hz).mul (slope_slice g ht).1).div hc
    (fun s ↦ (hk s).ne'),hd⟩

#print axioms inv_cont
#print axioms panel_cont
#print axioms sample_cont
#print axioms panel_time_cont
#print axioms sample_derivative
#print axioms slope_slice
#print axioms power_slice

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
