import HourAUniform
import HourDMeasured

/-!
Use the three physical legs at the same energy and the same bandwidth.
Only the two tested disks are relevant for the middle resolvent.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open Set Filter Topology MeasureTheory
open Helmholtz.P1S4Budget (first divided)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (inverseIntegral)
open Helmholtz.HourD (Operators BandGains)
open scoped Real

variable {a b h T A C ε : ℝ} {Ω : Set Plane} {X Y J W : Kernel}
    {χ ω : ℝ → ℝ} {m n : ℝ → Plane → ℝ} {p : Plane → ℝ}
    {s t R U : ResolvingRows} {q v : Signal} {rev : Bool} {u : Shape}
    {M : Signal →L[ℂ] BandData a b} {F : FilterChoice (turn*ε)}

def DiskDensity (a b h A : ℝ) (χ ω : ℝ → ℝ) (Ω : Set Plane) (R s : ResolvingRows)
    (m : Plane → ℝ) (X : Kernel) :=
  ∀ E ∈ Icc (a^2) (b^2), ∀ x ∈ Ω, ∀ y : Plane, ‖y‖ ≤ 2 →
    ‖factor h χ R s m E x y - timeKernel h ω X E x y‖ ≤ A*h^8

theorem disk_of_loss {m₀ : Plane → ℝ} (hl : windowLoss a b h 7 A χ ω R (arrivals h m₀ s) X)
    (Ω : Set Plane) : DiskDensity a b h A χ ω Ω R s m₀ X := by
  intro E hE x _ y _
  exact from_windowLoss hl hE x (fun _ => 1) y one_ne_zero

structure Comparison (rev : Bool) (T h A : ℝ) (Ω : Set Plane) (χ ω : ℝ → ℝ)
    (R U s t : ResolvingRows) (m n : Plane → ℝ) (X J Y W : Kernel)
    (M : Signal →L[ℂ] BandData a b) : Prop where
  measurement : measuresRows χ (orderRows rev R U) M
  compact : ∀ x ∉ Ω, ∀ E, R E x = 0
  clock : Continuous ω
  support : ∀ u ∉ times T, ω u = 0
  bounded : ∀ u ∈ times T, |ω u| ≤ A
  first : DiskDensity a b h A χ ω Ω R s m X
  third : DiskDensity a b h A χ ω Ω U t n Y
  second : ∀ E ∈ Icc (a^2) (b^2), ∀ z y : Plane, ‖z‖ ≤ 2 → ‖y‖ ≤ 2 →
    W E y z = upperTime h ω (adjKernel J) E y z

def Recovered (F : FilterChoice (turn*ε)) (h : ℝ) (p : Plane → ℝ) (q : Signal) :=
  ∀ x, (p x:ℂ) = (F.θ x:ℂ)*inverseIntegral (filterSpectrum F.β h q) x

def Comparison.correction
    (d : Comparison rev T h A Ω χ ω R U s t (m h) (n h) X J Y W M)
    (he : 0 < ε) (hh : 0 < h) (hA : 0 ≤ A) (hF : u.Compatible (turn*ε) F)
    (hp : Recovered F h p q)
    (H : ThreeBounds T h A (qNorm v) X J Y
      (Helmholtz.P1S4Budget.first m u.θ u.β ε h q) (divided m n u.θ u.β ε h v)) :
    Correction rev h T A 2 (qNorm v) Ω χ (m h) (n h) p W s t (F.test h v) M := by
  have hz (x : Plane) (hx : 2 < ‖x‖) : u.θ x = 0 := by
    change (u.t x:ℂ) = 0
    rw [u.cut.2.2.2.2 _ hx.le,Complex.ofReal_zero]
  have hq (x : Plane) (hx : Helmholtz.P1S4Budget.first m u.θ u.β ε h q x ≠ 0) : ‖x‖ ≤ 2 :=
    le_of_not_gt fun h' => hx (by simp [Helmholtz.P1S4Budget.first,hz x h'])
  have hv (x : Plane) (hx : divided m n u.θ u.β ε h v x ≠ 0) : ‖x‖ ≤ 2 :=
    le_of_not_gt fun h' => hx (by
      simp [divided,Helmholtz.P1S4Budget.factor,Helmholtz.P1S4Budget.formula,hz x h'])
  refine ⟨R,U,X,Y,J,ω,_,_,_,H.qtest,H.vtest,u.loc_cont he hh v,u.test_eq he hF hh v,
    u.defect_divided he hF q hp,u.test_divided he hF hh v,H.qmass,H.vmass,
    d.measurement,d.compact,d.clock,d.support,d.bounded,H.left,H.right,H.center,
    H.instantaneous,?_,?_,?_⟩
  · exact fun E hE x hx y hy => d.first E hE x hx y (hq y hy)
  · exact fun E hE x hx y hy => d.third E hE x hx y (hv y hy)
  · intro E hE z y hz hy
    rw [d.second E hE z y (hq z hz) (hv y hy),sub_self,norm_zero]
    positivity

theorem low_joint {m : Plane → ℝ} (hm : Continuous m) (hm' : ∀ x, 0 < m x)
    (hp : Continuous p) (hw : joint W) : joint (fun E => lowKernel E m p (W E)) := by
  have h : Continuous (fun x => (Real.sqrt (m x))⁻¹) :=
    hm.sqrt.inv₀ (fun x => (Real.sqrt_pos.2 (hm' x)).ne')
  unfold joint at hw ⊢
  unfold lowKernel
  exact (Complex.continuous_ofReal.comp continuous_fst).mul
    ((Complex.continuous_ofReal.comp (h.comp (continuous_snd.fst))).mul
      (hw.mul (Complex.continuous_ofReal.comp (h.comp continuous_snd.snd)))) |>.mul
        (Complex.continuous_ofReal.comp (hp.comp continuous_snd.snd))

theorem Comparison.recover (D : Operators) {r r' : Plane → ℝ}
    (d : Comparison rev T h A Ω χ ω R U (D.r (m h)) (D.r (n h)) (m h) (n h) X J Y W M)
    (he : 0 < ε) (hh : 0 < h) (hu : h ≤ 1) (hA : 0 ≤ A) (hF : u.Compatible (turn*ε) F)
    (hp : Recovered F h p q)
    (H : ThreeBounds T h A (qNorm v) X J Y
      (Helmholtz.P1S4Budget.first m u.θ u.β ε h q) (divided m n u.θ u.β ε h v))
    (ha : 0 < a) (hab : a ≤ b) (hΩ : IsCompact Ω)
    (hm : Continuous (m h)) (hn : Continuous (n h))
    (hm' : ∀ x, 0 < m h x) (hn' : ∀ x, 0 < n h x)
    (hs : positiveRows (D.r (m h))) (ht : positiveRows (D.r (n h))) (hχ : Continuous χ)
    (hw : joint W) (hK : GreenWindow (D.R (m h)) (m h) p W a b h C)
    (hr : BandGains D r (m h) a b h 2 C) (hr' : BandGains D r' (n h) a b h 2 C)
    (hc : Continuous p) (hz : onDisk 2 (F.test h v)) (hv : realTest v) :
    ∃ Y : BandData a b,
      (∀ᵐ E ∂bandMeasure a b, Y E =
        lowAngular rev 2 h χ (m h) p W (D.r (m h)) (D.r (n h)) (F.test h v) E) ∧
      ‖projectBand h M Y‖ ≤ projectionCost T A a b Ω*h^(1/2:ℝ)*qNorm v := by
  have hS := (norm_nonneg _).trans (qMass_norm v hv.1)
  refine (d.correction he hh hA hF hp H).project ha hab hh hu hA hS hΩ hm hn hm' hn' hs ht
    hχ hw (low_joint hm hm' hc hw)
    (fun k h => ⟨(hr k h).smooth,(hr' k h).smooth⟩) ?_ ?_ hz
  · intro E hE
    obtain ⟨_,_,_,_,_,hb⟩ := hK E hE
    exact hb
  · intro x hx
    have h := hp x
    rw [F.cut.2.2.2.2 _ hx.le,Complex.ofReal_zero,zero_mul] at h
    exact Complex.ofReal_eq_zero.mp h

end Helmholtz.Nontrapping.ShellGain.Causal
end
