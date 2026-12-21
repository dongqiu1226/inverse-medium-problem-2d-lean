import HourAAverage

/-!
Lemma 4.7. A uniform pointwise three-leg bound before averaging over
time or energy. Resolve the two input symbols and the middle symbol
separately, using the same flow. Each triple is estimated by the
physical-box calculation with coefficient one.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open Set Filter Topology MeasureTheory
open Helmholtz.P1Path Helmholtz.Interfaces
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget Helmholtz.P1S4Actual
open Helmholtz.P1S4Moving Helmholtz.P1S4Profile Helmholtz.P1S4RawProp
open Helmholtz.WFA3 (CutPair Resolution resolve boxes product expand_product)
open Helmholtz.P1S4Integral (term)
open scoped SchwartzMap Real

variable {B Z : Set Phase} {R l T d r ε : ℝ} {Φ : Flow}
    {m n : ℝ → Plane → ℝ} {χ ϑ : ℝ → ℝ} {L J N : CutPair B R l}

theorem resolution_joint (D : Resolution L m χ Φ T d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Joint (L.W m χ) h := by
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr fun i => (D.box i).leg.joint]
    with h hh hj
  have h' : 0 < h := hh
  unfold Joint
  simp_rw [D.reconstruct h h']
  exact continuous_finsetSum _ (fun i _ => hj i)

theorem resolve_term (D : Resolution L m χ Φ T d) (E : Resolution J m ϑ Φ T d)
    (F : Resolution N n χ Φ T d) {h : ℝ} (hh : 0 < h) (x : Plane)
    (t : Times) (q v : Plane → ℂ) :
    term (side (L.W m χ) h (-(t 0)) x) (side (N.W n χ) h (-(t 2)) x)
      (hub (J.W m ϑ) h (t 1)) q v =
      product D.box E.box F.box h x t 1 q v := by
  have h₁ : side (L.W m χ) h (-(t 0)) x =
      (fun y => ∑ i, side (D.box i).leg.W h (-(t 0)) x y) :=
    funext fun y => D.side_eq hh _ x y
  have h₂ : hub (J.W m ϑ) h (t 1) =
      (fun y z => ∑ i, hub (E.box i).leg.W h (t 1) y z) :=
    funext fun y => funext fun z => E.hub_eq hh _ y z
  have h₃ : side (N.W n χ) h (-(t 2)) x =
      (fun y => ∑ i, side (F.box i).leg.W h (-(t 2)) x y) :=
    funext fun y => F.side_eq hh _ x y
  rw [Helmholtz.WFA3.product,h₁,h₂,h₃,one_mul]

def Instant (T h C : ℝ) (X J Y : ℝ → Plane → Plane → ℂ)
    (q v : Plane → ℂ) (Q S : ℝ) : Prop :=
  ∀ x : Plane, ∀ u ∈ times T, ∀ t ∈ future T, ∀ w ∈ times T,
    ‖term (X u x) (Y w x) (J t) q v‖ ≤ C*h^3*Q*S

def outerLeg (L : CutPair B R l) (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (h : ℝ) :=
  fun t => side (L.W m χ) h (-t)

def centerLeg (J : CutPair B R l) (m : ℝ → Plane → ℝ) (ϑ : ℝ → ℝ) (h : ℝ) :=
  fun t => hub (J.W m ϑ) h t

set_option maxHeartbeats 900000 in
theorem instant_static (hc : Calculus) (a : Point → ℝ) (ha : ContDiff ℝ 1 a)
    (T : ℝ) (hT : 0 ≤ T) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, z.2 ≠ 0)
    (hm : Smoothing m) (hn : Smoothing n)
    (hu : LimitUniqueness m) (hv : LimitUniqueness n)
    (hu' : Approaches m a) (hv' : Approaches n a) {Ψ Ξ : ℝ → Flow}
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hΞ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (n h) z (fun t => Ξ h t z))
    (θ β : 𝓢(Plane,ℂ)) (hk : HasCompactSupport (θ : Plane → ℂ))
    (hβ : ∀ y, 2 < ‖y‖ → β y = 0) (R l : ℝ) (hl : 0 < l) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → 8*π*ε < r →
      ∀ {χ ϑ : ℝ → ℝ}, Profile χ → Profile ϑ →
      ∀ (L J N : CutPair B R l) (z : Phase), z ∈ Z →
      near L.incoming z r → near N.incoming z r →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
        Joint (L.W m χ) h ∧ Joint (J.W m ϑ) h ∧ Joint (N.W n χ) h ∧
        ∀ q v : Signal, Test (first m θ β ε h q) ∧ Test (divided m n θ β ε h v) ∧
          Instant T h C (outerLeg L m χ h) (centerLeg J m ϑ h) (outerLeg N n χ h)
            (first m θ β ε h q) (divided m n θ β ε h v) ‖q‖ ‖v‖ := by
  obtain ⟨Φ,hΦ,hadd,hrev,henergy,hclose,hclose'⟩ :=
    Helmholtz.P1S4Reference.common ha hm hn hu hv hu' hv' hΨ hΞ
  let X : Helmholtz.WFA3.Medium m Φ := ⟨Ψ,hm,hu,hΨ,hclose⟩
  let Y : Helmholtz.WFA3.Medium n Φ := ⟨Ξ,hn,hv,hΞ,hclose'⟩
  obtain ⟨r,d,hr,hd,_,H⟩ := low_point Φ a hΦ hadd hrev T hT hz hb
    (fun z h => henergy z (he z h)) hm hn θ β hk hβ R l hl
  refine ⟨r,hr,?_⟩
  intro ε he₀ hε χ ϑ hχ hϑ L J N z hZ hL hN
  obtain ⟨D⟩ := resolve hc X hχ L hT hd
  obtain ⟨E⟩ := resolve hc X hϑ J hT hd
  obtain ⟨F⟩ := resolve hc Y hχ N hT hd
  let ι := (Fin F.outSize × Fin F.inSize) × (Fin D.outSize × Fin D.inSize) ×
    (Fin E.outSize × Fin E.inSize)
  let P := boxes D.box E.box F.box hZ (D.near_start hL) (F.near_start hN)
  obtain ⟨C,hC,hbound⟩ := H ε he₀ hε P 2 le_rfl (↑(3:ℕ)) 1
  refine ⟨(Fintype.card ι:ℝ)*C,by positivity,?_⟩
  have hsum := expand_product D.box E.box F.box hZ (D.near_start hL) (F.near_start hN)
  filter_upwards [hbound,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)),hsum,first_test hm θ β hk he₀,
    divided_test hm hn θ β hk he₀,resolution_joint D,resolution_joint E,resolution_joint F]
    with h hbound hh hu hsum hq hv hD hE hF
  have hh' : 0 < h := hh
  have hu' : h ≤ 1 := (show h < 1 from hu).le
  have hw : ‖(1:ℂ)‖ ≤ 1*(h^2)⁻¹ := by
    rw [norm_one,one_mul]
    exact (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hh'.le hu')
  refine ⟨hD,hE,hF,?_⟩
  intro q v
  refine ⟨hq q,hv v,?_⟩
  intro x u hu t ht w hw'
  let τ : Times := ![u,t,w]
  have ht' : ∀ i, |τ i| ≤ T := by
    intro i
    fin_cases i
    · exact abs_le.mpr hu
    · exact abs_le.mpr ht.2
    · exact abs_le.mpr hw'
  change ‖term (side (L.W m χ) h (-(τ 0)) x) (side (N.W n χ) h (-(τ 2)) x)
    (hub (J.W m ϑ) h (τ 1)) _ _‖ ≤ _
  rw [resolve_term D E F hh',hsum x τ 1 _ _ (hq q) (hv v)]
  refine (norm_sum_le _ _).trans ?_
  have hpoint (i : ι) := hbound i x τ 1 ht' hw q v
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.rpow_natCast] at htotal
  exact htotal.trans_eq (by ring)

end Helmholtz.Nontrapping.ShellGain.Causal
end
