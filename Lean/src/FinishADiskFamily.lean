import FinishADiskProof

/-! Lemma 4.3 on the entire family, with arbitrary moving choices
of the coefficient. The same clock works for all orders, both the
compact energy window and its complement, and every spatial test. -/
noncomputable section
namespace Helmholtz.Main.Evaluation
open MeasureTheory Set Filter
open scoped Topology ContDiff Real
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (Pair Smoothing timeIntegral)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.HourD (Operators)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.WaveWindow.Control (Eligible)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2400000

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m : ℝ → Plane → ℝ} {χ η «ω» : ℝ → ℝ} {a b R S d k₀ A h E T : ℝ}

def AtOrder (D : Operators) (R a b : ℝ) (q : Plane → ℝ) (η χ «ω» : ℝ → ℝ)
    (j n : ℕ) (h C : ℝ) :=
  let m := fun _ : ℝ => q
  let W := fun E => (fun p => (χ E:ℂ)*localDensity D R m h E p) -
    timeIntegral «ω» (evolution R m η χ) h E
  (∀ E ∈ Icc (a^2) (b^2), ContDiff ℝ ∞ (W E) ∧
    ∀ p, ‖iteratedFDeriv ℝ j (W E) p‖ ≤ C*h^n) ∧
  (∀ E ∉ Icc (a^2) (b^2), ∀ p,
    ‖timeIntegral «ω» (evolution R m η χ) h E p‖ ≤ C*h^n/(1+|E|)^n)

def RealOrder (D : Operators) (R a b : ℝ) (q : Plane → ℝ) (η χ «ω» : ℝ → ℝ)
    (j : ℕ) (M h C : ℝ) :=
  let m := fun _ : ℝ => q
  let W := fun E => (fun p => (χ E:ℂ)*localDensity D R m h E p) -
    timeIntegral «ω» (evolution R m η χ) h E
  (∀ E ∈ Icc (a^2) (b^2), ContDiff ℝ ∞ (W E) ∧
    ∀ p, ‖iteratedFDeriv ℝ j (W E) p‖ ≤ C*h^M) ∧
  (∀ E ∉ Icc (a^2) (b^2), ∀ p,
    ‖timeIntegral «ω» (evolution R m η χ) h E p‖ ≤ C*h^M*(1+|E|)^(-M))

theorem AtOrder.real {v : Plane → ℝ} {M C : ℝ} {j n : ℕ}
    (p : AtOrder D R a b v η χ «ω» j n h C) (hh : 0 < h) (hu : h ≤ 1)
    (hc : 0 < C) (hn : M ≤ n) : RealOrder D R a b v η χ «ω» j M h C := by
  have hv : h^n ≤ h^M := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh hu hn
  have h₁ := mul_le_mul_of_nonneg_left hv hc.le
  refine ⟨fun E hE => ⟨(p.1 E hE).1,fun z => ((p.1 E hE).2 z).trans h₁⟩,?_⟩
  intro E hE z
  refine (p.2 E hE z).trans ?_
  rw [div_eq_mul_inv,← Real.rpow_natCast (1+|E|),← Real.rpow_neg (by positivity)]
  exact mul_le_mul h₁ (Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_right (abs_nonneg E)) (neg_le_neg hn)) (by positivity) (by positivity)

theorem all_real_orders {I : Type} (v : I → ℝ → Plane → ℝ)
    (hp : ∀ j n : ℕ, ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : I,
      AtOrder D R a b (v i h) η χ «ω» j n h C) :
    ∀ (j : ℕ) (M : ℝ), ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : I,
      RealOrder D R a b (v i h) η χ «ω» j M h C := by
  intro j M
  obtain ⟨n,hn⟩ := exists_nat_gt M
  obtain ⟨C,hC,h⟩ := hp j n
  refine ⟨C,hC,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with h ht hh hu i
  exact (ht i).real hh (le_of_lt hu) hC hn.le

#print axioms all_real_orders

theorem orders (e : Interior) (q : Homogeneous) (P : Physics Y G D S k₀ A d)
    (hr : 0 < R) (hs : 2*R < S) (hm : Smoothing m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (u : Energy χ a b) (c : Clock «ω» T) (X : Exit m χ «ω» S T)
    (g : Profile η) (he : ∀ t ∈ tsupport χ, η t = 1) (j n : ℕ) :
    ∃ c₀ : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ c₀,
      AtOrder D R a b (m h) η χ «ω» j n h C := by
  obtain ⟨hj,hrep⟩ := difference_jets e q P hr hs hm (hg.mono fun _ h => h.2) u c g
  have hop := residual_small P hr hs hm hg u c X g he
  have hp := P1S4Mean.rapid hop hrep (WFA0.lipschitz hj)
  obtain ⟨L,hL,h₁⟩ := hj.rapid hp j n
  obtain ⟨Z,hZ,h₂⟩ := band_outside e hr hm u c g n
  refine ⟨max L Z,?_⟩
  filter_upwards [h₁,h₂,hj.1,P1S4Resolvent.resolves hm,self_mem_nhdsWithin]
    with h hv hw hs' hJ hh C hC
  have hp' : 0 < h := hh
  constructor
  · intro E hE
    have hb : |E| ≤ b^2 := by
      rw [abs_of_nonneg ((sq_nonneg _).trans hE.1)]
      exact hE.2
    have h₃ := hs' E hb
    have h₄ := hv E hb trivial
    rw [clip_eq hE,difference_eq hp' u.profile c.smooth.continuous c.compact hJ.2] at h₃ h₄
    exact ⟨h₃,fun p => (h₄ p).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans hC) (by positivity))⟩
  intro E hE p
  exact (hw E hE p).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC) (by positivity)) (by positivity))

#print axioms orders
end Helmholtz.Main.Evaluation

namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter
open scoped Topology
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Main.Evaluation
open Helmholtz.Interfaces (TimeInput Pair)
variable {S : Set Medium} {G U : Set Coeff} {l u L S₀ K k₀ d R : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {Y : Radial.Profile} {D : Operators} {χ : ℝ → ℝ}

theorem Experiment.lemma_4_3_kernel (P : Experiment S G U μ Y D l u L S₀ K k₀ d)
    (e : Interior) (q : Homogeneous) (H : Profile χ) (r : ℝ)
    (hr : 0 < R) (hs : 2*R < S₀) :
    ∃ (a b T : ℝ) (η «ω» : ℝ → ℝ), 0 < T ∧ r ≤ T ∧ a < b ∧ Energy χ a b ∧
      Profile η ∧ (∀ t ∈ tsupport χ, η t = 1) ∧ Clock «ω» (T+2) ∧
      (∀ t, |t| ≤ T → «ω» t = 1) ∧ (∀ t, 2*T ≤ |t| → «ω» t = 0) ∧
      (∀ σ : ℝ → S, Actual D R a b (movingAt μ σ) η χ ∧
        ∀ Z : Set Interfaces.Pair, IsCompact Z →
          TimeInput χ (localDensity D R (movingAt μ σ)) (evolution R (movingAt μ σ) η χ)
            (Icc (a^2) (b^2)) Z T) ∧
      ∀ j n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v : S,
        AtOrder D R a b (smoothAt μ v.val.n h) η χ «ω» j n h C := by
  obtain ⟨η,a,b,_,hab,u,g,he⟩ := Early.energy_band H
  obtain ⟨T,«ω»,ht,hr',c,hw,hready⟩ := long_plateau P.reference P.physics.spectral
    P.finite P.escape P.physics.radius u r
  have ht' : 0 < T := by linarith
  have hd : T+2 ≤ 2*T := by linarith
  refine ⟨a,b,T,η,«ω»,ht',hr',hab,u,g.profile,he,c,hw,fun _ h => c.stop _ (hd.trans h),?_,?_⟩
  · intro σ
    obtain ⟨M⟩ := P.flight.motion σ
    obtain ⟨X⟩ := hready M.motion d (M.family.and (M.admitted.mono (fun _ h => h.1)))
    exact ⟨actual e q P.physics hr hs M.motion.smooth (M.admitted.mono fun _ h => h.2)
      u g.profile he,fun _ hz => time_local e q P.physics hr hs M.motion.smooth
      M.admitted u c X g.profile he ht' hd hw hz⟩
  intro j n
  let goal (v : S) (h C : ℝ) := AtOrder D R a b (smoothAt μ v.val.n h) η χ «ω» j n h C
  have hp : ∃ c₀ : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ c₀, ∀ v : S, goal v h C := by
    apply P.co.uniform_sample P.flight.unit goal
    intro σ w hw _
    obtain ⟨M⟩ := P.flight.motion σ
    obtain ⟨X⟩ := hready M.motion d (M.family.and (M.admitted.mono (fun _ h => h.1)))
    exact orders e q P.physics hr hs M.motion.smooth M.admitted u c X g.profile he j n
  obtain ⟨C,hC⟩ := hp
  exact ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),
    hC.mono fun _ h => h _ (le_max_left _ _)⟩

#print axioms Experiment.lemma_4_3_kernel
end Helmholtz.Nontrapping.ShellGain.Arc
end
