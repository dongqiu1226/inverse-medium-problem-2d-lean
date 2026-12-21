import HourAData
import HourDPositive

/-!
Lemma 4.7, C¹,¹. Each arm records the scalar kernels of the
propagated cutoffs and the two testing rows. The two arms use one
common comparison experiment and one common low-pass multiplier.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open Set Filter Topology MeasureTheory
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.HourD (Operators BandGains ClassicalFacts PhysicalCuts BoundedCuts
  circle_basis positive_rows)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.Concentration.Virial (Coefficient)
open Helmholtz.P1S4Budget (first divided)
open Helmholtz.WaveWindow.Control (Eligible)
open scoped Real

variable {a b h A B K C d ε τ P S k₀ D₀ : ℝ} {Ω : Set Plane}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {n n' : Plane → ℝ} {G : Set (Plane → ℝ)} {D : Operators} {H : Radial.Profile}
    {χ : ℝ → ℝ} {v : Signal} {u : Shape} {F : FilterChoice (turn*ε)}
    {M : Signal →L[ℂ] BandData a b} {rev : Bool}

structure Arm (D : Operators) (μ : Measure Plane)
    (u : Shape) (F : FilterChoice (turn*ε)) (rev : Bool)
    (n n' : Plane → ℝ) (τ h A C : ℝ) (Ω : Set Plane)
    (χ : ℝ → ℝ) (M : Signal →L[ℂ] BandData a b) where
  R : ResolvingRows
  U : ResolvingRows
  X : Kernel
  Y : Kernel
  J : Kernel
  W : Kernel
  ω : ℝ → ℝ
  compare : Comparison rev τ h A Ω χ ω R U (D.r (smoothAt μ n h)) (D.r (smoothAt μ n' h))
    (smoothAt μ n h) (smoothAt μ n' h) X J Y W M
  continuous : joint W
  green : GreenWindow (D.R (smoothAt μ n h)) (smoothAt μ n h) (F.defect μ h n) W a b h C
  legs : ∀ q v : Signal, ‖q‖ ≤ A → realTest v →
    ThreeBounds τ h A (qNorm v) X J Y (first (smoothAt μ n) u.θ u.β ε h q)
      (divided (smoothAt μ n) (smoothAt μ n') u.θ u.β ε h v)

theorem Arm.estimate
    (L : Arm D μ u F rev n n' τ h A C Ω χ M)
    (c : ClassicalFacts H) (hd : 0 < d) (hS : 2 < S) (hp : PhysicalCuts D G S)
    (hel : ∀ p ∈ G, Eligible d p)
    (hm : smoothAt μ n h ∈ G) (hm' : smoothAt μ n' h ∈ G)
    (he : 0 < ε) (hh : 0 < h) (hu : h ≤ 1) (hA : 0 ≤ A) (hF : u.Compatible (turn*ε) F)
    (ha : 0 < a) (hab : a ≤ b) (hΩ : IsCompact Ω) (hχ : Continuous χ)
    (hr : BandGains D n (smoothAt μ n h) a b h 2 C)
    (hr' : BandGains D n' (smoothAt μ n' h) a b h 2 C)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hs : radius h ≤ 1/2)
    (hn : Coefficient n D₀) (hex : ∀ x, 1 < ‖x‖ → n x = 1)
    (hc : F.cost D₀ ≤ C) (hraw : rawCost D₀ ≤ A)
    (hz : onDisk 2 (F.test h v)) (hv : realTest v) :
    DefectCuts n (smoothAt μ n h) (F.defect μ h n) h C ∧
      ∃ Y : BandData a b,
        (∀ᵐ E ∂bandMeasure a b, Y E = lowAngular rev 2 h χ (smoothAt μ n h)
          (F.defect μ h n) L.W (D.r (smoothAt μ n h)) (D.r (smoothAt μ n' h)) (F.test h v) E) ∧
        ‖projectBand h M Y‖ ≤ projectionCost τ A a b Ω*h^(1/2:ℝ)*qNorm v := by
  have hem := hel _ hm
  have hem' := hel _ hm'
  obtain ⟨hdc,hcont,q,hq,heq⟩ := filtered_defect F hμ hh hu hs hn hex hem.1.continuous hc hraw
  have hS' : 3/2 < S := by linarith
  exact ⟨hdc,L.compare.recover D he hh hu hA hF heq (L.legs q v hq hv) ha hab hΩ
    hem.1.continuous hem'.1.continuous (fun x => hd.trans_le (hem.2.1 x))
    (fun x => hd.trans_le (hem'.2.1 x)) (positive_rows c hd hS' hp hm hem)
    (positive_rows c hd hS' hp hm' hem') hχ L.continuous L.green hr hr' hcont hz hv⟩

variable {Q W : LongChain.Op}

def correctedCost (P a b B C τ A : ℝ) (Ω : Set Plane) :=
  measuredCost P a b B (handCost C) + 2*projectionCost τ A a b Ω

set_option maxHeartbeats 1200000 in
theorem c11 (g : GramBranch Q W a b h)
    (c : ClassicalFacts H) (hd : 0 < d) (hS : 2 < S) (hp : PhysicalCuts D G S)
    (hb : BoundedCuts D G S k₀ K) (hel : ∀ p ∈ G, Eligible d p)
    (hn : n ∈ G) (hn' : n' ∈ G)
    (hm : smoothAt μ n h ∈ G) (hm' : smoothAt μ n' h ∈ G)
    (he : 0 < ε) (hh : 0 < h) (hu : h ≤ 1) (hA : 0 ≤ A) (hF : u.Compatible (turn*ε) F)
    (ha : 0 < a) (hab : a ≤ b) (hΩ : IsCompact Ω) (hk : k₀ ≤ a/h)
    (hc : 1 ≤ C) (hC : K*b ≤ C) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hr : BandGains D n (smoothAt μ n h) a b h 2 C)
    (hr' : BandGains D n' (smoothAt μ n' h) a b h 2 C)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hs : radius h ≤ 1/2)
    (hn₀ : Coefficient n D₀) (hex : ∀ x, 1 < ‖x‖ → n x = 1)
    (hn₁ : Coefficient n' D₀) (hex' : ∀ x, 1 < ‖x‖ → n' x = 1)
    (hfc : F.cost D₀ ≤ C) (hraw : rawCost D₀ ≤ A) (hε : (turn*ε)^(-1/4:ℝ) ≤ C)
    (hM : ‖g.M‖ ≤ 4*π*h*P) (hχ : ∀ E ∈ Icc (a^2) (b^2), |g.χ E| ≤ B)
    (hg : g.s = D.r (smoothAt μ n h)) (hg' : g.t = D.r (smoothAt μ n' h))
    (L : Arm D μ u F false n n' τ h A C Ω g.χ g.M)
    (R : Arm D μ u F true n' n τ h A C Ω g.χ g.M)
    (hv : realTest v) :
    ‖Q (W v)‖ ≤ correctedCost P a b B C τ A Ω*Real.sqrt h*
      (window (dataError (D.r n) (D.r n') v) a b h + qNorm v) := by
  obtain ⟨e,he'⟩ := circle_basis
  have hv' := qMass_norm v hv.1
  obtain ⟨hf,hz,ht,_⟩ := F.project_test hh (hv.disk (by norm_num)) hv.quarter hv' hc hε
  obtain ⟨hd₁,hy⟩ := L.estimate c hd hS hp hel hm hm' he hh hu hA hF ha hab hΩ g.hχ hr hr'
    hμ hs hn₀ hex hfc hraw ht hv
  obtain ⟨hd₂,hy'⟩ := R.estimate c hd hS hp hel hm' hm he hh hu hA hF ha hab hΩ g.hχ hr' hr
    hμ hs hn₁ hex' hfc hraw ht hv
  have hcont := field_continuous (positive_rows c hd (by linarith) hp hn (hel _ hn))
    (positive_rows c hd (by linarith) hp hn' (hel _ hn')) hv
  have hZ := g.input hv
  rw [hg,hg'] at hZ
  have H₀ := measured_c11 he' hp hb hel hn hm hn' hm' ha hab hh hu hk (by norm_num : (3:ℝ)/2 ≤ 2)
    hS (zero_le_one.trans hc) hC hB hP (projectionCost_nn τ hA a b Ω)
    hr hr' hd₁ hd₂ L.green R.green hf hz hv' (hv.disk (by norm_num)) g.hχ hχ hcont hM hZ hy hy'
  rw [waveBand_window _ _ _ hh,← Real.sqrt_eq_rpow] at H₀
  rw [g.gram]
  exact H₀

end Helmholtz.Nontrapping.ShellGain.Causal
end
