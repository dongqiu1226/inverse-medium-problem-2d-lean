import HourDSpectrum
import HourDLocal
import HourDHerglotz

/-!
Section 3, Proposition 3.3. Passing to the physical L² forward map keeps
the averaged error in the estimate. The closed-window and upper-half
versions follow separately. No wave branch, graph factorization, uniform
resolvent estimate or continuity of the forward map is an input.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Real
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Continuation
open Helmholtz.Direct.Comparison Helmholtz.Radial
open Helmholtz.WaveWindow.Control
namespace Helmholtz.HourD
local notation "Raw" => Helmholtz.Direct.Cut.Medium

/-- The scalar special-function and fixed-equation results used by the
cut resolvent argument. The observation disk has fixed radius 8. -/
structure ClassicalFacts (H : Profile) : Prop where
  nicholson : Nicholson H
  relations : Relations H
  recurrence : Radial.SignedGraf.Recurrence H
  graf : GrafFormula H
  green : FreeGreen H
  poisson : PoissonInteriorL2
  hankel : OutgoingHankel H
  exterior : ExteriorModes H
  extension : DiskExtension
  algebra : DiskAlgebra
  integration : ClassicalGreen
  unique : HomogeneousUnique
/-- The constants and the compact limit set may be larger than those
of the original class. They do not depend on the pair or on frequency. -/
def Geometry (A : Set Medium) : Prop :=
  ∃ (a B : ℝ) (Z : Set Raw), 0 < a ∧ 0 ≤ B ∧
    (∀ n ∈ A, ContDiff ℝ 1 n.n ∧ (∀ x, a ≤ n.n x) ∧ (∀ x, |n.n x-1| ≤ B)) ∧
    (∀ m ∈ Z, Eligible a m ∧ LocalThree m) ∧ LimitCompact (media A) Z

variable {A : Set Medium} {F : Forward} {H : Profile} {k₀ ρ K : ℝ}

theorem original {n : Medium} (hn : ContDiff ℝ 1 n.n) : OriginalMedium n.n :=
  ⟨hn,n.pos,fun x hx => n.exterior x hx.le⟩

theorem ClassicalFacts.solvable (c : ClassicalFacts H) (m : Raw) (hd : ContDiff ℝ 1 m)
    (hp : ∀ x, 0 < m x) (hf : Concentration.Virial.flatOutside m (3/2))
    (k : ℝ) (hk : 0 < k) : ∃ R : Direct.Cut.Resolvent, Canonical R m k 8 := by
  obtain ⟨R,hr,_⟩ := canonical_exists c.nicholson c.relations c.green c.unique hd hp hf hk
    (by norm_num : (3:ℝ)/2 < 8)
  exact ⟨R,hr⟩

theorem ClassicalFacts.lippmann (c : ClassicalFacts H) : Lippmann H :=
  lippmann_from_free c.green c.unique

theorem ClassicalFacts.localSource (c : ClassicalFacts H) : DirectLocal :=
  direct_local c.nicholson c.relations c.green c.unique

theorem ClassicalFacts.continuity (c : ClassicalFacts H) : AxisContinuity := by
  apply WFA2.axis_continuity c.nicholson c.relations c.lippmann c.green c.hankel c.unique
    (S := 8) (by norm_num)
  intro n hn
  change OriginalMedium n at hn
  exact c.solvable n hn.1 hn.2.1 (fun x hx => hn.2.2 x (by linarith))

theorem forward_continuous (c : ClassicalFacts H) (h : Acoustic.ForwardProblem A F)
    {n : Medium} (hn : n ∈ A) (hreg : ContDiff ℝ 1 n.n) :
    ContinuousOn (F n) (Ioi 0) := by
  obtain ⟨W,hp,hw⟩ := choose_data h
  exact hw.continuous hp c.continuity hn (original hreg)

theorem mean_error {W : Direct.Acoustic.Forward} (hw : Labels A F W)
    {n m : Medium} (hn : n ∈ A) (hm : m ∈ A) (hρ : 0 < ρ) (hK : 0 < K) :
    bandMean (mismatch F n m) (ρ*K) K = deltaE W n.n m.n ρ K := by
  unfold bandMean deltaE Direct.Interpolation.mean
  apply congrArg (· / (K-ρ*K))
  apply setIntegral_congr_fun measurableSet_Icc
  exact fun k hk => hw.error hn hm ((mul_pos hρ hK).trans_le hk.1)

/-- Averaged data before any choice of cutoff. -/
theorem averaged_windows (c : ClassicalFacts H) (g : Geometry A)
    (h : Acoustic.ForwardProblem A F) (hk : 0 < k₀) (hρ : 0 < ρ) (hu : ρ < 1) :
    ∃ C₀ C b : ℝ, 0 ≤ C₀ ∧ 0 < C ∧ 0 < b ∧
    ∀ n ∈ A, ∀ m ∈ A, ∀ K : ℝ, k₀ ≤ K →
      FourierBallBound (halfBall (mediumProfile n m)) K
        (bandMean (mismatch F n m) (ρ*K) K) (negativeNorm (mediumProfile n m)) C₀ C b := by
  obtain ⟨a,B,Z,ha,hB,hA,hZ,hc⟩ := g
  obtain ⟨W,hp,hw⟩ := choose_data h
  have hr : ∀ n ∈ media A, OriginalMedium n := by
    rintro _ ⟨n,hn,rfl⟩
    exact original (hA n hn).1
  have hlo : ∀ n ∈ media A, ∀ x, a ≤ n x := by
    rintro _ ⟨n,hn,rfl⟩
    exact (hA n hn).2.1
  have hb : ∀ n ∈ media A, ∀ x, |n x-1| ≤ B := by
    rintro _ ⟨n,hn,rfl⟩
    exact (hA n hn).2.2
  have hs : PointwiseSolvable 8 (Z ∪ {n | OriginalMedium n}) := by
    intro n hn
    rcases hn with hn|hn
    · obtain ⟨⟨hd,hl,hf⟩,_⟩ := hZ n hn
      exact c.solvable n hd (fun x => ha.trans_le (hl x)) hf
    change OriginalMedium n at hn
    exact c.solvable n hn.1 hn.2.1 (fun x hx => hn.2.2 x (by linarith))
  obtain ⟨C₀,C,b,h₀,hC,hb',hmain⟩ := (WFA2.band_estimates c.nicholson c.relations
    c.recurrence c.graf c.green herglotz c.poisson c.lippmann c.localSource c.hankel
    c.exterior c.extension c.algebra c.integration c.unique hρ hu hk hB ha
    (by norm_num : (7:ℝ) < 8) hr hlo hb hZ hc hs).1
  refine ⟨C₀,C,b,h₀.le,hC,hb',?_⟩
  intro n hn m hm K hK N hN
  rw [ball_eq,negative_eq,mean_error hw hn hm hρ (hk.trans_le hK)]
  have he := hmain W hp K hK N hN n.n ⟨n,hn,rfl⟩ m.n ⟨m,hm,rfl⟩
  simpa only [neg_mul,Helmholtz.Direct.Comparison.penalty,Helmholtz.Continuation.price] using he

theorem upper_half (e : ℝ → ℝ) (K : ℝ) :
    bandMean e ((1/2)*K) K = Data.mean e K := by
  rw [bandMean,Data.mean,band,show (1:ℝ)/2*K = K/2 by ring,
    show K-K/2 = K/2 by ring,div_eq_mul_inv,inv_div,mul_comm]

theorem mean_windows (c : ClassicalFacts H) (g : Geometry A)
    (h : Acoustic.ForwardProblem A F) :
    ∃ C₀ C b : ℝ, 0 ≤ C₀ ∧ 0 < C ∧ 0 < b ∧
    ∀ n ∈ A, ∀ m ∈ A, ∀ K : ℝ, 2 ≤ K →
      FourierBallBound (halfBall (mediumProfile n m)) K
        (Data.mean (mismatch F n m) K) (negativeNorm (mediumProfile n m)) C₀ C b := by
  obtain ⟨C₀,C,b,h₀,hC,hb,he⟩ := averaged_windows c g h (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨C₀,C,b,h₀,hC,hb,?_⟩
  intro n hn m hm K hK
  rw [← upper_half]
  exact he n hn m hm K hK

theorem ball_windows (c : ClassicalFacts H) (g : Geometry A)
    (h : Acoustic.ForwardProblem A F) (hk : 0 < k₀) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C₀ C b : ℝ, 0 ≤ C₀ ∧ 0 < C ∧ 0 < b ∧
      Helmholtz.Main.BallWindows A F k₀ ρ C₀ C b := by
  intro ρ hρ hu
  obtain ⟨C₀,C,b,h₀,hC,hb,he⟩ := averaged_windows c g h hk hρ hu
  obtain ⟨a,B,Z,_,_,hA,_⟩ := g
  refine ⟨C₀,C,b,h₀,hC,hb,?_⟩
  intro n hn m hm K δ hK _ obs N hN
  have hpos := hk.trans_le hK
  have hi : IntegrableOn (mismatch F n m) (Icc (ρ*K) K) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact ((forward_continuous c h hn (hA n hn).1).sub
      (forward_continuous c h hm (hA m hm).1)).norm.mono
        (fun _ hx => (mul_pos hρ hpos).trans_le hx.1)
  have ht : ρ*K < K := mul_lt_of_lt_one_left hpos hu
  have hδ : bandMean (mismatch F n m) (ρ*K) K ≤ δ := by
    apply (div_le_iff₀ (sub_pos.mpr ht)).mpr
    calc
      _ ≤ ∫ _k in Icc (ρ*K) K, δ :=
        setIntegral_mono_on hi (integrableOn_const measure_Icc_lt_top.ne)
          measurableSet_Icc (fun k h' => obs k h')
      _ = δ * (K - ρ*K) := by
        rw [setIntegral_const,Real.volume_real_Icc_of_le ht.le,smul_eq_mul,mul_comm]
  exact (he n hn m hm K hK N hN).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hδ (Real.exp_pos _).le) le_rfl) hC.le)

#print axioms averaged_windows
#print axioms mean_windows
#print axioms ball_windows
end Helmholtz.HourD
end
