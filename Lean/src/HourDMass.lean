import HourDMassPatch

/-! Lemma 4.5, physical conclusion. A partition on the compact
two-disk is fixed before h. Each observed piece is uniformly
bounded at every point. The complement is estimated on the
whole angular Hilbert space at order zero. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.P1S4Actual (Pure near)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.HourD (Operators)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.P1S4Moving (Calculus)
open Helmholtz.P1S4Reference (Approaches)
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Nontrapping.ShellGain.Elliptic (PoissonGradient)
open Helmholtz.Paper.SmoothRows (weighted)
variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m : ℝ → Plane → ℝ} {χ «ω» : ℝ → ℝ} {w f : Fn}
    {a b S T A d k₀ C C₀ c : ℝ} {B : Symbol}

theorem observed_mass (rules : Calculus) (P : Physics Y G D S k₀ A d)
    (H : Band χ «ω» a b T) (X : Exit m χ «ω» S T) (M : Motion m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (hf : CompleteFlow w) (ha : ContDiff ℝ 1 w) (hl : Approaches m w)
    (hb : Bounds w C₀) (hflat : flatOutside w 2)
    (hc : 0 < c) (hv : ∀ x : Plane, ‖x‖ ≤ 2 → Positive w f c x)
    (hB : Pure B) (hr : ∀ x ∈ footprint B, ‖x‖+1 ≤ S) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v : Weights (m h),
      ∀ E ∈ Icc (a^2) (b^2), χ E = 1 → ∀ x, ‖x‖ ≤ 2 →
        ‖observed v h (D.V (m h)) S B E x‖ ≤ Z := by
  let K := tsupport (Function.uncurry B) ∩ {z : Phase | ‖z.1‖ ≤ 2}
  have hk : IsCompact K := hB.compact.isCompact.inter_right
    (isClosed_le continuous_fst.norm continuous_const)
  obtain ⟨δ,hδ,hcells⟩ := cell_radius rules M H hf ha hl hb hflat hc hv hk (fun _ h => h.2)
  obtain ⟨j,z,e,hz,he,hs,hu⟩ := P1S4Test.finite_partition hk hδ
  let L : Fin j → Symbol := fun i x ξ => B x ξ * e i (x,ξ)
  have hp (i) : Pure (L i) := ⟨hB.smooth.mul (he i),hB.compact.mul_right⟩
  have hloc (i) : near (L i) (z i) δ := by
    have hi : tsupport (Function.uncurry (L i)) ⊆ Metric.closedBall (z i) δ := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro p hne
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (hs i p (right_ne_zero_of_mul (show B p.1 p.2 * e i p ≠ 0 from hne))).le
    exact fun p h => Metric.mem_closedBall.mp (hi h)
  have hfoot (i) : footprint (L i) ⊆ footprint B := by
    apply image_mono
    apply closure_mono
    intro p hne
    exact left_ne_zero_of_mul (show B p.1 p.2 * e i p ≠ 0 from hne)
  have hsum (x : Plane) (hx : ‖x‖ ≤ 2) (ξ : Plane) : B x ξ = ∑ i, L i x ξ := by
    unfold L
    rw [← Finset.mul_sum]
    by_cases hn : B x ξ = 0
    · rw [hn,zero_mul]
    rw [hu (x,ξ) ⟨subset_tsupport _ hn,hx⟩,mul_one]
  choose Z hZ hz' using fun i => patch_mass P H X M hg (hp i)
    (fun x h => hr x (hfoot i h)) (hcells (z i) (hz i) _ (hp i) (hloc i))
  refine ⟨∑ i, Z i,Finset.sum_nonneg (fun i _ => hZ i),?_⟩
  filter_upwards [eventually_all.mpr hz',self_mem_nhdsWithin] with s hs' hh v E hE hχ x hx
  rw [observed_sum hB hp hh (hsum x hx) v _ _ _]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hs' i v E hE hχ x))

theorem smooth_mass (ref : StaticConstruction.ReferenceRules)
    (P : Physics Y G D S k₀ A d) (H : Band χ «ω» a b T)
    (X : Exit m χ «ω» S T) (M : Motion m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (hs : 5 ≤ S) (grad : PoissonGradient C) (hp : 0 ≤ C)
    (hf : CompleteFlow w) (ha : ContDiff ℝ 1 w) (hl : Approaches m w)
    (hb : Bounds w C₀) (hflat : flatOutside w 2)
    (hc : 0 < c) (hv : ∀ x : Plane, ‖x‖ ≤ 2 → Positive w f c x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ E ∈ Icc (a^2) (b^2), χ E = 1 → ∀ x, ‖x‖ ≤ 2 →
        ‖D.r (m h) (Real.sqrt E/h) x‖ ≤ B := by
  have hs' : 4 ≤ S := by linarith
  obtain ⟨J,hJ,hj⟩ := localized_symbol ref.classical M H.profile hs' H.length
  obtain ⟨L,hL,hℓ,he⟩ := disk_symbol hJ hs
  obtain ⟨K,hK,hk⟩ := point_gain P H X M.smooth hg hs' hJ hj grad hp 0
  obtain ⟨Z,hZ,hz⟩ := observed_mass ref.calculus P H X M hg hf ha hl hb hflat hc hv hL hℓ
  obtain ⟨_,_,_,_,hw⟩ := weight_uniform M.smooth
  have hd := P.lower
  refine ⟨(K+Z)/Real.sqrt d,by positivity,?_⟩
  filter_upwards [hk,hz,hw,hg,self_mem_nhdsWithin] with s hk' hz' hw' hg' hh E hE hχ x hx
  obtain ⟨v⟩ := hw'.2.1
  have h₁ := hk' v E hE hχ x hx
  rw [pow_zero,mul_one] at h₁
  have h₂ := hz' v E hE hχ x hx
  rw [observed_eq v _ (he s hh x hx)] at h₂
  have h₃ := (norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₂)
  rw [weighted,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h₃
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hd),mul_comm]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hg'.1.2.1 x)) (norm_nonneg _)).trans h₃

#print axioms observed_mass
#print axioms smooth_mass
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
