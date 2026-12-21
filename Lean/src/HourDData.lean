import HourDConvention
import Helmholtz.P1S5Closure

/-!
A representative on the full angular square is chosen from the classical
radiation expansion. An arbitrary representative of the L² pattern need
not give a continuous slice at fixed incidence. The operator norm and
band integral below use no additional factor of 2π.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.ScatteringPhysical
open Helmholtz.Direct.Comparison
open Helmholtz.Radial.Circle (ν)
open Helmholtz.WFA2 (pair_arc pair_error)
namespace Helmholtz.HourD
local notation "Pt" => Helmholtz.Data.Plane

variable {A : Set Medium} {F : Forward} {n m : Medium} {k : ℝ}

/-- The underlying set of physical coefficients, forgetting the bundled
Lebesgue representatives of the contrast. -/
def media (A : Set Medium) := Medium.n '' A

/-- Pointwise physical data with a fixed relation to the prescribed map. -/
def Labels (A : Set Medium) (F : Forward) (W : Direct.Acoustic.Forward) : Prop :=
  ∀ n ∈ A, ∀ k : ℝ, 0 < k →
    (fun z : ℝ × ℝ => F n k z) =ᵐ[arcPair] Function.uncurry (W n.n k)

theorem choose_data (h : ForwardProblem A F) :
    ∃ W : Direct.Acoustic.Forward, PhysicalMap (media A) W ∧ Labels A F W := by
  classical
  have aux (b : Pt → ℝ) (k : ℝ) :
      ∃ p : ℝ × ℝ → ℂ, ∀ n ∈ A, n.n = b → 0 < k →
        (fun z => F n k z) =ᵐ[arcPair] p ∧
        ∃ v : ℝ → Pt → ℂ, (∀ θ, solution n k θ (v θ)) ∧
          ∀ θ, expansion k (v θ) (fun t => p (t,θ)) := by
    by_cases hb : b ∈ media A ∧ 0 < k
    · obtain ⟨⟨n,hn,rfl⟩,hk⟩ := hb
      obtain ⟨v,hv,p,hp,he⟩ := h n hn k hk
      refine ⟨p,?_⟩
      intro m _ hm _
      obtain rfl := P1S5Prior.medium_eq hm
      exact ⟨he.symm,v,hv,hp⟩
    refine ⟨0,fun n hn he hk => (hb ⟨⟨n,hn,he⟩,hk⟩).elim⟩
  choose p hp using aux
  let W : Direct.Acoustic.Forward := fun b k t θ => p b k (t,θ)
  refine ⟨W,?_,fun n hn k hk => (hp n.n k n hn rfl hk).1⟩
  rintro _ ⟨n,hn,rfl⟩ k hk
  obtain ⟨v,hv,he⟩ := (hp n.n k n hn rfl hk).2
  refine ⟨fun x θ => field k v θ x,?_⟩
  intro θ
  refine ⟨solution_eq (hv θ),?_⟩
  change Direct.Acoustic.Pattern k (field k v θ - Direct.Acoustic.inc k θ)
    (fun t => p n.n k (t,θ))
  rw [total_sub]
  exact expansion_eq.mp (he θ)

variable {W : Direct.Acoustic.Forward}

theorem Labels.error (hw : Labels A F W) (hn : n ∈ A) (hm : m ∈ A) (hk : 0 < k) :
    mismatch F n m k = Direct.Acoustic.error W n.n m.n k :=
  pair_error (hw n hn k hk) (hw m hm k hk)

private theorem continuous_slices {P : ℝ → Pattern} {p : ℝ → ℝ → ℝ → ℂ}
    (he : ∀ k : ℝ, 0 < k → (fun z => P k z) =ᵐ[arcPair] Function.uncurry (p k))
    (hc : ContinuousOn (fun q : ℝ × ℝ × ℝ => p q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ (univ : Set (ℝ × ℝ)))) :
    ContinuousOn P (Ioi 0) := by
  letI := finite_arc
  intro k hk
  have hk' : 0 < k := hk
  let I := Icc (k/2) (k+1)
  let J := Icc 0 (2*π)
  have hI : I ∈ 𝓝 k := Icc_mem_nhds (by linarith) (by linarith)
  have hi {s : ℝ} (hs : s ∈ I) : 0 < s := (half_pos hk').trans_le hs.1
  have hK : IsCompact (I ×ˢ (J ×ˢ J)) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (hc.mono (fun q hq => ⟨hi hq.1,mem_univ _⟩))
  have hpt (s : ℝ) (hs : 0 < s) : Continuous (Function.uncurry (p s)) := by
    exact hc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨hs,mem_univ z⟩)
  let f := fun s (z : ℝ × ℝ) => ‖p s z.1 z.2 - p k z.1 z.2‖^2
  have ht : Tendsto (fun s => ∫ z, f s z ∂ν.prod ν) (𝓝 k) (𝓝 (∫ _z, (0:ℝ) ∂ν.prod ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (B+B)^2)
    · filter_upwards [hI] with s hs
      exact (((hpt s (hi hs)).sub (hpt k hk')).norm.pow 2).aestronglyMeasurable
    · filter_upwards [hI] with s hs
      have hz : ∀ᵐ z ∂ν.prod ν, z ∈ J ×ˢ J := by
        rw [ν,Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
        exact ⟨Ioc_subset_Icc_self hz.1,Ioc_subset_Icc_self hz.2⟩
      filter_upwards [hz] with z hz'
      dsimp only [f]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hB (s,z) ⟨hs,hz'⟩) (hB (k,z) ⟨mem_of_mem_nhds hI,hz'⟩))) 2
    · exact integrable_const _
    · filter_upwards with z
      have hq : ContinuousAt (fun s => p s z.1 z.2) k :=
        (hc.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
          (show (k,z) ∈ Ioi 0 ×ˢ (univ : Set (ℝ × ℝ)) from ⟨hk,mem_univ z⟩))).comp (f := fun s : ℝ => (s,z)) (x := k)
            ((continuous_id.prodMk (continuous_const (y := z))).continuousAt)
      simpa [f] using! ((hq.sub continuousAt_const).norm.pow 2 :
        ContinuousAt (fun s => ‖p s z.1 z.2-p k z.1 z.2‖^2) k).tendsto
  rw [integral_zero] at ht
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hI,ht.sqrt.eventually (gt_mem_nhds
    (show Real.sqrt 0 < ε by simpa using hε))] with s hs h
  rw [dist_eq_norm,pair_error (he s (hi hs)) (he k hk')]
  exact h

theorem Labels.continuous (hw : Labels A F W) (hp : PhysicalMap (media A) W)
    (hc : AxisContinuity) (hn : n ∈ A) (hreg : OriginalMedium n.n) :
    ContinuousOn (F n) (Ioi 0) :=
  continuous_slices (hw n hn) (hp.continuous hc ⟨n,hn,rfl⟩ hreg)

#print axioms choose_data
#print axioms Labels.error
#print axioms Labels.continuous
end Helmholtz.HourD
end
