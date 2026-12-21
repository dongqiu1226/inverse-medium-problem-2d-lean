import Helmholtz.P1S4RuleClosure
import WFA1JetGap

/-!
Lemma 4.2. The energy neighbourhood and the clock are independent
of the number of commutations. On this neighbourhood the true and
bounded-clock vector fields agree, for the approximating media too.
-/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}

open Metric

def pointEnergy (q : ℝ × Pair) : ℝ := ‖q.2.2‖^2 / q.1

theorem levelContinuous (hl : Limit m σ a) : Continuous (level a) :=
  (continuous_snd.norm.pow 2).div (hl.2.1.continuous.comp continuous_fst)
    (fun z => (hl.2.2.1 _).ne')

set_option maxHeartbeats 1200000 in
theorem close_levels (hl : Limit m σ a) (hk : IsCompact K) (he : 0 < ε) :
    ∃ r > 0, ∀ᶠ l in atTop, ∀ x ∈ K, ∀ z : Pair, ‖z-x‖ ≤ r →
      |level (m (σ l)) z - level a x| < ε := by
  let J : Pair → ℝ × Pair := fun z => (a z.1,z)
  have hj : Continuous J := (hl.2.1.continuous.comp continuous_fst).prodMk continuous_id
  let L := cthickening 1 K
  have hL : IsCompact L := hk.cthickening
  have hkL : K ⊆ L := fun x hx => mem_cthickening_of_dist_le x x 1 K hx (by simp)
  let G := J '' L
  have hg : IsCompact G := hL.image hj
  have ho : IsOpen {q : ℝ × Pair | q.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hsub : G ⊆ {q : ℝ × Pair | q.1 ≠ 0} := by
    rintro _ ⟨z,_,rfl⟩
    exact (hl.2.2.1 _).ne'
  obtain ⟨ρ,hρ,hn⟩ := hg.exists_cthickening_subset_open ho hsub
  have hc : ContinuousOn pointEnergy (cthickening ρ G) := by
    apply ContinuousOn.div (continuous_snd.snd.norm.pow 2).continuousOn
      continuous_fst.continuousOn
    exact fun _ h => hn h
  obtain ⟨δ,hδ,hy⟩ := uniformContinuousOn_iff.mp
    (hg.cthickening.uniformContinuousOn_of_continuous hc) (ε/2) (by positivity)
  obtain ⟨η,hη,hx⟩ := uniformContinuousOn_iff.mp
    (hL.uniformContinuousOn_of_continuous (levelContinuous hl).continuousOn) (ε/2) (by positivity)
  refine ⟨min 1 (η/2),by positivity,?_⟩
  filter_upwards [hl.2.2.2 _ (hL.image continuous_fst) (min ρ δ) (by positivity)]
    with l hd x hxK z hz
  have hz' : z ∈ L := mem_cthickening_of_dist_le z x 1 K hxK
    (by rw [dist_eq_norm];exact hz.trans (min_le_left _ _))
  have hd' : dist (m (σ l) z.1,z) (J z) < min ρ δ := by
    simp only [J,Prod.dist_eq,Real.dist_eq,dist_self]
    exact max_lt ((le_add_of_nonneg_right (norm_nonneg _)).trans_lt
      (hd _ (mem_image_of_mem Prod.fst hz'))) (lt_min hρ hδ)
  have hJ : J z ∈ G := mem_image_of_mem J hz'
  have h₁ : dist (level (m (σ l)) z) (level a z) < ε/2 :=
    hy (m (σ l) z.1,z) (mem_cthickening_of_dist_le (m (σ l) z.1,z) (J z) ρ G hJ (hd'.le.trans (min_le_left _ _)))
      (J z) (mem_cthickening_of_dist_le (J z) (J z) ρ G hJ (by simpa using hρ.le))
      (hd'.trans_le (min_le_right _ _))
  have h₂ := hx z hz' x (hkL hxK) (show dist z x < η by
    rw [dist_eq_norm];exact (hz.trans (min_le_right _ _)).trans_lt (half_lt_self hη))
  rw [← Real.dist_eq]
  exact (dist_triangle _ (level a z) _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

structure Band (K : Set Pair) (m : Plane → ℝ) (U : Set ℝ) (ε d C : ℝ) : Prop where
  active : ∀ x ∈ K, ∀ z : Pair, ‖z-x‖ ≤ C*d → level m z ∈ U
  nearby : ∀ x ∈ K, ∀ z : Pair, ‖z-x‖ ≤ d^2 → |level m x - level m z| < ε

theorem choose_band (hl : Limit m σ a) (hk : IsCompact K) (he : 0 < ε)
    (ho : IsOpen U) (ha : ∀ x ∈ K, level a x ∈ U) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ x ∈ K, ‖Hamilton a x‖+12 ≤ C) ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ d ≤ 1 ∧ d^2 < ε ∧
        ∀ᶠ l in atTop, Band K (m (σ l)) U ε d C := by
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn
    (P1S4Jet.continuous hl.2.1 hl.2.2.1).continuousOn
  let C := |A|+12
  have hC : 1 ≤ C := by unfold C; linarith [abs_nonneg A]
  refine ⟨C,hC,fun x hx => add_le_add ((hA _ hx).trans (le_abs_self _)) le_rfl,?_⟩
  obtain ⟨δ,hδ,hU⟩ := (hk.image (levelContinuous hl)).exists_cthickening_subset_open ho
    (image_subset_iff.mpr ha)
  obtain ⟨r,hr,h⟩ := close_levels hl hk (lt_min hδ (half_pos he))
  have h₁ : ∀ᶠ d in 𝓝 (0:ℝ), C*d < r :=
    (continuousAt_id.const_mul C).eventually (Iio_mem_nhds (by simpa using hr))
  have h₂ : ∀ᶠ d in 𝓝 (0:ℝ), d^2 < ε :=
    (continuousAt_id.pow 2).eventually (Iio_mem_nhds (by simpa using he))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds] with d hd h1 h₃ h₄
  have hd' : 0 < d := hd
  have hu : d ≤ 1 := (show d < 1 from h1).le
  refine ⟨hd',hu,h₄,h.mono ?_⟩
  intro l hl'
  constructor
  · intro x hx z hz
    apply hU
    apply mem_cthickening_of_dist_le _ (level a x) _ _ (mem_image_of_mem _ hx)
    rw [Real.dist_eq]
    exact (hl' x hx z (hz.trans h₃.le)).le.trans (min_le_left _ _)
  intro x hx z hz
  have hr' : ‖z-x‖ ≤ r := hz.trans (by nlinarith [mul_le_mul_of_nonneg_right hC hd'.le])
  have h₁ := (hl' x hx z hr').trans_le (min_le_right _ _)
  have h₂ := (hl' x hx x (by simpa using hr.le)).trans_le (min_le_right _ _)
  rw [← Real.dist_eq] at h₁ h₂ ⊢
  exact (dist_triangle_right _ _ (level a x)).trans_lt (by linarith)

theorem same_principal (F : ℝ → Pair → ℝ) (W Z : Pair → Pair)
    (hd : Differentiable ℝ (Function.uncurry F))
    (he : ∀ z, F s z ≠ 0 → W z = Z z) :
    principal F W t s = principal F Z t s := by
  funext z
  by_cases h : F s z = 0
  · have hh (V : Pair → Pair) : principal F V t s z = 0 := by
      have hf : DifferentiableAt ℝ (fun r : ℝ => F (s+r) (z+r • signed t (V z))) 0 :=
        (hd _).comp (0:ℝ) (by fun_prop : DifferentiableAt ℝ
          (fun r : ℝ => (s+r,z+r • signed t (V z))) 0)
      unfold Helmholtz.P1S4Test.principal directional
      simpa [h] using! (hf.hasDerivAt.pow 2).deriv
    rw [hh,hh]
  rw [Helmholtz.P1S4Test.principal,Helmholtz.P1S4Test.principal,he z h]

theorem tube_clock {C : ℝ} {x : Pair} (hl : Limit m σ a)
    (hd : 0 < d) (hu : d ≤ 1) (hv : v ∈ Icc (0:ℝ) 1) (hx : x ∈ K)
    (hC : ‖Hamilton a x‖+12 ≤ C)
    (ha : ∀ z, 0 < m h z) (hb : Band K (m h) U ε d C)
    (hp : ∀ (a : Plane → ℝ) (z : Pair), 0 < a z.1 → level a z ∈ U →
      clockField p a z = Hamilton a z) (hs : s ∈ Icc 0 (duration t d)) :
    principal (tube x (Hamilton a) t d v N i) (clockField p (m h)) t s =
    principal (tube x (Hamilton a) t d v N i) (Hamilton (m h)) t s := by
  apply same_principal
  · exact (ball_smooth _ _ _ _ _ _).differentiable (by simp)
  intro z hz
  have ht := duration_bound hd t
  have hpace := (pace_bounds ⟨hd.le,hu⟩ hv).1
  have hs' := (shell_bound (sq_pos_of_pos hd) hpace hs hz).le.trans
    (radius_range (sq_pos_of_pos hd) hpace hs N i).2
  exact hp _ _ (ha _) (hb.active _ hx _ (reach ⟨hd.le,hu⟩ hv ht.2 hs
    ((add_le_add (signed_norm t _) le_rfl).trans hC) hs'))

#print axioms choose_band
#print axioms tube_clock
end Helmholtz.StaticConstruction
end
