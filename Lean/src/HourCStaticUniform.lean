import HourCStaticPacked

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


theorem weight_limited (A : Family) (p : Program χ) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ x, 0 < a x) (τ : Tag)
    (hr : ∀ᶠ y in 𝓝 (τ.1.1,τ.1.2), Limited R (A.raw y.1 y.2)) :
    Limited R (weight A p a τ) := by
  rw [weight_as_jet]
  have hw := smooth_clock p ha hp
  refine ⟨(((A.square_smooth τ.1.1).fderiv_right (by simp)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply
      (contDiff_const.prodMk (by fun_prop)),?_⟩
  intro z hz
  have he : A.square τ.1.1 =ᶠ[𝓝 (τ.1.2,z)] (fun _ => if A.complement then 1 else 0) := by
    have h₁ : ∀ᶠ y in 𝓝 (τ.1.2,z), Limited R (A.raw τ.1.1 y.1) :=
      (show Tendsto (fun y : ℝ × Pair => (τ.1.1,y.1)) (𝓝 (τ.1.2,z)) (𝓝 (τ.1.1,τ.1.2)) from
        (continuous_const.prodMk continuous_fst).continuousAt).eventually hr
    have h₂ : ∀ᶠ y in 𝓝 (τ.1.2,z), R < ‖y.2‖ :=
      continuous_snd.norm.continuousAt.eventually (Ioi_mem_nhds hz)
    filter_upwards [h₁,h₂] with y hy hu
    simp only [Family.square,Family.test,hy.vanish y.2 hu]
    split <;> norm_num
  rw [Family.jet,he.fderiv_eq]
  simp

theorem support_scaled {f : Pair → ℝ} (hf : Limited R f) :
    tsupport (f ∘ scalePhase h) ⊆ {z | ‖scalePhase h z‖ ≤ R} := by
  apply closure_minimal _ (isClosed_le (scalePhase h).continuous.norm continuous_const)
  intro z hz
  exact le_of_not_gt fun he => hz (hf.vanish (scalePhase h z) he)

def compactZone (A : Family) (R c b D : ℝ) : Set Point :=
  ((A.parameters ×ˢ A.times) ×ˢ Icc (-1:ℝ) 1) ×ˢ
    Metric.closedBall (0:Pair) R ×ˢ Icc c b ×ˢ Metric.closedBall (0:Differential) D

theorem compactZone_isCompact (A : Family) (R c b D : ℝ) : IsCompact (compactZone A R c b D) :=
  ((A.compact.prod A.interval).prod isCompact_Icc).prod
    ((isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _)))

theorem compactZone_subset {A : Family} {R c b D : ℝ} (hc : 0 < c) :
    compactZone A R c b D ⊆ zone := fun _ hy => hc.trans_le hy.2.2.1.1

theorem assemble_mem {A : Family} {R c b D : ℝ} {τ : Tag}
    (hθ : A.Region τ.1.1 τ.1.2) (hr : |τ.2| ≤ 1)
    (hm : ∀ x, c ≤ m h x ∧ m h x ≤ b)
    (hd : ∀ z, ‖(sampled m h z).2‖ ≤ D) {z : Pair} (hz : ‖scalePhase h z‖ ≤ R) :
    assemble m h τ z ∈ compactZone A R c b D :=
  ⟨⟨hθ,abs_le.mp hr⟩,by rw [Metric.mem_closedBall,dist_zero_right];exact hz,hm _,
    by rw [Metric.mem_closedBall,dist_zero_right];exact hd z⟩

theorem bounded_on_support {g : Point → ℝ} {f : Pair → Point} {M : Set Point}
    {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hg : ContDiffOn ℝ ∞ g zone) (hf : JetBound f N A)
    (hu : ∀ j ≤ N, ∀ u ∈ M, ‖iteratedFDerivWithin ℝ j g zone u‖ ≤ B)
    (hzone : MapsTo f univ zone) (hk : MapsTo f (tsupport (g ∘ f)) M) :
    ∀ j ≤ N, ∀ z, ‖iteratedFDeriv ℝ j (g ∘ f) z‖ ≤ N.factorial*B*A^N := by
  intro j hj z
  have ha := zero_lt_one.trans_le hA
  have hb := zero_lt_one.trans_le hB
  by_cases hz : z ∈ tsupport (g ∘ f)
  · have he := norm_iteratedFDerivWithin_comp_le hg hf.smooth.contDiffOn (n:=j)
      (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))
      zone_open.uniqueDiffOn uniqueDiffOn_univ hzone (mem_univ z)
      (fun i hi => hu _ (hi.trans hj) _ (hk hz)) (D:=A)
      (fun i hi hi' => by
        rw [iteratedFDerivWithin_univ]
        exact (hf.jets z i hi (hi'.trans hj)).trans (le_self_pow₀ hA (by omega)))
    rw [iteratedFDerivWithin_univ] at he
    exact he.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hb.le)
      (pow_le_pow_right₀ hA hj) (by positivity) (by positivity))
  have he : iteratedFDeriv ℝ j (g ∘ f) z = 0 := by
    by_contra hn
    exact hz (support_iteratedFDeriv_subset (𝕜:=ℝ) (f:=g ∘ f) j hn)
  rw [he,norm_zero]
  positivity

#print axioms weight_limited
#print axioms bounded_on_support
end Helmholtz.StaticConstruction
end
