import FinishADiskTerms

/-! Estimate the true residual on the two spatial disks before using
any elliptic bound on its kernel. -/
noncomputable section
namespace Helmholtz.Main.Evaluation
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff InnerProduct Real ComplexConjugate
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State Op Pair Represents Smoothing)
open Helmholtz.P1S4Local (truncate)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.HourD (Operators)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.WaveWindow.Control (Eligible)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2200000

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m : ℝ → Plane → ℝ} {χ η «ω» : ℝ → ℝ} {a b R S d k₀ A h E T : ℝ}

theorem time_test (H : Profile χ) (G : Profile η) (he : ∀ t ∈ tsupport χ, η t = 1)
    (hw : Continuous «ω») (hk : HasCompactSupport «ω»)
    (hj : IsSelfAdjoint (P1S4Resolvent.resolvent (m h) h)) (hh : 0 < h)
    (R E : ℝ) (f g : State) :
    let F := source m η R h
    inner ℂ f ((F ∘L transformed m χ «ω» h E ∘L F†) g) =
      fullTime m χ «ω» h E ((adjoint (truncate 0 R)) f) ((adjoint (truncate 0 R)) g) := by
  let F := source m η R h
  have hi (t : ℝ) :
      inner ℂ (adjoint F f) (P1S4Resolvent.operator m χ h t (adjoint F g)) =
      inner ℂ ((adjoint (truncate 0 R)) f)
        (P1S4Resolvent.operator m χ h t ((adjoint (truncate 0 R)) g)) := by
    rw [adjoint_inner_left,adjoint_inner_left]
    exact congrArg (fun A : Op => inner ℂ f (A g)) (evolution_eq m H G he R h t)
  have ht : twoSignals m χ h (adjoint F f) (adjoint F g) =
      twoSignals m χ h ((adjoint (truncate 0 R)) f) ((adjoint (truncate 0 R)) g) :=
    funext fun t => funext fun _ => funext fun _ => hi t
  change inner ℂ f (F (transformed m χ «ω» h E (adjoint F g))) = _
  rw [← adjoint_inner_left F,fullTime,← ht,← fullTime,
    full_response H hw hk m hj hh,transformed,smul_apply,inner_smul_right]

theorem norm_test (V : Op) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ f g : State, ‖inner ℂ f (V g)‖ ≤ C*‖f‖*‖g‖) : ‖V‖ ≤ C := by
  apply opNorm_le_bound _ hc
  intro g
  by_cases hg : V g = 0
  · rw [hg,norm_zero]
    positivity
  have hs := he (V g) g
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,sq,mul_right_comm C]
    at hs
  exact le_of_mul_le_mul_right hs (norm_pos_iff.mpr hg)

def clip (a b E : ℝ) := min (max E (a^2)) (b^2)

theorem clip_mem (ha : 0 < a) (hab : a ≤ b) (E : ℝ) :
    clip a b E ∈ Icc (a^2) (b^2) :=
  ⟨le_min (le_max_right _ _) (pow_le_pow_left₀ ha.le hab 2),min_le_right _ _⟩

theorem clip_eq (he : E ∈ Icc (a^2) (b^2)) : clip a b E = E := by
  rw [clip,max_eq_left he.1,min_eq_left he.2]

theorem residual_small (P : Physics Y G D S k₀ A d) (hr : 0 < R)
    (hs : 2*R < S) (hm : Smoothing m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (e : Energy χ a b) (c : Clock «ω» T) (X : Exit m χ «ω» S T)
    (g : Profile η) (he : ∀ t ∈ tsupport χ, η t = 1) :
    P1S4Kernel.Rapid (fun h E => residual D R m η χ «ω» h (clip a b E))
      (fun _ _ => True) (b^2) := by
  intro n
  obtain ⟨K,hK,hq⟩ := matrix_band P e c X hm hg n
  let B := (adjoint (truncate 0 R))
  refine ⟨1+K*‖B‖^2,by positivity,?_⟩
  filter_upwards [hq,P1S4Resolvent.resolves hm,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with h hw hj hh h₁ E _ _
  have hp : 0 < h := hh
  let E' := clip a b E
  have hE : E' ∈ Icc (a^2) (b^2) := clip_mem e.pos e.order _
  apply norm_test _ (by positivity)
  intro f v
  let w := Classical.choice hw.1
  have hu := hw.2 w E' hE (B f) (B v) (test_inside hr hs f) (test_inside hr hs v)
  rw [residual,channel,dif_pos hw.1,sub_apply,inner_sub_right,spectrum_test,
    time_test e.profile g he c.smooth.continuous c.compact hj.2 hp]
  refine hu.trans ?_
  calc
    _ ≤ K*h^n*(‖B‖*‖f‖)*(‖B‖*‖v‖) := by
      have hn := pow_le_pow_of_le_one hp.le (le_of_lt h₁) (Nat.le_add_right n 3)
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hn hK) (B.le_opNorm _)
        (norm_nonneg _) (by positivity)) (B.le_opNorm _) (norm_nonneg _) (by positivity)
    _ = K*‖B‖^2*h^n*‖f‖*‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (by positivity)) (norm_nonneg _)) (norm_nonneg _)

theorem sub_action {A B : Op} {f g : Helmholtz.Interfaces.Pair → ℂ} (ha : Represents A f) (hb : Represents B g) :
    Represents (A-B) (f-g) := by
  intro u hu
  filter_upwards [ha u hu,hb u hu,Lp.coeFn_sub (A u) (B u)] with x h₁ h₂ hs
  simp only [Pi.sub_apply,sub_mul]
  refine ⟨h₁.1.sub h₂.1,?_⟩
  rw [sub_apply,hs,Pi.sub_apply,h₁.2,h₂.2,integral_sub h₁.1 h₂.1]

#print axioms residual_small
end Helmholtz.Main.Evaluation
end
