import P1S5AveragedRow
import P1S5Optical

/-!
Class C. Lemma 5.5, source/main.tex 1635–1678.
Construct the continuous normal test lift from the optical data.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Window Helmholtz.P1S5Gain Helmholtz.P1S5Polar Helmholtz.P1S5Kernel
open MeasureTheory Set Metric
set_option maxHeartbeats 1500000

variable {A : Type*} [MetricSpace A] {s r c b B : ℝ} {G : A → Coeffs}
    {n : Medium} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}

def Chart (n : Medium) (r b : ℝ) (u : Rays) (τ : ExitTimes) (g : Coeffs) : Prop :=
  ∃ (Q : Entry) (P : Center) (j : Kernel) (T : ℝ),
    PullbackNull b Q ∧ Through n τ Q P ∧ Santalo n b u τ Q ∧
    InteriorPolar r n u τ Q P j ∧ Measurable (Function.uncurry j) ∧
    (∀ x ∈ D, ∀ y ∈ D, x ≠ y → j x y = j y x) ∧
    (∀ᵐ x ∂area, ∀ᵐ θ ∂circle, τ n (Q x θ) ≤ T) ∧ OpticalIdentity r n j g

theorem Chart.geometry {g : Coeffs} (h : Chart n r b u τ g) (hg : g.OnDisk s c B) :
    Geometry n r b u τ s c B := by
  obtain ⟨Q,P,j,T,hq,hp,ha,hl,hm,hy,ht,he⟩ := h
  exact ⟨Q,P,j,T,hq,hp,ha,hl,hm,hy,ht,g,hg,he⟩

theorem normal_lift [CompactSpace A] {F : A → Medium} (hs : 1 < s) (hr : r < s)
    (hc : 0 < c) (hg : ∀ a, (G a).OnDisk s c B) (ha : VariableArea s G)
    (hrep : RayRepresentation (range F) b u τ J)
    (ht : ∀ a, TestRays r (F a) b u τ J)
    (hp : ∀ a, Chart (F a) r b u τ (G a)) (i : Test r) :
    ∃ N : A → State, Continuous N ∧ ∀ a, ∀ v : Contrast, Supported v →
      inner ℝ (down v) (N a) = inner ℝ (J (F a) v) (J (F a) i.val) := by
  obtain ⟨f,hf,_,h₁,h₂⟩ := i.property
  obtain ⟨L,hL⟩ := fixed_held hs hr hc hg ha hf h₁
  obtain ⟨N,hN,hn⟩ := hL.graph (zero_lt_one.trans hs) (fixed_confined hs)
  refine ⟨N,hN,?_⟩
  intro a v hv
  obtain ⟨w,hw,hw'⟩ := hn a
  obtain ⟨Q,P,j,T,hq,hP,hsan,hl,hm,_,_,hj⟩ := hp a
  have han : F a ∈ range F := ⟨a,rfl⟩
  have he : inner ℝ v w = ∫ y, v y * w y ∂area := by
    rw [L2.inner_def]
    have h₃ : (∫ y, v y * w y ∂area) = ∫ y, v y * w y := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hv] with y hy
      intro h
      rw [hy (by simpa [D,mem_ball] using h),zero_mul]
    rw [h₃]
    apply integral_congr_ae
    filter_upwards with y
    rw [Real.inner_apply,mul_comm]
  rw [← graph_pair hw',he,adjoint_ray han hrep hsan hv]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet D),
    ae_restrict_of_ae hw,test_rows (ht a) hq hP hl hm i] with y hy he' ht'
  obtain ⟨hi,hj'⟩ := averaged_row hs hr hj h₁ h₂ hL hy
  rw [he',hj',ht' hi]

#print axioms Chart.geometry
#print axioms normal_lift
end Helmholtz.Interfaces.RayForms
end
