import FinishAShort
import FinishAPropagation

/-! §4.3. A homogeneous scalar equation on an observation disk.
The local bound here is a separate classical interior elliptic estimate.
The input contains neither a scattering field nor a spectral measure.
The common operator bound of the actual superpositions will provide
the right hand side. -/
noncomputable section
namespace Helmholtz.Main.Evaluation
open MeasureTheory Set Filter
open Metric (closedBall)
open scoped Topology ContDiff InnerProduct Real
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State Smoothing)
open Helmholtz.P1S4Local (cutoff truncate cutoff_mult cutoff_zero)
open Helmholtz.HourD (Operators)
open Helmholtz.Concentration.LocalResolvent (equation)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Direct.Cut (Synthesis synthesisValue)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2200000

def restrictedField (R : ℝ) (q : Plane → ℝ) (u : Plane → ℂ) (x : Plane) :=
  (cutoff 0 R x : ℂ) * ((Real.sqrt (q x) : ℂ) * u x)

def DiskEstimate (j r : ℕ) (c C b B R S D : ℝ) :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k : ℝ, 0 < k → h*k ≤ b →
    ∀ q : Plane → ℝ, ContDiff ℝ ∞ q → (∀ x, c ≤ q x ∧ q x ≤ C) →
    (∀ x ∈ closedBall (0:Plane) S, LocalSize q h x r B) →
    ∀ u : Plane → ℂ, Continuous u → equation (1/k) q u 0 →
    ∀ v : State, (∀ᵐ x : Plane, v x = (ball S).indicator u x) →
    ContDiff ℝ ∞ (restrictedField R q u) ∧
    ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i (restrictedField R q u) x‖ ≤ D*(h^(i+1))⁻¹*‖v‖

def Homogeneous :=
  ∀ j : ℕ, ∃ r : ℕ, ∀ c C b B R S : ℝ,
    0 < c → 0 < C → 0 < b → 0 < B → 0 < R → 2*R < S →
    ∃ D > (0:ℝ), DiskEstimate j r c C b B R S D

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {a b R S d k₀ A : ℝ}

def survey (R : ℝ) {q : Plane → ℝ} (w : Weights q) (V : Synthesis) : Synthesis :=
  (truncate 0 R).comp (w.T.comp V)

theorem fixed_size {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q) (h S : ℝ) (r : ℕ) :
    ∃ B > (0:ℝ), ∀ x ∈ closedBall (0:Plane) S, LocalSize q h x r B := by
  induction r with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro x hx i hi hi'
    omega
  | succ r ih =>
    obtain ⟨B,hB,hp⟩ := ih
    have hc : Continuous (fun y => h^(r+1) * ‖iteratedFDeriv ℝ (r+1) q y‖) :=
      continuous_const.mul ((hq.continuous_iteratedFDeriv (by
        exact_mod_cast (le_top : ((r+1:ℕ):ℕ∞) ≤ ⊤))).norm)
    obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Plane) (S+1)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max B D,hB.trans_le (le_max_left _ _),?_⟩
    intro x hx i hi hi' y hy
    rcases hi'.eq_or_lt with rfl|hi'
    · have hv : y ∈ closedBall (0:Plane) (S+1) := Metric.mem_closedBall.mpr
        ((dist_triangle y x 0).trans
          (by linarith [Metric.mem_closedBall.mp hy,Metric.mem_closedBall.mp hx]))
      exact (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]
        exact (hD _ hv).trans (le_max_right _ _))
    exact (hp x hx i hi (Nat.le_of_lt_succ hi') y hy).trans (le_max_left _ _)

def Order (F : Synthesis) (j : ℕ) (h L : ℝ) :=
  ∃ s : Scalar F (j+1),
    ∀ i ≤ j, ∀ x f, ‖iteratedFDeriv ℝ i (s.value f) x‖ ≤ L*(h^(i+1))⁻¹*‖f‖

theorem survey_bounds (e : Homogeneous) (P : Physics Y G D S k₀ A d) (hr : 0 < R)
    (hs : 2*R < S) (hm : Smoothing m) (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ G)
    (ha : 0 < a) (hab : a ≤ b) (j : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E ∈ Icc (a^2) (b^2), ∀ w : Weights (m h),
      let V := D.V (m h) (Real.sqrt E/h)
      Order (survey R w V) j h L ∧ ∀ n : ℕ, ∃ L', Order (survey R w V) n h L' := by
  obtain ⟨c,C,hc,hC,h₁⟩ := hm.1
  obtain ⟨r,h₂⟩ := e (j+1)
  obtain ⟨B,hB,h₃⟩ := uniform_size hm r
  obtain ⟨K,hK,h₄⟩ := h₂ c C b B R S hc hC (ha.trans_le hab) hB hr hs
  have ha' := P.bounded.nonneg
  have h₅ : ∀ᶠ h in 𝓝[>] (0:ℝ), k₀*h < a :=
    (show Continuous (fun s : ℝ => k₀*s) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show k₀ * (0:ℝ) < a by simpa using ha))
  let L := K*(A/Real.sqrt a + 1)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  filter_upwards [h₁,h₃,h₅,hg,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with h hq hsz hk hg hh hu E hE w
  have hp : 0 < h := hh
  let k := Real.sqrt E/h
  let V := D.V (m h) k
  let u := D.U (m h) k
  have hw := wave_range ha hp hab hE
  have hka : a ≤ k := ((le_div_iff₀ hp).mpr
    (mul_le_of_le_one_right ha.le (le_of_lt hu))).trans hw.1
  have hk' := ha.trans_le hka
  have hk₀ := ((le_div_iff₀ hp).mpr hk.le).trans hw.1
  have hb : h*k ≤ b := by rw [mul_comm]; exact (le_div_iff₀ hp).mp hw.2
  have hv : ‖V‖ ≤ A/Real.sqrt a + 1 :=
    (P.bounded.synthesis _ hg _ hk₀).trans ((div_le_div_of_nonneg_left ha'
      (by positivity) (Real.sqrt_le_sqrt hka)).trans (le_add_of_nonneg_right zero_le_one))
  have hcut := P.cuts.cut _ hg k hk'
  have ht := P.cuts.total _ hg k hk'
  let val := fun g => restrictedField R (m h) (synthesisValue u g)
  have hval (g : CircleL2) : ⇑(survey R w V g) =ᵐ[volume] val g := by
    filter_upwards [cutoff_mult hr 0 (w.T (V g)),w.root (V g),hcut g] with x hx hy hz
    change truncate 0 R (w.T (V g)) x = _
    rw [hx,hy,hz]
    by_cases hv' : x ∈ ball S
    · rw [indicator_of_mem hv']
      rfl
    have hn : S ≤ ‖x‖ := le_of_not_gt (mt mem_ball.mpr hv')
    simp [val,restrictedField,cutoff_zero hr (x:=0) (z:=x)
      (by rw [dist_zero_right]; exact hs.le.trans hn)]
  have build (j r : ℕ) (B K : ℝ) (hK : 0 < K)
      (hsize : ∀ x ∈ closedBall (0:Plane) S, LocalSize (m h) h x r B)
      (hest : DiskEstimate (j+1) r c C b B R S K) :
      Order (survey R w V) j h (K*(A/Real.sqrt a+1)) := by
    let L := K*(A/Real.sqrt a+1)
    have hL : 0 < L := by unfold L; positivity
    have hreg (g : CircleL2) := hest h hp (le_of_lt hu) k hk' hb (m h) hq.1 hq.2
      hsize _ (ht g).1 (ht g).2.1 (V g) (hcut g)
    have hbnd (i : ℕ) (hi : i ≤ j+1) (x : Plane) (g : CircleL2) :
        ‖iteratedFDeriv ℝ i (val g) x‖ ≤ L*(h^(i+1))⁻¹*‖g‖ := by
      refine ((hreg g).2 i hi x).trans ?_
      refine (mul_le_mul_of_nonneg_left ((V.le_opNorm g).trans
        (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) (by positivity)).trans_eq ?_
      unfold L
      ring
    refine ⟨⟨val,hval,fun g => (hreg g).1.of_le (by
      exact_mod_cast (le_top : ((j+1:ℕ):ℕ∞) ≤ ⊤)),?_⟩,fun i hi => hbnd i (by omega)⟩
    intro x
    refine ⟨1,L*(h^(j+1+1))⁻¹,zero_lt_one,by positivity,?_⟩
    intro y _ i hi g
    refine (hbnd i hi y g).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hL.le) (norm_nonneg _))
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_of_le_one hp.le (le_of_lt hu) (by omega))
  refine ⟨build j r B K hK (fun x _ => hsz x) h₄,?_⟩
  intro n
  obtain ⟨s,he⟩ := e (n+1)
  obtain ⟨B',hB',hsize⟩ := fixed_size hq.1 h S s
  obtain ⟨K',hK',hest⟩ := he c C b B' R S hc hC (ha.trans_le hab) hB' hr hs
  exact ⟨_,build n s B' K' hK' hsize hest⟩

#print axioms survey_bounds
end Helmholtz.Main.Evaluation
end
