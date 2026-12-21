import HourDPositive
import HourDVolume
import HourAVolume

/-!
Identify the measured rows in the bilinear volume formula. This
argument does not select a continuous representative of the given L²
far field. It only uses a representative supplied by the radiation
expansion of the very same wave family.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.ScatteringPhysical
open Helmholtz.Direct.Comparison Helmholtz.WaveWindow.Control
open Helmholtz.Radial.Circle (ν CircleL2)
open Helmholtz.Nontrapping.ShellGain (volumeData productWave WaveFamily)
open Helmholtz.Paper.SmoothRows (anglesOf row_dual_difference)
namespace Helmholtz.HourD

variable {H : Radial.Profile} {G : Set (Data.Plane → ℝ)} {D : Operators}
    {n m : Medium} {S k a : ℝ}

set_option maxHeartbeats 800000 in
private theorem identify_angular_rows (c : ClassicalFacts H) (ha : 0 < a)
    (hp : PhysicalCuts D G S) (hn : n.n ∈ G) (he : Eligible a n.n) (hk : 0 < k)
    (U : Plane → ℝ → ℂ) (hU : Continuous (Function.uncurry U))
    (ht : Helmholtz.Paper.SmoothRows.totalSolution n.n k U) :
    ∀ x, anglesOf U (D.r n.n k) x := by
  have hcont (x : Plane) : Continuous (fun θ => conj (U x θ)) :=
    Complex.continuous_conj.comp (hU.comp ((continuous_const (y := x)).prodMk (continuous_id (X := ℝ))))
  have hmem (x : Plane) : MemLp (fun θ => conj (U x θ)) 2 ν := by
    rw [memLp_two_iff_integrable_sq_norm (hcont x).aestronglyMeasurable]
    exact compact_arc (f := fun θ => ‖conj (U x θ)‖^2) ((hcont x).norm.pow 2)
  let r (x : Plane) : CircleL2 := (hmem x).toLp _
  have hr (x : Plane) : anglesOf U r x := (hmem x).coeFn_toLp
  intro x
  have hb := row_dual_difference (u := D.U n.n k) (v := U) (r := D.r n.n k) (s := r) (x := x) (hp.angular n.n hn k hk x) (hr x)
    (show (0:ℝ) ≤ 0 from le_rfl) (fun g => by
      rw [total_unique c.unique ha he hk (hp.total n.n hn k hk) ht g, sub_self, norm_zero, zero_mul])
  have heq : D.r n.n k x = r x := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa only [mul_zero] using hb) (norm_nonneg _)))
  change ∀ᵐ θ ∂ν, D.r n.n k x θ = conj (U x θ)
  rw [heq]
  exact (hmem x).coeFn_toLp

set_option maxHeartbeats 800000 in
theorem observed_at (c : ClassicalFacts H) (ha : 0 < a)
    (hp : PhysicalCuts D G S) (hn : n.n ∈ G) (he : Eligible a n.n)
    (hk : 0 < k) {v : WaveFamily} (hs : ∀ θ, solution n k θ (v θ))
    {P : Data.Pattern} (hv : represents k v P) :
    Continuous (fun p : Plane × ℝ => field k v p.2 p.1) ∧
      ∀ x, anglesOf (fun y θ => field k v θ y) (D.r n.n k) x := by
  obtain ⟨p,hw,_⟩ := hv
  let F : Direct.Acoustic.Forward := fun _ _ t θ => p (t,θ)
  let U := fun y θ => field k v θ y
  have hf : Physical F n.n k U := by
    intro θ
    refine ⟨solution_eq (hs θ),?_⟩
    change Direct.Acoustic.Pattern k (field k v θ - Direct.Acoustic.inc k θ)
      (fun t => p (t,θ))
    rw [total_sub]
    exact expansion_eq.mp (hw θ)
  have hu := physical_observations c.localSource hk (original he.1) hf
  have ht := observed_rows c.nicholson c.relations c.lippmann c.green herglotz hk
    (original he.1) hu
  exact ⟨hu.1,identify_angular_rows c ha hp hn he hk U hu.1 ht⟩

set_option maxHeartbeats 800000 in
theorem observed_data (c : ClassicalFacts H) (ha : 0 < a)
    (hp : PhysicalCuts D G S) (he : ∀ m ∈ G, Eligible a m)
    {A : Set Medium} {F : Forward} (hF : ForwardProblem A F) (hG : media A ⊆ G)
    (hn : n ∈ A) (hm : m ∈ A) (hk : 0 < k) :
    volumeData F n m k (D.r n.n k) (D.r m.n k) := by
  obtain ⟨v,hv,hp'⟩ := hF _ hn k hk
  obtain ⟨w,hw,hq'⟩ := hF _ hm k hk
  have h₁ := hG (show n.n ∈ media A from ⟨n,hn,rfl⟩)
  have h₂ := hG (show m.n ∈ media A from ⟨m,hm,rfl⟩)
  obtain ⟨hc,hr⟩ := observed_at (n := n) (v := v) c ha hp h₁ (he _ h₁) hk hv hp'
  obtain ⟨hd,hs⟩ := observed_at (n := m) (v := w) c ha hp h₂ (he _ h₂) hk hw hq'
  refine ⟨v,w,kernel H k,kernel_symmetric H k,?_,?_,?_,hp',hq',?_,?_,?_⟩
  · exact physical_volume (n := n) (v := v) c (he n.n h₁).1 hk hv hp'
  · exact physical_volume (n := m) (v := w) c (he m.n h₂).1 hk hw hq'
  · exact kernel_finite_of_raw_integral (a := n) (b := m) (v := v) (w := w) (kernel_integrable c hk) hv hw
  · have f : Continuous (fun p : Plane × ℝ × ℝ => (p.1,p.2.1)) := continuous_fst.prodMk continuous_snd.fst
    have g : Continuous (fun p : Plane × ℝ × ℝ => (p.1,p.2.2)) := continuous_fst.prodMk continuous_snd.snd
    have hprod := (hc.comp f).mul (hd.comp g)
    simpa only [Function.comp_def,Pi.mul_apply,productWave] using! hprod
  · exact fun x _ => hr x
  · exact fun x _ => hs x

#print axioms observed_at
#print axioms observed_data
end Helmholtz.HourD
end
