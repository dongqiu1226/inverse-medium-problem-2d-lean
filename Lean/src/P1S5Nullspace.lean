import P1S5KernelLimit
import P1S5SpectralRecovery
import Helmholtz.P1S5GraphTwo
import Helmholtz.P1S5UndoGraph

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Recover the regularity of every distributional null vector. Only
the physical pairing of compactly supported L² samples with smooth
tests is used. The enlarged disk allows first and second centered
differences to be tested without any assumption outside that disk.

The kernel A here includes the smooth left factor −n^(1/4)/2
multiplying the residual of the full normal operator. This convention
keeps the pairing with the metric-weighted test in both summands.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel Helmholtz.P1S5Polar MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1200000

variable {n : Medium} {r C R : ℝ} {A : Matrix} {N : Test r → State} {z : State}

def LocalPairing (n : Medium) (N : Test r → State) {D : Plane → ℝ}
    {A : Matrix} (ha : Bound D A) : Prop :=
  ∀ (v w : Contrast) (u : State), Supported v → Scaled n v w → Spectral w u →
    ∀ (i : Test r) (g : Contrast) (H : State), Scaled n i.val g → Spectral g H →
      inner ℝ (down v) (N i) = 2 * (inner ℝ u H - inner ℝ (ha.act v) g)

theorem limit_equation {ha : Regular C R A} (hp : LocalPairing n N ha.bound)
    {v w : ℕ → Contrast} {u : ℕ → State} {U F : State}
    (hv : ∀ i, Supported (v i)) (hw : ∀ i, Scaled n (v i) (w i))
    (hu : ∀ i, Spectral (w i) (u i)) (hd : Tendsto (fun i => down (v i)) atTop (𝓝 z))
    (ht : Tendsto u atTop (𝓝 U))
    (hf : Tendsto (fun i => freq (ha.bound.act (v i))) atTop (𝓝 F))
    (hz : ∀ i, inner ℝ z (N i) = 0)
    (i : Test r) (g : Contrast) (H : State) (hg : Scaled n i.val g) (hH : Spectral g H) :
    inner ℝ U H = inner ℝ F (freq g) := by
  have he (j : ℕ) : inner ℝ (down (v j)) (N i) =
      2 * (inner ℝ (u j) H - inner ℝ (freq (ha.bound.act (v j))) (freq g)) := by
    rw [freq_pair]
    exact hp _ _ _ (hv j) (hw j) (hu j) i g H hg hH
  have hl := tendsto_nhds_unique
    ((hd.inner (tendsto_const_nhds (x:=N i))).congr he)
    (((ht.inner (tendsto_const_nhds (x:=H))).sub
      (hf.inner (tendsto_const_nhds (x:=freq g)))).const_mul 2)
  rw [hz i] at hl
  linarith

theorem normal_recovery (hn : ContDiff ℝ 4 n.n) (hr : 1 < r)
    (ha : Regular C R A) (hp : LocalPairing n N ha.bound)
    (hz : z ∈ Limits) (h : ∀ i, inner ℝ z (N i) = 0) :
    ∃ v w : Contrast, ∃ U : State, Supported v ∧ Scaled n v w ∧ Spectral w U ∧ down v = z := by
  obtain ⟨a,b,u,U,hv,hw,hu,hd,ht⟩ := riesz_lift hn hz
  obtain ⟨F,hF,hf⟩ := kernel_limit ha hv hd.cauchySeq
  have hs (i : ℕ) : Supported (b i) := (hw i).support (hv i)
  have hi := weak_gain (n:=n) (k:=0) (.inl rfl) hr hs hu ht hF
    (limit_equation (ha:=ha) hp hv hw hu hd ht hf h)
  obtain ⟨w,hs',he⟩ := spectral_recovery hs hu ht hi
  obtain ⟨v,hv',hw'⟩ := undo_exists n hs'
  exact ⟨v,w,U,hv',hw',he,undo_limit hn hv hw hu hd ht hv' hw' he⟩

theorem normal_regularity (hn : ContDiff ℝ 4 n.n) (hr : 1 < r)
    (ha : Regular C R A) (he : Estimates C (Function.uncurry A))
    (hp : LocalPairing n N ha.bound)
    (hz : z ∈ Limits) (h : ∀ i, inner ℝ z (N i) = 0) :
    ∃ v : Contrast, Supported v ∧ down v = z ∧ InHOne v := by
  obtain ⟨v,w,U,hv,hw,hu,hd⟩ := normal_recovery hn hr ha hp hz h
  refine ⟨v,hv,hd,inverse_one hn hv hw hu ?_⟩
  refine weak_gain (n:=n) (k:=2) (.inr rfl) hr
    (w:=fun _ => w) (u:=fun _ => U) (fun _ => hw.support hv)
    (fun _ => hu) tendsto_const_nhds (kernel_two ha he hv) ?_
  intro i g H hg hH
  have ht := hp _ _ _ hv hw hu i g H hg hH
  rw [hd,h i] at ht
  rw [freq_pair]
  linarith

#print axioms limit_equation
#print axioms normal_recovery
#print axioms normal_regularity
end Helmholtz.P1S5Gain
end
