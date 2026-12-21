import FinishB1Shooting

/-! Restriction of a Banach-space chart to a topological parameter.
Spatial differentiation commutes with this restriction. In particular
we obtain continuity in the strong multilinear norm, including at
points of the zero face of the polar compactification. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

variable {A E F G : Type} [TopologicalSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def embed (c : A → Model) (z : A × E) := (c z.1,z.2)

def Chart (c : A → Model) (r : ℕ∞ω) (f : A → E → F) (p : A × E) :=
  ∃ H : Model × E → F, ContDiffAt ℝ r H (embed c p) ∧
    ∀ᶠ z in 𝓝 p, f z.1 z.2 = H (embed c z)

namespace Chart
variable {c : A → Model} {r s : ℕ∞ω} {f : A → E → F} {p : A × E}

theorem lower (h : Chart c r f p) (hs : s ≤ r) : Chart c s f p := by
  obtain ⟨H,hH,he⟩ := h
  exact ⟨H,hH.of_le hs,he⟩

theorem regular (h : Chart c r f p) : ContDiffAt ℝ r (f p.1) p.2 := by
  obtain ⟨H,hH,he⟩ := h
  have hx : ContDiffAt ℝ r (fun x => H (c p.1,x)) p.2 :=
    hH.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact hx.congr_of_eventuallyEq
    ((tendsto_const_nhds.prodMk_nhds tendsto_id : Tendsto (fun x => (p.1,x))
      (𝓝 p.2) (𝓝 p)).eventually he)

theorem continuous (h : Chart c r f p) (hc : Continuous c) :
    ContinuousAt (fun z : A × E => f z.1 z.2) p := by
  obtain ⟨H,hH,he⟩ := h
  have hu : Continuous (embed (E:=E) c) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  exact (hH.continuousAt.comp hu.continuousAt).congr_of_eventuallyEq he

private theorem partial_fderiv (H : G × E → F) (x : G) (y : E)
    (hH : DifferentiableAt ℝ H (x,y)) :
    fderiv ℝ (fun z => H (x,z)) y =
      fderiv ℝ H (x,y) ∘L ContinuousLinearMap.inr ℝ G E :=
  (hH.hasFDerivAt.comp (f:=fun z : E => (x,z)) y
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) x y)).fderiv

theorem deriv (h : Chart c r f p) (hc : Continuous c) (hs : s+1 ≤ r) :
    Chart c s (fun a => fderiv ℝ (f a)) p := by
  obtain ⟨H,hH,he⟩ := h
  refine ⟨fun w => fderiv ℝ H w ∘L ContinuousLinearMap.inr ℝ Model E,
    (hH.fderiv_right hs).clm_comp contDiffAt_const,?_⟩
  have hu : Continuous (embed (E:=E) c) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  have hd : ∀ᶠ w in 𝓝 (embed c p), DifferentiableAt ℝ H w :=
    ((hH.of_le (show (1:ℕ∞ω) ≤ r from
      (le_add_of_nonneg_left (show 0 ≤ s from bot_le)).trans hs)).eventually (by norm_num)).mono fun _ hw =>
        hw.differentiableAt one_ne_zero
  filter_upwards [eventually_eventually_nhds.mpr he,(hu.tendsto p).eventually hd] with z hz hz'
  have ht : Tendsto (fun y => (z.1,y)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have heq : f z.1 =ᶠ[𝓝 z.2] fun y => H (c z.1,y) := ht.eventually hz
  rw [heq.fderiv_eq]
  exact partial_fderiv H (c z.1) z.2 hz'

theorem jets (h : Chart c r f p) (hc : Continuous c) (i : ℕ) (hi : (i:ℕ∞ω) ≤ r) :
    ContinuousAt (fun z : A × E => iteratedFDeriv ℝ i (f z.1) z.2) p := by
  induction i generalizing F r with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.comp
      (h.continuous hc)
  | succ i ih =>
    rw [Nat.cast_succ] at hi
    have hd := h.deriv hc hi
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ i E F).symm.continuous.continuousAt.comp
      (ih hd le_rfl)

theorem restrict (h : Chart c r f p) {g : G → E} {y : G}
    (he : p.2 = g y) (hg : ContDiffAt ℝ r g y) :
    Chart c r (fun a z => f a (g z)) (p.1,y) := by
  obtain ⟨H,hH,hu⟩ := h
  let q := fun w : Model × G => (w.1,g w.2)
  have hq : ContDiffAt ℝ r q (c p.1,y) :=
    contDiffAt_fst.prodMk (hg.comp _ contDiffAt_snd)
  have hp : embed c p = q (c p.1,y) := Prod.ext rfl he
  rw [hp] at hH
  refine ⟨H ∘ q,hH.comp _ hq,?_⟩
  have ht : Tendsto (fun w : A × G => (w.1,g w.2)) (𝓝 (p.1,y)) (𝓝 (p.1,g y)) :=
    continuousAt_fst.tendsto.prodMk_nhds (hg.continuousAt.comp continuousAt_snd).tendsto
  rw [← he] at ht
  exact ht.eventually hu

end Chart
#print axioms Chart.jets
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
