import HourAHigh

/-!
Keep the physical rows on the disk of radius two for the window
argument. This makes them globally square integrable in the spatial
variable. The clipping leaves both the volume solution and the
interaction with every admissible test unchanged.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Set Filter Topology
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Radial.Circle (CircleL2 ν)
open Helmholtz.HourD (Operators ClassicalFacts PhysicalCuts observed_data media positive_rows)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Acoustic (ForwardProblem)
open scoped Real

variable {H : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {S : Set Data.Medium} {F : Data.Forward} {s t : ResolvingRows}
    {L d a b k h : ℝ} {x y : Data.Medium} {v : Signal}

def restrictRows (s : ResolvingRows) : ResolvingRows :=
  fun k => if 0 < k then diskRow 2 (s k) else 0

theorem restrict_measurable (hs : positiveRows s) :
    StronglyMeasurable (Function.uncurry (restrictRows s)) := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : IsFiniteMeasure ν := Helmholtz.Direct.Comparison.finite_arc
  letI : MeasurableSpace CircleL2 := borel CircleL2
  letI : BorelSpace CircleL2 := ⟨rfl⟩
  let δ (i : ℕ) := 1/((i:ℝ)+1)
  let f (i : ℕ) (p : ℝ × Plane) :=
    if 0 < p.1 then diskRow 2 (s (max (δ i) p.1)) p.2 else 0
  have hm (i : ℕ) : Measurable (f i) := by
    have hp : 0 < δ i := by unfold δ; positivity
    have hc : Continuous (fun p : ℝ × Plane => s (max (δ i) p.1) p.2) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      exact (hs (p.2,max (δ i) p.1) (hp.trans_le (le_max_left _ _))).comp (f := fun u : ℝ × Plane => (u.2,max (δ i) u.1)) (x := p)
        (continuousAt_snd.prodMk (continuousAt_const.max continuousAt_fst))
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (Measurable.ite (measurableSet_le measurable_snd.norm measurable_const)
        hc.measurable measurable_const) measurable_const
  have ht : Tendsto f atTop (𝓝 (Function.uncurry (restrictRows s))) := by
    apply tendsto_pi_nhds.mpr
    rintro ⟨k,x⟩
    have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_const_nhds.congr'
    by_cases hk : 0 < k
    · filter_upwards [hδ.eventually (gt_mem_nhds hk)] with i hi
      simp [Function.uncurry,restrictRows,f,hk,max_eq_right (show δ i ≤ k from le_of_lt hi)]
    · filter_upwards with i
      simp [Function.uncurry,restrictRows,f,hk]
  exact (measurable_of_tendsto_metrizable hm ht).stronglyMeasurable

def SelectedRows (S : Set Data.Medium) (D : Operators) (U : AngularFamily) :=
  ∀ x ∈ S, ∀ y ∈ S, U.left (x,y) = restrictRows (D.r x.n) ∧
    U.right (x,y) = restrictRows (D.r y.n)

theorem choose_angular (c : ClassicalFacts H) (hd : 0 < d) (hL : 3/2 < L)
    (hp : PhysicalCuts D G L) (he : ∀ m ∈ G, Eligible d m) (hS : media S ⊆ G) :
    ∃ U : AngularFamily, SelectedRows S D U := by
  classical
  let u := fun x : Data.Medium => if x ∈ S then restrictRows (D.r x.n) else 0
  have hm (x : Data.Medium) : StronglyMeasurable (Function.uncurry (u x)) := by
    by_cases hx : x ∈ S
    · have hg := hS (show x.n ∈ media S from ⟨x,hx,rfl⟩)
      simpa [u,hx] using restrict_measurable (positive_rows c hd hL hp hg (he _ hg))
    · simp only [u,if_neg hx]
      exact stronglyMeasurable_const
  refine ⟨⟨fun p => u p.1,fun p => u p.2,fun p => hm _,fun p => hm _⟩,?_⟩
  intro x hx y hy
  exact ⟨if_pos hx,if_pos hy⟩

theorem restrict_volume (hk : 0 < k) (hv : volumeData F x y k (s k) (t k)) :
    volumeData F x y k (restrictRows s k) (restrictRows t k) := by
  obtain ⟨v,w,K,hK,hv,hw,hf,hx,hy,hc,hr,hs⟩ := hv
  refine ⟨v,w,K,hK,hv,hw,hf,hx,hy,hc,?_,?_⟩
  · intro z hz
    rw [restrictRows,if_pos hk,disk_eval (by linarith : ‖z‖ ≤ 2)]
    exact hr z hz
  · intro z hz
    rw [restrictRows,if_pos hk,disk_eval (by linarith : ‖z‖ ≤ 2)]
    exact hs z hz

theorem SelectedRows.window {U : AngularFamily} (hu : SelectedRows S D U)
    (hx : x ∈ S) (hy : y ∈ S) (hv : realTest v) (ha : 0 < a) (hh : 0 < h) (b : ℝ) :
    window (U.error (x,y) v) a b h = window (dataError (D.r x.n) (D.r y.n) v) a b h := by
  obtain ⟨h₁,h₂⟩ := hu x hx y hy
  unfold Helmholtz.Nontrapping.window
  congr 2
  apply setIntegral_congr_fun measurableSet_Icc
  intro k hk
  have hk' := (div_pos ha hh).trans_le hk.1
  simp only [AngularFamily.error,h₁,h₂,dataError,fieldData,restrictRows,if_pos hk']
  rw [← disk_interaction (hv.disk (by norm_num : (5:ℝ)/4 ≤ 2))]

def SingleRows (S : Set Data.Medium) (D : Operators) (a b : ℝ) : Prop :=
  ∀ γ, plateau γ (9/8) (5/4) →
    ∃ B C A μ d : ℝ, 1 < B ∧ 0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ μ ∧ 0 < d ∧
      ∀ x ∈ S, ∀ h : ℝ, 0 < h → h < d → ∀ k ∈ Icc (a/h) (b/h),
        LocalRow γ (diskRow 2 (D.r x.n k)) h B C (A*h^(2+μ))

theorem field_window (c : ClassicalFacts H) (hd : 0 < d)
    (hp : PhysicalCuts D G L) (he : ∀ m ∈ G, Eligible d m) (hS : media S ⊆ G)
    (hf : ForwardProblem S F) {U : AngularFamily} (hu : SelectedRows S D U)
    (ha : 0 < a) (hr : SingleRows S D a b) (near : MediumPair → Prop) :
    FieldWindow S F U near a b := by
  intro γ hγ
  obtain ⟨B,C,A,μ,d,hB,hC,hA,hμ,hd',H⟩ := hr γ hγ
  obtain ⟨K,hK⟩ := frequency_cut_exists (zero_lt_one.trans hB)
  refine ⟨B,rowPrice K C,A,μ,d,hB,price_nn K hC,hA,hμ,hd',?_⟩
  intro x hx y hy _ h hh ht k hk
  obtain ⟨hl,hr⟩ := hu x hx y hy
  have hk' := (div_pos ha hh).trans_le hk.1
  rw [hl,hr]
  refine ⟨?_,restrict_volume hk' (observed_data c hd hp he hf hS hx hy hk')⟩
  simp only [restrictRows,if_pos hk']
  exact split hK hB hh hC (H x hx h hh ht k hk) (H y hy h hh ht k hk)

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
