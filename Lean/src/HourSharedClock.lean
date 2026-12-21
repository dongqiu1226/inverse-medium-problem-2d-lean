import HourDCommonExit
import HourDiskDensity
import HourFTerminalSpeed
import HourMeasured

/- A single time cutoff is chosen before the two media, the small
phase cells and h. It serves both the narrow testing profile and
the wider plateau used to remove the input cutoff. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.HourD.Flight (compactEscape common_exit ClassAt)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.WaveWindow.Control (Eligible)
variable {S a b T : ℝ} {G : ClassAt} {χ ϑ «ω» : ℝ → ℝ}

structure Energy (χ : ℝ → ℝ) (a b : ℝ) : Prop where
  pos : 0 < a
  order : a ≤ b
  profile : Profile χ
  cover : tsupport χ ⊆ Ioo (a^2) (b^2)

structure Clock («ω» : ℝ → ℝ) (T : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ «ω»
  compact : HasCompactSupport «ω»
  unit : «ω» 0 = 1
  even : ∀ t, «ω» (-t) = «ω» t
  length : 0 ≤ T
  stop : ∀ t, T ≤ |t| → «ω» t = 0

def Energy.band (e : Energy χ a b) (c : Clock «ω» T) : Band χ «ω» a b T :=
  ⟨Ioo (a^2) (b^2),e.pos,e.order,e.profile,c.smooth,c.compact,c.unit,c.even,c.length,
    c.stop,isOpen_Ioo,e.cover,Ioo_subset_Icc_self⟩

theorem choose_clock (hT : 0 < T) :
    ∃ «ω» : ℝ → ℝ, Clock «ω» (T+2) ∧ ∀ t ∈ Ioc 0 (T+2), deriv «ω» t ≠ 0 → T ≤ t := by
  let p : ContDiffBump (0:ℝ) := ⟨T,T+1,hT,by linarith⟩
  let «ω» := fun t => (p t + p (-t))/2
  have hone (t : ℝ) (ht : |t| ≤ T) : p t = 1 := by
    apply p.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact ht
  have hz (t : ℝ) (ht : T+2 ≤ |t|) : p t = 0 := by
    apply p.zero_of_le_dist
    rw [dist_zero_right,Real.norm_eq_abs]
    change T+1 ≤ |t|
    linarith
  have he (t : ℝ) (ht : |t| ≤ T) : «ω» t = 1 := by
    unfold «ω»
    rw [hone t ht,hone (-t) (by simpa using ht)]
    norm_num
  have he' (t : ℝ) (ht : T+2 ≤ |t|) : «ω» t = 0 := by
    simp [«ω»,hz t ht,hz (-t) (by simpa using ht)]
  refine ⟨«ω»,⟨(p.contDiff.add (p.contDiff.comp contDiff_id.neg)).div_const _,?_,
    he 0 (by simpa using hT.le),?_,by positivity,he'⟩,?_⟩
  · apply (isCompact_Icc : IsCompact (Icc (-(T+2)) (T+2))).of_isClosed_subset
      isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro t ht
    exact abs_le.mp (le_of_not_gt (fun h => ht (he' t h.le)))
  · intro t
    simp [«ω»,add_comm]
  intro t ht hn
  by_contra! h
  have hu : |t| < T := by rwa [abs_of_pos ht.1]
  have ha : «ω» =ᶠ[𝓝 t] (fun _ => 1) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hu)] with s hs
    exact he s hs.le
  exact hn (by rw [ha.deriv_eq];simp)

def Ready (G : ClassAt) (S T : ℝ) (χ «ω» : ℝ → ℝ) :=
  ∀ {m : ℝ → Plane → ℝ}, Motion m → ∀ d : ℝ,
    (∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ G h ∧ Eligible d (m h)) → Nonempty (Exit m χ «ω» S T)

theorem shared_clock (ref : StaticConstruction.ReferenceRules)
    (spec : PositiveSpectralTheorem) (speed : Terminal.FiniteSpeed)
    (hg : compactEscape G) (hs : 3/2 < S) (H : Energy χ a b) (J : Energy ϑ a b) :
    ∃ (T : ℝ) («ω» : ℝ → ℝ), Clock «ω» T ∧ Ready G S T χ «ω» ∧ Ready G S T ϑ «ω» := by
  have rules := StaticConstruction.symbol_rules ref.classical
  have law := Terminal.cosine_law spec speed
  have ha := H.pos
  have hb := ha.trans_le H.order
  have ho : Ioo (a^2) (b^2) ⊆ Icc (a^2) (b^2) := Ioo_subset_Icc_self
  obtain ⟨t,ht,hu⟩ := common_exit hg hs (sq_pos_of_pos ha) (sq_pos_of_pos hb)
    (H.cover.trans ho) H.profile rules law
  obtain ⟨s,hs',hv⟩ := common_exit hg hs (sq_pos_of_pos ha) (sq_pos_of_pos hb)
    (J.cover.trans ho) J.profile rules law
  obtain ⟨«ω»,hω,hd⟩ := choose_clock (add_pos ht hs')
  refine ⟨t+s+2,«ω»,hω,?_,?_⟩
  · intro m M d he
    exact hu _ (by linarith) «ω» (fun u h hn => (le_add_of_nonneg_right hs'.le).trans
      (hd u h hn)) m M.flow d M.smooth M.unique he M.solves
  intro m M d he
  exact hv _ (by linarith) «ω» (fun u h hn => (le_add_of_nonneg_left ht.le).trans
    (hd u h hn)) m M.flow d M.smooth M.unique he M.solves
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
