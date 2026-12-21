import FinishAWindow
import NextA1Energy

/-! The time plateau may be required to cover any prescribed fixed interval.
Fix it on the entire escaping class, before choosing scale-dependent media. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.HourD.Flight (compactEscape common_exit ClassAt)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.WaveWindow.Control (Eligible)
variable {S a b T : ℝ} {G : ClassAt} {χ ϑ «ω» : ℝ → ℝ}

theorem choose_plateau (hT : 0 < T) :
    ∃ «ω» : ℝ → ℝ, Clock «ω» (T+2) ∧ (∀ t, |t| ≤ T → «ω» t = 1) ∧
      ∀ t ∈ Ioc 0 (T+2), deriv «ω» t ≠ 0 → T ≤ t := by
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
    he 0 (by simpa using hT.le),?_,by positivity,he'⟩,he,?_⟩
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

theorem long_plateau (ref : StaticConstruction.ReferenceRules)
    (spec : PositiveSpectralTheorem) (speed : Terminal.FiniteSpeed)
    (hg : compactEscape G) (hs : 3/2 < S) (H : Energy χ a b) (r : ℝ) :
    ∃ (T : ℝ) («ω» : ℝ → ℝ), 2 ≤ T ∧ r ≤ T ∧ Clock «ω» (T+2) ∧
      (∀ t, |t| ≤ T → «ω» t = 1) ∧ Ready G S (T+2) χ «ω» := by
  have rules := StaticConstruction.symbol_rules ref.classical
  have law := Terminal.cosine_law spec speed
  have ha := H.pos
  have hb := ha.trans_le H.order
  obtain ⟨t,ht,hu⟩ := common_exit hg hs (sq_pos_of_pos ha) (sq_pos_of_pos hb)
    (H.cover.trans Ioo_subset_Icc_self) H.profile rules law
  obtain ⟨«ω»,hω,he,hd⟩ := choose_plateau (ht.trans_le (le_max_left t (max 2 r)))
  refine ⟨max t (max 2 r),«ω»,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),hω,he,?_⟩
  intro m M d h
  exact hu (max t (max 2 r)+2) (by linarith [le_max_left t (max 2 r)]) «ω»
    (fun x hx hn => (le_max_left t (max 2 r)).trans (hd x hx hn)) m M.flow d M.smooth M.unique h M.solves

theorem clock_for (ref : StaticConstruction.ReferenceRules)
    (spec : PositiveSpectralTheorem) (speed : Terminal.FiniteSpeed)
    (hg : compactEscape G) (hs : 3/2 < S) (H : Energy χ a b) (r : ℝ) :
    ∃ (T : ℝ) («ω» : ℝ → ℝ), Clock «ω» T ∧ (∀ t, |t| ≤ r → «ω» t = 1) ∧ Ready G S T χ «ω» := by
  obtain ⟨T,«ω»,_,hr,hc,he,hg⟩ := long_plateau ref spec speed hg hs H r
  exact ⟨T+2,«ω»,hc,fun x hx => he x (hx.trans hr),hg⟩

open Helmholtz.HourD (Operators)
open Helmholtz.Interfaces (Smoothing)
variable {Y : Radial.Profile} {U : Set (Plane → ℝ)} {D : Operators}
    {m : ℝ → Plane → ℝ} {A d k₀ : ℝ}

def OnDisks (D : Operators) (S a b : ℝ) (χ «ω» : ℝ → ℝ)
    (h N C : ℝ) (q : Plane → ℝ) : Prop :=
  Nonempty (Weights q) ∧
  (∀ w : Weights q, ∀ E ∈ Icc (a^2) (b^2), ∀ f g : Signal, Inside S f → Inside S g →
    ‖(χ E:ℂ)*densityPair h (traceRow (D.V q (Real.sqrt E/h)) (w.T f))
      (traceRow (D.V q (Real.sqrt E/h)) (w.T g)) -
        fullTime (fun _ => q) χ «ω» h E f g‖ ≤ C*h^N*‖f‖*‖g‖) ∧
  (∀ E ∉ Ioo (a^2) (b^2), ∀ f g : Signal,
    ‖fullTime (fun _ => q) χ «ω» h E f g‖ ≤ C*h^N*(1+|E|)^(-N)*‖f‖*‖g‖)

theorem time_disks (P : Physics Y U D S k₀ A d) (e : Energy χ a b) (c : Clock «ω» T)
    (X : Exit m χ «ω» S T) (hm : Smoothing m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ U) (N : ℝ) :
    ∃ c₀ : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ c₀,
      OnDisks D S a b χ «ω» h N C (m h) := by
  obtain ⟨n,hn⟩ := exists_nat_gt N
  obtain ⟨L,hL,h₁⟩ := matrix_band P e c X hm hg n
  obtain ⟨R,hR,h₂⟩ := signal_tail hm e.profile c.smooth c.compact isOpen_Ioo e.cover n
  refine ⟨max L R,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with h hu hv hp hq C hC
  have hp' : 0 < h := hp
  have hq' : h ≤ 1 := le_of_lt hq
  have h₃ : L ≤ C := (le_max_left _ _).trans hC
  have h₄ : R ≤ C := (le_max_right _ _).trans hC
  have h₅ := hL.trans h₃
  refine ⟨hu.1,?_,?_⟩
  · intro w E hE f g hf hg
    refine (hu.2 w E hE f g hf hg).trans ?_
    rw [← Real.rpow_natCast]
    have hpw := Real.rpow_le_rpow_of_exponent_ge hp' hq'
      (show N ≤ ((n+3:ℕ):ℝ) by push_cast; linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul h₃ hpw (by positivity) h₅) (norm_nonneg f)) (norm_nonneg g)
  intro E hE f g
  refine (hv E hE f g).trans ?_
  rw [← Real.rpow_natCast]
  have hpw := Real.rpow_le_rpow_of_exponent_ge hp' hq' hn.le
  have hew := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg E) :
    1 ≤ 1+|E|) (neg_le_neg hn.le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul h₄ hpw (by positivity) h₅) hew (by positivity) (by positivity))
      (norm_nonneg f)) (norm_nonneg g)

#print axioms time_disks
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
