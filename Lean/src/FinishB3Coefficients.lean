import FinishB3Distances

/-! Real coefficients for the same fan on the two observation sets of
Lemma 5.2. Regularity means restriction of joint fields on a neighborhood,
including the edge of the closed unit disk. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Incoming.Boundary Defect Defect.Cone
open Set Filter Metric
open scoped Topology ContDiff Real
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {γ A : ℝ}

def RealCoefficients (d : Collar hs γ) :=
  let s := reference d
  let g := layout d
  ∃ (φ a b : ↥S → Joint → ℝ) (a₀ : ℝ), 0 < a₀ ∧
    Jets 5 0 (ball 0 g.R) φ ∧ Jets 3 0 (ball 0 g.R) a ∧ Jets 1 0 (ball 0 g.R) b ∧
    ∀ i : S, ∀ x t, ObservationPair d x t →
      let y := pole s t
      φ i (y,x) = OpticalVariation.distance s.b x y i.val.n ∧
      a₀ ≤ a i (y,x) ∧
      a i (y,x) = (Real.sqrt (8*π*s.j i.val y x))⁻¹ ∧
      b i (y,x) = s.correct i.val x t ∧
      ∀ hn : ContDiff ℝ 5 i.val.n,
        let p := (chosen (s:=s) d rfl i.property hn t).beam (g.crop t)
        p.φ x = φ i (y,x) ∧ p.a x = a i (y,x) ∧ p.b x = b i (y,x)

theorem real_coefficients (d : Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) : RealCoefficients d := by
  let s := reference d
  let g := layout d
  have h : Geometry hs (1+4*γ) := ⟨hne,d.simple⟩
  have hm := fifth hf
  have hD : 1 ≤ g.R := (s.hd.trans (s.hb.trans (Recorded.size g))).le
  have hR : g.R < 1+4*γ := by change 1+31*γ/8 < _; linarith [d.pos]
  obtain ⟨c,hc,hM⟩ := h.margin hm g.small hD hR
  obtain ⟨φ,hφ,hd⟩ := h.separated_distance (n:=3) hm le_rfl zero_le_one g.small hR
  obtain ⟨_,hJ,ha,hb⟩ := h.fields hm g.small hc hR
  obtain ⟨B,hB,hu⟩ := hJ.step.1
  let a₀ := (Real.sqrt (8*π*(B+1)))⁻¹
  refine ⟨φ,leadAt hs g.small hc,secondAt hs g.small hc,a₀,
    by unfold a₀; positivity,hφ,ha,hb,?_⟩
  intro i x t hp
  let y := pole s t
  obtain ⟨hx,hF⟩ := observed_region d hp
  have hy : ‖y‖ = s.b := pole_norm s t
  have hY := hy.trans_lt (Recorded.size g)
  have hx' := hx.trans_lt (Recorded.size g)
  have h₁ : φ i (y,x) = distance i.val y x :=
    hd i y x hY hx' (by rw [norm_sub_rev]; exact hF.1.le)
  have hs' := s.hd.trans s.hb
  have hu' := (Recorded.size g).trans hR
  have hv : ValidPair i.val (1+4*γ) x y :=
    ⟨(h.disk i).simple,(hx.trans_lt hu').le,(hy.trans_lt hu').le⟩
  have hd₀ : φ i (y,x) = OpticalVariation.distance s.b x y i.val.n := by
    erw [(h.disk i).minimum hs'.le hu' (mem_closedBall_zero_iff.mpr hx)
      (on_boundary hs' t),hv.symmetric,h₁]
  have hn : ContDiff ℝ 5 i.val.n := by simpa using contDiff_infty.mp (hf _ i.property).1 5
  let q := chosen (s:=s) d rfl i.property hn t
  have hq := chosen_regular (s:=s) d rfl i.property hn t
  have hF' : x ∈ field y g.r g.R := ⟨hF.1,hF.2.trans g.chart⟩
  have hv' := h.at_source (p:=q) (i:=i) hm g.small hc hM hD hR
    (Recorded.base_large s t) hY hq.orbit hF'
  have hJ₀ : s.j i.val y x = densityAt hs g.small hc i (y,x) := by
    have hh : s.b < 1+3*γ := by change 1+γ < _; linarith [d.pos]
    have he : y ≠ x := Ne.symm (norm_sub_pos_iff.mp (g.small.trans hF.1))
    change localJ (1+3*γ) i.val y x = _
    rw [localJ_eq (hy.trans_lt hh) (hx.trans_lt hh) he]
    exact h.jac_common (p:=q) (i:=i) hm g.small hc hM hD hR (g.crop t)
      (Recorded.base_large s t) hY hq hF
  have hpos : 0 < densityAt hs g.small hc i (y,x) := guardJ_pos hc _
  have ha₀ : leadAt hs g.small hc i (y,x) =
      (Real.sqrt (8*π*s.j i.val y x))⁻¹ := by
    rw [hJ₀,Real.sqrt_mul (by positivity : (0:ℝ) ≤ 8*π),mul_inv] <;> rfl
  have hw : s.j i.val y x ≤ B+1 := by
    rw [hJ₀]
    exact (le_abs_self _).trans ((hu i _ (pair_ball hY hx')).trans
      (le_add_of_nonneg_right zero_le_one))
  have hl : a₀ ≤ leadAt hs g.small hc i (y,x) := by
    rw [ha₀]
    have hpos' : 0 < s.j i.val y x := hJ₀.symm ▸ hpos
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw (by positivity)))
  have hb₀ := q.beam_agrees (g.crop t) hF
  refine ⟨hd₀,hl,ha₀,?_,?_⟩
  · exact ((chosen_value (s:=s) d rfl i.property hn x t).trans
      (hb₀.2.2.trans hv'.2.2)).symm
  intro _
  refine ⟨hb₀.1.trans ?_,hb₀.2.1.trans hv'.2.1,hb₀.2.2.trans hv'.2.2⟩
  obtain ⟨⟨u,θ⟩,hz,he⟩ := q.onto x hF'
  change q.X u θ = x at he
  have hp' : ValidPair i.val (1+4*γ) y (q.X u θ) := by rw [he]; exact hv.flip
  have ht := (hq.orbit.matching (g.small.trans (q.start _ hz).1)
    (Recorded.base_large s t) hp').1
  rw [h₁,← he,ht]
  exact (q.value (u:=u) (θ:=θ) hz).1

#print axioms real_coefficients
end Helmholtz.Simple.Upper.Uniform
end
