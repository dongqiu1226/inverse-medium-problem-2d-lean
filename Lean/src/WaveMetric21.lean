import SphereClock21

/-! Identify the physical half-wave Hamiltonian in the conformal chart
and check the sign of both components of the backwards lift. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {M : Model ℂ} {a T : ℝ} {D : Set ℂ} {f : ℂ → Triple} {x : PhasePt} {V : Set PhasePt}
set_option maxHeartbeats 2600000

def chartEnergy (f : ℂ → Triple) (x : PhasePt) :=
  ‖x.2‖ / Real.sqrt (len2 (tangent f x.1 1 0))

theorem chart_energy (_bg : M.Background) (r : IsRound M a D f) (hx : x.1 ∈ D) :
    chartEnergy f x = radialNorm M x / a := by
  rw [chartEnergy,metric_value r hx,one_pow,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,mul_one,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq r.positive.le,radialNorm]
  ring

private theorem velocity_line (z v : ℂ) :
    HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)

theorem momentum_differential (bg : M.Background) (r : IsRound M a D f)
    (hx : x.1 ∈ D) (hr : 0 < radialNorm M x) (v : ℂ) :
    HasDerivAt (fun t : ℝ => chartEnergy f (x.1,x.2 + t • v))
      (-inner ℝ v (backBase M a x)) 0 := by
  have hn := index_pos bg x.1
  have hs := Real.sqrt_pos.mpr hn
  have ha := r.positive
  have hp : 0 < ‖x.2‖ := by
    by_contra! he
    exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg he hs.le)) hr
  have h := (velocity_line x.2 v).norm_sq.sqrt (by simp [hp.ne'])
  simp only [zero_smul,add_zero,Real.sqrt_sq (norm_nonneg _)] at h
  have he := (h.div_const (Real.sqrt (1+M.r x.1))).div_const a
  have eq : (fun t : ℝ => chartEnergy f (x.1,x.2 + t • v)) =
      (fun t : ℝ => ‖x.2 + t • v‖ / Real.sqrt (1+M.r x.1) / a) := by
    funext t
    exact chart_energy bg r (x:=(x.1,x.2 + t • v)) hx
  rw [eq]
  convert! he using 1
  rw [backBase,real_inner_smul_right,real_inner_comm v x.2,radialNorm]
  have heq := Real.sq_sqrt hn.le
  field_simp
  rw [heq]

theorem spatial_differential (bg : M.Background) (r : IsRound M a D f)
    (hx : x.1 ∈ D) (v : ℂ) :
    HasDerivAt (fun t : ℝ => chartEnergy f (x.1 + t • v,x.2))
      (inner ℝ v (backFiber M a x)) 0 := by
  have hn := index_pos bg x.1
  have hs := Real.sqrt_pos.mpr hn
  have ha := r.positive
  let z := fun t : ℝ => x.1 + t • v
  have he : z 0 = x.1 := by simp [z]
  have hv : HasDerivAt z v 0 := velocity_line _ _
  have hm := (M.sr.differentiable (by simp) (z 0)).hasFDerivAt.comp_hasDerivAt 0 hv
  have h := ((hm.const_add 1).sqrt (by simpa only [Function.comp_apply,he] using hn.ne'))
  have hg := ((hasDerivAt_const (0:ℝ) ‖x.2‖).div h
    (by simpa only [Function.comp_apply,he] using hs.ne')).div_const a
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), z t ∈ D :=
    hv.continuousAt.eventually (r.region.mem_nhds (he.symm ▸ hx : z 0 ∈ D))
  have hf : (fun t : ℝ => chartEnergy f (x.1 + t • v,x.2)) =ᶠ[𝓝 0]
      (fun t => ‖x.2‖ / Real.sqrt (1+M.r (z t)) / a) :=
    hp.mono fun t ht => chart_energy bg r (x:=(z t,x.2)) ht
  simp only [Function.comp_apply,he] at hg
  convert! hg.congr_of_eventuallyEq hf using 1
  rw [backFiber,real_inner_smul_right,riesz_inner,radialNorm,Real.sq_sqrt hn.le]
  field_simp
  ring

def HamiltonArc (g : PhasePt → ℝ) (T : ℝ) (x : PhasePt) (V : Set PhasePt) :=
  ∃ Y : ℝ → PhasePt, Y 0 = x ∧ ContinuousOn Y (Icc 0 T) ∧ MapsTo Y (Icc 0 T) V ∧
    (∀ s ∈ Icc 0 T, 0 < g (Y s)) ∧
    ∀ s ∈ Ioo 0 T, ∃ u w : ℂ, HasDerivAt (fun r => (Y r).1) u s ∧
      HasDerivAt (fun r => (Y r).2) w s ∧
      ∀ v : ℂ, HasDerivAt (fun t : ℝ => g ((Y s).1,(Y s).2+t • v)) (-inner ℝ v u) 0 ∧
        HasDerivAt (fun t : ℝ => g ((Y s).1+t • v,(Y s).2)) (inner ℝ v w) 0

theorem physical_arc (bg : M.Background) (r : IsRound M a D f)
    (hv : V ⊆ phaseOpen M D) (h : UnitTrace M a T x V) :
    HamiltonArc (chartEnergy f) T x V := by
  obtain ⟨Y,h₀,hc,hm,hp,hd⟩ := h
  have hx (s) (hs : s ∈ Icc 0 T) := (hv (hm hs)).1
  refine ⟨Y,h₀,hc,hm,?_,?_⟩
  · intro s hs
    rw [chart_energy bg r (hx s hs)]
    exact div_pos (hp _ hs) r.positive
  intro s hs
  have hs' := Ioo_subset_Icc_self hs
  exact ⟨_,_,(hd _ hs).1,(hd _ hs).2,fun v =>
    ⟨momentum_differential bg r (hx _ hs') (hp _ hs') v,spatial_differential bg r (hx _ hs') v⟩⟩

#print axioms physical_arc
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
