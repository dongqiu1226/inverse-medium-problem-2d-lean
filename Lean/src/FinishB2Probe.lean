import FinishB2Segment

/-! The low norm of a coefficient direction is measured after
restriction to the path. This step separates the C⁴ topology needed
for smooth dependence from the C¹ and C² sizes paid by perturbations. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
open Helmholtz.Data (Medium energyError Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Interfaces.RayForms.OpticalPath (Path liftPhase)
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 1536
attribute [local instance] modelGroup modelSpace
set_option backward.isDefEq.respectTransparency false

open Helmholtz.WFB1.Paths (compose_regular)

abbrev Body := Plane × Path × C(I,ℝ)
abbrev Reading := ℝ × (Plane →L[ℝ] ℝ)
abbrev Stream := C(I,Reading)
abbrev Node := Model × Body

local instance : NormedAddCommGroup Body := inferInstance
local instance : NormedSpace ℝ Body := inferInstance
local instance : NormedAddCommGroup Stream := inferInstance
local instance : NormedSpace ℝ Stream := inferInstance
set_option synthInstance.maxHeartbeats 150000

variable {R M : ℝ} {a b : Medium} {«σ» : Stock R} {u d : Model} {w : Body}

def atState (z : Pencil.Initial) : Reading :=
  (readout z.1 z.2.1,fderiv ℝ (readout z.1) z.2.1)

theorem atState_smooth : ContDiff ℝ 3 atState := by
  have hp : ContDiff ℝ 3 (fun z : Pencil.Initial => (z.1,z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  exact ((readout_smooth.of_le (by norm_num : (3:ℕ∞ω) ≤ 4)).comp hp).prodMk
    (readout_one.comp hp)

def sampler : C(Pencil.Initial,Reading) := ⟨atState,atState_smooth.continuous⟩

def probe (z : Node) : Stream := sampler.comp (Pencil.join (z.1,z.2.2.1))

theorem probe_smooth : ContDiff ℝ 3 probe := by
  have h : ContDiff ℝ 3 (sampler.comp : C(I,Pencil.Initial) → Stream) := by
    simpa using! compose_regular 3 sampler (by simpa using! atState_smooth)
  have hj : ContDiff ℝ 3 (Pencil.join : Model × Path → C(I,Pencil.Initial)) :=
    ContinuousLinearMap.contDiff _
  exact h.comp (hj.comp (contDiff_fst.prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))

theorem probe_line (u d : Model) (t : ℝ) (w : Body) :
    probe (u + t • d,w) = probe (u,w) + t • probe (d,w) := by
  ext1 r
  let x := (w.2.1 r).1
  apply Prod.ext
  · rfl
  change fderiv ℝ (fun y => readout u y + t • readout d y) x =
    fderiv ℝ (readout u) x + t • fderiv ℝ (readout d) x
  exact (((readout_spec u).1.differentiable (by norm_num) x).hasFDerivAt.add
    (((readout_spec d).1.differentiable (by norm_num) x).hasFDerivAt.const_smul t)).fderiv

theorem probe_neg (u : Model) (w : Body) : probe (-u,w) = -probe (u,w) := by
  have h₀ : probe (0,w) = 0 := by
    ext1 t
    change ((0:ℝ),fderiv ℝ (fun _ : Plane => (0:ℝ)) _) = ((0:ℝ),0)
    rw [fderiv_fun_const] <;> rfl
  simpa [h₀] using probe_line 0 u (-1) w

theorem probe_first (u d : Model) (w : Body) :
    fderiv ℝ probe (u,w) (d,0) = probe (d,w) := by
  have hc : HasDerivAt (fun t : ℝ => (u + t • d,w)) (d,0) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add u).prodMk
      (hasDerivAt_const (0:ℝ) w)
  have h := ((probe_smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt
    0 hc)
  have he : HasDerivAt (fun t : ℝ => probe (u + t • d,w)) (probe (d,w)) 0 := by
    simp_rw [probe_line]
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (probe (d,w))).const_add (probe (u,w))
  simpa only [zero_smul,add_zero] using h.unique he

def fixed (d : Model) (w : Body) : Stream := probe (d,w)

theorem fixed_smooth (d : Model) : ContDiff ℝ 3 (fixed d) :=
  probe_smooth.comp (contDiff_const.prodMk contDiff_id)

theorem charge_pos {g : Plane → ℝ} (p : Scales.Prior g M) :
    0 ≤ firstJet g ∧ firstJet g ≤ secondJet g :=
  ⟨(p.pos (by decide : 0 ≤ 4)).trans (le_max_left _ _),le_max_left _ _⟩

theorem fixed_size {g : Plane → ℝ} (p : Scales.Prior g M) (hd : readout d = g) (w : Body) :
    ‖fixed d w‖ ≤ firstJet g := by
  apply (ContinuousMap.norm_le _ (charge_pos p).1).mpr
  intro r
  let x := (w.2.1 r).1
  change ‖(readout d x,fderiv ℝ (readout d) x)‖ ≤ _
  rw [hd,Prod.norm_def,← norm_iteratedFDeriv_zero (𝕜:=ℝ) (f:=g) (x:=x),← norm_iteratedFDeriv_one (𝕜:=ℝ) g]
  exact max_le_max (p.point (by decide : 0 ≤ 4) x) (p.point (by decide : 1 ≤ 4) x)

theorem fixed_lip {g : Plane → ℝ} (p : Scales.Prior g M) (hd : readout d = g) (v w : Body) :
    ‖fixed d v - fixed d w‖ ≤ secondJet g * ‖v-w‖ := by
  have hp := (charge_pos p).1.trans (charge_pos p).2
  apply (ContinuousMap.norm_le _ (mul_nonneg hp (norm_nonneg _))).mpr
  intro t
  let x := (v.2.1 t).1
  let y := (w.2.1 t).1
  have hxy : ‖x-y‖ ≤ ‖v-w‖ := by
    have h : ‖x-y‖ ≤ ‖(v.2.1-w.2.1) t‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    apply (h.trans ((v.2.1-w.2.1).norm_coe_le_norm t)).trans
    rw [Prod.norm_def,Prod.norm_def (v-w).2]
    exact (le_max_left _ _).trans (le_max_right _ _)
  change ‖(readout d x-readout d y,
    fderiv ℝ (readout d) x-fderiv ℝ (readout d) y)‖ ≤ _
  rw [hd,Prod.norm_def]
  exact max_le ((p.low x y).trans (mul_le_mul
    ((le_max_right _ _).trans (le_max_left _ _)) hxy (norm_nonneg _) hp))
    ((p.next x y).trans (mul_le_mul (le_max_right _ _) hxy (norm_nonneg _) hp))

theorem fixed_deriv {g : Plane → ℝ} (p : Scales.Prior g M) (hd : readout d = g)
    (w : Body) : ‖fderiv ℝ (fixed d) w‖ ≤ secondJet g := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((charge_pos p).1.trans (charge_pos p).2)
  intro v
  have hf := (fixed_smooth d).differentiable (by norm_num) w
  apply le_of_tendsto ((hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have hv := fixed_lip p hd (w + t • v) w
  rw [add_sub_cancel_left,norm_smul] at hv
  change ‖t⁻¹ • (fixed d (w+t • v)-fixed d w)‖ ≤ secondJet g * ‖v‖
  rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ht'),mul_left_comm]
  exact hv

theorem charges (l : Chord «σ» a b) (p : Scales.Prior (perturbE a b) M) (w : Body) :
    ‖fixed (l.stop-l.start) w‖ ≤ firstJet (perturbE a b) ∧
    ‖fderiv ℝ (fixed (l.stop-l.start)) w‖ ≤ secondJet (perturbE a b) := by
  have he : readout (l.start-l.stop) = perturbE a b := by
    funext x
    change readout l.start x - readout l.stop x = a.n x - b.n x
    rw [l.left,l.right]
  have hn : fixed (l.stop-l.start) = -fixed (l.start-l.stop) := by
    funext v
    rw [← neg_sub,Pi.neg_apply]
    exact probe_neg _ _
  have hdiff : fderiv ℝ (-fixed (l.start-l.stop)) w =
      -fderiv ℝ (fixed (l.start-l.stop)) w :=
    (((fixed_smooth _).differentiable (by norm_num) w).hasFDerivAt.neg).fderiv
  rw [hn,Pi.neg_apply,norm_neg,hdiff,norm_neg]
  exact ⟨fixed_size p he _,fixed_deriv p he _⟩

#print axioms charges
end Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
end
