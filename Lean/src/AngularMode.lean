import MomentTails

/-!
Lemma 5.8, explicit single angular mode. Classification C.
The radial function is fixed before the integer frequency. All coordinates
and volume measures are the same as for the Fourier transform in Lines.
-/

noncomputable section
namespace Helmholtz.Concentration.Angular
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ComplexConjugate Real

def coord (z : Plane) : ℂ := ⟨z 0,z 1⟩
def rot (u : ℂ) (z : Plane) : Plane := !₂[(u*coord z).re,(u*coord z).im]

theorem coord_inj : Function.Injective coord := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem coord_norm (z : Plane) : ‖coord z‖ = ‖z‖ := by
  have h : ‖coord z‖^2 = ‖z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,← real_inner_self_eq_norm_sq]
    simp only [coord,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply] <;> ring
  nlinarith [norm_nonneg (coord z),norm_nonneg z]

theorem coord_add (z w : Plane) : coord (z+w) = coord z + coord w := by
  apply Complex.ext <;> simp [coord]

theorem coord_smul (t : ℝ) (z : Plane) : coord (t • z) = (t:ℂ)*coord z := by
  apply Complex.ext <;> simp [coord,Complex.mul_re,Complex.mul_im]

theorem coord_smooth : ContDiff ℝ ∞ coord := by
  have he : coord = fun z : Plane => (z 0 : ℂ) + (z 1 : ℂ)*Complex.I := by
    funext z
    apply Complex.ext <;> simp [coord]
  rw [he]
  change ContDiff ℝ ∞ (fun z : Plane => Complex.ofRealCLM (z 0) + Complex.ofRealCLM (z 1) * Complex.I)
  fun_prop

theorem coord_rot (u : ℂ) (z : Plane) : coord (rot u z) = u*coord z := by
  apply Complex.ext <;> simp [rot,coord]

theorem rot_norm {u : ℂ} (hu : ‖u‖ = 1) (z : Plane) : ‖rot u z‖ = ‖z‖ := by
  rw [← coord_norm (rot u z),coord_rot,norm_mul,hu,one_mul,coord_norm]

theorem rot_measure {u : ℂ} (hu : ‖u‖ = 1) : MeasurePreserving (rot u) volume volume := by
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let L : Plane ≃ₗ[ℝ] Plane :=
    { toFun := rot u
      invFun := rot u⁻¹
      left_inv := by
        intro z
        apply coord_inj
        rw [coord_rot,coord_rot,inv_mul_cancel_left₀ hu₀]
      right_inv := by
        intro z
        apply coord_inj
        rw [coord_rot,coord_rot,mul_inv_cancel_left₀ hu₀]
      map_add' := by
        intro z w
        apply coord_inj
        rw [coord_rot,coord_add,coord_add,coord_rot,coord_rot,mul_add]
      map_smul' := by
        intro t z
        change rot u (t • z) = t • rot u z
        apply coord_inj
        rw [coord_rot,coord_smul,coord_smul,coord_rot]
        ring }
  let T : Plane ≃ₗᵢ[ℝ] Plane := ⟨L,rot_norm hu⟩
  exact T.measurePreserving

theorem integral_rotate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℂ} (hu : ‖u‖ = 1) {g : Plane → E} (hg : Integrable g volume) :
    (∫ z : Plane, g (rot u z)) = ∫ z : Plane, g z := by
  have hm := rot_measure hu
  have hmeas : AEStronglyMeasurable g (Measure.map (rot u) volume) := by
    rw [hm.map_eq]
    exact hg.aestronglyMeasurable
  rw [← integral_map hm.measurable.aemeasurable hmeas,hm.map_eq]

/-- A genuine compact smooth annulus. The plateau contains the circle of
radius 1/6 and the support is contained in the closed disk of radius 1/4. -/
def cutoff : ContDiffBump (1/6 : ℝ) := ⟨1/24,1/12,by norm_num,by norm_num⟩

def radial (z : Plane) : ℝ := cutoff ‖z‖
def unitCoord (z : Plane) : ℂ := coord z / (‖z‖ : ℂ)
def pureMode (N : ℕ) (z : Plane) : ℂ := (radial z : ℂ) * (unitCoord z)^N
def mode (N : ℕ) (z : Plane) : ℝ := (pureMode N z).re

theorem radial_zero {z : Plane} (hz : ‖z‖ ≤ 1/12 ∨ 1/4 ≤ ‖z‖) : radial z = 0 := by
  apply cutoff.zero_of_le_dist
  rw [Real.dist_eq]
  change (1:ℝ)/12 ≤ |‖z‖ - 1/6|
  rcases hz with h|h
  · linarith [neg_le_abs (‖z‖ - 1/6)]
  · linarith [le_abs_self (‖z‖ - 1/6)]

theorem pure_zero (N : ℕ) {z : Plane} (hz : ‖z‖ ≤ 1/12 ∨ 1/4 ≤ ‖z‖) :
    pureMode N z = 0 := by simp [pureMode,radial_zero hz]

theorem mode_zero (N : ℕ) {z : Plane} (hz : ‖z‖ ≤ 1/12 ∨ 1/4 ≤ ‖z‖) :
    mode N z = 0 := by simp [mode,pure_zero N hz]

theorem unitCoord_norm {z : Plane} (hz : z ≠ 0) : ‖unitCoord z‖ = 1 := by
  rw [unitCoord,norm_div,coord_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]

theorem pure_norm (N : ℕ) (z : Plane) : ‖pureMode N z‖ = radial z := by
  by_cases hz : z = 0
  · have h : radial z = 0 := radial_zero (Or.inl (by simp [hz]))
    simp [pureMode,h]
  have hr : 0 ≤ radial z := cutoff.nonneg
  rw [pureMode,norm_mul,norm_pow,unitCoord_norm hz,one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

theorem mode_bound (N : ℕ) (z : Plane) : |mode N z| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [pure_norm]
  exact cutoff.le_one

theorem mode_at_center (N : ℕ) : mode N (!₂[1/6,0] : Plane) = 1 := by
  let z := (!₂[1/6,0] : Plane)
  have hc : coord z = ((1/6 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [coord,z]
  have hn : ‖z‖ = 1/6 := by
    rw [← coord_norm,hc,Complex.norm_real,Real.norm_eq_abs]
    norm_num
  have hr : radial z = 1 := by
    apply cutoff.one_of_mem_closedBall
    rw [Metric.mem_closedBall]
    rw [hn,dist_self]
    exact cutoff.rIn_pos.le
  have hu : unitCoord z = 1 := by
    rw [unitCoord,hc,hn,div_self (by norm_num)]
  change mode N z = 1
  simp [mode,pureMode,hr,hu]

theorem compact_of_off {E : Type} [Zero E] {f : Plane → E}
    (h : ∀ z : Plane, 1/4 ≤ ‖z‖ → f z = 0) : HasCompactSupport f := by
  have hs : Function.support f ⊆ closedBall (0:Plane) (1/4) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun hn => hz (h z hn.le)
  exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal hs isClosed_closedBall)

theorem unitCoord_smooth {z : Plane} (hz : z ≠ 0) : ContDiffAt ℝ ∞ unitCoord z := by
  have hn : ContDiffAt ℝ ∞ (fun x : Plane => ‖x‖) z := contDiffAt_norm ℝ hz
  have hd : ContDiffAt ℝ ∞ (fun x : Plane => (‖x‖ : ℂ)) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hn
  have hne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  unfold unitCoord
  simp only [div_eq_mul_inv]
  exact (coord_smooth.contDiffAt (x := z)).mul (hd.inv hne)

theorem pure_smooth (N : ℕ) : ContDiff ℝ ∞ (pureMode N) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have h : (pureMode N) =ᶠ[𝓝 (0:Plane)] (fun _ => (0:ℂ)) := by
      filter_upwards [ball_mem_nhds (0:Plane) (by norm_num : (0:ℝ) < 1/12)] with x hx
      rw [mem_ball,dist_zero_right] at hx
      exact pure_zero N (Or.inl hx.le)
    exact contDiffAt_const.congr_of_eventuallyEq h
  have hn : ContDiffAt ℝ ∞ (fun x : Plane => ‖x‖) z := contDiffAt_norm ℝ hz
  have hr : ContDiffAt ℝ ∞ radial z := cutoff.contDiff.contDiffAt.comp z hn
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hr).mul ((unitCoord_smooth hz).pow N)

theorem mode_smooth (N : ℕ) : ContDiff ℝ ∞ (mode N) :=
  Complex.reCLM.contDiff.comp (pure_smooth N)

theorem mode_compact (N : ℕ) : HasCompactSupport (mode N) :=
  compact_of_off (fun _ h => mode_zero N (Or.inr h))

theorem rotate_pure (N : ℕ) {u : ℂ} (hu : ‖u‖ = 1) (z : Plane) :
    pureMode N (rot u z) = u^N * pureMode N z := by
  unfold pureMode radial unitCoord
  rw [rot_norm hu,coord_rot,mul_div_assoc,mul_pow]
  ring

/-- A unit complex rotation taking the k-th power to the prescribed phase. -/
theorem phase_root {k : ℕ} (hk : 0 < k) (t : ℝ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u^k = Complex.exp ((t:ℂ)*Complex.I) := by
  let u := Complex.exp (((t / k : ℝ) : ℂ)*Complex.I)
  refine ⟨u,?_,?_⟩
  · simp [u,Complex.norm_exp]
  · unfold u
    rw [← Complex.exp_nat_mul]
    apply congrArg Complex.exp
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp

theorem negative_root {k : ℕ} (hk : 0 < k) : ∃ u : ℂ, ‖u‖ = 1 ∧ u^k = -1 := by
  obtain ⟨u,hu,h⟩ := phase_root hk π
  exact ⟨u,hu,h.trans Complex.exp_pi_mul_I⟩

theorem sign_rotation {N : ℕ} (hN : 0 < N) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : Plane, mode N (rot u z) = -mode N z := by
  obtain ⟨u,hu,h⟩ := negative_root hN
  refine ⟨u,hu,?_⟩
  intro z
  simp [mode,rotate_pure N hu,h]

#print axioms coord_inj
#print axioms coord_norm
#print axioms coord_add
#print axioms coord_smul
#print axioms coord_smooth
#print axioms coord_rot
#print axioms rot_norm
#print axioms rot_measure
#print axioms integral_rotate
#print axioms radial_zero
#print axioms pure_zero
#print axioms mode_zero
#print axioms unitCoord_norm
#print axioms pure_norm
#print axioms mode_bound
#print axioms mode_at_center
#print axioms compact_of_off
#print axioms unitCoord_smooth
#print axioms pure_smooth
#print axioms mode_smooth
#print axioms mode_compact
#print axioms rotate_pure
#print axioms phase_root
#print axioms negative_root
#print axioms sign_rotation
end Helmholtz.Concentration.Angular
end
