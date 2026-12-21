import CnPeano
import UniformEscape

/-!
Appendix A, lines 2697–2699. Reuse conservation of energy and time reversal from the Hamiltonian module. The velocity-zero case is kept separate from normalization by the square root of the energy.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace

variable {m : Fn} {C E r : ℝ} {X P Y Q : ℝ → Plane}

theorem shell_of_solves (hm : Bounds m C) (hd : Differentiable ℝ m)
    (h : solves m X P) (he : energy m X P 0 = E) (t : ℝ) :
    ‖P t‖^2 = E*m (X t) :=
  (div_eq_iff (hm.pos _).ne').mp ((energy_conserved hd hm.pos h 0 t).trans he)

theorem freeze (hm : Bounds m C) (hd : Differentiable ℝ m)
    (h : solves m X P) (he : energy m X P 0 = E) : Frozen m E X P := by
  intro t
  obtain ⟨hx,v,hv,hu⟩ := h t
  have hp := hm.pos (X t)
  have hh : v = E • force m (X t) := by
    ext i
    have hi := hu (basis i)
    rw [shell_of_solves hm hd h he t] at hi
    rw [PiLp.smul_apply,smul_eq_mul,force_component,← proj_eval]
    change inner ℝ (basis i) v = _
    rw [hi]
    field_simp
    <;> ring
  rw [hh] at hv
  exact ⟨hx,hv⟩

theorem Frozen.to_arc (h : Frozen m 1 X P) (hm : Bounds m C)
    (hd : ContDiff ℝ 1 m) (h₀ : ‖P 0‖^2 = m (X 0)) (T : ℝ) :
    UnitArc m T X P := by
  have hx := h.xcont
  have hp := h.pcont
  refine ⟨hx.continuousOn,hp.continuousOn,?_,?_,?_⟩
  · intro t _
    simpa only [one_mul] using h.shell (hd.differentiable one_ne_zero) (by simpa using h₀) t
  · intro t _
    have hc := velocity_cont hm hd.continuous hx hp
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (h s).1)
      (hc.intervalIntegrable (μ := volume) 0 t)
    change X t = X 0 + ∫ s in (0:ℝ)..t, velocity m (X s) (P s)
    rw [he]
    abel
  · intro t _
    have hc := (force_cont hm hd).comp hx
    have hv (s : ℝ) : HasDerivAt P (force m (X s)) s :=
      by simpa only [one_smul] using (h s).2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hv s)
      (hc.intervalIntegrable (μ := volume) 0 t)]
    abel

theorem forward_unique (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (hu : UniqueArc m)
    (hx : solves m X P) (hy : solves m Y Q) (he : energy m X P 0 = 1)
    (h₀ : X 0=Y 0) (h₁ : P 0=Q 0) {t : ℝ} (ht : 0 ≤ t) :
    X t=Y t ∧ P t=Q t := by
  have hD := hd.differentiable one_ne_zero
  have hp := momentum_square hD hm.pos hx he 0
  have hq : ‖Q 0‖^2=m (Y 0) := by rw [← h₀,← h₁,hp]
  have he' : energy m Y Q 0 = 1 := by rw [energy,hq,div_self (hm.pos _).ne']
  exact hu t ht X P Y Q ((freeze hm hD hx he).to_arc hm hd hp t)
    ((freeze hm hD hy he').to_arc hm hd hq t) h₀ h₁ t ⟨ht,le_rfl⟩

theorem unit_global (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (hu : UniqueArc m) :
    UniqueFlow m := by
  intro X P Y Q hx hy he h₀ h₁ t
  rcases le_total 0 t with ht|ht
  · exact forward_unique hm hd hu hx hy he h₀ h₁ ht
  have he' : energy m (fun s ↦ X (0-s)) (fun s ↦ -P (0-s)) 0 = 1 := by
    simpa only [energy,sub_zero,norm_neg] using he
  -- Time reversal is local here, before the optical metric is constructed.
  have rev {Z V : ℝ → Plane} (h : solves m Z V) :
      solves m (fun t => Z (0-t)) (fun t => -V (0-t)) := by
    intro s
    obtain ⟨hz,v,hv,hf⟩ := h (0-s)
    have ds : HasDerivAt (fun r : ℝ => 0-r) (-1) s := (hasDerivAt_id' s).const_sub 0
    refine ⟨?_,v,?_,?_⟩
    · simpa [Function.comp_def] using! hz.scomp s ds
    · simpa [Function.comp_def] using! (hv.scomp s ds).neg
    intro w
    simpa using hf w
  have hr := forward_unique hm hd hu (rev hx) (rev hy) he'
    (by simpa using h₀) (by simpa using h₁) (neg_nonneg.mpr ht)
  simpa using hr

theorem zero_frozen (h : Frozen m 0 X P) (h₀ : ‖P 0‖^2 = 0) (t : ℝ) :
    X t = X 0 ∧ P t=0 := by
  have hZ : P 0=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h₀)
  have hp (s : ℝ) : P s=0 :=
    (constant_of_zero (fun v ↦ by simpa only [zero_smul] using (h v).2) s).trans hZ
  exact ⟨constant_of_zero (fun v ↦ by
    simpa only [velocity,hp v,smul_zero] using (h v).1) t,hp t⟩

theorem reparameterize (h : Frozen m (r^2) X P) (hr : 0 < r) :
    Frozen m 1 (fun t ↦ X (t/r)) (fun t ↦ r⁻¹ • P (t/r)) := by
  intro t
  have ht := (hasDerivAt_id' t).div_const r
  have hx := (h (t/r)).1.scomp t ht
  have hp := ((h (t/r)).2.scomp t ht).const_smul r⁻¹
  have he : (1/r) • velocity m (X (t/r)) (P (t/r)) =
      velocity m (X (t/r)) (r⁻¹ • P (t/r)) := by
    rw [velocity,velocity,smul_smul,smul_smul,one_div,mul_comm]
  have hf (u : Plane) : r⁻¹ • ((1/r) • (r^2 • u)) = (1:ℝ) • u := by
    rw [smul_smul,smul_smul]
    congr 1
    field_simp
  rw [he] at hx
  rw [hf] at hp
  exact ⟨hx,hp⟩

theorem normal_shell (hr : 0 < r)
    (hs : ‖P 0‖^2 = r^2*m (X 0)) :
    ‖r⁻¹ • P (0/r)‖^2 = 1*m (X (0/r)) := by
  rw [zero_div,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hs]
  field_simp

def AllUnique (m : Fn) :=
  ∀ X P Y Q : ℝ → Plane, solves m X P → solves m Y Q →
    X 0=Y 0 → P 0=Q 0 → ∀ t, X t=Y t ∧ P t=Q t

theorem all_unique (hm : Bounds m C) (hd : ContDiff ℝ 1 m)
    (hu : UniqueArc m) : AllUnique m := by
  intro X P Y Q hx hy h₀ h₁ t
  have hD := hd.differentiable one_ne_zero
  let r := Real.sqrt (energy m X P 0)
  have hp := hm.pos (X 0)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : energy m X P 0 = r^2 :=
    (Real.sq_sqrt (by unfold energy; positivity)).symm
  have he' : energy m Y Q 0 = r^2 := by
    simpa only [energy,h₀,h₁] using he
  have hs := shell_of_solves hm hD hx he 0
  have hs' := shell_of_solves hm hD hy he' 0
  have hX := freeze hm hD hx he
  have hY := freeze hm hD hy he'
  rcases hr.eq_or_lt with hz|hr'
  · have hzero : r^2=0 := by rw [← hz]; norm_num
    rw [hzero] at hX hY hs hs'
    obtain ⟨ha,hb⟩ := zero_frozen hX (by simpa using hs) t
    obtain ⟨hc,hd'⟩ := zero_frozen hY (by simpa using hs') t
    exact ⟨ha.trans (h₀.trans hc.symm),hb.trans hd'.symm⟩
  · have hₓ := (reparameterize hX hr').solves hm hD (normal_shell hr' hs)
    have hᵧ := (reparameterize hY hr').solves hm hD (normal_shell hr' hs')
    have e : energy m (fun s ↦ X (s/r)) (fun s ↦ r⁻¹ • P (s/r)) 0 = 1 := by
      rw [energy,normal_shell hr' hs,one_mul,div_self (hm.pos _).ne']
    have hh := unit_global hm hd hu _ _ _ _ hₓ hᵧ e (by simp [h₀]) (by simp [h₁]) (t*r)
    rw [mul_div_cancel_right₀ t hr'.ne'] at hh
    have hq := congrArg (fun p : Plane ↦ r • p) hh.2
    refine ⟨hh.1,?_⟩
    simpa only [smul_smul,mul_inv_cancel₀ hr'.ne',one_smul] using hq

#print axioms shell_of_solves
#print axioms freeze
#print axioms Frozen.to_arc
#print axioms forward_unique
#print axioms unit_global
#print axioms zero_frozen
#print axioms reparameterize
#print axioms normal_shell
#print axioms all_unique

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
