import CnMomentum

/-!
Appendix A. The commutation of ordinary material derivatives yields
the differentiated tangent and matching endpoint velocity. These
are the hypotheses used by the previously proved length identity.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

variable {m : Fn} {I : Set ℝ} {P : ℝ → ℝ} {Y : Family} {t : ℝ} {C R : ℝ}

theorem velocity_periodic (h : Classical I Y) (ht : t ∈ I)
    (ho : I ∈ 𝓝 t) : Function.Periodic (velocityAt Y t) 1 := by
  intro u
  have he : (fun s => Y s (u+1)) =ᶠ[𝓝 t] (fun s => Y s u) := by
    filter_upwards [ho] with s hs
    exact (h.embedded s hs).periodic u
  exact he.deriv_eq

theorem coordinate_loop (hm : Coefficient m C) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (ht : t ∈ I) (hb : ∀ u, ‖Y t u‖ ≤ R) :
    Loop m R (P t) (coordinates P Y t) (coordinates P (momentum m P Y) t)
      (coordinates P (appliedForce m P Y) t) := by
  have hp := g.positive _ ht
  have hperiod := coordinates_repeated (P := P) (W := Y) (h.embedded t ht).periodic hp
  refine ⟨hp,by simpa using hperiod 0,coordinates_repeated (force_periodic hm h ht P) hp,
    fun s => hb _,fun s => momentum_shell hm g ht _,?_,?_,?_⟩
  · intro s
    have hd := coordinates_derivative Y P s t (h.immersed.diff t ht _)
    have he : (1/P t) • deriv (Y t) (s/P t) =
        (2/m (coordinates P Y t s)) • coordinates P (momentum m P Y) t s := by
      have hx := hm.pos (Y t (s/P t))
      rw [coordinates,coordinates,momentum,smul_smul]
      unfold tangent
      congr 1
      field_simp
    exact he ▸ hd
  · intro s
    have hd := (momentum_derivative hm h ht P (s/P t)).differentiableAt
    have hx := coordinates_derivative (momentum m P Y) P s t hd
    change HasDerivAt _ (force m (Y t (s/P t)) + appliedForce m P Y t (s/P t)) s
    rw [appliedForce,add_comm,sub_add_cancel]
    exact hx
  · exact (force_cont hm h ht P).comp (continuous_id.div_const _)

theorem coordinate_motion (hm : Coefficient m C) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (ht : t ∈ I) (ho : I ∈ 𝓝 t)
    (hb : ∀ u, ‖Y t u‖ ≤ R) :
    Motion m R P (coordinates P Y) (coordinates P (momentum m P Y)) t
      (coordinates P (appliedForce m P Y) t) (coordinates P (velocityAt Y) t)
      (coordinates P (vDerivative Y P) t) := by
  have hp := g.positive _ ht
  refine ⟨coordinate_loop hm h g ht hb,?_,(g.smooth t ht).differentiableAt (by norm_num),
    ?_,?_,?_,?_,?_⟩
  · filter_upwards [ho] with a ha
    intro s
    exact momentum_shell hm g ha _
  · intro u
    rw [coordinates_at _ hp]
    apply (h.speed ht u).congr_of_eventuallyEq
    filter_upwards [ho] with s hs
    exact coordinates_at Y (g.positive _ hs) u
  · intro u
    rw [coordinates_at _ hp,vDerivative,smul_smul,mul_one_div,div_self hp.ne',one_smul]
    apply (h.commute ht u).congr_of_eventuallyEq
    filter_upwards [ho] with s hs
    exact material_vector hm (g.positive _ hs) Y u
  · intro s
    exact coordinates_derivative (velocityAt Y) P s t
      ((space_chart (h.velocity t ht _)).differentiableAt (by norm_num))
  · have h₀ := coordinates_repeated (momentum_periodic h ht m P) hp 0
    have h₁ := coordinates_repeated (velocity_periodic h ht ho) hp 0
    simpa only [zero_add] using And.intro h₀ h₁
  · intro s
    obtain ⟨lam,hlam⟩ := g.normal t ht (s/P t)
    let x := Y t (s/P t)
    have hx : 0 < m x := hm.pos _
    refine ⟨lam*(2*P t/m x),?_⟩
    change velocityAt Y t (s/P t) = (1/(2*m x)) • appliedForce m P Y t (s/P t) +
      (lam*(2*P t/m x)) • momentum m P Y t (s/P t)
    have hf : (1/(2*m x)) • appliedForce m P Y t (s/P t) =
        naturalCurvature m Y P t (s/P t) := force_is_curvature hm h g ht _
    rw [hlam,hf,momentum,smul_smul]
    change _ = _ + (lam*(2*P t/m x)*(m x/(2*P t))) • _
    rw [show lam*(2*P t/m x)*(m x/(2*P t)) = lam by field_simp]

theorem material_eq (g : ShorteningLaw m I Y P) (ht : t ∈ I) (ho : I ∈ 𝓝 t)
    (u : ℝ) : material P (coordinates P Y) =ᶠ[𝓝 (t,u)] joint Y := by
  filter_upwards [(continuous_fst.continuousAt (x := (t,u))).preimage_mem_nhds ho] with z hz
  exact coordinates_at Y (g.positive z.1 hz) z.2

theorem coordinate_smooth (h : Classical I Y) (g : ShorteningLaw m I Y P)
    (ht : t ∈ I) (ho : I ∈ 𝓝 t) (u : ℝ) :
    ContDiffAt ℝ 2 (material P (coordinates P Y)) (t,u) := by
  exact ((h.smooth t ht u).of_le (by
    have hl (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
    exact hl 2)).congr_of_eventuallyEq (material_eq g ht ho u)

#print axioms velocity_periodic
#print axioms coordinate_loop
#print axioms coordinate_motion
#print axioms material_eq
#print axioms coordinate_smooth

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
