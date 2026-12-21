import NestedDomains
import FrenetEvolution

/-!
Appendix A. Local invertibility of the moving circles and recovery
of the actual arrival function. We use the two columns of the material
parametrization, not a periodic real lift of its inverse. The classical
local inverse theorem is isolated below as a named library obligation.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding

def material (P : ℝ → ℝ) (X : Family) (z : ℝ × ℝ) :=
  X z.1 (P z.1*z.2)

variable {m : Fn} {p : Plane} {R C E t : ℝ} {P : ℝ → ℝ} {X q : Family}
  {F V B : ℝ → Plane} {D : Domains}

/-- Ordinary two-dimensional C² inverse theorem. This names the
unverified local library bridge. It is completely independent of
Hamilton flow, convexity, the family and the arrival function. -/
def LocalInverse : Prop :=
  ∀ (G : ℝ × ℝ → Plane) (z : ℝ × ℝ),
    ContDiffAt ℝ 2 G z → Function.Injective (fderiv ℝ G z) →
    ∃ J : Plane → ℝ × ℝ, J (G z) = z ∧ ContDiffAt ℝ 2 J (G z) ∧
      ∀ᶠ x in 𝓝 (G z), G (J x) = x

theorem material_columns (a : Motion m R P X q t F V B) {u : ℝ}
    (hs : ContDiffAt ℝ 2 (material P X) (t,u)) :
    fderiv ℝ (material P X) (t,u) (1,0) = V (P t*u) ∧
    fderiv ℝ (material P X) (t,u) (0,1) = materialTangent m P X q u t := by
  have hd := (hs.differentiableAt (by norm_num)).hasFDerivAt
  have h₀ := hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t u))
  have h₁ := hd.comp_hasDerivAt u ((hasDerivAt_const u t).prodMk (hasDerivAt_id' u))
  refine ⟨h₀.unique (a.dxTime u),?_⟩
  have h₂ := (a.loop.dx (P t*u)).scomp u ((hasDerivAt_id' u).const_mul (P t))
  have he := h₁.unique h₂
  rw [he,materialTangent,position,smul_smul,mul_one]
  congr 1
  ring

/-- C. Curvature gives transversality even if tangential speed is
large and even where the local angle chart crosses a branch cut. -/
theorem material_injective (hm : Coefficient m C) (a : Motion m R P X q t F V B)
    {u : ℝ} (hs : ContDiffAt ℝ 2 (material P X) (t,u))
    (hb : 0 < bend m (X t (P t*u)) (F (P t*u))) :
    Function.Injective (fderiv ℝ (material P X) (t,u)) := by
  let A := fderiv ℝ (material P X) (t,u)
  let s := P t*u
  let d := 2*P t/m (X t s)
  have hp := hm.pos (X t s)
  have hP := a.loop.period
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨h₁,h₂⟩ := material_columns a hs
  have he (z : ℝ × ℝ) : A z = z.1 • V s + (z.2*d) • q t s := by
    have hz : z = z.1 • ((1,0):ℝ × ℝ) + z.2 • ((0,1):ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [hz]
    unfold A
    rw [map_add,map_smul,map_smul,h₁,h₂,materialTangent,position,smul_smul]
  have hz (z : ℝ × ℝ) (h : A z = 0) : z = 0 := by
    rw [he] at h
    have ho := congrArg (fun v => inner ℝ v (F s)) h
    simp only [inner_add_left,real_inner_smul_left,inner_zero_left,loop_normal hm a.loop,
      a.normal_speed hm,mul_zero,add_zero] at ho
    have ht := (mul_eq_zero.mp ho).resolve_right (mul_pos (by norm_num) hb).ne'
    rw [ht,zero_smul,zero_add] at h
    have hq := (div_pos zero_lt_one hm.cp).trans_le (momentum_bounds hm a.loop s).1
    have hu := (mul_eq_zero.mp ((smul_eq_zero.mp h).resolve_right
      (norm_pos_iff.mp hq))).resolve_right hd.ne'
    exact Prod.ext ht hu
  intro z y h
  exact sub_eq_zero.mp (hz (z-y) (by unfold A; rw [map_sub,h,sub_self]))

def Swept (D : Domains) (E : ℝ) (X : Family) : Prop :=
  ∀ s ∈ Ioo 0 E, D s \ interior (D s) = Set.range (X s)

theorem swept_value (h : Nested D p E) (hx : Swept D E X)
    (ht : t ∈ Ioo 0 E) (s : ℝ) : arrival D E (X t s) = -t := by
  apply h.arrival_eq ⟨ht.1.le,ht.2.le⟩
  rw [hx t ht]
  exact ⟨s,rfl⟩

theorem swept_time (h : Nested D p E) (hx : Swept D E X)
    (ht : t ∈ Ioo 0 E) (P : ℝ → ℝ) (u : ℝ) :
    (fun z => arrival D E (position P X u z)) =ᶠ[𝓝 t] fun z => -z := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
  exact swept_value h hx hz (P z*u)

theorem swept_smooth (hi : LocalInverse) (hm : Coefficient m C)
    (h : Nested D p E) (hx : Swept D E X) (ht : t ∈ Ioo 0 E)
    (a : Motion m R P X q t F V B) (hs : ∀ u, ContDiffAt ℝ 2 (material P X) (t,u))
    (hb : ∀ s, 0 < bend m (X t s) (F s)) (s : ℝ) :
    ContDiffAt ℝ 2 (arrival D E) (X t s) := by
  let u := s/P t
  have hp := a.loop.period
  have he : P t*u = s := by unfold u; field_simp
  have hy : material P X (t,u) = X t s := by simp [material,he]
  obtain ⟨J,hJ,hc,hq⟩ := hi _ _ (hs u) (material_injective hm a (hs u) (hb _))
  have ht' : (J (material P X (t,u))).1 ∈ Ioo 0 E := by rw [hJ]; exact ht
  have hu : ∀ᶠ y in 𝓝 (material P X (t,u)), (J y).1 ∈ Ioo 0 E :=
    hc.continuousAt.fst.eventually (isOpen_Ioo.mem_nhds ht')
  rw [← hy]
  refine hc.fst.neg.congr_of_eventuallyEq ?_
  filter_upwards [hu,hq] with y h₀ h₁
  have hv := swept_value h hx h₀ (P (J y).1*(J y).2)
  change arrival D E (material P X (J y)) = - (J y).1 at hv
  rw [h₁] at hv
  exact hv

theorem arrival_derivatives {f : Fn} {x : Plane} (h : ContDiffAt ℝ 2 f x) :
    (DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (fderiv ℝ f) x) ∧
      ContinuousAt (fderiv ℝ (fderiv ℝ f)) x := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ f) x := h.fderiv_right (by norm_num)
  have h₂ : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ f)) x := h₁.fderiv_right (by norm_num)
  exact ⟨⟨h.differentiableAt (by norm_num),h₁.differentiableAt one_ne_zero⟩,h₂.continuousAt⟩

theorem swept_charts (hi : LocalInverse) (hm : Coefficient m C)
    (h : Nested D p E) (hx : Swept D E X)
    (hs : ∀ t ∈ Ioo 0 E, ∀ u, ContDiffAt ℝ 2 (material P X) (t,u))
    (ha : ∀ t ∈ Ioo 0 E, ∃ F V B, Motion m R P X q t F V B ∧
      ∀ s, 0 < bend m (X t s) (F s)) :
    ShrinkingCharts m (arrival D E) (interior (D 0)) p E := by
  refine ⟨h.center,h.final_continuity,?_⟩
  intro x hx' hn
  obtain ⟨ht,hb⟩ := h.boundary hx' hn
  let t := last D E x
  obtain ⟨F,V,B,h₀,h₁⟩ := ha t ht
  rw [hx _ ht] at hb
  obtain ⟨s,h₂⟩ := hb
  have hd (r : ℝ) := arrival_derivatives (swept_smooth hi hm h hx ht h₀ (hs t ht) h₁ r)
  refine ⟨R,t,s,P,X,q,F,V,B,ht.2,h₂,h₀,?_,?_⟩
  · exact ⟨swept_value h hx ht,swept_time h hx ht P,fun r => (hd r).1⟩
  · rw [← h₂]
    exact (hd s).2

#print axioms material_columns
#print axioms material_injective
#print axioms swept_value
#print axioms swept_time
#print axioms swept_smooth
#print axioms arrival_derivatives
#print axioms swept_charts

end Helmholtz.Concentration.Shortening.Rounding
end
