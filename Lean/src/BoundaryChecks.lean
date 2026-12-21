import NextA1Flat
import CoWKBInteriors
import CoWKBTrace
import NextB3Fixed

-- review/B8/arcs/DiskB8.lean
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc.Flat
open Set Filter MeasureTheory
open scoped Real ContDiff Topology
open Helmholtz.Direct.Comparison
open Helmholtz.Paper.SmoothRows
open Helmholtz.Paper.WKB (diskInterior localEquation)
set_option maxHeartbeats 900000
variable {r R h C : ℝ} {a b : Plane → ℂ} {u v : Signal}
theorem multiply_cont (ha : Continuous a) (hb : ∀ x, ‖a x‖ ≤ C) (u : Signal) :
    ∃ F : Signal, Mapped a u F ∧ ‖F‖ ≤ C*‖u‖ := by
  have hc := (norm_nonneg _).trans (hb 0)
  have h : MemLp (fun x => C*‖u x‖) 2 volume := (Lp.memLp u).norm.const_smul C
  have hi : MemLp (fun x => a x*u x) 2 volume := by
    refine h.mono' (ha.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  let F : Signal := hi.toLp _
  have he : Mapped a u F := hi.coeFn_toLp
  refine ⟨F,he,?_⟩
  calc
    _ ≤ ‖(C:ℂ) • u‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [he,Lp.coeFn_smul (C:ℂ) u] with x hx hy
      rw [hx,hy,Pi.smul_apply,norm_mul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
    _ = _ := by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc]

theorem graph_local (hh : 0 < h) (ha : agreesOn a u R) (hb : agreesOn b v R)
    (hl : ∀ φ, Here R φ → zeroTest (fun x => a x * (-((h:ℂ)^2)*Helmholtz.Concentration.LocalResolvent.lap φ x) - b x * φ x)) :
    InGraph R u (((h:ℂ)^2)⁻¹ • v : Signal) := by
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have he : InGraph R a (fun x => ((h:ℂ)^2)⁻¹*b x) := by
    intro φ hφ
    have hw := hl φ hφ
    have hz : zeroTest (fun x => a x * (-((h:ℂ)^2)*Helmholtz.Concentration.LocalResolvent.lap φ x) -
        b x * φ x) := hw
    apply (hz.scale (((h:ℂ)^2)⁻¹)).change
    filter_upwards with x
    field_simp
    <;> ring
  apply he.change
  · filter_upwards [ha] with x hx ht
    exact (hx ht.le).symm
  filter_upwards [hb,Lp.coeFn_smul (((h:ℂ)^2)⁻¹) v] with x hx hy ht
  rw [hy,Pi.smul_apply,smul_eq_mul,hx ht.le]

theorem scaled_graph (p : PoissonInteriorL2) (hr : 0 < r) (hrR : r < R) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (a : Plane → ℂ) (u v : Signal),
    agreesOn a u R → InGraph R u (((h:ℂ)^2)⁻¹ • v : Signal) →
    scaledH2 r h a (P*(‖u‖+‖v‖)) := by
  obtain ⟨A,hA,hp⟩ := p ((r+R)/2) R (by linarith) (by linarith)
  obtain ⟨C,hC,⟨b⟩⟩ := bump (r:=r) (R:=(r+R)/2) hr (by linarith)
  have hc := zero_le_one.trans hC
  refine ⟨1+2*C*(2+3*A)+4*A,by positivity,?_⟩
  intro h hh hs a u v hu hgraph
  obtain ⟨D,Q,hq⟩ := (hp _ _ hgraph).zero_extension
  let B := ‖u‖+‖v‖
  obtain ⟨h₁,h₂⟩ := hq.coordinate
  have hd (i) : h^2*‖D i‖ ≤ A*B :=
    (mul_le_mul_of_nonneg_left (h₁ i) (sq_nonneg _)).trans (scale_graph hA hh hs u v)
  have he (i j) : h^2*‖Q i j‖ ≤ A*B :=
    (mul_le_mul_of_nonneg_left (h₂ i j) (sq_nonneg _)).trans (scale_graph hA hh hs u v)
  have hr : r ≤ (r+R)/2 := by linarith
  have hb : ‖u‖ ≤ B := le_add_of_nonneg_right (norm_nonneg _)
  have hi (i) := gradient b hc hh hs hb (hd i) (he i i) (hq.1 i) (hq.2.1 i i)
  have hj (i j) : h^2*‖trim r (Q i j)‖ ≤ A*B :=
    (mul_le_mul_of_nonneg_left (trim_norm _ _) (sq_nonneg _)).trans (he i j)
  refine ⟨trim r u,fun i => trim r (D i),fun i j => trim r (Q i j),
    trim_agrees hu hrR.le,trim_zero _ _,
    fun i => ⟨restrict_derivative (hq.1 i) hr,trim_zero _ _⟩,
    fun i j => ⟨restrict_derivative (hq.2.1 i j) hr,trim_zero _ _⟩,?_⟩
  simp only [Fin.sum_univ_two]
  change _ ≤ (1+2*C*(2+3*A)+4*A)*B
  linarith only [(trim_norm r u).trans hb,hi 0,hi 1,hj 0 0,hj 0 1,hj 1 0,hj 1 1]

theorem inner_embedding (hl : 1 < R) : ∃ A : ℝ, 0 ≤ A ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (f : Plane → ℂ) (P : ℝ), Continuous f → scaledH2 R h f P → ∀ x : Plane, ‖x‖ ≤ 1 → h*‖f x‖ ≤ A*P := by
  obtain ⟨C,hC,⟨b⟩⟩ := bump (r:=1) (R:=R) one_pos hl
  have hc := zero_le_one.trans hC
  have ha : 0 ≤ Helmholtz.P1S4Resolvent.area 1 := by unfold Helmholtz.P1S4Resolvent.area; positivity
  refine ⟨Helmholtz.P1S4Resolvent.area 1 * C * 3,by positivity,?_⟩
  rintro h hh hs f P hf ⟨w,v,Q,hw,_,hv,hQ,hp⟩ x hx
  obtain ⟨F,hF,h₀⟩ := multiply b.test b.base w
  have rep : (⇑F) =ᵐ[volume] fun x => b.f x * f x := by
    filter_upwards [hF,hw] with y hy hz
    rw [hy]
    rcases le_total ‖y‖ R with hr|hr
    · rw [hz hr]
    rw [b.test.test.2 y hr,zero_mul,zero_mul]
  obtain ⟨D,G,hD,h₁⟩ := b.component hF (derivative_iff.mp (hv 0).1)
    (derivative_iff.mp (hQ 0 0).1)
  obtain ⟨E,J,hE,h₂⟩ := b.component hF (derivative_iff.mp (hv 1).1)
    (derivative_iff.mp (hQ 1 1).1)
  have he := point_eval hD hE hh (b.test.1.continuous.mul hf) rep x
  rw [Pi.mul_apply,b.flat x (by linarith),one_mul] at he
  refine he.trans ((mul_le_mul_of_nonneg_left
    (add_le_add h₀ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg h))) ha).trans ?_)
  have hcost := mul_le_mul_of_nonneg_left (cost hh hs w v Q hp) (mul_nonneg ha hc)
  linarith only [hcost]

theorem variable_interior (p : PoissonInteriorL2) (hr : 0 < r) (hrR : r < R) :
    ∃ Q : ℝ, 0 ≤ Q ∧ diskInterior R r Q := by
  obtain ⟨P,hP,H⟩ := scaled_graph p hr hrR
  refine ⟨P,hP,?_⟩
  intro _ _ k hk n hn u f g t _ hc hu hf he
  have hk0 : 0 < k := by linarith
  let h := 1/k
  have hh : 0 < h := by unfold h; positivity
  have hs : h ≤ 1 := by simpa only [h,one_div] using inv_le_one_of_one_le₀ hk
  let N := ⨆ x, |n x|
  have hN : ∀ x, ‖(n x:ℂ)‖ ≤ N := by
    intro x
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply le_ciSup (f:=fun x => |n x|)
    obtain ⟨M,hM⟩ := hn
    exact ⟨M,by rintro _ ⟨z,rfl⟩;exact hM z⟩
  obtain ⟨v,hv,hb⟩ := multiply_cont (Complex.continuous_ofReal.comp hc) hN g
  let B : Plane → ℂ := fun x => (n x:ℂ)*u x + (h:ℂ)^2*f x
  let V : Signal := v + (h:ℂ)^2 • t
  have hV : agreesOn B V R := by
    filter_upwards [hv,hu,hf,Lp.coeFn_add v ((h:ℂ)^2 • t),Lp.coeFn_smul ((h:ℂ)^2) t]
      with x hx hy hz ha hq hw
    simp only [V,B,ha,Pi.add_apply,hq,Pi.smul_apply,smul_eq_mul,hx,hy hw,hz hw]
    rfl
  have hG := graph_local hh hu hV (fun φ hφ => he φ hφ)
  apply (H h hh hs u g V hu hG).mono
  apply mul_le_mul_of_nonneg_left _ hP
  have hnorm : ‖V‖ ≤ N * ‖g‖ + ‖t‖/k^2 := by
    refine (norm_add_le _ _).trans (add_le_add hb ?_)
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hh.le]
    unfold h
    apply le_of_eq
    ring
  change _ ≤ ‖g‖ + ‖t‖/k^2 + ‖g‖ * N
  linarith

#print axioms variable_interior
#print axioms inner_embedding
end Helmholtz.Nontrapping.ShellGain.Arc.Flat
end

-- review/B8/arcs/StationaryShort.lean
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Data (Plane Medium)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Interfaces.RayForms (BoundaryLaunchFamily)
open Helmholtz.P1S5Prior (Param media covers)
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open Helmholtz.Radial (Profile Relations)
open Adaptive Defect Defect.Cone
open MeasureTheory Filter Set Metric
open scoped Topology Real ContDiff
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 512

variable {s : Survey} {S : Set Medium} {hs : SimpleFamily S}
  {γ H J B A c C : ℝ} {P : Profile} {l : ℕ} {β : ℝ} {o : Observation}
structure LocalJets (d : Collar hs γ) (H J B : ℝ) : Prop where
  positive : 0 < H
  mixed : ∀ n ∈ S, Mixed (s.model n) (1+3*γ/4) H
  components : ∀ n ∈ S, InitialJets (s.model n) (1+3*γ/4) H
  joint : JointSlab (fun a => s.model (media hs a)) s.D (arclength s.b)
  correction : ∀ n ∈ S, Measurable (Function.uncurry (s.correct n))
  circle : ∀ n ∈ S, ∀ x ∈ ball (0:Plane) s.D,
    Controlled 3 J ((s.model n).fromBoundary x) ∧ Controlled 1 B (s.correct n x)

def StationaryJets (d : Collar hs γ) : Prop :=
  ∃ H J B : ℝ, LocalJets (s:=reference d) d H J B

theorem LocalJets.stationary {d : Collar hs γ}
    (h : LocalJets (s:=s) d H J B) (hne : S.Nonempty)
    (hd : s.D = 1+γ/2) (hp : Physical s (1+3*γ)) (he : s.correct = emitted s.b γ)
    (p : RegularPolar hs (1+3*γ))
    (hgeo : ∀ a, Geodesics s (media hs a) (aim s.b (media hs a)) (1+3*γ/4))
    (hc : 0 < c) (hC : 0 < C) (hj : ∀ n ∈ S, Jets.Comparable n (1+3*γ) c C)
    (ha : edgeCost s H J B c ≤ s.A)
    (cy : CylinderAtlas s hs) (hF : FiniteMorse.RealArc.FresnelLimit) :
    ∃ δ, ∃ hδ : 0 < δ, (s.withPatch δ hδ).Valid S := by
  have hu := fun a => smooth_disk hs hne a (p.simple a)
  have hh : Adaptive.Lens s hs (1+3*γ) (1+3*γ/4) H :=
    ⟨fun a => aim s.b (media hs a),hgeo,hp.radius,by linarith [d.pos],h.positive,hu,
      h.mixed,h.components,h.joint⟩
  obtain ⟨m,W,⟨family⟩⟩ := hh.family hne
  suffices ∃ δ, ∃ hδ : 0 < δ, StationaryAtlas (s.withPatch δ hδ) S by
    obtain ⟨δ,hδ,hv⟩ := this
    exact ⟨δ,hδ,hv.valid (cy.repatch hδ)⟩
  refine family.stationary cy hF ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨a,rfl⟩ := covers hs hn
    exact edge_regular hp (hu a) (hgeo a) (h.mixed _ hn) hc (hj _ hn)
      (cy.record a).measurable (h.correction _ hn) (h.circle _ hn) ha
  · intro n hn e
    obtain ⟨a,rfl⟩ := covers hs hn
    rw [hp.ends]
    exact (hu a).endpoint_meas (s.hd.trans s.hb) hp.radius
      ((hu a).entry_measurable (s.hd.trans s.hb) hp.radius
        (continuous_interior_map hs hne a false)).1 e
  · intro n _ x _
    exact ⟨by rw [he]; exact emitted_periodic s γ n x,hp.periodic_cosine n x⟩
  intro n hn
  obtain ⟨a,rfl⟩ := covers hs hn

  exact hp.orientation (cy.simple a)

theorem StationaryJets.valid {d : Collar hs γ} (h : StationaryJets d) (hne : S.Nonempty)
    (p : RegularPolar hs (1+3*γ)) (hn : NormalVariationFormula)
    (hw : PolarJacobiFormula) (hl : SantaloIdentity)
    (hf : ∀ a, BoundaryLaunchFamily (1+γ) (media hs a))
    (hF : FiniteMorse.RealArc.FresnelLimit) :
    ∃ c T δ, ∃ hc : 0 < c, ∃ hδ : 0 < δ,
      ((instrument γ c T d.pos hc).withPatch δ hδ).Valid S := by
  obtain ⟨H,J,B,hj⟩ := h

  obtain ⟨c,_,hc,_,hg⟩ := p.choose d.pos hn hne
  obtain ⟨m,C,hm,hC,hb⟩ := p.bounds
  let T := edgeCost (instrument γ c 1 d.pos hc) H J B m
  let s := instrument γ c T d.pos hc
  have hp : Physical s (1+3*γ) := survey_physical _ _ _ _ _ _ _ _
  obtain ⟨⟨cy⟩,_⟩ := p.atlas hne hp.radius hp.jacobi
    (p.fan hw hl hne hp.toAligned) hf
  have jets : LocalJets (s:=s) d H J B :=
    ⟨hj.positive,hj.mixed,hj.components,hj.joint,hj.correction,hj.circle⟩
  obtain ⟨δ,hδ,hv⟩ := jets.stationary hne rfl hp rfl p (fun a => (hg T a).1)
    hm hC hb le_rfl cy hF
  exact ⟨c,T,δ,hc,hδ,hv⟩

#print axioms StationaryJets.valid
end Helmholtz.Simple.Upper.Incoming.Boundary
end
