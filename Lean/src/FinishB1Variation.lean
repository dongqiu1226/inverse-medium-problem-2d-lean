import FinishB1Perturbed

/-! Build the actual one-parameter line in the Banach space of jets.
The carrier Medium may be an arbitrary choice outside a neighborhood
of zero. The derivative test below is entirely local. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open scoped Topology ContDiff
set_option maxHeartbeats 2100000
attribute [local instance] modelGroup modelSpace
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {n : Medium} {R : ℝ} {f : Plane → ℝ} {d : ℝ → Medium}

theorem test_code (hf : ContDiff ℝ 4 f) (hk : tsupport f ⊆ ball (0:Plane) 1) :
    ∃ v : Model, readout v = f := by
  have he : jet f = (extended (store f hf) : Plane → Jet) := by
    funext x
    change jet f x = jet f (clamp x).1
    rcases le_or_gt ‖x‖ 2 with hx|hx
    · rw [clamp_inside hx]
    have hh (y : Plane) (hy : 1 < ‖y‖) : jet f y = 0 := by
      have h : f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hy)] with t ht
        exact test_outside hk _ (le_of_lt ht)
      funext i
      change iteratedFDeriv ℝ i.val f y = 0
      rw [(h.iteratedFDeriv ℝ i.val).eq_of_nhds]
      by_cases hi : i.val = 0
      · have : i = 0 := Fin.ext hi
        subst i
        apply norm_eq_zero.mp
        change ‖iteratedFDeriv ℝ 0 (fun _ : Plane => (0:ℝ)) y‖ = 0
        rw [norm_iteratedFDeriv_zero,norm_zero]
      rw [iteratedFDeriv_const_of_ne hi,Pi.zero_apply]
    rw [hh x (by linarith),hh (clamp x).1 (by rw [clamp_outside hx]; norm_num)]
  let u : Model := ⟨store f hf,f,hf,he⟩
  refine ⟨u,?_⟩
  funext x
  change continuousMultilinearCurryFin0 ℝ Plane ℝ (extended (store f hf) x 0) = _
  rw [← he] <;> rfl

theorem diff_bound (u v : Model) (i : ℕ) (hi : i ≤ 4) (x : Plane) :
    ‖iteratedFDeriv ℝ i (readout u) x - iteratedFDeriv ℝ i (readout v) x‖ ≤ ‖u-v‖ := by
  rw [← sample_eq i hi,← sample_eq i hi,← map_sub]
  exact sample_bound i hi _ _

theorem point_bound (u v : Model) (x : Plane) :
    |readout u x - readout v x| ≤ ‖u-v‖ := by
  have hh := sample_bound 0 (by decide) (u-v) x
  rw [sample_eq,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hh
  exact hh

theorem lower_near (b : Floor) {u v : Model} (h : ∀ x, 2*b.d ≤ readout u x)
    (hc : ‖v-u‖ < b.d) (x : Plane) : b.d ≤ readout v x := by
  have ht := (point_bound v u x).trans_lt hc
  linarith [(abs_lt.mp ht).1,h x]

theorem perturbation (ho : SimpleOpen) (hn : ContDiff ℝ 4 n.n) (hd : SimpleDisc n R)
    (hf : ContDiff ℝ 4 f) (hk : tsupport f ⊆ ball (0:Plane) 1)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), (∀ x, (d t).n x = n.n x + t * f x) ∧
      ContDiff ℝ 4 (d t).n) :
    ∃ b : Floor, ∃ w : ℝ → Model, ContDiff ℝ 3 w ∧
      ∀ᶠ t in 𝓝 (0:ℝ), b.agrees (w t) (d t) ∧ SimpleDisc (d t) R ∧ ContDiff ℝ 4 (d t).n := by
  obtain ⟨δ,hδ,q⟩ := ho _ _ hd
  obtain ⟨b,hb⟩ := floor_exists n
  obtain ⟨v,hv⟩ := test_code hf hk
  let u := code n hn
  let w (t : ℝ) := u + t • v
  have h₀ : readout u = n.n := read_code _ _
  have hc : ContDiff ℝ 3 w := contDiff_const.add (contDiff_id.smul contDiff_const)
  have ht : Tendsto w (𝓝 0) (𝓝 u) := by
    simpa only [show w 0 = u by simp [w]] using hc.continuous.tendsto 0
  refine ⟨b,w,hc,?_⟩
  filter_upwards [h,ht.eventually (ball_mem_nhds u (lt_min hδ b.pos))] with t h₁ h₂
  erw [dist_eq_norm,lt_min_iff] at h₂
  have he : (d t).n = readout (w t) := by
    funext x
    rw [h₁.1]
    change _ = readout u x + t * readout v x
    rw [h₀,hv]
  refine ⟨?_,q _ (h₁.2.of_le (by norm_num)) ?_,h₁.2⟩
  · unfold Floor.agrees
    rw [he]
    exact funext fun x => b.lift_eq (lower_near b (u:=u) (v:=w t) (by rw [h₀]; exact hb) h₂.2 x)
  intro j hj x
  rw [he,← h₀]
  exact (diff_bound _ _ _ (by omega) x).trans_lt h₂.1

#print axioms perturbation
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
