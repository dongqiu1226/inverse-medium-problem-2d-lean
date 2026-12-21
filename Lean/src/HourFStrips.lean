import HourFWeakShift

/-! Construction of StripInputs. No input is made about the shifted
outgoing field, and no equality of global outgoing solutions is used.
Both weak equations hold on the full disk after the first is cut off. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {r p i j a b : ℕ} {h : LensData r p} {F : ℝ → DiskOp}
    {A : Op ℂ LocalOp} {q : Bool → Slice ℂ} {lee : LeeFlow (Phase ℂ)}
    {B : ℂ → ℂ} {rev : Bool} {c l : ℝ} {N k t : ℕ → ℝ}
    {u v w : ℕ → Waves area} {y : ℕ → GlobalWave}

theorem wf_near (d : Mesh N k) (hL : Localization A)
    (hu : Moderate (scale k) u) (hv : Moderate (scale k) v)
    {D : Set ℂ} (hD : IsOpen D) {x : ℂ × ℂ} (hd : ‖x.1‖ < 4) (hx : x.1 ∈ D)
    (he : ∀ m, ∀ᵐ z ∂area, coordinates z ∈ D → u m z = v m z)
    (hw : x ∈ WF A (scale k) u) : x ∈ WF A (scale k) v := by
  let z := fun m => v m - u m
  have hz : Moderate (scale k) z := hv.sub hu d.pos d.upper
  have hzero : silent (scale k) z x := by
    apply silent_on hD hx
    intro m
    filter_upwards [Lp.coeFn_sub (v m) (u m),he m] with a ha he'
    intro hm
    rw [show z m a = v m a - u m a from ha,he' hm,sub_self]
  have ht : x ∈ WF A (scale k) (fun m => v m - z m) := by
    simpa only [z,sub_sub_cancel] using hw
  exact (wf_sub d.pos d.upper d.anti d.zero hL hv hz hd ht).resolve_right
    ((hL _ d.pos d.anti d.zero z hz x hd).mpr hzero)

theorem shift_solution (hj : j < 2^r) (hb : b < 2^r) (d : Mesh N k)
    (hr : InteriorRegularity) (hg : GreenTesting)
    (hu : Moderate (scale k) u) (hv : Moderate (scale k) v)
    (hw : ∀ m, Weak insertTest (freeDifferential (scale k m)) (baseOp area coordinates (medium h))
      (u m) (v m)) :
    ∃ U f : ℕ → Waves area, Moderate (scale k) U ∧ Moderate (scale k) f ∧
      (∀ m, Weak insertTest (freeDifferential (scale k m)) (baseOp area coordinates (medium h))
        (U m) (f m)) ∧
      ∀ m, ∀ᵐ x ∂area, tube h (coordinates x) →
        U m x = aligned (spacing r) j b (u m) x ∧
        f m x = aligned (spacing r) j b (v m) x := by
  obtain ⟨φ,hφ,_,hc,he⟩ := bigger_bump zero_lt_one (by norm_num : (1:ℝ)<3) (0:ℂ)
  have hc' : tsupport φ ⊆ Metric.closedBall (0:ℂ) 2 := by
    simpa only [show ((1:ℝ)+3)/2 = 2 by norm_num] using hc
  have hi : tsupport φ ⊆ interior :=
    hc'.trans (Metric.closedBall_subset_ball (by norm_num : (2:ℝ) < 3))
  have hh : ∀ z, ‖z‖ ≤ 1 → φ z = 1 := fun z hz => he z (by
    rw [Metric.mem_closedBall,dist_zero_right]; exact hz)
  choose a b' ha hb' using fun m => hr (medium h) (scale k m) (d.pos m) (u m) (v m)
    (hw m) interior Metric.isOpen_ball interior_small
  let W := fun m => spatial φ (u m)
  let g := fun m => forcing (medium h) (scale k m) hφ (u m) (v m) (a m) (b' m)
  have hW : Moderate (scale k) W := mod_op d.pos hu _
  have hG : Moderate (scale k) g :=
    forcing_growth (medium h) (disk_margin h).1 hg d hu hv hw ha hb' hφ hc'
  exact ⟨fun m => aligned (spacing r) j b (W m),
    fun m => residual (medium h) r j b (W m) (g m),mod_align r j b hW,
    residual_bound _ r j b d hW hG,
    fun m => weak_shift _ r j b (weak_cut (medium h) (hw m) (ha m) (hb' m) hφ hi),
    fun m => local_shift hj hb (local_forcing (medium h) (scale k m) hφ hh
      (u m) (v m) (a m) (b' m))⟩

set_option maxHeartbeats 4500000 in
theorem strips (o : Optics F A lee B) (s : Aperture h q rev c l)
    (J : ℕ) : StripInputs h F A q J rev := by
  intro i hi j hj _ _ _ a ha b hb he N k y hy hN hanti hzero
  have d : Mesh N k := mesh_of_window
    (fun m => ⟨(hy m).1,(hy m).2.1.1⟩) hN hanti hzero
  have H := all_copies o d s (y:=y) (fun m => (hy m).2.2)
  let v := placed r i y
  let g := placed r a y
  let u := fieldSeq h F k v
  let V := fieldSeq h F k g
  have S : Source h A (scale k) rev l i v := H i hi
  have T : Source h A (scale k) rev l a g := H a ha
  have hm : Moderate (scale k) u := o.field_bound d h S.bound
  have hm' : Moderate (scale k) V := o.field_bound d h T.bound
  obtain ⟨U,f,hU,hf,hweak,hloc⟩ :=
    shift_solution hj hb d o.interior o.green hm S.bound (o.field_weak d h v)
  have hWF (x : ℂ × ℂ) (hz : tube h x.1) (hx : x ∈ WF A (scale k) U) :
      (shift r j b x.1,tangent r j b x.2) ∈ WF A (scale k) u := by
    have hd := compact_axis h (tube_plateau h hz)
    have hd' := compact_axis h (shift_plateau h hj hb hz)
    apply wf_align r j b d.pos d.anti d.zero o.loc hm hd hd'
    exact wf_near d o.loc hU (mod_align r j b hm)
      (strip_open east north (-(1/8)) (1/8) (height h)) (by linarith) hz
      (fun m => (hloc m).mono fun _ hx' hzone => (hx' hzone).1) hx
  refine ⟨east,north,-(1/8),1/8,height h,c,orient rev,entrance r rev,f,g,U,
    narrow h s.chan,orient_abs rev,entrance_in r rev,
    fun _ hz => (compact_axis h (tube_plateau h hz)).trans (by norm_num),
    hf,T.bound,fun _ hz => after_entry h hb rev hz,?_,hU,hm',hweak,o.field_weak d h g,
    ?_,?_,?_,?_⟩
  · intro m
    exact (hloc m).mono fun _ hx hz => (hx (s.inside b _ hz).2).1
  · intro m
    exact (hloc m).mono fun _ hx hz => ⟨(hx hz).2,rfl⟩
  · intro x hz _ hsection
    refine ⟨fun hx => ?_,?_⟩
    · exact S.clear o d s (x:=(shift r j b x.1,tangent r j b x.2))
        (shift_plateau h hj hb hz) (fun _ hn => section_before h hi ha he rev hsection hn)
        (hWF x hz hx)
    · apply T.clear o d s (tube_plateau h hz)
      intro z hn
      rw [hsection]
      exact after_entry h ha rev hn
  · intro x hx _ hz
    have hp := shift_plateau h hj hb hz
    obtain ⟨hc,hl⟩ := S.response_rays o d s _ (hWF x hz hx) (compact_axis h hp) hp
    simp only [Model.Char,tangent_norm,shift_medium h hj hb hz,east_eq,tangent_re] at hc hl ⊢
    exact ⟨hc,s.lower.trans hl⟩
  · intro x hx hd hz
    obtain ⟨hc,hl⟩ := T.response_rays o d s x hx hd (tube_plateau h hz)
    exact ⟨hc,s.lower.trans hl⟩

theorem near_uniform (o : Optics F A lee B) (s : Aperture h q rev c l)
    (J : ℕ) (a : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ y, allSources h F A q rev N k y →
      NearSource r (panels h N) (R (medium h) (F k)) rev y (N^(-a)) :=
  near_from_strips h F A q lee o.principle o.loc o.interior o.green o.plancherel
    (strips o s J) a

theorem earlier_uniform (o : Optics F A lee B) (s : Aperture h q rev c l)
    (J : ℕ) (a : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ y, allSources h F A q rev N k y →
      ∀ i < 2^r, ∀ j < 2^r, ¬follows rev i j →
        ‖panels h N j (R (medium h) (F k) (liftPatch (spacing r) i y))‖ ≤ N^(-a) := by
  have hall : ∀ᶠ N : ℝ in atTop, ∀ i j : Fin (2^r), ¬follows rev i j →
      ∀ k ∈ Icc (N^2) (N^J), ∀ y, allSources h F A q rev N k y →
        ‖panels h N j (R (medium h) (F k) (liftPatch (spacing r) i y))‖ ≤ N^(-a) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hr : follows rev i j
    · exact Eventually.of_forall (fun _ hn => (hn hr).elim)
    let W := fun (N k : ℝ) (v : Waves area) => ∃ y, allSources h F A q rev N k y ∧
      v = panels h N j (R (medium h) (F k) (liftPatch (spacing r) i y))
    have hh : ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ v, W N k v → ‖v‖ ≤ N^(-a) := by
      refine uniform_of_sequences W J ?_ a
      intro N k v hv hN ha hz
      have d := mesh_of_window (N:=N) (k:=k)
        (fun m => ⟨(hv m).1,(hv m).2.1.1⟩) hN ha hz
      have H (m : ℕ) := (hv m).2.2
      unfold W at H
      choose y hy he using H
      rw [funext he]
      exact (all_copies o d s hy i i.isLt).earlier o d s hr
    exact hh.mono fun N hn _ k hk y hy => hn k hk _ ⟨y,hy,rfl⟩
  exact hall.mono fun _ hN k hk y hy i hi j hj hn =>
    hN ⟨i,hi⟩ ⟨j,hj⟩ hn k hk y hy

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
