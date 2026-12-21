import HourFLaplacian

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! The two target wavefront checks are different. At one end
we use ordinary restriction. At the other we transport the reflected
frequency by the dual rigid motion, then use the unshifted ray bound. -/

variable {E X Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {t N k : ℕ → ℝ} {S : SphereChart E} {A : Op ℂ LocalOp}
    {u v : ℕ → Waves area} {r p j a b : ℕ} {h : LensData r p}
    {rev : Bool} {δ l : ℝ}

theorem mod_apply {w : ℕ → X} (ht : ∀ n, 0 < t n) (L : X →L[ℂ] Y) (hw : Moderate t w) :
    Moderate t (fun n => L (w n)) :=
  mod_product ht (mod_const _ L) hw (fun n => L.le_opNorm _)

theorem mod_comp {R : ℕ → Y →L[ℂ] Z} {L : ℕ → X →L[ℂ] Y}
    (ht : ∀ n, 0 < t n) (hR : Moderate t R) (hL : Moderate t L) :
    Moderate t (fun n => (R n).comp (L n)) :=
  mod_product ht hR hL (fun n => (R n).opNorm_comp_le _)

def target (h : LensData r p) (b : ℕ) (rev : Bool) (δ : ℝ) : Set (ℂ × ℂ) :=
  {x | x.1 ∈ port h b ∧ (medium h).Char x ∧ 1-4*δ ≤ orient rev * inner ℝ east x.2}

theorem target_compact (h : LensData r p) (hb : b < 2^r) (rev : Bool) (δ : ℝ) :
    IsCompact (target h b rev δ) := by
  have hc : IsClosed {x : ℂ × ℂ | (medium h).Char x} :=
    isClosed_eq (continuous_snd.norm.pow 2)
      (continuous_const.add ((medium h).sr.continuous.comp continuous_fst))
  have hd : Continuous (fun x : ℂ × ℂ => orient rev * inner ℝ east x.2) := by fun_prop
  have hh : IsClosed (target h b rev δ) :=
    ((port_closed h b).preimage continuous_fst).inter (hc.inter
      (isClosed_le (show Continuous (fun _ : ℂ × ℂ => 1-4*δ) from continuous_const) hd))
  refine ((port_compact h hb).prod (isCompact_closedBall (0:ℂ) 1)).of_isClosed_subset hh ?_
  intro x hx
  refine ⟨hx.1,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact characteristic_size hx.2.1

theorem target_backwards (lee : LeeFlow (Phase ℂ)) (m : Margin h δ)
    (hab : Hop rev a b) (ha : a < 2^r) (hb : b < 2^r) :
    Backwards (medium h) lee (frequency r) (corridor h (min a b)) (target h b rev δ) π := by
  intro x hx
  obtain ⟨s,hs,hT,_,hG⟩ := backward_transit lee m hab ha hb hx.1 hx.2.1 hx.2.2
  exact ⟨hx.2.1,s,hs,hT,hG⟩

theorem port_right (h : LensData r p) (hab : Hop rev a b) (ha : a < 2^r) (hb : b < 2^r) :
    port h b ⊆ corridor h (min a b) := by
  have hh := hab.opposite.labels
  rw [min_comm] at hh
  exact corridor_port h (hab.valid ha hb) hh

theorem corridor_small (h : LensData r p) (hj : j+1 < 2^r) :
    corridor h j ⊆ Metric.ball (0:ℂ) 4 :=
  (corridor_domain h j).trans ((domain_disk h hj).trans
    (Metric.closedBall_subset_ball (by norm_num)))

abbrev pairChart (S : SphereChart E) (h : LensData r p) (j : ℕ) :=
  Atlas S (medium h) (disk_margin h).1 (frequency r) (domain h j) (globe r)

theorem target_left (d : Mesh N k) (hL : Localization A) (hl : 1-4*δ ≤ l)
    (hab : Hop rev a b) (ha : a < 2^r) (hb : b < 2^r)
    (L : pairChart S h (min a b))
    (hu : Quasimode (medium h) (corridor h (min a b)) (scale k) u)
    (hr : Rays h A (scale k) rev l u)
    (hv : Moderate (scale k) v)
    (he : ∀ m, ∀ᵐ x ∂area, coordinates x ∈ corridor h (min a b) → v m x = u m x) :
    let w := fun m => L.read (L.lift (v m))
    LocalSolution (medium h) (port h b) (scale k) w ∧
    (∀ x ∈ WF A (scale k) w, x.1 ∈ port h b → x ∈ target h b rev δ) ∧
    ∀ m, ∀ᵐ x ∂area, coordinates x ∈ port h b → w m x = u m x := by
  let G := corridor h (min a b)
  have hs := port_right h hab ha hb
  have ht (m : ℕ) : ∀ᵐ x ∂area, coordinates x ∈ G → L.read (L.lift (v m)) x = u m x := by
    filter_upwards [L.restriction (v m),he m] with x hx he'
    intro hz
    exact (hx (corridor_domain h _ hz)).trans (he' hz)
  refine ⟨⟨u,id,G,G,isometry_id,corridor_open h _,corridor_small h (hab.valid ha hb),hu,
    corridor_open h _,hs,fun _ hz => hz,?_⟩,?_,fun m => (ht m).mono fun _ hx hz => hx (hs hz)⟩
  · intro m
    simp only [id_eq,extend_at]
    exact ht m
  intro x hx hz
  have hp := tube_plateau h (port_tube h hb hz)
  have hh := compact_axis h hp
  have hm := mod_apply d.pos L.read (mod_apply d.pos L.lift hv)
  have hw := wf_near d hL hm hu.1 (corridor_open h _) (by linarith) (hs hz) ht hx
  obtain ⟨hc,hξ⟩ := hr x hw hh hp
  exact ⟨hz,hc,hl.trans hξ⟩

theorem target_right (d : Mesh N k) (hL : Localization A) (hl : 1-4*δ ≤ l)
    (hab : Hop rev a b) (ha : a < 2^r) (hb : b < 2^r)
    (L : pairChart S h (min a b))
    (hu : Quasimode (medium h) (corridor h (min a b)) (scale k) u)
    (hr : Rays h A (scale k) rev l u)
    (hv : Moderate (scale k) v)
    (he : ∀ m, ∀ᵐ x ∂area, coordinates x ∈ corridor h (min a b) → v m x = u m x) :
    let w := fun m => L.read (S.P (L.lift (v m)))
    LocalSolution (medium h) (port h b) (scale k) w ∧
    (∀ x ∈ WF A (scale k) w, x.1 ∈ port h b → x ∈ target h b rev δ) ∧
    ∀ m, ∀ᵐ x ∂area, coordinates x ∈ port h b →
      w m x = aligned (spacing r) a b (u m) x := by
  let G := corridor h (min a b)
  let τ := shift r a b
  let U := G ∩ τ ⁻¹' G
  have hτ : Isometry τ := Isometry.of_dist_eq (shift_dist r a b)
  have ho : IsOpen U := (corridor_open h _).inter
    ((corridor_open h _).preimage hτ.continuous)
  have hg := corridor_small h (hab.valid ha hb)
  have hs : port h b ⊆ U := by
    intro z hz
    exact ⟨port_right h hab ha hb hz,
      corridor_port h (hab.valid ha hb) hab.labels (port_shift h hz a)⟩
  have ht (m : ℕ) : ∀ᵐ x ∂area, coordinates x ∈ U →
      L.read (S.P (L.lift (v m))) x = extendDisk (u m) (τ (coordinates x)) := by
    let P := fun z => z ∈ G → extendDisk (v m) z = extendDisk (u m) z
    have hp : ∀ᵐ x ∂area, P (coordinates x) := by
      simp only [P,extend_at]
      exact he m
    filter_upwards [L.antipodal τ hτ (v m),move_ae r a b P hp] with x hx he'
    intro hz
    exact (hx (corridor_domain h _ hz.1) (corridor_domain h _ hz.2)
      (hab.opposite.antipode r _)).trans
        (he' (Metric.ball_subset_closedBall (hg hz.2)) hz.2)
  have hv' (m : ℕ) : ∀ᵐ x ∂area, coordinates x ∈ U →
      L.read (S.P (L.lift (v m))) x = aligned (spacing r) a b (u m) x := by
    filter_upwards [ht m,lift_rep (spacing r) b (local_ae (spacing r) a (u m))] with x hx hy
    intro hz
    exact (hx hz).trans hy.symm
  refine ⟨⟨u,τ,G,U,hτ,corridor_open h _,hg,hu,ho,hs,fun _ hz => hz.2,ht⟩,?_,
    fun m => (hv' m).mono fun _ hx hz => hx (hs hz)⟩
  intro x hx hz
  have hp := port_tube h hb hz
  have hh := compact_axis h (tube_plateau h hp)
  have hm := mod_apply d.pos L.read (mod_apply d.pos S.P (mod_apply d.pos L.lift hv))
  have hw := wf_near d hL hm (mod_align r a b hu.1) ho (by linarith) (hs hz) hv' hx
  obtain ⟨hc,hξ⟩ := rays_aligned d hL ha hb hu.1 hr x hw hh hp
  exact ⟨hz,hc,hl.trans hξ⟩

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
