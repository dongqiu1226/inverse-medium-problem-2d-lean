import ExtendedField

/- Lemmas 2.1, 5.8 and 5.9. Conservation follows by an open and closed
argument before identifying the extension with Hamilton's equations.
The phase path is a function on the entire real line. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

theorem derivative_defect {m : Plane → ℝ} {C : ℝ} (hm : Coefficient m C)
    {X P : ℝ → Plane} {t : ℝ}
    (hx : HasDerivAt X (speed m (C+1) (X t) (P t)) t)
    (hp : HasDerivAt P (force m (X t)) t) (h : ‖P t‖ ≤ C+1) :
    HasDerivAt (fun s => ‖P s‖^2 - m (X s)) 0 t := by
  have hn : HasDerivAt (fun s => ‖P s‖^2)
      (2*inner ℝ (P t) (force m (X t))) t := by
    have d := hp.inner ℝ hp
    rw [real_inner_comm (force m (X t)) (P t),← two_mul] at d
    simpa only [real_inner_self_eq_norm_sq,real_inner_comm (force m (X t)) (P t)] using d
  have hC := hm.cp
  rw [speed,clip_small (by positivity) h] at hx
  have hv := hn.sub ((hm.diff (X t)).hasFDerivAt.comp_hasDerivAt t hx)
  rw [map_smul,smul_eq_mul,force_inner] at hv
  convert hv using 1 <;> first | rfl | ring

theorem zero_propagates {f : ℝ → ℝ} (hc : Continuous f) (h₀ : f 0 = 0)
    (hd : ∀ s, f s < 1 → HasDerivAt f 0 s) (t : ℝ) : f t = 0 := by
  let Z := {s : ℝ | f s = 0}
  have hclosed : IsClosed Z := isClosed_eq hc continuous_const
  have hopen : IsOpen Z := by
    refine Metric.isOpen_iff.mpr ?_
    intro s hs
    have hi : f s = 0 := hs
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp
      (isOpen_lt hc (continuous_const (y := (1:ℝ)))) s (by change f s < 1; linarith)
    have hder (u : ℝ) (hu : u ∈ ball s r) := hd u (hb hu)
    have hdiff (u : ℝ) (hu : u ∈ ball s r) : DifferentiableAt ℝ f u :=
      (hder u hu).differentiableAt
    have hnorm (u : ℝ) (hu : u ∈ ball s r) : ‖deriv f u‖ ≤ 0 := by
      rw [(hder u hu).deriv,norm_zero]
    refine ⟨r,hr,?_⟩
    intro u hu
    have he := (convex_ball s r).norm_image_sub_le_of_norm_deriv_le
      hdiff hnorm (mem_ball_self hr) hu
    change f u = 0
    simpa [hi] using he
  have hcl : IsClopen Z := ⟨hclosed,hopen⟩
  have he : Z = univ := hcl.eq_univ ⟨0,h₀⟩
  exact (show t ∈ Z by rw [he]; exact mem_univ t)

theorem recover_energy {m : Plane → ℝ} {C : ℝ} (hm : Coefficient m C)
    {X P : ℝ → Plane}
    (hx : ∀ t, HasDerivAt X (speed m (C+1) (X t) (P t)) t)
    (hp : ∀ t, HasDerivAt P (force m (X t)) t) (h₀ : ‖P 0‖^2 = m (X 0)) :
    (∀ t, ‖P t‖^2 = m (X t)) ∧ solves m X P := by
  have hc := hm.cp
  have hx' : Continuous X := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have hp' : Continuous P := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have hclip (t : ℝ) (h : ‖P t‖^2 - m (X t) < 1) : ‖P t‖ ≤ C+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [hm.upper (X t)]
  have hf : Continuous (fun t => ‖P t‖^2 - m (X t)) :=
    (hp'.norm.pow 2).sub (hm.diff.continuous.comp hx')
  have hd (t : ℝ) : ‖P t‖^2 = m (X t) := by
    apply sub_eq_zero.mp
    exact zero_propagates hf (sub_eq_zero.mpr h₀)
      (fun s hs => derivative_defect hm (hx s) (hp s) (hclip s hs)) t
  refine ⟨hd,?_⟩
  intro t
  have hv := hx t
  rw [speed,clip_small (by positivity) (hclip t (by rw [hd,sub_self]; norm_num))] at hv
  refine ⟨hv,_,hp t,?_⟩
  intro w
  have hn := (hm.pos (X t)).ne'
  rw [force_inner,hd]
  field_simp

theorem hamilton_exists {m : Plane → ℝ} {C : ℝ} (hm : Coefficient m C)
    (x p : Plane) (he : ‖p‖^2 = m x) :
    ∃ X P : ℝ → Plane, X 0 = x ∧ P 0 = p ∧ solves m X P ∧ ∀ t, energy m X P t = 1 := by
  obtain ⟨Z,h₀,h⟩ := Helmholtz.Flow.global_solution hm.field_cont
    (rate_lower hm.cp.le) hm.field_lip (x,p)
  let X := fun t => (Z t).1
  let P := fun t => (Z t).2
  have hx : X 0 = x := congrArg Prod.fst h₀
  have hp : P 0 = p := congrArg Prod.snd h₀
  have hx' (t : ℝ) : HasDerivAt X (speed m (C+1) (X t) (P t)) t := (h t).fst
  have hp' (t : ℝ) : HasDerivAt P (force m (X t)) t := (h t).snd
  obtain ⟨hv,hs⟩ := recover_energy hm hx' hp' (by rw [hx,hp]; exact he)
  refine ⟨X,P,hx,hp,hs,?_⟩
  intro t
  rw [energy,hv,div_self (hm.pos _).ne']

theorem unit_flow_equation {m : Plane → ℝ} {C : ℝ} (hm : Coefficient m C)
    {X P : ℝ → Plane} (h : solves m X P) (he : energy m X P 0 = 1) (t : ℝ) :
    HasDerivAt (fun u => (X u,P u)) (field m (C+1) (X t,P t)) t := by
  have hc := hm.cp
  have hs := momentum_square hm.diff hm.pos h he t
  have hP : ‖P t‖ ≤ C+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [hm.upper (X t)]
  obtain ⟨hx,v,hv,hv'⟩ := h t
  have hvf : v = force m (X t) := by
    have hh (w : Plane) : inner ℝ w (v-force m (X t)) = 0 := by
      have hn := (hm.pos (X t)).ne'
      rw [inner_sub_right,hv',force_inner,hs]
      field_simp
      <;> ring
    have hvv := hh (v-force m (X t))
    rw [real_inner_self_eq_norm_sq] at hvv
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  rw [hvf] at hv
  simpa [field,speed,clip_small (by positivity : 0 < C+1) hP] using hx.prodMk hv

theorem hamilton_unique {m : Plane → ℝ} {C : ℝ} (hm : Coefficient m C)
    {X P Y Q : ℝ → Plane} (h : solves m X P) (k : solves m Y Q)
    (he : energy m X P 0 = 1) (hk : energy m Y Q 0 = 1)
    (hx : X 0 = Y 0) (hp : P 0 = Q 0) : X = Y ∧ P = Q := by
  have ha := Helmholtz.Flow.path_unique hm.field_cont
    (unit_flow_equation hm h he) (unit_flow_equation hm k hk)
    (rate_lower hm.cp.le) hm.field_lip (Prod.ext hx hp)
  exact ⟨funext fun t => congrArg Prod.fst (congrFun ha t),
    funext fun t => congrArg Prod.snd (congrFun ha t)⟩

#print axioms derivative_defect
#print axioms zero_propagates
#print axioms recover_energy
#print axioms hamilton_exists
#print axioms unit_flow_equation
#print axioms hamilton_unique
end Helmholtz.Concentration.Virial
end
