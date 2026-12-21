import Helmholtz.P1S5BoundsAt
import Helmholtz.P1S5OffDiagonal

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
The normalized map is smooth near unit direction and zero increment.
Its two-jet bounds depend only on the coordinate radius.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Helmholtz.Data Set Metric
open scoped ContDiff
set_option maxHeartbeats 1100000

theorem compact_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {S : Set E}
    (hs : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, Bounded C f x := by
  have h (i : ℕ) (hi : i ≤ 2) := hs.exists_bound_of_continuousOn
    (f:=iteratedFDeriv ℝ i f) (fun x hx =>
      ((hf x hx).continuousAt_iteratedFDeriv (by exact_mod_cast hi)).continuousWithinAt)
  obtain ⟨u,hu⟩ := h 0 (by decide)
  obtain ⟨v,hv⟩ := h 1 (by decide)
  obtain ⟨w,hw⟩ := h 2 (by decide)
  refine ⟨|u|+|v|+|w|,by positivity,fun x hx => ⟨hf x hx,?_⟩⟩
  intro i hi
  interval_cases i
  · exact (hu x hx).trans (by linarith [le_abs_self u,abs_nonneg v,abs_nonneg w])
  · exact (hv x hx).trans (by linarith [le_abs_self v,abs_nonneg u,abs_nonneg w])
  · exact (hw x hx).trans (by linarith [le_abs_self w,abs_nonneg u,abs_nonneg v])

abbrev Polar := Plane × ℝ × Plane
abbrev Chart := Polar × (Plane × Plane)

def domain (R : ℝ) : Set Polar := closedBall 0 R ×ˢ (Icc 0 R ×ˢ sphere 0 1)

def delta (u : Chart) : Plane := u.1.2.2+u.2.2-u.2.1

def Q (u : Chart) : ℝ := ‖delta u‖

def T (u : Chart) : Polar :=
  (u.1.1+u.1.2.1 • u.2.1,u.1.2.1*Q u,(Q u)⁻¹ • delta u)

theorem domain_compact (R : ℝ) : IsCompact (domain R) :=
  (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_sphere _ _))

theorem domain_unit {R : ℝ} {a : Polar} (ha : a ∈ domain R) : ‖a.2.2‖ = 1 := by
  simpa [mem_sphere] using (show a.2.2 ∈ sphere (0 : Plane) 1 from ha.2.2)

theorem Q_self {R : ℝ} {a : Polar} (ha : a ∈ domain R) : Q (a,0) = 1 := by
  simp [Q,delta,domain_unit ha]

theorem T_self {R : ℝ} {a : Polar} (ha : a ∈ domain R) : T (a,0) = a := by
  simp [T,Q_self ha,delta]

theorem delta_diff (u : Chart) : ContDiffAt ℝ 2 delta u := by
  unfold delta
  fun_prop

theorem Q_diff {u : Chart} (hu : Q u ≠ 0) : ContDiffAt ℝ 2 Q u :=
  (delta_diff u).norm ℝ (norm_ne_zero_iff.mp hu)

theorem T_diff {u : Chart} (hu : Q u ≠ 0) : ContDiffAt ℝ 2 T u := by
  have hq := Q_diff hu
  have hd := delta_diff u
  unfold T
  fun_prop (disch := assumption)

theorem normalized_bound (B R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : Polar) (F : Polar → ℝ), a ∈ domain R → Bounded B F a →
    Bounded M (fun u => Q u * F (T u)) (a,0) := by
  let K := domain R ×ˢ ({0} : Set (Plane × Plane))
  have hk : IsCompact K := (domain_compact R).prod isCompact_singleton
  have hn (u : Chart) (hu : u ∈ K) : Q u ≠ 0 := by
    rcases u with ⟨a,e⟩
    have he : e = 0 := hu.2
    have ha : a ∈ domain R := hu.1
    rw [he,Q_self ha]
    norm_num
  obtain ⟨L,hL,hl⟩ := compact_bound hk (fun u hu => Q_diff (hn u hu))
  obtain ⟨N,hN,hk'⟩ := compact_bound hk (fun u hu => T_diff (hn u hu))
  refine ⟨4*L*(2*|B| *(N+1)^2),by positivity,?_⟩
  intro a F ha hf
  have hu : (a,(0 : Plane × Plane)) ∈ K := ⟨ha,rfl⟩
  have hm : Bounded |B| F (T (a,0)) := by rw [T_self ha,abs_of_nonneg hf.pos]; exact hf
  exact (hl _ hu).mul (hm.comp (hk' _ hu))

#print axioms compact_bound
#print axioms domain_compact
#print axioms domain_unit
#print axioms Q_self
#print axioms T_self
#print axioms delta_diff
#print axioms Q_diff
#print axioms T_diff
#print axioms normalized_bound
end Helmholtz.P1S5Polar
end
