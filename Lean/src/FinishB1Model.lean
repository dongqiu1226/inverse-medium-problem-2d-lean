import FinishB1Open

/-! Coefficient space for the joint implicit function argument. Store
a genuine fourth jet on a closed ball, reconstructing the whole plane
by a continuous radial retraction. The true media and all compactly
supported variations are included. The subspace is closed by passage
to the limit in the derivative identities. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.P1S5Prior
open scoped Topology ContDiff
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 512

abbrev Store := ↥(closedBall (0:Plane) 2)
abbrev All := C(Store,Jet)

def clamp (x : Plane) : Store :=
  ⟨(2 / max 2 ‖x‖) • x,by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity)]
    have h := le_max_right (2:ℝ) ‖x‖
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h (by norm_num)⟩

theorem clamp_cont : Continuous clamp := by
  unfold clamp
  exact Continuous.subtype_mk ((continuous_const.div (continuous_const.max continuous_norm)
    (fun _ => by positivity)).smul continuous_id) _

theorem clamp_inside {x : Plane} (hx : ‖x‖ ≤ 2) : (clamp x).val = x := by
  simp [clamp,max_eq_left hx]

theorem clamp_outside {x : Plane} (hx : 2 < ‖x‖) : ‖(clamp x).val‖ = 2 := by
  change ‖(2 / max 2 ‖x‖) • x‖ = 2
  rw [norm_smul,Real.norm_of_nonneg (by positivity),max_eq_right hx.le,
    div_mul_cancel₀ _ (by linarith)]

def extended (a : All) : Section := ⟨fun x => a (clamp x),a.continuous.comp clamp_cont⟩

def space : Submodule ℝ All where
  carrier := {a | ∃ f : Plane → ℝ, ContDiff ℝ 4 f ∧ jet f = (extended a : Plane → Jet)}
  zero_mem' := by
    refine ⟨fun _ => 0,contDiff_const,?_⟩
    funext x i
    change iteratedFDeriv ℝ i.val (fun _ : Plane => (0:ℝ)) x = 0
    apply norm_eq_zero.mp
    by_cases h : i.val = 0
    · have hi : i = 0 := Fin.ext h
      subst i
      change ‖iteratedFDeriv ℝ 0 (fun _ : Plane => (0:ℝ)) x‖ = 0
      rw [norm_iteratedFDeriv_zero,norm_zero]
    rw [iteratedFDeriv_const_of_ne h,Pi.zero_apply,norm_zero]
  add_mem' := by
    rintro a b ⟨f,hf,h⟩ ⟨g,hg,k⟩
    refine ⟨f+g,hf.add hg,?_⟩
    funext x i
    have hf' : ContDiff ℝ i.val f := hf.of_le (by exact_mod_cast (show i.val ≤ 4 by omega))
    have hg' : ContDiff ℝ i.val g := hg.of_le (by exact_mod_cast (show i.val ≤ 4 by omega))
    change iteratedFDeriv ℝ i.val (f+g) x = extended a x i + extended b x i
    rw [iteratedFDeriv_add hf' hg',Pi.add_apply,← h,← k] <;> rfl
  smul_mem' := by
    rintro c a ⟨f,hf,h⟩
    refine ⟨fun y => c • f y,(contDiff_const (c:=c)).smul hf,?_⟩
    funext x i
    have hf' : ContDiff ℝ i.val f := hf.of_le (by exact_mod_cast (show i.val ≤ 4 by omega))
    change iteratedFDeriv ℝ i.val (fun y => c • f y) x = c • (extended a x i)
    rw [iteratedFDeriv_const_smul_apply' hf'.contDiffAt,← h] <;> rfl

abbrev Model := ↥space

theorem space_closed : IsClosed (space : Set All) := by
  apply isClosed_of_closure_subset
  intro a ha
  obtain ⟨A,hA,ht⟩ := mem_closure_iff_seq_limit.mp ha
  change ∀ i, ∃ f : Plane → ℝ, ContDiff ℝ 4 f ∧ jet f = (extended (A i) : Plane → Jet) at hA
  choose f hf he using hA
  have hu : Approach f (extended a) := by
    intro K _
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds (α:=All) (u:=A) (a:=a)).mp ht ε hε] with i hi
    intro x _
    rw [he i,dist_comm,dist_eq_norm]
    exact ((A i-a).norm_coe_le_norm (clamp x)).trans_lt
      ((dist_eq_norm (A i) a).symm.trans_lt hi)
  have hd (i : ℕ) : ContDiff ℝ (4:ℕ) (f i) := by simpa using hf i
  refine ⟨value (extended a),by simpa using hu.smooth hd,?_⟩
  funext x i
  exact congrFun (hu.identify hd i.val (by omega)) x

instance : CompleteSpace Model := completeSpace_coe_iff_isComplete.mpr space_closed.isComplete

def readout (u : Model) := value (extended u.val)

theorem readout_spec (u : Model) :
    ContDiff ℝ 4 (readout u) ∧ jet (readout u) = (extended u.val : Plane → Jet) := by
  obtain ⟨f,hf,he⟩ := u.property
  have hh : readout u = f := by
    funext x
    unfold readout value part
    rw [← he] <;> rfl
  rw [hh]
  exact ⟨hf,he⟩

variable {f : Plane → ℝ} {S : Set Medium} {n : Medium}

def store (f : Plane → ℝ) (hf : ContDiff ℝ 4 f) : All :=
  ⟨fun x => jet f x.1,(jet_continuous hf).comp continuous_subtype_val⟩

def code (n : Medium) (hn : ContDiff ℝ 4 n.n) : Model :=
  ⟨store n.n hn,by
    refine ⟨n.n,hn,?_⟩
    funext x
    change jet n.n x = jet n.n (clamp x).1
    rcases le_or_gt ‖x‖ 2 with hx|hx
    · rw [clamp_inside hx]
    have hh (y : Plane) (hy : 1 < ‖y‖) : jet n.n y = jet (fun _ => 1) y := by
      have h : n.n =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hy)] with t ht
        exact n.exterior _ (le_of_lt ht)
      funext i
      exact (h.iteratedFDeriv ℝ i.val).eq_of_nhds
    rw [hh x (by linarith),hh (clamp x).1 (by rw [clamp_outside hx]; norm_num)]
    funext i
    by_cases hi : i.val = 0
    · have : i = 0 := Fin.ext hi
      subst i
      rfl
    simp only [jet,iteratedFDeriv_const_of_ne hi,Pi.zero_apply]⟩

theorem read_code (n : Medium) (hn : ContDiff ℝ 4 n.n) : readout (code n hn) = n.n := by
  funext x
  change continuousMultilinearCurryFin0 ℝ Plane ℝ
    (jet n.n (clamp x).1 0) = n.n x
  change n.n (clamp x).1 = n.n x
  rcases le_or_gt ‖x‖ 2 with hx|hx
  · rw [clamp_inside hx]
  rw [n.exterior _ (by rw [clamp_outside hx]; norm_num),n.exterior x (by linarith)]

def familyCode (hs : SimpleFamily S) (k : Param S) := code (media hs k) (media_spec hs k).2.2.1

theorem code_cont (hs : SimpleFamily S) : Continuous (familyCode hs) := by
  apply continuous_iff_seqContinuous.mpr
  intro A a ht
  refine (Metric.tendsto_nhds (α:=Model) (u:=familyCode hs ∘ A) (a:=familyCode hs a)).mpr ?_
  intro ε hε
  filter_upwards [global_jet_limit hs ht (ε/2) (by positivity)] with i hi
  refine (dist_eq_norm (familyCode hs (A i)) (familyCode hs a)).trans_lt ?_
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change ‖(familyCode hs (A i)).val - (familyCode hs a).val‖ ≤ ε/2
  exact (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun x => (hi x.1).le

#print axioms space_closed
#print axioms code_cont
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
