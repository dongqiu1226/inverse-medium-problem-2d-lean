import WFC1NextClock

/-! §6.2. The off-graph estimate needs the entire path in the
coordinate domain, including the limiting times of sampled propagators.
Use the positive clock to cut the trajectory at the requested time.
The Hamiltonian in these coordinates is |ξ|/(λ√n). -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits

variable {M : Model ℂ} {«λ₀» T ρ : ℝ} {x : PhasePt} {V : Set PhasePt}
    {X : ℝ → PhasePt} {t : ℝ → ℝ}

/-- Base and fibre components of the *negative* Hamilton vector
field in a conformal chart, with radial frequency frozen along the ray. -/
def backBase (M : Model ℂ) («λ₀» : ℝ) (x : PhasePt) : ℂ :=
  (-1 / («λ₀» * radialNorm M x * (1+M.r x.1))) • x.2

def backFiber (M : Model ℂ) («λ₀» : ℝ) (x : PhasePt) : ℂ :=
  (-radialNorm M x / (2*«λ₀»*(1+M.r x.1))) • riesz ℂ (fderiv ℝ M.r x.1)

/-- Reparametrization retains the exact time interval of the wave group. -/
def Trace (M : Model ℂ) («λ₀» T : ℝ) (x : PhasePt) (V : Set PhasePt) :=
  ∃ (b : ℝ) (X : ℝ → PhasePt) (t : ℝ → ℝ), 0 < b ∧ X 0 = x ∧
    t 0 = 0 ∧ t b = T ∧ StrictMonoOn t (Icc 0 b) ∧
    t '' Icc 0 b = Icc 0 T ∧ IsCompact (X '' Icc 0 b) ∧ X '' Icc 0 b ⊆ V ∧
    ∀ r ∈ Icc 0 b, radialNorm M (X r) = radialNorm M x ∧ 0 < radialNorm M (X r) ∧
      ∃ a : ℝ, 0 < a ∧ HasDerivAt t a r ∧
        HasDerivAt (fun z => (X z).1) (a • backBase M «λ₀» (X r)) r ∧
        HasDerivAt (fun z => (X z).2) (a • backFiber M «λ₀» (X r)) r

theorem leg_velocity (bg : M.Background) (hl : 0 < «λ₀») (hp : 0 < ρ) {r : ℝ}
    (h : Leg M «λ₀» ρ X t r) :
    ∃ a : ℝ, 0 < a ∧ HasDerivAt t a r ∧
      HasDerivAt (fun z => (X z).1) (a • backBase M «λ₀» (X r)) r ∧
      HasDerivAt (fun z => (X z).2) (a • backFiber M «λ₀» (X r)) r := by
  have hn := index_pos bg (X r).1
  refine ⟨_,by exact mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hl) hn,h.2.1,?_,?_⟩
  · rw [backBase,leg_norm bg hp h,smul_smul,
      show 2*«λ₀»*(1+M.r (X r).1)*(-1/(«λ₀»*ρ*(1+M.r (X r).1))) = -2/ρ by
        field_simp <;> ring]
    exact h.2.2.1
  rw [backFiber,leg_norm bg hp h,smul_smul,
    show 2*«λ₀»*(1+M.r (X r).1)*(-ρ/(2*«λ₀»*(1+M.r (X r).1))) = -ρ by
      field_simp <;> ring]
  exact h.2.2.2

theorem trace_of_path (bg : M.Background) (hl : 0 < «λ₀») (ht : 0 < T)
    (p : BackPath M «λ₀» T x V) : Trace M «λ₀» T x V := by
  obtain ⟨ρ,b,X,t,hp,hb,hx,hz,hT,H⟩ := p
  have hc : ContinuousOn t (Icc 0 b) :=
    fun r hr => (H r hr).2.1.continuousAt.continuousWithinAt
  have hm : StrictMonoOn t (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    intro r hr
    rw [(H r (interior_subset hr)).2.1.deriv]
    exact mul_pos (mul_pos (by norm_num) hl) (index_pos bg _)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hb.le hc
    (show T ∈ Icc (t 0) (t b) from ⟨hz.trans_le ht.le,hT⟩)
  have hp' : 0 < s := hs.1.lt_of_ne (fun eq => ht.ne' (he.symm.trans
    ((congrArg t eq.symm).trans hz)))
  have hsb : Icc (0:ℝ) s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have hu (r : ℝ) (hr : r ∈ Icc 0 s) : t r ≤ T :=
    (hm.monotoneOn (hsb hr) hs hr.2).trans_eq he
  have hh (r : ℝ) (hr : r ∈ Icc 0 s) : Leg M «λ₀» ρ X t r := by
    obtain ⟨a,b,c,d,_⟩ := H r (hsb hr)
    exact ⟨a,b,c,d⟩
  have hi : radialNorm M x = ρ := by
    rw [← hx]
    exact leg_norm bg hp (hh _ (left_mem_Icc.mpr hp'.le))
  refine ⟨s,X,t,hp',hx,hz,he,fun _ hr _ hy h => hm (hsb hr) (hsb hy) h,?_,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨r,hr,rfl⟩
      exact ⟨hz.symm.trans_le (hm.monotoneOn (left_mem_Icc.mpr hb.le) (hsb hr) hr.1),hu r hr⟩
    simpa only [hz,he] using intermediate_value_Icc hp'.le (hc.mono hsb)
  · apply isCompact_Icc.image_of_continuousOn
    intro r hr
    exact ((hh r hr).2.2.1.continuousAt.prodMk
      (hh r hr).2.2.2.continuousAt).continuousWithinAt
  · rintro _ ⟨r,hr,rfl⟩
    exact (H r (hsb hr)).2.2.2.2 (hu r hr)
  intro r hr
  have hρ := leg_norm bg hp (hh r hr)
  exact ⟨hρ.trans hi.symm,hp.trans_eq hρ.symm,leg_velocity bg hl hp (hh r hr)⟩

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
