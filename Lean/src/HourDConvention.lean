import DiskKernelBridge
import WFA2Physical
import WFA2Arc

/-!
Sections 2–3. Identify the two classical forward conventions on the same
Euclidean plane. The ray parameter in the Sommerfeld condition is the
physical radius. The observation angle is independent of the incidence.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.ScatteringPhysical
open Helmholtz.Direct.Acoustic (inc laplace Sommerfeld OutgoingSolution turn_inverse)
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (projection)
namespace Helmholtz.HourD
local notation "Pt" => Helmholtz.Data.Plane
local notation "ray" => Helmholtz.Optimality.AngularParity.Disk.axis

theorem direction_eq (t : ℝ) : direction t = ray t := by
  change Complex.orthonormalBasisOneI.repr (turn t) = _
  ext i
  rw [Complex.orthonormalBasisOneI_repr_apply]
  fin_cases i
  · change (turn t).re = Real.cos t
    simp [turn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · change (turn t).im = Real.sin t
    simp [turn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem projection_eq (x : Pt) (t : ℝ) : inner ℝ x (direction t) = projection t x := by
  rw [direction_eq,PiLp.inner_apply,Fin.sum_univ_two]
  simp [Helmholtz.Optimality.AngularParity.Disk.axis, projection, Real.inner_apply,
    mul_comm]

theorem incident_eq (k t : ℝ) : incident k t = inc k t := by
  funext x
  rw [incident,projection_eq,inc,turn,Complex.ofReal_mul]
  congr 1
  ring

theorem line_second {f : Pt → ℂ} (hf : ContDiff ℝ 2 f) (x y : Pt) :
    iteratedDeriv 2 (fun t : ℝ => f (x + t • y)) 0 =
      fderiv ℝ (fun z => fderiv ℝ f z y) x y := by
  have hd (g : Pt → ℂ) (hg : Differentiable ℝ g) :
      deriv (fun t : ℝ => g (x + t • y)) = fun t => fderiv ℝ g (x + t • y) y := by
    funext t
    have ht : HasDerivAt (fun s : ℝ => x + s • y) y t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).const_add x
    exact ((hg _).hasFDerivAt.comp_hasDerivAt t ht).deriv
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 1 (fun z => fderiv ℝ f z y) := hc.clm_apply contDiff_const
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one,
    hd f (hf.differentiable (by norm_num)),
    hd _ (hg.differentiable one_ne_zero)]
  simp only [zero_smul,add_zero]

theorem laplace_eq {f : Pt → ℂ} (hf : ContDiff ℝ 2 f) (x : Pt) :
    laplace f x = laplacian f x := by
  have e₀ : axis 0 = (!₂[(1:ℝ),0] : Pt) := by
    ext i
    fin_cases i <;> simp [axis]
  have e₁ : axis 1 = (!₂[(0:ℝ),1] : Pt) := by
    ext i
    fin_cases i <;> simp [axis]
  rw [laplace,laplacian,Fin.sum_univ_two,e₀,e₁,line_second hf,line_second hf]

theorem outgoing_eq {f : Pt → ℂ} (hf : ContDiff ℝ 2 f) (k : ℝ) :
    outgoing k f ↔ Sommerfeld k f := by
  have he (r θ : ℝ) :
      ‖(Real.sqrt r : ℂ) * (deriv (fun t : ℝ => f (t • ray θ)) r -
          Complex.I * k * f (r • ray θ))‖ =
      Real.sqrt r * ‖fderiv ℝ f (r • direction θ) (direction θ) -
          Complex.I * k * f (r • direction θ)‖ := by
    have h : HasDerivAt (fun t : ℝ => t • ray θ) (ray θ) r := by
      simpa only [one_smul] using (hasDerivAt_id' r).smul_const (ray θ)
    have he := ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r h).deriv
    simp only [Function.comp_def] at he
    rw [direction_eq,he,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  constructor
  · intro h ε hε
    obtain ⟨R,hr⟩ := eventually_atTop.mp (h ε hε)
    refine ⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
    intro r hR θ
    rw [he]
    exact hr _ ((le_max_left _ _).trans hR) θ
  · intro h ε hε
    obtain ⟨R,_,hr⟩ := h ε hε
    filter_upwards [eventually_ge_atTop R] with r hR
    intro θ
    rw [← he]
    exact hr _ hR θ

theorem solution_eq {n : Medium} {k θ : ℝ} {v : Pt → ℂ} (h : solution n k θ v) :
    OutgoingSolution n.n k θ (incident k θ + v) := by
  rcases h with ⟨hu,hv,ho,hp⟩
  refine ⟨⟨hu,fun x => ?_⟩,?_⟩
  · rw [laplace_eq hu]
    exact hp _
  · rw [← incident_eq,add_sub_cancel_left]
    exact (outgoing_eq hv k).mp ho

theorem normalized_eq (k : ℝ) (v : Pt → ℂ) (θ r : ℝ) :
    demodulated k v θ r = (Real.sqrt r : ℂ) * turn (-(k*r)) * v (r • ray θ) := by
  rw [demodulated,direction_eq,turn,Complex.ofReal_neg,Complex.ofReal_mul,
    show -Complex.I * (k : ℂ) * r = -(↑k * ↑r) * Complex.I by ring]

theorem expansion_eq {k : ℝ} {v : Pt → ℂ} {p : ℝ → ℂ} :
    expansion k v p ↔ Direct.Acoustic.Pattern k v p := by
  constructor
  · rintro ⟨C,hC,h⟩
    obtain ⟨R,hR⟩ := eventually_atTop.mp h
    refine ⟨fun r θ => demodulated k v θ r - p θ,C,max R 1,hC,
      lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
    intro r hr θ
    have hs : (Real.sqrt r : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
        (lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hr))).ne'
    refine ⟨by rw [div_eq_mul_inv]; exact hR r ((le_max_left _ _).trans hr) θ,?_⟩
    rw [add_comm (p θ),sub_add_cancel,normalized_eq]
    symm
    calc
      _ = turn (-(k*r)) * turn (k*r) * v (r • ray θ) := by field_simp
      _ = _ := by rw [turn_inverse,one_mul]
  · rintro ⟨e,C,R,hC,hR,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop R] with r hr
    intro θ
    obtain ⟨hb,hv⟩ := h r hr θ
    have hs : (Real.sqrt r : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hR.trans_le hr)).ne'
    have he : demodulated k v θ r = p θ + e r θ := by
      rw [normalized_eq,hv]
      calc
        _ = turn (-(k*r)) * turn (k*r) * (p θ + e r θ) := by field_simp
        _ = _ := by rw [turn_inverse,one_mul]
    rw [he,add_sub_cancel_left,← div_eq_mul_inv]
    exact hb

theorem total_sub (k : ℝ) (v : ℝ → Pt → ℂ) (θ : ℝ) :
    field k v θ - inc k θ = v θ := by
  rw [field,← incident_eq,add_sub_cancel_left]

#print axioms solution_eq
#print axioms expansion_eq
end Helmholtz.HourD
end
