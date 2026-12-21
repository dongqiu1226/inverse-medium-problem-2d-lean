import WFC3FinishGeodesics

/-! Class C, main.tex 2220 and 2250. In canonical coordinates the
energy is (p²+q²)/(2n). A Jacobi field is a solution of the linearized
Hamilton equations whose base component vanishes at both ends. Here
all four derivatives of the Hamilton vector field in the direction of
the variation are taken as actual real derivatives. -/
noncomputable section
namespace Helmholtz.Main.OpticalAudit
open Set
open scoped ContDiff
open Helmholtz.Data (Medium Plane)
open Helmholtz.Instability.Strip (dx dy Conjugate)
set_option maxHeartbeats 2400000

def chart (x y : ℝ) : Plane := !₂[x,y]
def localValue (u : Medium) (x y : ℝ) := u.n (chart x y)

theorem chart_expand (x y : ℝ) :
    chart x y = x • (!₂[1,0] : Plane) + y • (!₂[0,1] : Plane) := by
  ext i
  fin_cases i <;> simp [chart]

theorem horizontal (x y : ℝ) :
    HasDerivAt (fun s => chart s y) (!₂[1,0] : Plane) x := by
  simp only [chart_expand]
  simpa only [one_smul] using
    (((hasDerivAt_id' x).smul_const (!₂[1,0] : Plane)).add_const (y • (!₂[0,1] : Plane)))

theorem vertical (x y : ℝ) :
    HasDerivAt (chart x) (!₂[0,1] : Plane) y := by
  rw [show chart x = fun s => x • (!₂[1,0] : Plane) + s • (!₂[0,1] : Plane) from
    funext (chart_expand x)]
  simpa only [one_smul] using
    (((hasDerivAt_id' y).smul_const (!₂[0,1] : Plane)).const_add (x • (!₂[1,0] : Plane)))

variable {u : Medium}

theorem partials (hd : ContDiff ℝ ∞ u.n) (x : ℝ) :
    Differentiable ℝ (localValue u x) ∧ Differentiable ℝ (dx (localValue u) x) ∧
      Differentiable ℝ (dy (localValue u) x) := by
  have hv : Differentiable ℝ (chart x) := fun y => (vertical x y).differentiableAt
  have hg := hd.differentiable (by simp)
  have ht : ContDiff ℝ 1 (fderiv ℝ u.n) := (contDiff_infty.mp hd 2).fderiv_right (by norm_num)
  have along (v : Plane) :
      Differentiable ℝ (fun y => fderiv ℝ u.n (chart x y) v) := by
    have h : ContDiff ℝ 1 (fun z => fderiv ℝ u.n z v) := ht.clm_apply contDiff_const
    exact (h.differentiable one_ne_zero).comp hv
  have hx : dx (localValue u) x = fun y => fderiv ℝ u.n (chart x y) !₂[1,0] :=
    funext fun y => ((hg _).hasFDerivAt.comp_hasDerivAt x (horizontal x y)).deriv
  have hy : dy (localValue u) x = fun y => fderiv ℝ u.n (chart x y) !₂[0,1] :=
    funext fun y => ((hg _).hasFDerivAt.comp_hasDerivAt y (vertical x y)).deriv
  rw [hx,hy]
  exact ⟨hg.comp hv,along _,along _⟩

def energyAt (n : ℝ → ℝ → ℝ) (x y p q : ℝ) := (p^2+q^2)/(2*n x y)

def forceAt (n dn : ℝ → ℝ → ℝ) (x y p q : ℝ) :=
  energyAt n x y p q * dn x y / n x y

/-- Hamilton's equations on the base and the linearized unit energy
shell. The variation in position is (0,J) and in momentum is (0,P).
The base points are explicitly required to be different. -/
def JacobiSegment (u : Medium) :=
  let n := localValue u
  ∃ (a T : ℝ) (J P : ℝ → ℝ), 0 < T ∧ chart a 0 ≠ chart (a+T) 0 ∧
    J 0 = 0 ∧ J T = 0 ∧ P 0 ≠ 0 ∧ (∃ t ∈ Ioo 0 T, J t ≠ 0) ∧
    ∀ t ∈ Icc 0 T,
      let x := a+t
      DifferentiableAt ℝ J t ∧ DifferentiableAt ℝ P t ∧
      energyAt n x 0 1 0 = 1/2 ∧
      HasDerivAt (fun s => a+s) (1/n x 0) t ∧
      HasDerivAt (fun _ : ℝ => (0:ℝ)) (0/n x 0) t ∧
      HasDerivAt (fun _ : ℝ => (1:ℝ)) (forceAt n (dx n) x 0 1 0) t ∧
      HasDerivAt (fun _ : ℝ => (0:ℝ)) (forceAt n (dy n) x 0 1 0) t ∧
      HasDerivAt (fun r => energyAt n x (r*J t) 1 (r*P t)) 0 0 ∧
      HasDerivAt (fun r => 1/n x (r*J t)) 0 0 ∧
      HasDerivAt (fun r => (r*P t)/n x (r*J t)) (deriv J t) 0 ∧
      HasDerivAt (fun r => forceAt n (dx n) x (r*J t) 1 (r*P t)) 0 0 ∧
      HasDerivAt (fun r => forceAt n (dy n) x (r*J t) 1 (r*P t)) (deriv P t) 0

theorem nonzero_field {T : ℝ} {J : ℝ → ℝ} {b : ℝ} (ht : 0 < T)
    (hz : J 0 = 0) (hb : b ≠ 0) (hd : HasDerivAt J b 0) :
    ∃ t ∈ Ioo 0 T, J t ≠ 0 := by
  by_contra! h
  have he : Set.EqOn J (fun _ => 0) (Icc 0 (T/2)) := by
    intro t tmem
    rcases tmem.1.eq_or_lt with e|e
    · exact e ▸ hz
    exact h t ⟨e,by linarith [tmem.2]⟩
  have hh : HasDerivWithinAt J 0 (Icc 0 (T/2)) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr he hz
  have hu : UniqueDiffWithinAt ℝ (Icc (0:ℝ) (T/2)) 0 :=
    uniqueDiffOn_Icc (half_pos ht) _ (left_mem_Icc.mpr (half_pos ht).le)
  exact hb ((hd.hasDerivWithinAt.derivWithin hu).symm.trans (hh.derivWithin hu))

theorem along_axis {f : ℝ → ℝ} (h : Differentiable ℝ f) (v : ℝ) :
    HasDerivAt (fun r => f (r*v)) (deriv f 0*v) 0 := by
  have q := ((h ((0:ℝ)*v)).hasDerivAt).comp (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).mul_const v)
  simpa only [Function.comp_def,one_mul,zero_mul] using q

theorem jacobi (hd : ContDiff ℝ ∞ u.n) (hc : Conjugate u) : JacobiSegment u := by
  let n := localValue u
  change Helmholtz.Instability.Strip.AxisConjugate n at hc
  obtain ⟨a,T,J,P,ht,hz,hT,hp,h⟩ := hc
  have different : chart a 0 ≠ chart (a+T) 0 := by
    intro eq
    have e : a = a+T := by simpa only [chart] using! congrArg (fun z : Plane => z 0) eq
    linarith
  have j0 := (h 0 ⟨le_rfl,ht.le⟩).2.2.2.2.1
  refine ⟨a,T,J,P,ht,different,hz,hT,hp,nonzero_field ht hz hp j0,?_⟩
  intro t hmem
  obtain ⟨hn,hx,hy,hxy,hj,hp'⟩ := h t hmem
  obtain ⟨hs,hsx,hsy⟩ := partials hd (a+t)
  have dn : HasDerivAt (fun r => n (a+t) (r*J t)) 0 0 := by
    have hdy : deriv (n (a+t)) 0 = 0 := hy
    simpa only [hdy,zero_mul] using (show HasDerivAt
      (fun r => n (a+t) (r*J t)) (deriv (n (a+t)) 0 * J t) 0 from along_axis hs (J t))
  have dn0 : n (a+t) (0*J t) ≠ 0 := by simp [hn]
  have dq : HasDerivAt (fun r => r*P t) (P t) 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const (P t)
  have en : HasDerivAt (fun r => energyAt n (a+t) (r*J t) 1 (r*P t)) 0 0 := by
    have e := ((hasDerivAt_const (0:ℝ) ((1:ℝ)^2)).add (dq.pow 2)).div
      (dn.const_mul 2) (mul_ne_zero (by norm_num) dn0)
    simpa [energyAt,hn] using! e
  have vertical_force (f : ℝ → ℝ → ℝ) (hf : Differentiable ℝ (f (a+t))) :
      HasDerivAt (fun r => forceAt n f (a+t) (r*J t) 1 (r*P t))
        (deriv (f (a+t)) 0*J t/2) 0 := by
    have b := (en.mul (along_axis hf (J t))).div dn dn0
    convert! b using 1
    all_goals first | rfl | (simp [forceAt,energyAt,hn] <;> ring)
  refine ⟨hj.differentiableAt,hp'.differentiableAt,?_,?_,?_,?_,?_,en,?_,?_,?_,?_⟩
  · change energyAt n (a+t) 0 1 0 = _
    norm_num [energyAt,hn]
  · change HasDerivAt (fun s : ℝ => a+s) (1/n (a+t) 0) t
    rw [hn,div_one]
    exact (hasDerivAt_id' t).const_add a
  · simpa using hasDerivAt_const t (0:ℝ)
  · change HasDerivAt (fun _ : ℝ => (1:ℝ)) (forceAt n (dx n) (a+t) 0 1 0) t
    simpa [forceAt,hx] using hasDerivAt_const t (1:ℝ)
  · change HasDerivAt (fun _ : ℝ => (0:ℝ)) (forceAt n (dy n) (a+t) 0 1 0) t
    simpa [forceAt,hy] using hasDerivAt_const t (0:ℝ)
  · simpa [hn] using! (hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div dn dn0
  · rw [hj.deriv]
    simpa [hn] using! dq.fun_div dn dn0
  · have hv := vertical_force (dx n) hsx
    rw [hxy] at hv
    exact hv
  rw [hp'.deriv]
  exact vertical_force (dy n) hsy

#print axioms chart_expand
#print axioms horizontal
#print axioms vertical
#print axioms partials
#print axioms nonzero_field
#print axioms along_axis
#print axioms jacobi
end Helmholtz.Main.OpticalAudit
end
