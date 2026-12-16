import Holant.MatchedCompression

/-!
# From a failed ordinary diagram to a supported channel defect

The witness records the actual ordered diagram, its normalization, the two
support isometries and the compressed channel. A failure yields a real
interior eigenvalue and violations on the reflected four-port powers.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Filter

/-- Normalized marginal source for the channel obstruction. -/
structure Defect (t : Marginal.Tensor K X Y) where
  scale : ℂ
  nonzero : scale ≠ 0
  m : ℕ
  n : ℕ
  A : Matrix X (Fin m) ℂ
  B : Matrix Y (Fin n) ℂ
  W : K → Matrix (Fin m) (Fin n) ℂ
  compression : Compression (ofTensor (scale • t)) W A B
  normalized : trace (choi W) = 1
  fails : ¬IsProjection W

omit [Fintype X] [Fintype Y] in
theorem joint_scale (t : Marginal.Tensor K X Y) (a : ℂ) :
    choi (ofTensor (a • t)) = (a * star a) • choi (ofTensor t) := by
  ext ⟨x,y⟩ ⟨i,j⟩
  exact Marginal.joint_scale t a x y i j

theorem normalized_failure {t : Marginal.Tensor K X Y} (hf : ¬Marginal.Pass t) :
    ∃ a : ℂ, a ≠ 0 ∧ trace (choi (ofTensor (a • t))) = 1 ∧
      ¬Matched (choi (ofTensor (a • t))) := by
  let R := choi (ofTensor t)
  have hz : R ≠ 0 := by
    intro he
    apply hf
    apply (passes_choi_iff t).mp
    change Passes R
    rw [he]
    intro x y i j
    simp
  have hr := choi_pos (ofTensor t)
  have ht : 0 < trace R :=
    lt_of_le_of_ne hr.trace_nonneg (Ne.symm (mt hr.trace_eq_zero_iff.mp hz))
  let a : ℂ := (Real.sqrt (trace R).re : ℂ)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Complex.pos_iff.mp ht).1).ne')
  refine ⟨a,ha,?_,?_⟩
  · rw [joint_scale,Matrix.trace_smul,smul_eq_mul,show star a = a by simp [a]]
    change a * a * trace R = 1
    rw [← sq,show a = (Real.sqrt (trace R).re : ℂ)⁻¹ from rfl, inv_pow,
      Corners.sqrt_nonneg_sq ht.le,inv_mul_cancel₀ ht.ne']
  · exact fun hm => hf ((Marginal.pass_scale t a ha).mp (matched_marginal_pass _ hm))

theorem defect_of_failure {t : Marginal.Tensor K X Y} (hf : ¬Marginal.Pass t) :
    Nonempty (Defect t) := by
  classical
  obtain ⟨a,ha,ht,hm⟩ := normalized_failure hf
  obtain ⟨m,n,A,B,W,c,hc⟩ := normalized_criterion _ ht
  exact ⟨⟨a,ha,m,n,A,B,W,c,c.trace.trans ht,mt hc.mpr hm⟩⟩

namespace Defect
variable {t : Marginal.Tensor K X Y} (d : Defect t)

theorem active : Supported d.W := d.compression.active

theorem interior : ∃ i, 0 < values d.active i ∧ values d.active i < 1 :=
  interior_of_not_projection d.active d.fails

theorem unmatched : ¬Matched (choi d.W) :=
  mt (projection_of_matched d.active) d.fails

theorem nonempty : Nonempty (Fin d.m) := by
  by_contra! hn
  have he := d.normalized
  simp [Matrix.trace] at he

theorem violations : ∀ᶠ n in atTop,
    Directed.Reflected (bend (linear d.W ^ n)) ∧ Directed.Balanced (bend (linear d.W ^ n)) ∧
      ¬Directed.PassesBase (bend (linear d.W ^ n)) := by
  let : Nonempty (Fin d.m) := d.nonempty
  filter_upwards [unmatched_failure d.active d.normalized d.unmatched] with n hn
  exact ⟨power_bend_reflected _ _,power_bend_balanced _ _,hn⟩

end Defect

variable {D : Type} [DecidableEq D] [Fintype D]

/-- Actual directed source of a defect, including the boundary reindexings. -/
structure DiagramDefect (T : Four D) where
  a : ℕ
  b : ℕ
  c : ℕ
  diagram : Directed.Test a b c
  K : Type
  X : Type
  Y : Type
  fk : Fintype K
  fx : Fintype X
  fy : Fintype Y
  u : K ≃ (Fin a → D)
  v : X ≃ (Fin b → D)
  w : Y ≃ (Fin c → D)
  fail : let _ := fk
         let _ := fx
         let _ := fy
         ¬Marginal.Pass (Directed.output diagram T u v w)
  witness : let _ := fk
            let _ := fx
            let _ := fy
            Defect (Directed.output diagram T u v w)

theorem diagram_defect {T : Four D} (hf : ¬Directed.Ordinary T) : Nonempty (DiagramDefect T) := by
  unfold Directed.Ordinary at hf
  push Not at hf
  obtain ⟨a,b,c,g,K,X,Y,fk,fx,fy,u,v,w,h⟩ := hf
  let _ := fk
  let _ := fx
  let _ := fy
  obtain ⟨d⟩ := defect_of_failure h
  exact ⟨⟨a,b,c,g,K,X,Y,fk,fx,fy,u,v,w,h,d⟩⟩

theorem language_defect {F : Alphabet D} (hf : ¬Directed.Passes F) :
    ∃ (G : Gadget F) (U : Four D), U ∈ closure (Gauge.orbit G.eval) ∧
      Directed.Balanced U ∧ U ≠ 0 ∧ Nonempty (DiagramDefect U) := by
  obtain ⟨G,U,hu,hb,hn,hd⟩ := (Directed.failure_iff F).mp hf
  exact ⟨G,U,hu,hb,hn,diagram_defect hd⟩

end Holant.Channel