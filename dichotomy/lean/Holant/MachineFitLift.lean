import Holant.MachinePushLift

/-!
# Descending a trace projection, including singular supports

If the trace projection of the algebra of a given ket is well defined
over an extension, it is well defined over the ground field. Use a
linear functional taking one to one to descend a solution. All linear
functionals together lift the uniqueness test. This argument also
identifies the actual projection in the given physical coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart

open Matrix
variable {A B C k L : Type} [Field k] [Field L] [Algebra k L]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "ι" => (algebraMap k L)

variable {F : Matrix (A × B) C k} {P D N : Matrix A A k}

omit [DecidableEq A] in
theorem traced (f : Module.Dual k L) (M : Matrix A A L) :
    f (trace M) = trace (M.map f) := by
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,Matrix.map_apply]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem retract (f : Module.Dual k L) (hf : f 1 = 1) (M : Matrix A B k) :
    (M.map ι).map f = M := by
  ext i j
  rw [Matrix.map_apply,Matrix.map_apply]
  simpa only [smul_eq_mul,hf,mul_one,Algebra.smul_def] using f.map_smul (M i j) (1 : L)

theorem Fits.up (h : Fits (Supported F P) D N) :
    Fits (Supported (F.map ι) (P.map ι)) (D.map ι) (N.map ι) := by
  refine ⟨h.1.up,fun E he => ?_⟩
  by_contra hn
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k (sub_ne_zero.mpr hn)
  rw [map_sub,traced,traced,Supported.pull_left,Supported.pull_left,h.2 _ (he.down f),
    sub_self] at hf
  exact hf rfl

theorem Fits.down {M : Matrix A A L}
    (h : Fits (Supported (F.map ι) (P.map ι)) (D.map ι) M)
    (f : Module.Dual k L) (hf : f 1 = 1) :
    Fits (Supported F P) D (M.map f) := by
  refine ⟨h.1.down f,fun E he => ?_⟩
  have r := congrArg f (h.2 _ he.up)
  rwa [traced,traced,Supported.pull_right,Supported.pull_right,retract f hf] at r

omit [DecidableEq A] in
theorem retract_read (f : Module.Dual k L) (Q : Matrix (A × A) (A × A) L)
    (D : Matrix A A k) :
    (readPair Q (D.map ι)).map f = readPair (Q.map f) D := by
  ext i j
  simp only [readPair,Matrix.map_apply,Matrix.of_apply,map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem Projection.descend {Q : Matrix (A × A) (A × A) L}
    (h : Projection (Supported (F.map ι) (P.map ι)) Q) :
    ∃ W : Matrix (A × A) (A × A) k, Projection (Supported F P) W ∧ W.map ι = Q := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero (α := L))
  have g (D : Matrix A A k) : Fits (Supported F P) D (readPair (Q.map f) D) := by
    rw [← retract_read]
    exact ((h _ _).mpr rfl).down f hf
  refine ⟨Q.map f,fun D N => ?_,?_⟩
  · constructor
    · intro s
      have r := congrArg (fun M : Matrix A A L => M.map f) ((h _ _).mp s.up)
      rwa [retract f hf,retract_read] at r
    · rintro rfl
      exact g D
  · apply Matrix.ext
    rintro ⟨a,i⟩ ⟨b,j⟩
    have d := (h _ _).mp (g (Matrix.single j i 1)).up
    have w := congrArg (fun T : Matrix A A L => T a b) d
    simpa only [Matrix.map_apply,read_unit,Matrix.map_single,map_one] using w

end Holant.Oracle.Chart
