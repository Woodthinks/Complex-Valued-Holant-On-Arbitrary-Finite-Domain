import Holant.MachineTransitionPrimal
import Holant.MachinePushLift

/-! The certifying coefficient of a pure visit may lie in the
algebraically closed residue extension. A column of the computed
primal has the same projective coefficient, and its supported inverse
lies in the computing field. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.Oracle.Transfer
open Matrix Chart ClassicalSum.Cycle Transition

variable {A B K L : Type} [Fintype A] [Field K] [Field L] [Algebra K L]
  {P Q M : Matrix A A K} {N : Matrix A A L}

theorem pure_inverse_descends (h : Pure (P.map (algebraMap K L)) (Q.map (algebraMap K L))
    (M.map (algebraMap K L)) N) :
    ∃ T : Matrix A A K,Pure P Q M T ∧ T.map (algebraMap K L) = N := by
  let ι := algebraMap K L
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have hfix (Z : Matrix A A K) : (Z.map ι).map f = Z := by
    ext i j
    have he (z : K) : ι z = z • (1 : L) := by rw [Algebra.smul_def,mul_one]
    simp only [Matrix.map_apply,he,map_smul,hf,smul_eq_mul,mul_one]
  have lift (Z W : Matrix A A K) (h₀ : Z.map ι = W.map ι) : Z = W :=
    Matrix.ext fun i j => ι.injective (congrFun (congrFun h₀ i) j)
  have r := congrArg (fun Z : Matrix A A L => Z.map f) h.right
  have l := congrArg (fun Z : Matrix A A L => Z.map f) h.left
  have o := congrArg (fun Z : Matrix A A L => Z.map f) h.onQ
  rw [Supported.pull_left,hfix] at r
  rw [Supported.pull_right,hfix] at l
  rw [Supported.pull_left] at o
  have hT : Pure P Q M (N.map f) := ⟨r,l,lift _ _ (by rw [Matrix.map_mul,h.onP]),o⟩
  refine ⟨N.map f,hT,pure_inverse_unique ?_ h⟩
  exact ⟨by rw [← Matrix.map_mul,hT.right],by rw [← Matrix.map_mul,hT.left],
    by rw [← Matrix.map_mul,hT.onP],by rw [← Matrix.map_mul,hT.onQ]⟩

variable {X : Type} {enc : X → Word} {K₀ L₀ : X → Type} [∀ x,Field (K₀ x)] [∀ x,Field (L₀ x)]
  [∀ x,Algebra (K₀ x) (L₀ x)] {e : Index K₀} [Fintype B] [Nonempty B]
  {P₀ Q₀ : ∀ x,Matrix A A (K₀ x)} {M₀ N₀ : ∀ x,Matrix A A (L₀ x)}
  {F : ∀ x,Matrix (A × A) B (K₀ x)}

theorem read_pure_visit_overfield (g : e.RingOps false (fun _ => True) enc)
    (hF : MatRead enc e F) (hp : MatRead enc e P₀) (hq : MatRead enc e Q₀)
    (hP : ∀ x,Support ((P₀ x).map (algebraMap (K₀ x) (L₀ x))))
    (hMN : ∀ x,let ι := algebraMap (K₀ x) (L₀ x)
      Pure ((P₀ x).map ι) ((Q₀ x).map ι) (M₀ x) (N₀ x))
    (cols : ∀ x,Columns ((F x).map (algebraMap (K₀ x) (L₀ x))) (M₀ x)) :
    ∃ (W T : ∀ x,Matrix A A (K₀ x)), MatRead enc e W ∧ MatRead enc e T ∧
      (∀ x,Pure (P₀ x) (Q₀ x) (W x) (T x)) ∧
      (∀ x,∃ c : L₀ x,c ≠ 0 ∧ (W x).map (algebraMap (K₀ x) (L₀ x)) = c • M₀ x) ∧
      ∀ x,(Transition.C (W x) (T x)).map (algebraMap (K₀ x) (L₀ x)) =
        Transition.C (M₀ x) (N₀ x) := by
  have col_map (x : X) (b : B) :
      (ketColumn (F x) b).map (algebraMap (K₀ x) (L₀ x)) =
        ketColumn ((F x).map (algebraMap (K₀ x) (L₀ x))) b := rfl
  have hcol (x : X) : ∃ b,ketColumn (F x) b ≠ 0 := by
    obtain ⟨b,hb⟩ := exists_ketColumn (hP x) (hMN x) (cols x)
    refine ⟨b,fun hz => hb ?_⟩
    rw [← col_map,hz,Matrix.map_zero _ (map_zero _)]
  obtain ⟨b,_,hb,hW⟩ := read_ketColumn g hF hcol
  let W (x : X) := ketColumn (F x) (b x)
  have exact_col (x : X) : ∃ c : L₀ x,c ≠ 0 ∧
      (W x).map (algebraMap (K₀ x) (L₀ x)) = c • M₀ x ∧
      Pure ((P₀ x).map (algebraMap (K₀ x) (L₀ x))) ((Q₀ x).map (algebraMap (K₀ x) (L₀ x)))
        ((W x).map (algebraMap (K₀ x) (L₀ x))) (c⁻¹ • N₀ x) ∧
      Transition.C ((W x).map (algebraMap (K₀ x) (L₀ x))) (c⁻¹ • N₀ x) =
        Transition.C (M₀ x) (N₀ x) := by
    rw [show (W x).map (algebraMap (K₀ x) (L₀ x)) = _ from col_map x (b x)]
    refine column_pure (hMN x) (cols x) ?_
    rw [← col_map]
    intro hz
    apply hb x
    ext i j
    apply (algebraMap (K₀ x) (L₀ x)).injective
    simpa only [Matrix.map_apply,Matrix.zero_apply,map_zero] using congrFun (congrFun hz i) j
  obtain ⟨T,hT,hWT⟩ := pure_inverse_read g hp hq hW (fun x => by
    obtain ⟨_,_,_,hn,_⟩ := exact_col x
    obtain ⟨T,hT,_⟩ := pure_inverse_descends hn
    exact ⟨T,hT⟩)
  refine ⟨W,T,hW,hT,hWT,fun x => ?_,fun x => ?_⟩
  · obtain ⟨c,hc,hc',_,_⟩ := exact_col x
    exact ⟨c,hc,hc'⟩
  · obtain ⟨c,_,_,hn,hbox⟩ := exact_col x
    let ι := algebraMap (K₀ x) (L₀ x)
    have hc : Pure ((P₀ x).map ι) ((Q₀ x).map ι) ((W x).map ι) ((T x).map ι) := by
      refine ⟨?_,?_,?_,?_⟩ <;> rw [← Matrix.map_mul]
      · rw [(hWT x).right]
      · rw [(hWT x).left]
      · rw [(hWT x).onP]
      · rw [(hWT x).onQ]
    have eN := pure_inverse_unique hc hn
    rw [← hbox,← eN]
    ext i j
    exact map_mul ι _ _

end Holant.Oracle.Transfer
