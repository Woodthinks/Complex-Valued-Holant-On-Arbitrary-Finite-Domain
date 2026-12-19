import Holant.MachineFitLift
import Holant.MachineExchangeProgram

/-!
# Ground-field recovery of geometric exchange tensors

The auxiliary factors and their matrix units may only exist over a
larger field. Both the trace projection and the unweighted exchange
are determined over the input field by the physical ket and support.
The algorithm never enumerates changes of basis in the larger field.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart
namespace Multiplicity
variable {k l H : Type} [Field k] [Field l] [Fintype H] (f : k →+* l)
  (Q : Matrix H H k)

theorem map_filter (b : ℕ) (s : List ℕ) :
    (filter Q b s).map f = filter (Q.map f) b s := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    rw [filter,filter]
    rw [← ih,← Matrix.map_mul,← Matrix.map_mul]
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
      map_mul,map_sub,map_inv₀,weight,map_natCast,map_pow]

theorem map_recover (d : ℕ) : (recover d Q).map f = recover d (Q.map f) := by
  simp only [recover,← map_filter]
  ext i j
  simp [Matrix.sum_apply]

end Multiplicity
namespace Pieces
variable {X H B C : Type} [Fintype H] [DecidableEq H] [Fintype B] [DecidableEq B] [Fintype C]
  {K L : X → Type} [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)]
  {enc : X → Word} {e : Index K}
  {I : X → Type} [∀ x, Fintype (I x)] {A : ∀ x, I x → Type}
  [∀ x i, Fintype (A x i)] [∀ x i, DecidableEq (A x i)]
  {D : ∀ x i, A x i → A x i → Matrix H H (L x)} {m : ∀ x, I x → ℕ}
  {F : ∀ x, Matrix (H × B) C (K x)} {P : ∀ x, Matrix H H (K x)}
  {d : ℕ}

theorem ground (g : e.RingOps false (fun _ => True) enc)
    (hf : MatRead enc e F) (hp : MatRead enc e P)
    (h : ∀ x, Pieces (D x) (m x)) (bounded : ∀ x i, m x i ≤ d)
    (sep : ∀ x, Multiplicity.Distinct (L x) d)
    (model : ∀ x N, N ∈ Space (entries (D x)) ↔
      Supported ((F x).map (algebraMap (K x) (L x))) ((P x).map (algebraMap (K x) (L x))) N) :
    ∃ Q : ∀ x, Matrix (H × H) (H × H) (K x),
      MatRead enc e Q ∧ MatRead enc e (fun x => Q x * Q x) ∧
      (∀ x, (Q x).map (algebraMap (K x) (L x)) = swap (D x)) ∧
      (∀ x, (Q x * Q x).map (algebraMap (K x) (L x)) = equal (D x)) := by
  have existsW (x : X) : ∃ W, Projection (Supported (F x) (P x)) W ∧
      W.map (algebraMap (K x) (L x)) = normalized (D x) (m x) := by
    apply Projection.descend
    have key := (h x).projected
    rwa [show (fun N => N ∈ Space (entries (D x))) =
      Supported ((F x).map (algebraMap (K x) (L x))) ((P x).map (algebraMap (K x) (L x)))
      from funext fun N => propext (model x N)] at key
  choose W hw hw' using existsW
  have r := Multiplicity.program g (Projection.compute g (Pushed.restricted g hf hp) hw) d
  have s (x : X) : (Multiplicity.recover d (W x)).map (algebraMap (K x) (L x)) = swap (D x) := by
    rw [Multiplicity.map_recover,hw',(h x).recovered (sep x) (bounded x)]
  exact ⟨_,r,MatRead.mul g r r,s,fun x => by rw [Matrix.map_mul,s,(h x).swapped]⟩

end Pieces
end Holant.Oracle.Chart
