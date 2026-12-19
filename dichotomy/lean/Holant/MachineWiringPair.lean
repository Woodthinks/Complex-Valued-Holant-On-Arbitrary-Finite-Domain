import Holant.MachineWiringScalar

/-!
# Mixed register frames with distinguished reference values

The scalar factors removed to isolate the registered component
can vary at every vertex. The dual is used only to certify the
quadratic property. The actual evaluation uses the ket entries.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic
open Matrix Oracle.Chart.Weyl

variable {k : Type} [Field k]

theorem Follows.renormalize {D : Type} [Fintype D]
    {x y : D → k} {M : Matrix D D k} (h : Follows x y M) {c : k} (hc : c ≠ 0) :
    Follows (c⁻¹ • x) (c • y) M := by
  unfold Follows
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  intro nz
  exact (congrArg (c⁻¹ • ·) (h nz)).trans (smul_comm _ _ _)

namespace Mixed.WeylNetwork
attribute [local instance] portFinite portDecidable portGroup
variable {v n d b : ℕ} {r : Fin v → ℕ} (p : Wiring r n)
  {D G B I : Fin n → Type} [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
  [∀ e, Fintype (G e)] [∀ e, DecidableEq (G e)] [∀ e, AddCommGroup (G e)]
  [∀ e, AddCommGroup (B e)] [∀ e, Fintype (B e)]
  {U : ∀ e, Matrix (D e) (G e) k} {V : ∀ e, Matrix (G e) (D e) k}
  {P : ∀ e, Characters (G e) (B e) k}
  {Q : ∀ e, I e → Matrix (D e × D e) (D e × D e) k}

def resolution (Q : ∀ e, I e → Matrix (D e × D e) (D e × D e) k)
    (a : Fin v) (j : Fin (r a)) :
    Port p I a j → Matrix (Port p D a j × Port p D a j) (Port p D a j × Port p D a j) k :=
  let u := p ⟨a,j⟩
  if u.2 then opposite (Q u.1) else Q u.1

def localPair (P : ∀ e, Characters (G e) (B e) k) (a : Fin v) :
    Characters (State p G a) (State p B a) k :=
  joint (G := Port p G a) (B := Port p B a) (fun j => P (p ⟨a,j⟩).1)

omit [∀ e, Fintype (B e)] in
theorem oriented (h : ∀ e, Coordinates (Q e) (U e) (V e) (P e))
    (a : Fin v) (j : Fin (r a)) :
    Coordinates (resolution p Q a j) (out p U V a j) (into p U V a j) (P (p ⟨a,j⟩).1) := by
  simp only [resolution,out,into]
  split
  · exact (h _).opposite
  · exact h _

variable {f g : ∀ a, State p D a → k} {s : Fin v → k}

theorem pair (h : ∀ e, Coordinates (Q e) (U e) (V e) (P e))
    (s0 : ∀ a, s a ≠ 0) (hB : ∀ e, (Fintype.card (B e) : k) ≠ 0)
    (norm : ∀ a, g a ⬝ᵥ f a = 1)
    (tested : ∀ a, ProductTest (resolution p Q a) (f a) (g a)) :
    ∃ w : ∀ a, State p G a → k, ∀ a,
      let z := transform p U V (fun i => (s i)⁻¹ • f i) a
      (∑ x, w a x * z x) = 1 ∧ (localPair p P a).Eigenlines z (w a) ∧ Paired z (w a) := by
  refine ⟨fun a => (s a • g a) ᵥ* kron (out p U V a),fun a => ?_⟩
  have sc : (s a • g a) ⬝ᵥ ((s a)⁻¹ • f a) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,norm,smul_eq_mul,smul_eq_mul,mul_one,mul_inv_cancel₀ (s0 a)]
  exact product_pair (G := Port p G a) (B := Port p B a) (oriented p h a)
    (fun M hm => (tested a M hm).renormalize (s0 a)) sc (fun j => hB (p ⟨a,j⟩).1)

end Mixed.WeylNetwork
end Holant.Quadratic
