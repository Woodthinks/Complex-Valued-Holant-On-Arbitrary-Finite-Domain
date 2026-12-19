import Holant.MachineWiringPair
import Holant.MachineWeylPhysical

/-! A retained physical product test gives a quadratic chart in the
paired translation coordinates. The proof retains the exact ket and
allows a nonzero reference scalar to be divided out at every vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D G B L : I → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (B i)] [∀ i, AddCommGroup (B i)]
  {Q : ∀ i, L i → Matrix (D i × D i) (D i × D i) K}
  {U : ∀ i, Matrix (D i) (G i) K} {V : ∀ i, Matrix (G i) (D i) K}
  {P : ∀ i, Characters (G i) (B i) K} {x y : (∀ i, D i) → K}

theorem quadratic_of_product (h : ∀ i, Coordinates (Q i) (U i) (V i) (P i))
    (s : ProductTest Q x y) (norm : y ⬝ᵥ x = 1)
    (hb : ∀ i, (Fintype.card (B i) : K) ≠ 0) :
    ∃ t, Chart (kron V *ᵥ x) t := by
  obtain ⟨hn,he,_⟩ := product_pair h s norm hb
  have hB : (Fintype.card (∀ i, B i) : K) ≠ 0 := by
    rw [Fintype.card_pi,Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hb i
  have hn' : (∑ g, (y ᵥ* kron U) g * (kron V *ᵥ x) g) ≠ 0 := hn.symm ▸ one_ne_zero
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn'
  exact ⟨a,(joint P).chart hB he (mul_ne_zero_iff.mp ha).1 (mul_ne_zero_iff.mp ha).2⟩

end Holant.Oracle.Chart.Weyl

namespace Holant.Quadratic.Mixed.WeylNetwork
open Matrix Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable portGroup

variable {v n : ℕ} {r : Fin v → ℕ} {K : Type} [Field K] (p : Wiring r n)
  {D G B I : Fin n → Type} [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
  [∀ e, Fintype (G e)] [∀ e, DecidableEq (G e)] [∀ e, AddCommGroup (G e)]
  [∀ e, AddCommGroup (B e)] [∀ e, Fintype (B e)]
  {U : ∀ e, Matrix (D e) (G e) K} {V : ∀ e, Matrix (G e) (D e) K}
  {P : ∀ e, Characters (G e) (B e) K}
  {Q : ∀ e, I e → Matrix (D e × D e) (D e × D e) K}
  {f g : ∀ a, State p D a → K} {s : Fin v → K}

theorem quadratic_in_frames (h : ∀ e, Coordinates (Q e) (U e) (V e) (P e))
    (hs : ∀ a, s a ≠ 0) (hB : ∀ e, (Fintype.card (B e) : K) ≠ 0)
    (norm : ∀ a, g a ⬝ᵥ f a = 1)
    (test : ∀ a, ProductTest (resolution p Q a) (f a) (g a)) :
    ∀ a, ∃ t, Chart (transform p U V (fun i => (s i)⁻¹ • f i) a) t := by
  intro a
  have sc : (s a • g a) ⬝ᵥ ((s a)⁻¹ • f a) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,norm,smul_eq_mul,smul_eq_mul,mul_one,mul_inv_cancel₀ (hs a)]
  exact quadratic_of_product (oriented p h a)
    (fun M hm => (test a M hm).renormalize (hs a)) sc (fun j => hB (p ⟨a,j⟩).1)

end Holant.Quadratic.Mixed.WeylNetwork
