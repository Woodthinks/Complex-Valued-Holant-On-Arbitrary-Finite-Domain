import Holant.MachineWiringPair

/-!
# Register assembly with local normalization

A choice of physical data specifies a separate Pauli chart on each
wire and a reference scalar for each local component. The resulting
mixed frame exposes all line and scalar computations used by a
separated block, while returning the original scalar after restoring
the common product.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork
open Matrix Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable portGroup

structure Register (k : Type) [Field k] where
  v : ℕ
  n : ℕ
  r : Fin v → ℕ
  p : Wiring r n
  D : Fin n → Type
  I : Fin n → Type
  G : Fin n → Type
  B : Fin n → Type
  [df : ∀ e, Fintype (D e)]
  [de : ∀ e, DecidableEq (D e)]
  [gf : ∀ e, Fintype (G e)]
  [ge : ∀ e, DecidableEq (G e)]
  [gg : ∀ e, AddCommGroup (G e)]
  [bf : ∀ e, Fintype (B e)]
  [bg : ∀ e, AddCommGroup (B e)]
  Q : ∀ e, I e → Matrix (D e × D e) (D e × D e) k
  U : ∀ e, Matrix (D e) (G e) k
  V : ∀ e, Matrix (G e) (D e) k
  P : ∀ e, Characters (G e) (B e) k
  fitted : ∀ e, Coordinates (Q e) (U e) (V e) (P e)
  f : ∀ a, State p D a → k
  g : ∀ a, State p D a → k
  norm : ∀ a, g a ⬝ᵥ f a = 1
  tested : ∀ a, ProductTest (resolution p Q a) (f a) (g a)
  scale : Fin v → k
  live : ∀ a, scale a ≠ 0
  hD : ∀ e, (Fintype.card (G e) : k) ≠ 0
  hB : ∀ e, (Fintype.card (B e) : k) ≠ 0

attribute [instance] Register.df Register.de Register.gf Register.ge Register.gg Register.bf Register.bg

namespace Register
variable {k L : Type} [Field k] (R : Register k) {d b : ℕ}

def reference := ∏ a, R.scale a

theorem reference_live : R.reference ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => R.live a

def value := eval R.p R.f

def ket := transform R.p R.U R.V (fun a => (R.scale a)⁻¹ • R.f a)

def dual (a : Fin R.v) := (R.scale a • R.g a) ᵥ* kron (out R.p R.U R.V a)

def pairings := localPair R.p R.P

theorem compatible : Compatible R.p R.P R.pairings := fun _ _ _ => rfl

theorem local_state (a : Fin R.v) :
    (∑ x, R.dual a x * R.ket a x) = 1 ∧
      (R.pairings a).Eigenlines (R.ket a) (R.dual a) ∧ Paired (R.ket a) (R.dual a) := by
  have t : (R.scale a • R.g a) ⬝ᵥ ((R.scale a)⁻¹ • R.f a) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,R.norm,smul_eq_mul,smul_eq_mul,mul_one,
      mul_inv_cancel₀ (R.live a)]
  exact product_pair (G := Port R.p R.G a) (B := Port R.p R.B a)
    (oriented R.p R.fitted a)
    (fun M hm => (R.tested a M hm).renormalize (R.live a)) t (fun j => R.hB (R.p ⟨a,j⟩).1)

structure Naming (L : Type) (d b : ℕ) where
  encode : Label R.G R.B → L
  decode : L → Option (Label R.G R.B)
  inverse : ∀ l z, decode l = some z ↔ l = encode z
  letters : ∀ e, List (R.G e)
  views : ∀ a, List (State R.p R.G a)
  full : ∀ e z, z ∈ letters e
  cover : ∀ a z, z ∈ views a
  hd : ∀ e, Fintype.card (R.G e) ≤ d
  hb : ∀ a, Fintype.card (State R.p R.G a) ≤ b

variable (N : R.Naming L d b)

def assemble : Frame L k d b where
  v := R.v
  n := R.n
  r := R.r
  p := R.p
  D := R.G
  B := R.B
  P := R.P
  C := R.pairings
  ket := R.ket
  compatible := R.compatible
  dual := ⟨R.dual,R.local_state⟩
  encode := N.encode
  decode := N.decode
  inverse := N.inverse
  letters := N.letters
  views := N.views
  full := N.full
  cover := N.cover
  hd := N.hd
  hb := N.hb
  hD := R.hD
  hB := R.hB

theorem scalar : R.reference * (R.assemble N).contraction = R.value :=
  with_reference R.p R.U R.V (fun e => (R.fitted e).forward) R.f R.scale R.live

theorem evaluated [DecidableEq k] : R.reference * (R.assemble N).compute = R.value := by
  rw [Frame.compute_correct,R.scalar]

theorem detects [DecidableEq k] [Fintype L] :
    (∑ l, (R.assemble N).line l) ≠ 0 ↔ R.value ≠ 0 := by
  rw [Frame.line_detects,← R.scalar N,mul_ne_zero_iff,and_iff_right R.reference_live]

end Register
end Holant.Quadratic.Mixed.WeylNetwork
