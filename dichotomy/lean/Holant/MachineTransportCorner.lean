import Holant.ResidueTransportRecord
import Holant.ResidueTransportLift

/-! The same bounded finite search works when the active edge projection
has less than full rank. The compression frame serves only to certify
that the search succeeds. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Pieces
open scoped Classical Kronecker

variable {X A B C : Type} {K L : X → Type}
  [∀ x, Field (K x)] [∀ x, Fintype (K x)] [∀ x, Field (L x)] [∀ x, Fintype (L x)]
  [∀ x, Algebra (K x) (L x)] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  {enc : X → Word} {e : Index K} {f : Index L}
  {F : ∀ x, Matrix (A × B) C (K x)} {G : ∀ x, Matrix C (A × B) (K x)}
  {P T : ∀ x, Matrix A A (K x)} {Q : ∀ x, Matrix (A × A) (A × A) (K x)} {d : ℕ}

theorem Record.search_on_active (h : ∀ x, Record (F x) (G x) (T x) (P x) (Q x))
    (hP : ∀ x, P x * P x = P x)
    (hF : ∀ x, (P x ⊗ₖ (1 : Matrix B B (K x))) * F x = F x)
    (g : Extension.Indexed enc e f) (primal : MatRead enc e F) (active : MatRead enc e P)
    (hd : Fintype.card A ≤ d) (hdeg : ∀ x, (d^2).factorial ∣ Module.finrank (K x) (L x))
    (hchar : ∀ x n, 0 < n → n ≤ Fintype.card A → (n : L x) ≠ 0) :
    Nonempty (Located enc f (fun x => (Q x).map (algebraMap (K x) (L x))) d) := by
  have hQ := Record.read_projection g.ground primal active h
  have hQ' : MatRead enc f (fun x => (Q x).map (algebraMap (K x) (L x))) :=
    fun a b => g.embed id _ (.identity _) (hQ a b)
  have found (x : X) : ∃ (s : Shape d) (U : ∀ i, s.Axis i → s.Axis i → Matrix A A (L x)),
      Pieces U s.multiplicity ∧ Pieces.normalized U s.multiplicity = (Q x).map (algebraMap (K x) (L x)) := by
    obtain ⟨n,s,U,m,hn,hu,hQ⟩ := (h x).trace_pieces_on_corner (hP x) (hF x)
      (Nat.pow_le_pow_left hd _) (hdeg x) (hchar x)
    obtain ⟨q,V,hV,hEq⟩ := realized_shape hu hn hd
    exact ⟨q,V,hV,hEq.trans hQ⟩
  obtain ⟨s,U,hs,hu⟩ := find_shape g.field hQ' found
  exact ⟨⟨s,hs,U,fun j => (hu j).1,fun j => (hu j).2⟩⟩

end Holant.Oracle.Chart.Transfer
