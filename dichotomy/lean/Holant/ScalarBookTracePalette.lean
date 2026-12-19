import Holant.ScalarBookDouble
import Holant.ChannelFlagScanSpectra

/-! The doubled-cover normalized traces have a graph-independent finite
palette as soon as the local displayed entries do. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.PhaseFlow.Local
open Matrix Channel Pauli Pauli.Change
open Many.Local
open scoped Classical

variable {D E X Ω : Type} [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype Ω] [DecidableEq Ω]

theorem trace_doubled_cover_spin (U : E → Op D) (hU : ∀ e, (U e)ᴴ * U e = 1)
    (g : X → (E → D) → ℂ) (edge : E → Equiv.Perm Ω) (x : Ω → Bool → X) :
    trace (tensor (liftPin (doublePin E) edge)
      (fun v => adjointCopy (g (x v.1 v.2)) v.2)) =
    trace (tensor (liftPin (doublePin E) edge)
      (fun v => adjointCopy (kron U *ᵥ g (x v.1 v.2)) v.2)) := by
  let R : Many.Group (Ω × E) D := fun q =>
    ⟨U q.2,(U q.2)ᴴ,mul_eq_one_comm.mp (hU q.2),hU q.2⟩
  let p := liftPin (doublePin E) edge
  let t : ∀ v : Ω × Bool, (E → D) → ℂ := fun v => adjointCopy (g (x v.1 v.2)) v.2
  let t' : ∀ v : Ω × Bool, (E → D) → ℂ := fun v =>
    adjointCopy (kron U *ᵥ g (x v.1 v.2)) v.2
  have ht : act p R t = t' := by
    funext v
    rcases v with ⟨q,_|_⟩
    · rfl
    funext y
    change (∑ z : E → D, (∏ i, (U i)ᴴ (z i) (y i)) * star (g (x q true) z)) =
      star ((kron U *ᵥ g (x q true)) y)
    simp only [Matrix.conjTranspose_apply,Matrix.mulVec,dotProduct,kron,Matrix.of_apply,
      star_sum,star_mul',star_prod]
  change trace (tensor p t) = trace (tensor p t')
  rw [← ht,tensor_act,Many.act,Matrix.trace_mul_comm,← Matrix.mul_assoc,Units.inv_val,Matrix.one_mul]

open Channel.Filtration.Spectra in
def doubledTracePalette (d r w : ℕ) (L : Set ℂ) : Set ℂ :=
  sums ((d+1)^(r*w)) (Palette.products (L ∪ star '' L) (2*w))

open Channel.Filtration.Spectra in
theorem finite_doubledTracePalette {L : Set ℂ} (h : L.Finite) (d r w : ℕ) :
    (doubledTracePalette d r w L).Finite :=
  sums_finite (Palette.finite_products (h.union (h.image _)) _) _

open Channel.Filtration.Spectra in
theorem trace_mem_doubledTracePalette (U : E → Op D) (hU : ∀ e, (U e)ᴴ * U e = 1)
    (g : X → (E → D) → ℂ) (edge : E → Equiv.Perm Ω) (x : Ω → Bool → X)
    {L : Set ℂ} (hg : ∀ a y, (kron U *ᵥ g a) y ∈ L)
    {d r w : ℕ} (hd : Fintype.card D ≤ d) (hr : Fintype.card E ≤ r) (hw : Fintype.card Ω ≤ w) :
    trace (tensor (liftPin (doublePin E) edge)
      (fun v => adjointCopy (g (x v.1 v.2)) v.2)) ∈ doubledTracePalette d r w L := by
  rw [trace_doubled_cover_spin U hU]
  let p := liftPin (doublePin E) edge
  change (∑ z : Ω × E → D, ∏ v : Ω × Bool,
    adjointCopy (kron U *ᵥ g (x v.1 v.2)) v.2 (layout p (z,z) v)) ∈ _
  have hc : Fintype.card (Ω × E → D) ≤ (d+1)^(r*w) := by
    rw [Fintype.card_fun,Fintype.card_prod,Nat.mul_comm r w]
    exact (Nat.pow_le_pow_left (hd.trans (Nat.le_succ _)) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul hw hr))
  have hp : Fintype.card (Ω × Bool) ≤ 2*w := by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_comm 2 w]
    exact Nat.mul_le_mul_right 2 hw
  refine sum_mem (fun z => Palette.prod hp (fun v => ?_)) hc
  rcases v with ⟨q,_|_⟩
  · exact Set.mem_union_left _ (hg _ _)
  · exact Set.mem_union_right _ (Set.mem_image_of_mem _ (hg _ _))

end Holant.PhaseFlow.Local
