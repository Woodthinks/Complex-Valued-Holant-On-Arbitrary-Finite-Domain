import Holant.MachineRelayNorm
import Holant.MachineWeylReorder
import Holant.ChannelFlagTileReduction

/-!
# Passing a retained tensor through the tile reduction

The physical positions of a tile may be listed in any order.
Only the registered factor is used here. Both scalar factors in
the integral splitting disappear from the eigenline equations.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Holant.Pauli.Projective
open Matrix Channel Channel.Filtration Channel.Filtration.Physical
open Controlled Oracle.Chart Oracle.Chart.Weyl

variable {I O Ω R A : Type} [CommRing O] [Field Ω]
    [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
    {E : R → Format A} {B : Fine E} {P : Tile B ℂ}
    {s : R → Bool} {h l : Local.Data O R A}
    {φ : O →+* ℂ} {ρ : O →+* Ω}
    (r : P.Reduction φ ρ s h l)
    [Fintype I] [DecidableEq I] {D G L : I → Type}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Nonempty (D i)]
    [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]
    (T : ∀ i, Projective (D i) (G i))
    {U V : ∀ i, Op (D i)}
    {x y : (∀ i, D i) → ℂ}

omit [Fintype R] [DecidableEq R] [Fintype A] in
theorem residue_tile (hu : Function.Injective φ) (unit : ∀ z, ρ z ≠ 0 → IsUnit z)
    (w : (∀ i, D i) ≃ Rigid.Word P.Reg)
    (hg : ProductTest (D := D) (fun i => (T i).lineProjector) x y) (hn : y ⬝ᵥ x = 1)
    (uv : ∀ i, U i * V i = 1) (vu : ∀ i, V i * U i = 1)
    {a b : ℂ}
    (hf : P.f ∘ w = a • (Oracle.Chart.Weyl.kron U *ᵥ x))
    (hd : P.d ∘ w = b • (y ᵥ* Oracle.Chart.Weyl.kron V))
    {J : ∀ i, G i → Relay.Label (D i) Ω}
    (hp : ∀ i j, Relay.Source φ ρ (RingHom.id Ω) ((T i).changed (U i) (V i) j) (J i j))
    {Q : ∀ i, L i → Relay.Label (D i) Ω}
    (cover : ∀ i k, Q i k = 0 ∨ ∃ j, Q i k = J i j) :
    ProductTest Q (r.f ∘ w) ((r.d ⬝ᵥ r.f)⁻¹ • (r.d ∘ w)) ∧
      ((r.d ⬝ᵥ r.f)⁻¹ • (r.d ∘ w)) ⬝ᵥ (r.f ∘ w) = 1 := by
  obtain ⟨a',_,ha⟩ := r.witness.fg
  obtain ⟨b',_,hb⟩ := r.witness.du
  have eq (f g : Rigid.Word P.Reg → O) : (g ∘ w) ⬝ᵥ (f ∘ w) = g ⬝ᵥ f :=
    w.sum_comp (fun i => g i * f i)
  have hc : ρ ((r.witness.u ∘ w) ⬝ᵥ (r.witness.g ∘ w)) ≠ 0 := by
    rw [eq]
    exact r.witness.mass
  have hf' : φ ∘ (r.witness.g ∘ w) = (a' * a) • (Oracle.Chart.Weyl.kron U *ᵥ x) := by
    rw [← smul_smul,← hf,← Function.comp_assoc,ha]
    rfl
  have hd' : φ ∘ (r.witness.u ∘ w) = (b' * b) • (y ᵥ* Oracle.Chart.Weyl.kron V) := by
    rw [← smul_smul,← hd,← Function.comp_assoc,hb]
    rfl
  have c := residue_pair T φ hu ρ unit (RingHom.id Ω)
    (r.witness.g ∘ w) (r.witness.u ∘ w) hc (f' := r.f ∘ w) (g' := r.d ∘ w)
    (congrArg (· ∘ w) r.witness.reads) (congrArg (· ∘ w) r.witness.co_reads)
    hg hn uv vu hf' hd' hp cover
  rwa [show (r.d ∘ w) ⬝ᵥ (r.f ∘ w) = r.d ⬝ᵥ r.f from w.sum_comp (fun i => r.d i * r.f i)] at c

end Holant.Pauli.Projective
