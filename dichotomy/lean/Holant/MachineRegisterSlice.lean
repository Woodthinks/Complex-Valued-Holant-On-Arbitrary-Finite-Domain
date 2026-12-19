import Holant.MachineRegisterPrimal

/-!
# Separating retained pairs after reduction

For a whole tensor, the complement of the retained slots is
specialized to a single assignment. A nonzero total pairing ensures
a choice for which the restricted pairing stays nonzero. The solver
may use any nonzero generator of the resulting column space.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace Holant.Pauli.Projective
open Matrix Channel Oracle.Chart Oracle.Chart.Weyl

variable {I O Ω Y : Type} [CommRing O] [Field Ω] [Fintype Y]
    {φ : O →+* ℂ} {ρ : O →+* Ω}
    [Fintype I] [DecidableEq I] {D G : I → Type}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Nonempty (D i)]
    [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]
    (T : ∀ i, Projective (D i) (G i))
    {U V : ∀ i, Op (D i)}
    {x y : (∀ i, D i) → ℂ}

theorem residue_slice (hu : Function.Injective φ) (unit : ∀ z, ρ z ≠ 0 → IsUnit z)
    (f g : Y → (∀ i, D i) → O) (mass : ρ (∑ j, g j ⬝ᵥ f j) ≠ 0)
    (hg : ProductTest (D := D) (fun i => (T i).lineProjector) x y) (hn : y ⬝ᵥ x = 1)
    (uv : ∀ i, U i * V i = 1) (vu : ∀ i, V i * U i = 1)
    (hf : ∀ j, ∃ a : ℂ, φ ∘ f j = a • (Oracle.Chart.Weyl.kron U *ᵥ x))
    (hd : ∀ j, ∃ b : ℂ, φ ∘ g j = b • (y ᵥ* Oracle.Chart.Weyl.kron V))
    {Q : ∀ i, G i → Relay.Label (D i) Ω}
    (hp : ∀ i j, Relay.Source φ ρ (RingHom.id Ω) ((T i).changed (U i) (V i) j) (Q i j))
    {v : (∀ i, D i) → Ω} (p : ∀ j, ∃ c : Ω, ρ ∘ f j = c • v) :
    Tested Q v := by
  obtain ⟨j,hj⟩ : ∃ j, ρ (g j ⬝ᵥ f j) ≠ 0 := by
    by_contra! e
    simp [map_sum,e] at mass
  obtain ⟨a,ha⟩ := hf j
  obtain ⟨b,hb⟩ := hd j
  obtain ⟨c,hc⟩ := p j
  obtain ⟨ht,hz⟩ := residue_pair T φ hu ρ unit (RingHom.id Ω) (f j) (g j) hj
    (f' := ρ ∘ f j) (g' := ρ ∘ g j) rfl rfl hg hn uv vu ha hb hp (Q := Q)
    (fun i l => .inr ⟨l,rfl⟩)
  have t : Tested Q (ρ ∘ f j) := ⟨_,ht,hz⟩
  rw [hc] at t
  exact t.cancel

open Channel.Filtration Channel.Filtration.Physical Controlled
variable {R A : Type} [Fintype R] [DecidableEq R] [DecidableEq A]
    {E : R → Format A} {B : Fine E}
    {h l : Local.Data O R A}

theorem residue_fine (hu : Function.Injective φ) (unit : ∀ z, ρ z ≠ 0 → IsUnit z)
    (r : (Y × (∀ i, D i)) ≃ B.Word) (mass : ρ (B.mass h l) ≠ 0)
    (hg : ProductTest (D := D) (fun i => (T i).lineProjector) x y) (hn : y ⬝ᵥ x = 1)
    (uv : ∀ i, U i * V i = 1) (vu : ∀ i, V i * U i = 1)
    (hf : ∀ j, ∃ a : ℂ, (fun i => φ (h (B.row (r (j,i))))) = a • (Oracle.Chart.Weyl.kron U *ᵥ x))
    (hd : ∀ j, ∃ b : ℂ, (fun i => φ (l (B.row (r (j,i))))) = b • (y ᵥ* Oracle.Chart.Weyl.kron V))
    {Q : ∀ i, G i → Relay.Label (D i) Ω}
    (hp : ∀ i j, Relay.Source φ ρ (RingHom.id Ω) ((T i).changed (U i) (V i) j) (Q i j))
    {v : (∀ i, D i) → Ω} (p : ∀ j, ∃ c : Ω, (fun i => ρ (h (B.row (r (j,i))))) = c • v) :
    Tested Q v := by
  apply residue_slice T hu unit (fun j i => h (B.row (r (j,i)))) (fun j i => l (B.row (r (j,i))))
    _ hg hn uv vu hf hd hp p
  rw [Fine.mass,← r.sum_comp (fun z => l (B.row z) * h (B.row z)),Fintype.sum_prod_type] at mass
  exact mass

end Holant.Pauli.Projective
