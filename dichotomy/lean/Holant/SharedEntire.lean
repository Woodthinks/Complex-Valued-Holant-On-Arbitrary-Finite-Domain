import Holant.SharedApplied
import Holant.SharedPull
import Holant.SharedInfo

/-! The full shared-logarithm lemma on every nonsingleton site. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Assembly
open Matrix Channel Cook.Directed Change
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D I X Y : Type} [Fintype I] [DecidableEq I]
  {B K : I → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (K i)]
  [∀ i, Nonempty (B i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
  [Fintype C] [DecidableEq C] [Fintype D] {base : Cook.Directed.Bundle C}
  {s : Finset I} {j : I} {P : ∀ i, Placement C D (B i)}
  {S : Set (Gate base D)} {U : ∀ i, Matrix (B i) (K i) ℂ} {g : Config K → ℂ}

variable [DecidableEq D] [Nonempty D]

set_option maxHeartbeats 1000000 in
theorem Included.shared (h : Included P S U g) (H : Physical S)
    (hn : NormOne g) (hf : ∀ i, (reduced g (Change.Bundle.one K i)).PosDef)
    (i : I) (hj : ∃ j, j ≠ i) :
    let R := fun j => returns (P j) S (U j)
    directions R g i = Shared.shared (directions R g) i := by
  let R := fun j => returns (P j) S (U j)
  have h1 : ∀ j, 1 ∈ R j := fun j => returns.one (h.gate j)
  have hm : ∀ j, ∀ A ∈ R j, ∀ T ∈ R j, A * T ∈ R j :=
    fun j _ ha _ hb => returns.mul (h.iso j) ha hb
  let A := Change.Bundle.one K i
  let L := Shared.shared (directions R g) i
  change directions R g i = L
  refine le_antisymm ?_ (iSup_le fun _ => iSup_le fun _ => inf_le_left)
  rintro _ ⟨Y,⟨ht,hy,hc⟩,rfl⟩
  change slot A Y g ∈ L
  obtain ⟨V,p,q,hp,rfl,hpos⟩ := pos_coordinates (hf i) hy hc
  obtain ⟨t,ht0,he⟩ := separated p q hpos
  let M := filterAt V q t
  have hl : filterAt V q (-t) * M = 1 := filter_cancel _ _ _
  have hr : M * filterAt V q (-t) = 1 := by simpa using filter_cancel V q (-t)
  have hv : M ∈ R i := by
    let : DecidableEq (B i) := Classical.decEq _
    exact returns.closed (tilt_mem (h1 i) (hm i) ht (t/2))
  have hg : slot A M g ≠ 0 := by
    intro hz
    have hg0 : g = 0 := by
      simpa only [← slot_mul,hl,slot_one,slot_zero] using congrArg (slot A (filterAt V q (-t))) hz
    simp [NormOne,hg0] at hn
  obtain ⟨c,hc0,hn'⟩ := normalize hg
  have hf' := filtered_faithful hf hc0 hl hr
  have hg' : Included P S U (filterMap A M c g) := (h.single_filter H i M hv).scale c
  obtain ⟨hz,hd⟩ := filtered_info A hc0 hpos hp he (hf i) (hf' i)
  have ha := pull_log hc0 hl hz (hg'.shared_log H hn' hf' i)
  change slot A (supportedLog (reduced (filterMap A M c g) A)) g ∈ L at ha
  rw [hd,slot_add,slot_add,← Complex.coe_smul,← Complex.coe_smul,slot_scale,slot_scale,
    slot_one,Complex.coe_smul,Complex.coe_smul] at ha
  have hb : g ∈ L := shared_scalar h1 hm hj
  have hd' : slot A (supportedLog (reduced g A)) g ∈ L := h.shared_log H hn hf i
  have hx := L.sub_mem (L.sub_mem ha (L.smul_mem (Real.log (Complex.normSq c)) hb)) hd'
  rw [add_sub_cancel_left,add_sub_cancel_left] at hx
  simpa only [inv_smul_smul₀ ht0] using L.smul_mem t⁻¹ hx

end Holant.Pauli.Assembly
