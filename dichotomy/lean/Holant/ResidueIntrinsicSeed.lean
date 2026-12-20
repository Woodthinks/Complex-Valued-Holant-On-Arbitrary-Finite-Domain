import Holant.ResidueIntrinsicCircuit
import Holant.MachineFibreSeedDetector

/-! Minimal product transports are precisely the minimal rank dependences.
Only the two implications on independent sets and circuits need to be
proved in physical coordinates. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.Ready
open Matrix Channel Bundle Oracle.Chart
open scoped Classical MatrixOrder ComplexOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {f : Config D → ℂ} {h : Ready f} {j : I} {s : Finset I}
  {x : Config D → K}

omit [(i : I) → DecidableEq (D i)] in
theorem circuit_inside (out : j ∉ s) (free : h.Free j) (dim : 1 < h.ranks.dim j)
    (dep : h.ranks.dependent j s) : ∃ t,t ⊆ s ∧ h.Circuit j t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases min : ∀ t,t ⊂ s → h.ranks.independent j t
    · exact ⟨s,Finset.Subset.refl _,out,dim,free,dep,min⟩
    push Not at min
    obtain ⟨t,sub,bad⟩ := min
    have tj : j ∉ t := fun a => out (sub.1 a)
    obtain ⟨u,small,circ⟩ := ih t sub tj ((h.ranks.either j t tj).resolve_left bad)
    exact ⟨u,small.trans sub.1,circ⟩

variable (noExtra : ∀ t : Finset I,j ∉ t → (∀ i ∈ t,h.Free i) →
    h.ranks.independent j t → ¬ Seed.Admits x j t)
  (allWords : ∀ t : Finset I,h.Circuit j t → Seed.Admits x j t)

include noExtra allWords in
theorem minimal_iff_circuit (free : h.Free j) (dim : 1 < h.ranks.dim j) :
    Seed.Minimal x j h.Free s ↔ h.Circuit j s := by
  constructor
  · rintro ⟨away,seen,minimal⟩
    have out : j ∉ s := fun e => (away j e).1 rfl
    have dep := (h.ranks.either j s out).resolve_left
      (fun ind => noExtra s out (fun i hi => (away i hi).2) ind seen)
    obtain ⟨t,sub,hit⟩ := circuit_inside out free dim dep
    have eq : t = s := Finset.Subset.antisymm sub
      (Classical.byContradiction fun le => minimal t ⟨sub,le⟩ (allWords t hit))
    exact eq ▸ hit
  · intro c
    refine ⟨fun i hi => ⟨c.other hi,c.unpaired hi⟩,allWords s c,?_⟩
    intro t sub
    exact noExtra t (fun e => c.outside (sub.1 e))
      (fun _ hi => c.unpaired (sub.1 hi)) (c.minimum t sub)

include noExtra allWords in
theorem detected_iff_line (free : h.Free j) (dim : 1 < h.ranks.dim j)
    (line : Matrix (D j) (D j) K → Prop)
    (characterize : ∀ (t : Finset I),h.Circuit j t → ∀ A,Seed.Transported x j t A ↔ line A)
    (A : Matrix (D j) (D j) K) :
    Seed.Detected x j h.Free A ↔ line A := by
  have hd : 1 < Fintype.card (D j) := dim
  constructor
  · rintro ⟨_,one|⟨t,min,transport⟩⟩
    · exact (hd.ne' one).elim
    · exact (characterize t ((minimal_iff_circuit noExtra allWords free dim).mp min) A).mp transport
  · intro found
    obtain ⟨t,_,c⟩ := free_circuit h j free dim
    have a := (characterize t c A).mpr found
    exact ⟨a.1,.inr ⟨t,(minimal_iff_circuit noExtra allWords free dim).mpr c,a⟩⟩

end Holant.Pauli.Change.Ready
