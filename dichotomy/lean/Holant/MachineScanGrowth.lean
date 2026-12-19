import Holant.MachineScanView

/-! First stage of one scan round. The old label count may grow;
the program keeps precisely the distinct nonzero image spaces. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Descent
open scoped Kronecker Classical

variable {X Y Z R I J K Ω : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype R]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq R] [Field K] [Field Ω]

namespace LocalView
open Images

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [Fintype J] [Fintype K] [Algebra K Ω] {π : Place Ω} {x : X → ℂ} {y : Y → K}
  {u : BasisMap X Y Ω} {a : BasisMap A B Ω}
  {w : X ≃ A × Z} {w' : Y ≃ B × R}
  {P : Channel.Op A} {P' : Matrix B B K}
  {Q' : Matrix (Y × Y) (Y × Y) K}
  {m p : ℕ} [CharP Ω p] (g : LocalView π x y u a w w')

theorem labels {E : J → Channel.Op X} {F : I → Channel.Op A}
    (world : Fintype.card X ≤ m) (large : m < p) (old : Conditional.Sectors E) (total : ∑ i, F i = P)
    (hp : a.Holds π (algebraMap K Ω) P P')
    (hq : (u.pair u).Holds π (algebraMap K Ω) (Register.control E E) Q')
    (look : ∀ L (C : J → Matrix X X Ω), Along π P L → (∀ j, Along π (E j) (C j)) →
      ∃ Q, Images.Scan (fun j => flat w (C j *ᵥ (π.reduce ∘ g.primal))) L Q ∧
        ∃ S, (∀ i, Along π (F i) (S i)) ∧ Enumerates Q S) :
    ∃ D : Matrix (B × B) (B × B) K,
      Nonempty (LabelData m w' Ω Q' y P' D) ∧
      (a.pair a).Holds π (algebraMap K Ω) (Register.control F F) D := by
  obtain ⟨L,l,r⟩ := hp
  obtain ⟨M,t,h⟩ := hq
  obtain ⟨C,cut,q,rfl⟩ := copy_specialize (world.trans_lt large) old t
  obtain ⟨Q,z,S,f,e⟩ := look L C l q
  have sum : ∑ i, S i = L := Images.same_value (Along.sum f) (total.symm ▸ l)
  rw [BasisMap.push_copy] at h
  have b : Images.Scan (fun j => flat w' (u.push (C j) *ᵥ (algebraMap K Ω ∘ y)))
      (P'.map (algebraMap K Ω)) (fun j => a.push (Q j)) := by
    rw [g.value,r]
    exact BasisMap.push_scan g.split g.live z e sum
  have v := a.push_listing e
  obtain ⟨D,x⟩ := Images.rational w' y (u.push_cut cut) h b v
  refine ⟨D,⟨⟨J,I,_,_,_,old.bound.trans world,u.push_cut cut,h,b,v,?_,x⟩⟩,
    Cut.copy S,?_,?_⟩
  · rw [← BasisMap.push_sum,sum,r]
  · refine Along.sum (A := fun i => F i ⊗ₖ F i) (B := fun i => S i ⊗ₖ S i) fun i => ?_
    obtain ⟨T,h₁,h₂⟩ := f i
    exact ⟨T ⊗ₖ T,by ext; simp [← h₁],by ext; simp [← h₂]⟩
  rw [BasisMap.push_copy,x]

end LocalView
end Holant.Oracle.Chart.Transfer
