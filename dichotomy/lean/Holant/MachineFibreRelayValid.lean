import Holant.MachineFibreTileValid
import Holant.MachineRelayFound
import Holant.MachineWeylRename

/-! A wire of the numerical fibre can use any enumeration of the recovered
projector set. The two orientations give the same applicability certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix

variable {D I J k : Type} [Fintype D] [DecidableEq D] [Field k]
  {d : ℕ} {P : I → Matrix (D × D) (D × D) k}

theorem Applicable.relabel (h : Applicable d P) (e : J ≃ I) : Applicable d (P ∘ e) := by
  obtain ⟨G,B,_,_,_,_,_,hg,hb,U,V,c,z⟩ := h
  refine ⟨G,B,_,_,_,_,_,hg,hb,U,V,c,z.forward,z.inverse,fun a b => ?_⟩
  obtain ⟨i,hi⟩ := z.line a b
  exact ⟨e.symm i,by simpa using hi⟩

theorem Applicable.reverse_orientation (h : Applicable d P) : Applicable d (opposite P) := by
  obtain ⟨G,B,_,_,_,_,_,hg,hb,U,V,c,z⟩ := h
  exact ⟨G,B,_,_,_,_,_,hg,hb,Vᵀ,Uᵀ,c,z.opposite⟩

end Holant.Oracle.Chart.Weyl

namespace Holant.Quadratic.Mixed.WeylNetwork.Source
open Matrix Oracle.Chart Oracle.Chart.Weyl

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {S : Source K}

structure EdgeCertificate (S : Source K) (Ω : Type) [Field Ω] [Algebra K Ω] (e : Fin S.n) : Prop where
  size : Fintype.card (S.I e) = Fintype.card (S.D e) ^ 2
  cut : Cut (S.Q e)
  app : Applicable (Fintype.card (S.D e)) (S.change (algebraMap K Ω) e)

variable {e : Fin S.n} {I : Type} [Fintype I]

/-- Match a readout of distinct numerical matrices to a certified packet by
its range. The solver does not depend on how the two lists were ordered. -/
theorem EdgeCertificate.of_range {P : I → Relay.Label (S.D e) K}
    (size : Fintype.card I = Fintype.card (S.D e) ^ 2) (cut : Cut P)
    (app : Applicable (Fintype.card (S.D e)) (fun j => (P j).map (algebraMap K Ω)))
    (distinct : Function.Injective (S.Q e)) (readout : Set.range (S.Q e) = Set.range P) :
    EdgeCertificate S Ω e := by
  have eq : ∀ i, ∃ j, P j = S.Q e i := by
    intro i
    change S.Q e i ∈ Set.range P
    rw [← readout]
    exact Set.mem_range_self i
  choose f hf using eq
  let b : S.I e ≃ I := Equiv.ofBijective f ⟨fun i j h => distinct ((hf i).symm.trans
    ((congrArg P h).trans (hf j))),fun j => by
      obtain ⟨i,hi⟩ : P j ∈ Set.range (S.Q e) := readout.symm ▸ Set.mem_range_self j
      exact ⟨i,cut.injective ((hf i).trans hi)⟩⟩
  refine ⟨(Fintype.card_congr b).trans size,⟨?_,?_,?_⟩,?_⟩
  · intro i
    rw [← hf i,cut.idem]
  · intro i j ne
    rw [← hf i,← hf j]
    exact cut.orth _ _ (b.injective.ne ne)
  · intro i
    rw [← hf i]
    exact cut.live _
  have h := app.relabel b
  have hp : (fun j => (P j).map (algebraMap K Ω)) ∘ b = S.change (algebraMap K Ω) e :=
    funext fun i => congrArg (fun M : Relay.Label (S.D e) K => M.map (algebraMap K Ω)) (hf i)
  exact hp ▸ h

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Changing indices and reversing the wire amounts to submatrix operations
on the recovered packet. This leaves the finite Weyl search applicable. -/
theorem EdgeCertificate.of_oriented_range (orient : Bool) (a : S.D e ≃ D)
    {Q : I → Relay.Label D K} (size : Fintype.card I = Fintype.card D ^ 2) (cut : Cut Q)
    (app : Applicable (Fintype.card D) (fun j => (Q j).map (algebraMap K Ω)))
    (distinct : Function.Injective (S.Q e))
    (readout : Set.range (S.Q e) = Set.range (reframe a (if orient then opposite Q else Q))) :
    EdgeCertificate S Ω e := by
  have c : Fintype.card (S.D e) = Fintype.card D := Fintype.card_congr a
  have q : Cut (if orient then opposite Q else Q) := by
    cases orient
    · exact cut
    · exact flip_cut cut
  have h : Applicable (Fintype.card D)
      (fun j => ((if orient then opposite Q else Q) j).map (algebraMap K Ω)) := by
    cases orient
    · exact app
    · exact app.reverse_orientation
  rw [← c] at size h
  exact EdgeCertificate.of_range size (cut_reframe a q) (h.reframe a) distinct readout

/-- A descended complex Pauli packet validates the actual numerical wire
readout, with either orientation and arbitrary finite solver labels. -/
theorem EdgeCertificate.of_residue_packet [Nonempty D] [AddCommGroup I] (T : Pauli.Projective D I)
    {U V : Channel.Op D} (uv : U * V = 1) (vu : V * U = 1)
    {O : ValuationSubring ℂ} (ρ : O →+* Ω) (units : ∀ z, ρ z ≠ 0 → IsUnit z)
    (hp : (Fintype.card D : Ω) ≠ 0) {Q : I → Relay.Label D K}
    (lift : ∀ j, Relay.Source O.subtype ρ (algebraMap K Ω) (T.changed U V j) (Q j))
    (orient : Bool) (a : S.D e ≃ D) (distinct : Function.Injective (S.Q e))
    (readout : Set.range (S.Q e) = Set.range (reframe a (if orient then opposite Q else Q))) :
    EdgeCertificate S Ω e :=
  EdgeCertificate.of_oriented_range orient a T.cardinality
    (T.specialized_cut vu Subtype.val_injective lift)
    (T.specialized_search uv vu O ρ units (algebraMap K Ω) le_rfl hp lift) distinct readout

end Holant.Quadratic.Mixed.WeylNetwork.Source

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : Fibre K} {d w : ℕ}

theorem valid_of_relay (bounds : B.Bounded d w)
    (packets : ∀ e, Source.EdgeCertificate B.reg Ω e)
    (active : ∀ i, ∃ z, Channel.Filtration.Rigid.Pieces.head (B.data i) z ≠ 0)
    (factor : ∀ v, LocalFactor B Ω v) : B.Valid d w Ω :=
  valid_of_localFactors bounds (fun e => (packets e).size) (fun e => (packets e).cut)
    (fun e => (packets e).app) active factor

end Holant.Quadratic.Mixed.WeylNetwork.Fibre
