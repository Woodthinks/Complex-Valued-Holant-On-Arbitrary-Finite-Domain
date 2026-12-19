import Holant.MachineRegisterGauge
import Holant.MachineFibreRelayValid

/-! Registered packet names are copied from the numerical wire. A paired
slot comparison certifies their actual projectors in either orientation. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Source
open Matrix Oracle.Chart Oracle.Chart.Weyl
open scoped Classical

variable {K Ω D J : Type} [Field K] [Field Ω] [Algebra K Ω]
  [Fintype D] [DecidableEq D] [Fintype J] {S : Source K} {e : Fin S.n}
  {P : J → Relay.Label D Ω} {U V : Matrix D D Ω}

theorem EdgeCertificate.of_terminal_packet
    (indices : S.I e ≃ J) (letters : S.D e ≃ D)
    (size : Fintype.card J = Fintype.card D ^ 2)
    (cut : Cut P) (applicable : Applicable (Fintype.card D) P)
    (uv : U * V = 1) (vu : V * U = 1)
    (match_read : ∀ i,(S.Q e i).map (algebraMap K Ω) =
      reframe letters (shear U V P) (indices i)) : EdgeCertificate S Ω e := by
  let Q (j : J) := S.Q e (indices.symm j)
  have fits (j : J) : (Q j).map (algebraMap K Ω) = reframe letters (shear U V P) j := by
    simpa only [Q,Equiv.apply_symm_apply] using match_read (indices.symm j)
  obtain ⟨cutQ,appQ⟩ := Weyl.recovered (algebraMap K Ω) letters cut applicable uv vu fits
  have eq (i : S.I e) : Q (indices i) = S.Q e i := by simp only [Q,Equiv.symm_apply_apply]
  have dim : Fintype.card (S.D e) = Fintype.card D := Fintype.card_congr letters
  refine ⟨(Fintype.card_congr indices).trans (size.trans (congrArg (· ^ 2) dim.symm)),⟨?_,?_,?_⟩,?_⟩
  · intro i
    rw [← eq i,cutQ.idem]
  · intro i j ne
    rw [← eq i,← eq j]
    exact cutQ.orth _ _ (indices.injective.ne ne)
  · intro i
    rw [← eq i]
    exact cutQ.live _
  rw [dim]
  have packet : (fun j => (Q j).map (algebraMap K Ω)) ∘ indices = S.change (algebraMap K Ω) e :=
    funext fun i => congrArg (fun M : Relay.Label (S.D e) K => M.map (algebraMap K Ω)) (eq i)
  exact packet ▸ appQ.relabel indices

theorem EdgeCertificate.of_terminal_orientation
    (side : Bool) (indices : S.I e ≃ J) (letters : S.D e ≃ D)
    (size : Fintype.card J = Fintype.card D ^ 2)
    (cut : Cut P) (applicable : Applicable (Fintype.card D) P)
    (uv : U * V = 1) (vu : V * U = 1)
    (match_read : ∀ i,(S.Q e i).map (algebraMap K Ω) =
      reframe letters (shear U V (if side then opposite P else P)) (indices i)) : EdgeCertificate S Ω e := by
  have c : Cut (if side then opposite P else P) := by
    cases side
    · exact cut
    · exact flip_cut cut
  have a : Applicable (Fintype.card D) (if side then opposite P else P) := by
    cases side
    · exact applicable
    · exact applicable.reverse_orientation
  exact EdgeCertificate.of_terminal_packet indices letters size c a uv vu match_read

end Holant.Quadratic.Mixed.WeylNetwork.Source
