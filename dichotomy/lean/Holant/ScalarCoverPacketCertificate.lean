import Holant.MachineTerminalPackets

/-! A square catalogue of distinct register lines, in the coefficient
field of the solver test. Reordering either the lines or the alphabet
preserves the certificate. The source uses its forward incidence. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix
open scoped Classical

variable {D E I J k : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
  [Fintype I] [Fintype J] [Field k]

structure PacketCertificate (P : I → Relay.Label D k) : Prop where
  size : Fintype.card I = Fintype.card D ^ 2
  cut : Cut P
  applicable : Applicable (Fintype.card D) P

namespace PacketCertificate

variable {P : I → Relay.Label D k} (h : PacketCertificate P)

include h

theorem renumber (r : J ≃ I) : PacketCertificate (P ∘ r) := by
  refine ⟨(Fintype.card_congr r).trans h.size,?_,h.applicable.relabel r⟩
  exact ⟨fun i => h.cut.idem (r i),fun i j diff => h.cut.orth (r i) (r j) (r.injective.ne diff),
    fun i => h.cut.live (r i)⟩

theorem reindex (u : E ≃ D) : PacketCertificate (reframe u P) := by
  refine ⟨?_,cut_reframe u h.cut,?_⟩
  · exact h.size.trans (congrArg (· ^ 2) (Fintype.card_congr u).symm)
  · rw [Fintype.card_congr u]
    exact h.applicable.reframe u

theorem change {U V : Matrix D D k} (uv : U * V = 1) (vu : V * U = 1) :
    PacketCertificate (shear U V P) :=
  ⟨h.size,shear_cut h.cut vu,h.applicable.shear uv vu⟩

theorem change_numbered {U V : Matrix D D k} (uv : U * V = 1) (vu : V * U = 1)
    {Q : J → Relay.Label D k} (r : J ≃ I) (read : ∀ j,Q j = shear U V P (r j)) :
    PacketCertificate Q := by
  have eq : Q = (shear U V P) ∘ r := funext read
  rw [eq]
  exact (h.change uv vu).renumber r

end PacketCertificate

end Holant.Oracle.Chart.Weyl

namespace Holant.Quadratic.Mixed.WeylNetwork.Source
open Matrix Oracle.Chart Oracle.Chart.Weyl
open scoped Classical
attribute [local instance] portFinite portDecidable

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (S : Source K)

theorem edges_of_resolutions
    (localCert : ∀ v i,PacketCertificate (resolution S.p (S.change (algebraMap K Ω)) v i)) :
    ∀ e,EdgeCertificate S Ω e := by
  have atEnd (q : (_ : Fin S.n) × Bool) :
      PacketCertificate (if q.2 then opposite (S.change (algebraMap K Ω) q.1)
        else S.change (algebraMap K Ω) q.1) := by
    obtain ⟨⟨v,i⟩,rfl⟩ := S.p.surjective q
    exact localCert v i
  intro e
  have h : PacketCertificate (S.change (algebraMap K Ω) e) := atEnd ⟨e,false⟩
  exact ⟨h.size,Cut.reflected (algebraMap K Ω) _ h.cut,h.applicable⟩

end Holant.Quadratic.Mixed.WeylNetwork.Source
