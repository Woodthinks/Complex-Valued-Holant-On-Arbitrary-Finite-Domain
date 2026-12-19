import Holant.MachineScanCertificate
import Holant.MachineScanObserved

/-! Numerical corrections are independent of the temporary sector order.
An accepted label trial and an accepted cut trial each have a unique
matrix over the field carried by the pages. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix
open scoped Kronecker

variable {A B I J U V K : Type} [Fintype A] [Fintype B] [Field K]

theorem Scan.rename_unique {P : Matrix A A K} {F : I → Matrix A B K} {G : J → Matrix A B K}
    {Q : I → Matrix A A K} {R : J → Matrix A A K} (hQ : Scan F P Q) (hR : Scan G P R)
    (e : I ≃ J) (h : ∀ i, F i = G (e i)) (i : I) : Q i = R (e i) := by
  apply hR.unique (e i)
  refine ⟨hQ.inside i,?_,?_⟩
  · rw [← h i]
    exact (hQ.support i).acts
  · intro j sep
    obtain ⟨k,rfl⟩ := e.surjective j
    have hsep : Separates F i k := by simpa only [Separates,h] using sep
    simpa only [h k] using (hQ.rule i).2.2 k hsep

omit [Fintype B] in
theorem Enumerates.copy_eq [Fintype U] [Fintype V] {Q : I → Matrix A A K} {R : J → Matrix A A K}
    {P : U → Matrix A A K} {S : V → Matrix A A K}
    (hP : Enumerates Q P) (hS : Enumerates R S) (e : I ≃ J) (h : ∀ i, Q i = R (e i)) :
    Cut.copy P = Cut.copy S := by
  have inclusion (u : U) : ∃ v, P u = S v := by
    obtain ⟨i,hi⟩ := hP.all u
    have w := hi.trans (h i)
    exact (hS.every (e i)).elim (fun z => (hP.cut.live u (w.trans z)).elim)
      (fun ⟨v,hv⟩ => ⟨v,w.trans hv⟩)
  choose f hf using inclusion
  have inj : Function.Injective f := by
    intro u u' eq
    exact hP.cut.injective ((hf u).trans ((congrArg S eq).trans (hf u').symm))
  have onto : Function.Surjective f := by
    intro v
    obtain ⟨j,hj⟩ := hS.all v
    obtain ⟨i,rfl⟩ := e.surjective j
    have w := hj.trans (h i).symm
    obtain ⟨u,hu⟩ := (hP.every i).resolve_left (fun z => hS.cut.live v (w.trans z))
    exact ⟨u,hS.cut.injective ((hf u).symm.trans (hu.symm.trans w.symm))⟩
  exact Fintype.sum_equiv (Equiv.ofBijective f ⟨inj,onto⟩) _ _
    (fun u => congrArg (fun M : Matrix A A K => M ⊗ₖ M) (hf u))

end Holant.Oracle.Chart.Images

namespace Holant.Oracle.Chart
open Matrix

variable {Y A B K Ω : Type} [Fintype Y] [Fintype A] [Fintype B] [DecidableEq Y] [DecidableEq A]
  [Field K] [Field Ω] [Algebra K Ω] {m : ℕ} {w : Y ≃ A × B}
  {C : Matrix (Y × Y) (Y × Y) K} {f : Y → K} {P : Matrix A A K}
  {D E : Matrix (A × A) (A × A) K}

omit [DecidableEq A] in
theorem LabelData.unique (d : LabelData m w Ω C f P D) (e : LabelData m w Ω C f P E) : D = E := by
  obtain ⟨b,hb⟩ := Cut.unique d.cut e.cut (d.prev.symm.trans e.prev)
  have hs : ∀ i, d.Q i = e.Q (b i) :=
    Images.Scan.rename_unique d.scan e.scan b (fun i => by rw [hb i])
  have h := (d.next.trans (d.names.copy_eq e.names b hs)).trans e.next.symm
  exact (Images.matrix_inj _).mp h

end Holant.Oracle.Chart
