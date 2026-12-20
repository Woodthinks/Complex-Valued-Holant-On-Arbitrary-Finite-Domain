import Holant.MachineScanLabels
import Holant.MachineScanCompute

/-! Read a support in the numerical field using the primal and dual
Gram images and their common integral place. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Along
open Matrix Descent

variable {A B K : Type} [Field K] {v : Place K}
  {M : Matrix A B ℂ} {N : Matrix A B K}

theorem transpose (h : Along v M N) : Along v Mᵀ Nᵀ := by
  obtain ⟨W,hW,hN⟩ := h
  refine ⟨Wᵀ,?_,?_⟩
  · ext i j; exact congrFun (congrFun hW j) i
  · ext i j; exact congrFun (congrFun hN j) i

end Holant.Oracle.Chart.Transfer.Along

namespace Holant.Oracle.Chart.Images
open Matrix Channel Pauli Channel.Filtration Channel.Filtration.ReplayOp Descent Oracle.Chart.Transfer
open scoped Classical MatrixOrder ComplexOrder

variable {X A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype C]
  {enc : X → Word} {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)]
  [∀ x,Algebra (K x) (L x)] {e : Index K}
  (ops : e.RingOps false (fun _ => True) enc)
  (place : ∀ x,Place (L x))
  (F : ∀ x,Matrix A B (K x)) (G : ∀ x,Matrix A C (K x))
  (readF : MatRead enc e F) (readG : MatRead enc e G)
  (complexF : X → Matrix A B ℂ) (complexG : X → Matrix A C ℂ)
  (complexP : X → Matrix A A ℂ)
  (forwardF : ∀ x,Along (place x) (complexF x)
    ((F x).map (algebraMap (K x) (L x))))
  (adjointF : ∀ x,∃ N,Along (place x) (complexF x)ᴴ N)
  (forwardG : ∀ x,Along (place x) (complexG x)
    ((G x).map (algebraMap (K x) (L x))))
  (adjointG : ∀ x,∃ N,Along (place x) (complexG x)ᴴ N)
  (regularF : ∀ x,Replay.regular (Good (place x)) (complexF x * (complexF x)ᴴ))
  (regularG : ∀ x,Replay.regular (Good (place x)) (complexG x * (complexG x)ᴴ))
  (supportF : ∀ x,SupportOf (complexF x * (complexF x)ᴴ) (complexP x))
  (supportG : ∀ x,SupportOf (complexG x * (complexG x)ᴴ) (complexP x)ᵀ)

include ops readF readG forwardF adjointF forwardG adjointG regularF regularG supportF supportG in
/-- Each support is searched in the existing working field; the two
regular Gram spectra ensure that the found projection is exactly the
specialization of the physical projection along the given place. -/
theorem paired_support_read :
    ∃ P : ∀ x,Matrix A A (K x),MatRead enc e P ∧
      ∀ x,Along (place x) (complexP x) ((P x).map (algebraMap (K x) (L x))) := by
  have found (x : X) : ∃ U : Matrix A A (L x),
      Along (place x) (complexP x) U ∧
      Range ((F x).map (algebraMap (K x) (L x))) U ∧
      Range ((G x).map (algebraMap (K x) (L x))) Uᵀ := by
    obtain ⟨adjF,hF⟩ := adjointF x
    obtain ⟨adjG,hG⟩ := adjointG x
    obtain ⟨U,alongU,rangeU⟩ := range_exists (forwardF x) hF (regularF x) (supportF x)
    obtain ⟨V,alongV,rangeV⟩ := range_exists (forwardG x) hG (regularG x) (supportG x)
    have same : V = Uᵀ := same_value alongV alongU.transpose
    exact ⟨U,alongU,rangeU,same ▸ rangeV⟩
  choose U along rangeF rangeG using found
  obtain ⟨P,read,eq⟩ := active ops readF readG rangeF rangeG
  exact ⟨P,read,fun x => (eq x).symm ▸ along x⟩

end Holant.Oracle.Chart.Images
