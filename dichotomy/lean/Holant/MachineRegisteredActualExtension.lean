import Holant.MachineWeylDegree
import Holant.MachineFieldExtension

/-! Choose a common field degree for the local register equations,
then use its indexed extension to implement the final coefficient field. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open scoped Classical

variable {X : Type} {enc : X → Word} {J Ω : X → Type}
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Field (Ω x)]
  [∀ x,Algebra (J x) (Ω x)] [∀ x,IsAlgClosed (Ω x)]
  (p : X → ℕ) [∀ x,Fact (p x).Prime] [∀ x,CharP (J x) (p x)]
  {l : Index J}

theorem with_register_extension (d : ℕ) (ops : l.RingOps false (fun _ => True) enc)
    {P : Prop}
    (compile : ∀ (H : X → Type) [∀ x,Field (H x)] [∀ x,Fintype (H x)]
      [∀ x,DecidableEq (H x)] [∀ x,Algebra (J x) (H x)] [∀ x,CharP (H x) (p x)]
      (f : Index H) (k : ℕ),Adequate d J Ω k → Extension.Indexed enc l f →
        (∀ x,k ∣ Module.finrank (J x) (H x)) → (∀ x,H x →ₐ[J x] Ω x) → P) : P := by
  obtain ⟨k,pos,good⟩ := adequate d J Ω
  let _ : NeZero k := ⟨pos.ne'⟩
  let H := fun x => FiniteField.Extension (J x) (p x) k
  let _ : ∀ x,Fintype (H x) := fun _ => Fintype.ofFinite _
  let _ : ∀ x,CharP (H x) (p x) := fun x =>
    charP_of_injective_algebraMap (algebraMap (J x) (H x)).injective _
  have degree (x) : Module.finrank (J x) (H x) = k :=
    FiniteField.finrank_extension (J x) (p x) k
  obtain ⟨f,ext⟩ := Extension.extend p ops k degree
  exact compile H f k good ext (fun x => by rw [degree]) (fun _ => IsAlgClosed.lift)

end Holant.Oracle.Chart.Weyl
