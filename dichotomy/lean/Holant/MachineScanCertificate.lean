import Holant.MachineScanRefine
import Holant.MachineScanProgram

/-! Arithmetic input contract for each local update. Temporary labels
can be recovered in an extension of fixed degree, but only a copy
matrix over the original field is retained between iterations. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Chart
open Matrix Images
open scoped Kronecker Classical

variable {Y A B : Type} [Fintype Y] [Fintype A] [Fintype B] [DecidableEq Y] [DecidableEq A]

structure LabelData (m : ℕ) (w : Y ≃ A × B) {K : Type} [Field K] (Ω : Type) [Field Ω]
    [Algebra K Ω] (C : Matrix (Y × Y) (Y × Y) K)
    (f : Y → K) (P : Matrix A A K) (D : Matrix (A × A) (A × A) K) where
  J : Type
  [labels : Fintype J]
  I : Type
  [fresh : Fintype I]
  T : J → Matrix Y Y Ω
  Q : J → Matrix A A Ω
  S : I → Matrix A A Ω
  bound : Fintype.card J ≤ m
  cut : Cut T
  prev : C.map (algebraMap K Ω) = Cut.copy T
  scan : Images.Scan (fun i => flat w (T i *ᵥ (algebraMap K Ω ∘ f))) (P.map (algebraMap K Ω)) Q
  names : Enumerates Q S
  total : ∑ i, S i = P.map (algebraMap K Ω)
  next : D.map (algebraMap K Ω) = Cut.copy S

attribute [instance] LabelData.labels LabelData.fresh

variable {X : Type} {K L Ω : X → Type}
    [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Field (Ω x)]
    [∀ x, Fintype (K x)] [∀ x, Fintype (L x)]
    [∀ x, Algebra (K x) (L x)] [∀ x, Algebra (K x) (Ω x)]
    {enc : X → Word} {e : Index K} {l : Index L}
    {m : ℕ} {w : Y ≃ A × B}
    {C : ∀ x, Matrix (Y × Y) (Y × Y) (K x)}
    {P : ∀ x, Matrix A A (K x)} {f : ∀ x, Y → K x}
    {D : ∀ x, Matrix (A × A) (A × A) (K x)}

theorem LabelData.read (g : Extension.Indexed enc e l)
    (θ : ∀ x, L x →ₐ[K x] Ω x)
    (d : ∀ x, m.factorial ∣ Module.finrank (K x) (L x))
    (hc : MatRead enc e C) (hf : ∀ i, e.Item false (fun _ => True) enc (fun x => f x i))
    (hp : MatRead enc e P) (h : ∀ x, Nonempty (LabelData m w (Ω x) (C x) (f x) (P x) (D x))) :
    MatRead enc e D := by
  let H := fun x => Classical.choice (h x)
  obtain ⟨N,r,k⟩ := Images.refine_copy w g θ (G := fun x => (H x).J) (I := fun x => (H x).I)
    (T := fun x => (H x).T) (Q := fun x => (H x).Q) (R := fun x => (H x).S)
    (fun x => (H x).bound) d hc (fun x => (H x).cut) (fun x => (H x).prev) hp hf
    (fun x => (H x).scan) (fun x => (H x).names) (fun x => (H x).total)
  have q : N = D := by
    funext x
    exact (matrix_inj _).mp ((k x).trans (H x).next.symm)
  rwa [← q]

end Holant.Oracle.Chart
