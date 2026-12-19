import Holant.MachineScanRead

/-! Uniform branch refinement. Extension coordinates are temporary.
The new copy matrix is returned in the same field as the input. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix
open scoped Kronecker Classical

variable {X A B Y J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype J]
  {K L Ω : X → Type} [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Field (Ω x)]
  {enc : X → Word} {e : Index K} {l : Index L}
  {I : X → Type} [∀ x, Fintype (I x)]
  {R : ∀ x, I x → Matrix A A (Ω x)}


variable [Fintype Y] [DecidableEq Y]
    [∀ x, Fintype (K x)] [∀ x, Fintype (L x)] [∀ x, Algebra (K x) (L x)]
    [∀ x, Algebra (K x) (Ω x)] {m : ℕ}
    {G : X → Type} [∀ x, Fintype (G x)]
    {T : ∀ x, G x → Matrix Y Y (Ω x)}
    {C : ∀ x, Matrix (Y × Y) (Y × Y) (K x)}
    {P : ∀ x, Matrix A A (K x)} {f : ∀ x, Y → K x} {Q : ∀ x, G x → Matrix A A (Ω x)}

theorem refine_copy (w : Y ≃ A × B) (g : Extension.Indexed enc e l)
    (θ : ∀ x, L x →ₐ[K x] Ω x) (bound : ∀ x, Fintype.card (G x) ≤ m)
    (d : ∀ x, m.factorial ∣ Module.finrank (K x) (L x))
    (hc : MatRead enc e C) (t : ∀ x, Cut (T x))
    (tc : ∀ x, (C x).map (algebraMap (K x) (Ω x)) = Cut.copy (T x))
    (hp : MatRead enc e P) (hf : ∀ i, e.Item false (fun _ => True) enc (fun x => f x i))
    (s : ∀ x, let ι := algebraMap (K x) (Ω x)
      Scan (fun j => flat w (T x j *ᵥ (ι ∘ f x))) ((P x).map ι) (Q x))
    (r : ∀ x, Enumerates (Q x) (R x))
    (u : ∀ x, ∑ i, R x i = (P x).map (algebraMap (K x) (Ω x))) :
    ∃ D : ∀ x, Matrix (A × A) (A × A) (K x), MatRead enc e D ∧
      ∀ x, (D x).map (algebraMap (K x) (Ω x)) = Cut.copy (R x) := by
  choose D hd using fun x => rational w (f x) (t x) (tc x) (s x) (r x)
  refine ⟨D,?_,hd⟩
  obtain ⟨U,hu,hh⟩ := Cut.many g θ bound d hc t tc
  let ψ := fun x => (θ x).toRingHom
  let b := fun x => algebraMap (K x) (L x)
  let W := fun x i => flat w (U x i *ᵥ (b x ∘ f x))
  have z {A B : Type} (x : X) (D : Matrix A B (K x)) :
      (D.map (b x)).map (ψ x) = D.map (algebraMap (K x) (Ω x)) :=
    Matrix.ext fun _ _ => (θ x).commutes _
  have ex (x : X) : ∃ U', Scan (fun i => (W x i).map (ψ x))
      (((P x).map (b x)).map (ψ x)) U' ∧ Enumerates U' (R x) := by
    obtain ⟨a,ha⟩ := (hh x).2
    rw [z]
    refine lift_table w (b x ∘ f x) (ψ x) a ha ?_ (r x)
    rw [show ψ x ∘ (b x ∘ f x) = algebraMap (K x) (Ω x) ∘ f x from
      funext fun _ => (θ x).commutes _]
    exact s x
  choose Y' h₁ h₂ using ex
  have p : MatRead enc l (fun x => (P x).map (b x)) :=
    fun i j => g.embed id _ (.identity _) (hp i j)
  have h (i) : MatRead enc l (fun x => W x i) := by
    intro a j
    exact g.field.sum_fixed (g := fun x t => U x i (w.symm (a,j)) t * b x (f x t))
      (fun t => g.field.mul (hu i _ t) (g.embed id _ (.identity _) (hf t)))
  have a : MatRead enc l (fun x => (D x).map (b x)) :=
    read_sweep g.field p (M := W) h ψ h₁ h₂ (fun x => (u x).trans (z x _).symm)
      (fun x => (z x _).trans (hd x))
  exact fun i j => g.down (a i j)

end Holant.Oracle.Chart.Images
