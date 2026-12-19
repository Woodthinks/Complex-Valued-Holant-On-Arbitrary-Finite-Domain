import Holant.MachineScanLiftTable
import Holant.MachineScanCompute

/-! Compiling the support scan and the copy certificate over a fixed
extension, then reading back the unique matrix over the ground field. -/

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


variable {P : ∀ x, Matrix A A (K x)} {M : ∀ x, J → Matrix A B (K x)}
  {Q : ∀ x, J → Matrix A A (K x)} {D : ∀ x, Matrix (A × A) (A × A) (K x)}

theorem test (g : e.RingOps false (fun _ => True) enc) (hp : MatRead enc e P)
    (hq : ∀ i, MatRead enc e (fun x => Q x i)) (hd : MatRead enc e D) :
    Tests enc (fun x => Certified (P x) (Q x) (D x)) := by
  have u := MatRead.one g A
  exact ((MatRead.mul g (MatRead.pair g hp u) hd).eq hd).and (Known.all fun j =>
    (MatRead.mul g (MatRead.pair g (hq j) u) hd).eq (MatRead.pair g (hq j) (hq j)))

theorem read_certified (g : e.RingOps false (fun _ => True) enc) (hp : MatRead enc e P)
    (hq : ∀ i, MatRead enc e (fun x => Q x i)) (θ : ∀ x, K x →+* Ω x)
    (hr : ∀ x, Enumerates (fun i => (Q x i).map (θ x)) (R x))
    (ht : ∀ x, (∑ i, R x i) = (P x).map (θ x))
    (hd : ∀ x, (D x).map (θ x) = Cut.copy (R x)) : MatRead enc e D := by
  have r (x : X) (M : Matrix (A × A) (A × A) (K x)) :
      Certified (P x) (Q x) M ↔ M = D x := by
    rw [← base_change (θ x),(hr x).certified (ht x),← hd x,matrix_inj]
  have a := MatRead.choose g (fun x => Certified (P x) (Q x))
    (fun p N l n => test (g.read p l) (hp.read p l)
      (Q := fun y => Q (p y)) (fun i => (hq i).read p l) n)
    (fun x => ⟨D x,(r x _).mpr rfl⟩)
  obtain ⟨N,n,h⟩ := a
  rwa [← show N = D from funext fun x => (r x _).mp (h x)]

theorem read_sweep (g : e.RingOps false (fun _ => True) enc) (hp : MatRead enc e P)
    (hm : ∀ i, MatRead enc e (fun x => M x i)) (θ : ∀ x, K x →+* Ω x)
    {Q : ∀ x, J → Matrix A A (Ω x)}
    (s : ∀ x, Scan (fun i => (M x i).map (θ x)) ((P x).map (θ x)) (Q x))
    (hr : ∀ x, Enumerates (Q x) (R x)) (ht : ∀ x, (∑ i, R x i) = (P x).map (θ x))
    (hd : ∀ x, (D x).map (θ x) = Cut.copy (R x)) : MatRead enc e D := by
  let _ : ∀ x, Algebra (K x) (Ω x) := fun x => (θ x).toAlgebra
  obtain ⟨U,u,a⟩ := branches (L := Ω) (Q := Q) g (M := M) hm hp s
  refine read_certified g hp (Q := U) u θ ?_ ht hd
  intro x
  rw [show (fun i => (U x i).map (θ x)) = Q x from funext (a x)]
  exact hr x

end Holant.Oracle.Chart.Images
