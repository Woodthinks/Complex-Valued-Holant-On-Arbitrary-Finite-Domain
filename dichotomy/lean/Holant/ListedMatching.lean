import Holant.ListedAlignment

/-! Finding a simultaneous ordering in bounded rank. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.FrameBook
open Matrix Module Oracle Oracle.Book
open scoped Classical


variable {F U : Type} [Field F] [AddCommGroup U] [Module F U]
  [Finite U] [FiniteDimensional F U] {m : ℕ}

def align (a d : Basis (Fin m) F U) : Equiv.Perm (Fin m) :=
  (fin m).perms.firstOf (Aligned a d) (aligned_exists a d)

theorem align_spec (a d : Basis (Fin m) F U) : Aligned a d (align a d) :=
  (fin m).perms.first_valid _ _

namespace Small


variable {X Y : Type} {enc : X → Word} {code : Y → Word}
  {K : X → Type} [∀ x, Field (K x)] {e : Oracle.Index K}
  {n : X → ℕ} {i j : ∀ x, Fin (n x)}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module (K x) (V x)]
  (b : ∀ x, Basis (Fin (n x)) (K x) (V x)) {c : ∀ x, Basis (Fin (n x)) (K x) (V x)}
  {t : ∀ x, Fin (n x) → V x}
  (h : Small enc e n)
include h


theorem matching [∀ x, Finite (V x)] [∀ x, FiniteDimensional (K x) (V x)]
    {d : ∀ x, Basis (Fin (n x)) (K x) (V x)}
    (hc : Read enc (fun x => basis (e.names x) (b x)) c)
    (hd : Read enc (fun x => basis (e.names x) (b x)) d) :
    Read enc (fun x => (fin (n x)).perms) (fun x => align (c x) (d x)) := by
  unfold align
  apply Book.select h.permutations
  intro Y code r p hr hp
  exact (h.read r hr).aligned (fun y => b (r y)) (hc.read r hr) (hd.read r hr) hp

end Small
end Holant.Channel.Filtration.FrameBook
