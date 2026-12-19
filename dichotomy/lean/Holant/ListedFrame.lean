import Holant.ListRing
import Holant.ChannelFlagCell

/-!
# Listing the local changes of frame

A frame is named by the matrix taking the reference frame to that
frame, together with its inverse. A tester lists the coordinates of its
vectors in the reference frame.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.FrameBook
open Matrix Module Oracle Oracle.Book
open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

def lines (k : Book K) (n : ℕ) := functions (fin n) (fun _ => k)
def square (k : Book K) (n : ℕ) : Book (Matrix (Fin n) (Fin n) K) :=
  (functions (fin n) (fun _ => lines k n)).transport Matrix.of

def pairs (k : Book K) (n : ℕ) := prod (square k n) (square k n)

abbrev Good (p : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) := p.1 * p.2 = 1

def chartBij (b : Basis (Fin n) K V) :
    Basis (Fin n) K V ≃ {p // Good (K := K) (n := n) p} :=
  Equiv.ofBijective
    (fun c => ⟨(c.toMatrix b,b.toMatrix c),c.toMatrix_mul_toMatrix_flip b⟩) (by
      constructor
      · intro c d he
        have f : b.toMatrix c = b.toMatrix d :=
          congrArg (fun v => v.val.2) he
        exact DFunLike.ext _ _ fun i => b.ext_elem fun j =>
          congrArg (fun m => m j i) f
      · rintro ⟨⟨M,N⟩,h⟩
        change M*N = 1 at h
        obtain ⟨c,e⟩ := Fiber.transition_surj b (⟨M,N,h,mul_eq_one_comm.mp h⟩)
        exact ⟨c,Subtype.ext (Prod.ext (congrArg Units.val e) (congrArg (·.inv) e))⟩)

def basis (k : Book K) (b : Basis (Fin n) K V) : Book (Basis (Fin n) K V) :=
  ((pairs k n).subset Good).transport (chartBij b).symm

def vector (k : Book K) (b : Basis (Fin n) K V) : Book V :=
  (lines k n).transport b.equivFun.toEquiv.symm

def testers (k : Book K) (b : Basis (Fin n) K V) : Book (Fin n → V) :=
  functions (fin n) (fun _ => vector k b)

theorem pivot_iff (c : Basis (Fin n) K V) (t : Fin n → V) (i : Fin n) :
    i ∈ pivotsOf c (Submodule.span K (Set.range t)) ↔
    ∃ w : Fin n → K, Leads c (∑ j, w j • t j) i := by
  simp only [pivotsOf,Finset.mem_filter,Finset.mem_univ,true_and,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨_,⟨w,rfl⟩,h⟩
    exact ⟨w,h⟩
  rintro ⟨w,h⟩
  exact ⟨_,⟨w,rfl⟩,h⟩

end Holant.Channel.Filtration.FrameBook
