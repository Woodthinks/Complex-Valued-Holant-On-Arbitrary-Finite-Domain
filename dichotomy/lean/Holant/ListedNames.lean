import Holant.ListedCatalog

/-! Generating specific names of variables and tests in the current chart. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Book
variable {X : Type} {enc : X → Word} {U V : X → Type}
    {a : ∀ x, Book (U x)} {b : ∀ x, Book (V x)}

theorem join {i : ∀ x, U x} {j : ∀ x, V x} (h : Read enc a i) (g : Read enc b j) :
    Read enc (fun x => (a x).prod (b x)) (fun x => (i x,j x)) := h.build.field g.build

theorem unit (enc : X → Word) : Read enc (fun _ => fixed Unit) (fun _ => ()) :=
  Builds.const _ _

end Holant.Oracle.Book

namespace Holant.Channel.Filtration.Atlas
open Oracle Oracle.Book
open scoped Classical

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {A : X → Atlas} {v : ∀ x, (A x).W}

variable {b : ∀ x, ((A x).G (v x)).Chart}
  {j : ∀ x, ((A x).G (v x)).Occ} {i k : ∀ x, ((A x).G (v x)).Idx (j x)}

theorem name_one (enc : X → Word) (A : X → Atlas) :
    Read enc (fun x => (A x).cols) (fun x => Program.scale (A x).G) :=
  Book.inl (Book.unit _) _

theorem name_test {e : ∀ x, (A x).E} {t : ∀ x, Testers (A x).K ((A x).V (e x))}
    (he : Read enc (fun x => (A x).blocks) e)
    (ht : Read enc (fun x => (A x).tests (e x)) t) :
    Read enc (fun x => (A x).cols) (fun x => Program.entry (A x).G (e x) (t x)) :=
  Book.inr _ (Book.inl (Book.bind he ht) _)

theorem name_mass (hv : Read enc (fun x => (A x).nodes) v)
    (hb : Read enc (fun x => (A x).charts (v x)) b) :
    Read enc (fun x => (A x).cols) (fun x => Program.mass (A x).G (v x) (b x)) := by
  have n : Read enc (fun x => option ((A x).weights (v x))) (fun _ => none) :=
    (Builds.const _ [false]).append (Book.unit enc).build
  exact Book.inr _ (Book.inr _ (Book.bind hv (Book.join hb n)))

theorem name_weight (hv : Read enc (fun x => (A x).nodes) v)
    (hb : Read enc (fun x => (A x).charts (v x)) b)
    (hj : Read enc (fun x => (A x).occ (v x)) j)
    (hi : Read enc (fun x => (A x).idx (v x) (j x)) i) :
    Read enc (fun x => (A x).cols) (fun x => Program.wt (A x).G (v x) (b x) (j x) (i x)) := by
  have t : Read enc (fun x => (A x).weights (v x)) (fun x => ⟨j x,i x⟩) :=
    Book.bind hj hi
  have n : Read enc (fun x => option ((A x).weights (v x))) (fun x => some ⟨j x,i x⟩) :=
    (Builds.const _ [true]).append t.build
  exact Book.inr _ (Book.inr _ (Book.bind hv (Book.join hb n)))

theorem name_gap (hv : Read enc (fun x => (A x).nodes) v)
    (hb : Read enc (fun x => (A x).charts (v x)) b)
    (hj : Read enc (fun x => (A x).occ (v x)) j)
    (hi : Read enc (fun x => (A x).idx (v x) (j x)) i)
    (hk : Read enc (fun x => (A x).idx (v x) (j x)) k) :
    Read enc (fun x => (A x).rows) (fun x =>
      ⟨v x,((A x).G (v x)).marked (b x) (j x) (i x) (k x)⟩) := by
  have h : Read enc (fun x => (A x).pairIdx (v x)) (fun x => ⟨j x,i x,k x⟩) :=
    Book.bind hj (Book.join hi hk)
  have u : Read enc (fun x => (A x).localChecks (v x)) (fun x =>
      ((A x).G (v x)).order (j x) (i x) (k x)) :=
    Book.inr _ (Book.inr _ (Book.inl h _))
  exact Book.bind hv (Book.inr _ (Book.inr _ (Book.join hb (Book.inr _ u))))

end Holant.Channel.Filtration.Atlas
