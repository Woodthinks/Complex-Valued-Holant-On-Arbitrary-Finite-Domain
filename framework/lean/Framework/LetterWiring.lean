import Framework.WordRouting

/-! Replacing each packed vertex by its ordered data vertices. The global pin bijection factors through the local orders and the ordered coordinates of each matched word. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing
open Plans

variable {D I V E : Type} {m : ℕ} {F : Alphabet D} (A : I → Box F m)
variable {l : V → I} (p : Layout (sizes A) l E) {w : E → Fin m} (h : Compatible A p w)

abbrev Vertices (l : V → I) := Σ v, Fin (A (l v)).vertices

def tags (l : V → I) (v : Vertices A l) : F.Label := (A (l v.1)).nodes v.2

def expand : Layout F.degree (tags A l) (Letters w) :=
  (Equiv.sigmaAssoc (fun v i => Fin (F.degree ((A (l v)).nodes i)))).trans
    ((Equiv.sigmaCongrRight (fun v => (A (l v)).pins)).trans
      ((Equiv.sigmaAssoc (fun v j => Place ((A (l v)).span j))).symm.trans (routes A p h)))

def localWord (x : Letters w → D) (v : V) (i : Letters (A (l v)).span) : D :=
  x (routes A p h ⟨⟨v,i.1⟩,i.2⟩).1

theorem compatible_port (x : Letters w → D) (v : V) :
    (wiring p).port (write w x) Empty.elim v=
      write (A (l v)).span (localWord A p h x v) := by
  funext j
  exact letter x (h ⟨v,j⟩)

theorem summand [Fintype V] [DecidableEq D] (x : Letters w → D) :
    (wiring p).term (fun i => (A i).entry) (write w x) Empty.elim=
      (wiring (expand A p h)).term F.table x Empty.elim := by
  unfold Wiring.term
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro v _
  change (A (l v)).entry ((wiring p).port (write w x) Empty.elim v)=_
  erw [compatible_port A p h,Box.unpack]
  rfl

end Holant.Framework.Packing
