import Holant.ListedNetwork

/-! Dimension and coordinate conversion of each label fiber. The numbering
depends only on the fixed alphabet and the current block labels. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
namespace Data
variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Data D}
  {v : ∀ x, (S x).W} {i : ∀ x, (S x).I (v x)}
  {e : ∀ x, (S x).C × D}

def width (p : D → D) (b : D) := Fintype.card {a // p a = b}

omit [Nonempty D] in
theorem width_le (p : D → D) (b : D) : width p b ≤ Fintype.card D :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

def address (p : D → D) (b : D) (j : ℕ) : D :=
  if h : j < width p b then
    ((Fintype.equivFinOfCardEq (α := {a // p a = b}) rfl).symm ⟨j,h⟩).val else b

omit [Nonempty D] in
theorem address_eq (p : D → D) (b : D) {n : ℕ} (g : width p b = n) (j : Fin n) :
    address p b j.val =
      ((Fintype.equivFinOfCardEq (α := {a // p a = b}) g).symm j).val := by
  subst n
  simp [address,j.isLt]
  rfl

abbrev dim (d : Data D) (e : d.C × D) :=
  Module.finrank d.K (Fiber.Space d.K (d.label e.1) e.2)

omit [Nonempty D] in
theorem dim_eq (d : Data D) (e : d.C × D) : d.dim e = width (d.label e.1) e.2 :=
  Module.finrank_pi _

theorem InputData.small (h : InputData enc S)
    (he : Read enc (fun x => (S x).atlas.blocks) e) :
    FrameBook.Small enc (order S) (fun x => (S x).dim (e x)) := by
  have p := h.labels id _ (Builds.identity _) (Book.left he)
  have t := Book.known (Book.right he)
  refine ⟨h.ops,?_,Fintype.card D,fun x => ((S x).dim_eq (e x)).le.trans (width_le _ _)⟩
  exact ((p.map₂ t width).output Encoding.unary).congr fun x =>
    congrArg Encoding.unary ((S x).dim_eq (e x)).symm

theorem InputData.coord (h : InputData enc S)
    (he : Read enc (fun x => (S x).atlas.blocks) e)
    {j : ∀ x, Fin ((S x).dim (e x))} (hj : Counts enc (fun x => (j x).val)) :
    Tests enc (fun x => Fiber.coord (S x).K ((S x).label (e x).1) (e x).2 (j x)) := by
  have p := h.labels id _ (Builds.identity _) (Book.left he)
  have t := Book.known (Book.right he)
  let l := fun x => (⟨(j x).val, (j x).isLt.trans_le (((S x).dim_eq (e x)).le.trans
    (width_le _ _))⟩ : Fin (Fintype.card D))
  have m : Tests enc l := Known.finite fun i =>
    (hj.eq (.const _ i.val)).iff fun _ => by rw [Fin.ext_iff]
  exact ((p.map₂ t address).map₂ m (fun f i => f i.val)).cong fun x =>
    address_eq _ _ (Module.finrank_pi (S x).K).symm (j x)

omit [DecidableEq D] [Nonempty D] in
theorem InputData.labels_list (h : InputData enc S) (hv : Read enc (fun x => (S x).nodes) v) :
    Listable enc (fun x => (S x).localTable (v x)) := by
  obtain ⟨N,k⟩ := h.bound
  have l := h.pos id _ (Builds.identity _) hv
  apply list_functions l (N := N) _ (fun _ _ _ _ => list_fixed D _)
  intro x
  exact (Book.length (fun y => (S y).pos (v y)) x).le.trans (k _ _)

end Data
end Holant.Channel.Filtration
