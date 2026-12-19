import Holant.MachineFieldModel
import Holant.MachinePorts
import Holant.ListedResult

/-! Polynomial access to the input of the flag procedure from the original graph bytes. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Integral Channel.Filtration Book
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}

def start (T : Model F) {L : Type} [Field L] [Fintype L] {n : ℕ}
    (ρ : AdjoinRoot T.poly →+* L) (a : L ≃ Fin n) (i : D) (G : Instance F) : Data D where
  K := L
  q := n
  code := a
  C := Fin G.edges
  W := Fin G.vertices
  I v := Fin (F.degree (G.graph.label v))
  wires := fin G.edges
  nodes := fin G.vertices
  pos v := fin (F.degree (G.graph.label v))
  pin := Many.ends G
  label _ _ := i
  table v t := ρ (T.table (G.graph.label v) t)

omit [DecidableEq D] in
theorem local_word {X : Type} {enc : X → Word} {l : X → F.Label}
    {t : ∀ x, Fin (F.degree (l x)) → D} (hl : Tests enc l)
    (ht : Read enc (fun x => functions (fin (F.degree (l x))) (fun _ => Book.fixed D)) t) :
    Tests enc (fun x => (⟨l x,t x⟩ : Σ j, Fin (F.degree j) → D)) := by
  let a := Book.sigma (Book.fixed F.Label) fun j =>
    functions (fin (F.degree j)) (fun _ => Book.fixed D)
  have k : Read enc (fun _ => a) (fun x => ⟨l x,t x⟩) :=
    Book.bind (Book.fixed_read hl) ht
  let : Nonempty (Σ j, Fin (F.degree j) → D) :=
    ⟨⟨none,fun _ => Classical.choice ‹Nonempty D›⟩⟩
  apply Known.finite
  intro i
  exact Book.eq k (Builds.const _ (a.name i))

variable (T : Model F)
variable {X : Type} {enc : X → Word} {G : X → Instance F}
    {K : X → Type} [∀ x, Field (K x)] [∀ x, Fintype (K x)]
    {ρ : ∀ x, AdjoinRoot T.poly →+* K x} {e : Oracle.Index K}

set_option maxHeartbeats 600000 in
theorem given (i : D)
    (h : Computes enc (fun x => Encoding.input (G x))) (ops : e.Algebra enc)
    (hρ : ∀ a : AdjoinRoot T.poly, e.Val enc (fun x => ρ x a)) :
    Data.InputData enc (fun x => start T (ρ x) (e.slot x) i (G x)) := by
  refine ⟨ops,list_fin (Header.edges h),list_fin (Header.vertices h),?_,?_,?_,?_,?_⟩
  · refine ⟨∑ i, F.degree i,fun x v => ?_⟩
    change Fintype.card (Fin (F.degree ((G x).graph.label v))) ≤ _
    rw [Fintype.card_fin]
    exact Finset.single_le_sum (f := F.degree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  · intro Y c r v hr hv
    exact list_fin (Header.ports (G := fun y => G (r y)) (v := v) (h.read r hr) hv)
  · intro Y c r v j hr hv hj
    exact Header.endAt (G := fun y => G (r y)) (v := v) (j := j) (h.read r hr) hv hj
  · exact fun _ _ _ _ => Known.const _ (fun _ => i)
  intro Y c r v t hr hv ht
  have a := Header.labelAt (G := fun y => G (r y)) (v := v) (h.read r hr) hv
  have b := local_word (F := F) (t := t) a ht
  exact b.branch (fun j y => Encoding.unary (e.slot (r y) (ρ (r y) (T.table j.1 j.2))).val)
    (fun j => (hρ (T.table j.1 j.2)).read r hr)

end Holant.Oracle.Modular
