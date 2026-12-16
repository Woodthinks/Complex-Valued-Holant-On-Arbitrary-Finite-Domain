import Holant.Covers
import Holant.MachinePacking
import Mathlib.Data.List.OfFn

/-! Exact serialization of an expanded bouquet. Its only variable records
are obtained from three natural numbers per sheet: the sheet number and
the values of the two permutations at it. -/

set_option autoImplicit false
namespace Holant.Encoding
open Oracle

theorem sheets {α : Type} {m n : ℕ} (f : Fin (m*n) → α) :
    List.ofFn f = (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n =>
      f (finProdFinEquiv (i,j))).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply congrArg f
  exact Fin.ext (show i.val * n + j.val = j.val + n * i.val from by ac_rfl)

theorem pack_append (x y : List Word) : pack (x ++ y) = pack x ++ pack y := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [List.cons_append,pack,ih,push_append,pack]

theorem pack_batches {n : ℕ} (f : Fin n → List Word) :
    pack (List.ofFn f).flatten = (List.ofFn (fun i => pack (f i))).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ,List.flatten_cons,pack_append]
    rw [ih]

def labels {k : ℕ} : List (Option (Fin k)) → Word
  | [] => []
  | i :: is => true :: push (label i) (labels is)

theorem header_append {k : ℕ} (x y : List (Option (Fin k))) (w : Word) :
    header (x ++ y) w = labels x ++ header y w := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [List.cons_append,header,labels,ih,push_append]

theorem header_repeat {k : ℕ} (n : ℕ) (l : List (Option (Fin k))) (w : Word) :
    header (List.replicate n l).flatten w = copies (labels l) n ++ false :: w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,header_append,ih,copies,List.append_assoc]

variable {D : Type} {F : Alphabet D} (G : Gadget F)

def sheetSlot {e : ℕ} (s p q : ℕ) : (Fin e × Bool) ⊕ Port → Word
  | .inl (i,b) => b :: unary (i.val + (e + 2) * s)
  | .inr (a,b) => b :: unary (e + a.toNat + (e + 2) * (if b then if a then q else p else s))

def payload (s p q : ℕ) : Word :=
  vector fun v => vector fun j => sheetSlot s p q (G.graph.pin ⟨v,j⟩)

def sheetLabels : Word := labels (List.ofFn G.graph.label)

theorem cover_rows (c : Cover) :
    rows F (G.expand c).graph =
      (List.ofFn fun i : Fin c.n => payload G i.val (c.π i).val (c.η i).val).flatten := by
  unfold rows
  simp only [Diagram.expand,vector]
  rw [sheets,pack_batches]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext s
  unfold payload
  apply congrArg pack
  apply congrArg List.ofFn
  funext v
  let v' : Fin c.n × Fin G.vertices := finProdFinEquiv.symm (finProdFinEquiv (s,v))
  let body (b : Fin c.n × Fin G.vertices) := vector fun j =>
    slot (Sum.map (Prod.map (Diagram.edgeNo c.n G.edges) id) id
      ((G.graph.expand c.perm).pin ⟨b,j⟩))
  change body v' = _
  rw [show v' = (s,v) from finProdFinEquiv.symm_apply_apply _]
  apply congrArg pack
  apply congrArg List.ofFn
  funext j
  change slot (.inl (Prod.map (Diagram.edgeNo c.n G.edges) id
    (Wiring.routeEquiv c.perm (s,G.graph.pin ⟨v,j⟩)))) = _
  rcases G.graph.pin ⟨v,j⟩ with ⟨i,b⟩|⟨a,b⟩
  · rfl
  · cases a <;> cases b <;> rfl

theorem input_cover (c : Cover) : input (G.expand c) =
    copies (sheetLabels G) c.n ++ false ::
      push (unary (c.n * G.vertices)) (push (unary (c.n * (G.edges + 2)))
        (List.ofFn fun i : Fin c.n => payload G i.val (c.π i).val (c.η i).val).flatten) := by
  have he : List.ofFn (G.expand c).graph.label = (List.replicate c.n (List.ofFn G.graph.label)).flatten := by
    change List.ofFn (fun j : Fin (c.n * G.vertices) => G.graph.label (finProdFinEquiv.symm j).2) = _
    rw [sheets]
    simp only [Equiv.symm_apply_apply,List.ofFn_const]
  rw [input, he, header_repeat, cover_rows]
  rfl

end Holant.Encoding
