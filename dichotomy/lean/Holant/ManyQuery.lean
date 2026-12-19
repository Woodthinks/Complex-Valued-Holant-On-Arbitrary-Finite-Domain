import Holant.ManyExpansion
import Holant.CoverProgram

/-! Serializing the incidence list of a cover of a fixed base. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Encoding Oracle

variable {D X : Type} {F : Alphabet D} (G : Instance F)

def site {e : ℕ} (s : ℕ) (q : Fin e → ℕ) (t : Fin e × Bool) : Word :=
  t.2 :: unary (t.1.val + e * (if t.2 then q t.1 else s))

def payload (s : ℕ) (q : Color G → ℕ) : Word :=
  vector fun v => vector fun j => site s q (ends G ⟨v,j⟩)

def tape (b : Sheets (Color G)) (i : Fin b.n) := payload G i.val (fun c => (b.wire c i).val)

theorem rows_expand (b : Sheets (Color G)) :
    rows F (expand G b).graph = (List.ofFn (tape G b)).flatten := by
  unfold rows
  simp only [expand,vector]
  rw [sheets,pack_batches]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext s
  unfold tape payload
  apply congrArg pack
  apply congrArg List.ofFn
  funext v
  let v' : Fin b.n × Fin G.vertices := finProdFinEquiv.symm (finProdFinEquiv (s,v))
  let body (t : Fin b.n × Fin G.vertices) := vector fun j =>
    Encoding.slot (Sum.map (Prod.map (number G b.n) id) id
      (((opened G).expand b.wire).pin ⟨t,j⟩))
  change body v' = _
  rw [show v' = (s,v) from finProdFinEquiv.symm_apply_apply _]
  apply congrArg pack
  apply congrArg List.ofFn
  funext j
  change Encoding.slot (.inl (Prod.map (number G b.n) id
    (Wiring.routeEquiv b.wire (s,Sum.inr (ends G ⟨v,j⟩))))) = _
  exact (show ∀ p : Color G × Bool, Encoding.slot (.inl (Prod.map (number G b.n) id
    (Wiring.routeEquiv b.wire (s,Sum.inr p)))) = site s.val (fun c => (b.wire c s).val) p
      from by rintro ⟨a,_|_⟩ <;> rfl) _

def onSheets (b : Sheets (Color G)) : Word := input (expand G b)

theorem input_expand (b : Sheets (Color G)) : onSheets G b =
    Oracle.copies (labels (List.ofFn G.graph.label)) b.n ++ false ::
      push (unary (b.n * G.vertices)) (push (unary (b.n * G.edges))
        (List.ofFn (tape G b)).flatten) := by
  have he : List.ofFn (expand G b).graph.label =
      (List.replicate b.n (List.ofFn G.graph.label)).flatten := by
    change List.ofFn (fun j : Fin (b.n * G.vertices) => G.graph.label (finProdFinEquiv.symm j).2) = _
    rw [sheets]
    simp only [Equiv.symm_apply_apply,List.ofFn_const]
  rw [onSheets,input,he,header_repeat,rows_expand]
  rfl

variable {ε : Bool} {ok : Answer → Prop} {enc : X → Word}

structure Provided {C : Type} (ε : Bool) (ok : Answer → Prop) (enc : X → Word)
    (b : X → Sheets C) : Prop where
  order : Unary ε ok enc (fun x => (b x).n)
  next : ∀ c, Unary ε ok (atIndex enc (fun x => (b x).n))
    (fun a => ((b a.1).wire c a.2).val)

theorem build_site {e : ℕ} {s : X → ℕ} {q : X → Fin e → ℕ}
    (hs : Unary ε ok enc s) (hq : ∀ c, Unary ε ok enc (fun x => q x c)) (t : Fin e × Bool) :
    Builds ε ok enc (fun x => site (s x) (q x) t) := by
  have h : Unary ε ok enc (fun x => if t.2 then q x t.1 else s x) := by
    cases t.2
    · simp only [Bool.false_eq_true,ite_false]
      exact hs
    · simp only [ite_true]
      exact hq _
  exact (Builds.const enc [t.2]).append
    (Unary.add (Unary.const enc t.1.val) (Unary.mul (Unary.const enc e) h))

theorem query_code {b : X → Sheets (Color G)} (h : Provided ε ok enc b) :
    Builds ε ok enc (fun x => onSheets G (b x)) := by
  have hp := Builds.collect (n := fun x => (b x).n) (fun x i => tape G (b x) i)
    h.order (Builds.vectorize _ (fun v => Builds.vectorize _ fun j =>
      build_site (X := Range (fun x => (b x).n)) (q := fun a c => ((b a.1).wire c a.2).val)
        (Unary.index _ _) h.next (ends G ⟨v,j⟩)))
  have hm := Unary.mul h.order (Unary.const enc G.vertices)
  have he := Unary.mul h.order (Unary.const enc G.edges)
  have hl := h.order.repeatWith (Builds.const enc (labels (List.ofFn G.graph.label)))
  refine (hl.append ((Builds.const enc [false]).append (hm.field (he.field hp)))).congr ?_
  intro x
  rw [input_expand]
  simp [unary]

end Holant.Many
